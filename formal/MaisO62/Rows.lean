import MaisO62.Chart
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-!
# Rows of the core in the chart, and the corrections from the doublets
-/

namespace MaisO62

open Finset Module Matrix Polynomial

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

/-- The linear functional on `NN Z` carried by a doublet. -/
lemma Aligned.func (A : Aligned X Y Z) {p : ZMod 9} (hp : p ∈ six) (h2 : (pur X p).card = 2) :
    ∃ s u, s ≠ u ∧ pur X p = {s, u} ∧ ∃ ws wu : ℂ, ws ≠ 0 ∧ wu ≠ 0 ∧
      (∀ r ∈ NN Z, ws * r s + wu * r u = 0) ∧ Y s p * Y u (-p) - Y s (-p) * Y u p ≠ 0 := by
  have T := A.tri
  have hpp := six_ne_neg p hp
  obtain ⟨ξ, hξ⟩ := A.propZ hp h2
  obtain ⟨s, u, hsu, he⟩ := card_eq_two.1 h2
  let v : ZMod 9 → ℂ := fun k => if k = p then ξ else if k = -p then -1 else 0
  have vp : v p = ξ := by simp [v]
  have vn : v (-p) = -1 := by simp [v, Ne.symm hpp]
  have v0 : ∀ l, l ≠ p → l ≠ -p → v l = 0 := fun l h1 h2 => by simp [v, h1, h2]
  have hoff : ∀ t ∉ pur X p, Z t ⬝ᵥ v = 0 := by
    intro t ht
    rw [sum_pair_support hpp _ _ v0, vp, vn, hξ t ht]; ring
  have hs : PureAt p (X s) := mem_pur.1 (by rw [he]; simp)
  have hu : PureAt p (X u) := mem_pur.1 (by rw [he]; simp)
  have xs : X s (-p) ≠ 0 := by rw [T.Xn]; simpa using pure_ne T hs
  have xu : X u (-p) ≠ 0 := by rw [T.Xn]; simpa using pure_ne T hu
  have ys := pure_ne A.swap12.tri (A.pur_all hs).1
  have yu := pure_ne A.swap12.tri (A.pur_all hu).1
  have comb : ∀ k l, (Z s ⬝ᵥ v) * (X s k * Y s l) + (Z u ⬝ᵥ v) * (X u k * Y u l)
      = if k = l ∧ k ∈ six then v k else 0 := by
    intro k l
    rw [← T.comb v k l, ← sum_pair (f := fun t => (Z t ⬝ᵥ v) * (X t k * Y t l)) hsu, ← he]
    exact sum_subset (subset_univ _) fun t _ ht => by rw [hoff t ht, zero_mul]
  have m1 := comb (-p) p
  have m2 := comb (-p) (-p)
  rw [ite_eq_right (fun e => hpp e.1.symm)] at m1
  rw [ite_eq_left ⟨rfl, six_neg p hp⟩, vn] at m2
  have ws0 : Z s ⬝ᵥ v ≠ 0 := by
    intro e
    rw [e, zero_mul, zero_add] at m1 m2
    have := (mul_eq_zero.1 m1).resolve_right (mul_ne_zero xu yu)
    rw [this, zero_mul] at m2; norm_num at m2
  have wu0 : Z u ⬝ᵥ v ≠ 0 := by
    intro e
    rw [e, zero_mul, add_zero] at m1 m2
    have := (mul_eq_zero.1 m1).resolve_right (mul_ne_zero xs ys)
    rw [this, zero_mul] at m2; norm_num at m2
  refine ⟨s, u, hsu, he, _, _, ws0, wu0, fun r hr => ?_, fun e => ys ?_⟩
  · rw [← sum_pair (f := fun t => (Z t ⬝ᵥ v) * r t) hsu, ← he,
      sum_subset (subset_univ (pur X p)) fun t _ ht => by rw [hoff t ht, zero_mul]]
    simp only [dotProduct, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun l _ => ?_
    have : ∀ t, Z t l * v l * r t = v l * (Z t l * r t) := fun t => by ring
    simp only [this, ← mul_sum]
    by_cases hl : l ∈ six
    · rw [mem_NN.1 hr l hl, mul_zero]
    · rw [v0 l (fun e => hl (e ▸ hp)) (fun e => hl (e ▸ six_neg p hp)), zero_mul]
  · linear_combination -Y s (-p) * m1 + Y s p * m2 - (Z u ⬝ᵥ v) * X u (-p) * e

lemma Core.sq_mem (C : Core X Y Z c) (k : ZMod 9) : (fun t => sq X c t k) ∈ NN Z :=
  fun m _ => C.sqX m k

/-- A quadratic row at a pure position. -/
lemma sq_pure {q k : ZMod 9} {t : Fin 11} (h : PureAt q (X t)) (h0 : k ≠ 0) (h1 : k ≠ 2 * q)
    (h2 : k ≠ -(2 * q)) : sq X c t k = 2 * c t * X t k := by
  rw [sq, ite_eq_right h0, sum_eq_zero, zero_add]
  intro r _
  by_cases r1 : r = q
  · rw [h (k - r) (fun e => h1 (by rw [r1] at e; linear_combination e))
      (fun e => h0 (by rw [r1] at e; linear_combination e)), mul_zero]
  by_cases r2 : r = -q
  · rw [h (k - r) (fun e => h0 (by rw [r2] at e; linear_combination e))
      (fun e => h2 (by rw [r2] at e; linear_combination e)), mul_zero]
  rw [h r r1 r2, zero_mul]

lemma two_facts : ∀ q ∈ six, 2 * q ≠ 0 ∧ 2 * q ≠ q ∧ 2 * q ≠ -q ∧ q ≠ 2 * q ∧ q ≠ -(2 * q) ∧
    2 * q ∈ six := by decide

lemma sq_pure_two {q : ZMod 9} (hq : q ∈ six) {t : Fin 11} (h : PureAt q (X t)) :
    sq X c t (2 * q) = X t q * X t q := by
  obtain ⟨h0, h1, h2, -⟩ := two_facts q hq
  rw [sq, ite_eq_right h0, h (2 * q) h1 h2, mul_zero, add_zero, Finset.sum_eq_single q]
  · congr 2; ring
  · intro r _ hr
    by_cases r2 : r = -q
    · rw [h (2 * q - r), mul_zero]
      · intro e; rw [r2] at e; exact h0 (by linear_combination e)
      · intro e; rw [r2] at e
        have : 4 * q = 0 := by linear_combination e
        exact absurd this (by clear h e hr r2 h0 h1 h2; revert q; decide)
    · rw [h r hr r2, zero_mul]
  · intro h; exact absurd (mem_univ q) h

/-- The bias vanishes on every doublet. -/
lemma Core.bias (C : Core X Y Z c) {p : ZMod 9} (hp : p ∈ six) (h2 : (pur X p).card = 2) :
    ∀ t ∈ pur X p, c t = 0 := by
  have A := C.aligned
  have T := A.tri
  obtain ⟨s, u, hsu, he, ws, wu, ws0, wu0, hf, hd⟩ := A.func hp h2
  have hs : PureAt p (X s) := mem_pur.1 (by rw [he]; simp)
  have hu : PureAt p (X u) := mem_pur.1 (by rw [he]; simp)
  obtain ⟨-, -, -, h3, h4, -⟩ := two_facts p hp
  have e1 := hf _ (C.sq_mem p)
  have e2 := hf _ (T.off_mem (six_ne_neg p hp))
  simp only [sq_pure hs (six_ne_zero p hp) h3 h4, sq_pure hu (six_ne_zero p hp) h3 h4] at e1
  have xs := pure_ne T hs
  have xu := pure_ne T hu
  have ys := pure_ne A.swap12.tri (A.pur_all hs).1
  have g1 : (c s : ℂ) * Y u (-p) = c u * Y s (-p) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ws0 xs) (mul_ne_zero wu0 xu))
    linear_combination (wu * X u p * Y u (-p) / 2) * e1 - (wu * X u p * c u) * e2
  have g2 : (c s : ℂ) * Y u p = c u * Y s p := by
    have := congrArg conj g1
    simpa [T.Yn] using this
  have cs : (c s : ℂ) = 0 := by
    apply (mul_eq_zero.1 (?_ : (c s : ℂ) * (Y s p * Y u (-p) - Y s (-p) * Y u p) = 0)).resolve_right hd
    linear_combination Y s p * g1 - Y s (-p) * g2
  have cu : (c u : ℂ) = 0 := by
    rw [cs, zero_mul] at g2
    exact (mul_eq_zero.1 g2.symm).resolve_right ys
  intro t ht
  rw [he, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl <;> assumption_mod_cast

/-- On a doublet the first factor is a multiple of the conjugate of the second. -/
lemma Core.lam_doublet (C : Core X Y Z c) {p : ZMod 9} (hp : p ∈ six) (h2 : (pur X p).card = 2) :
    ∃ l : ℂ, l ≠ 0 ∧ ∀ t ∈ pur X p, X t p = l * Y t (-p) := by
  have A := C.aligned
  have T := A.tri
  obtain ⟨s, u, hsu, he, ws, wu, ws0, wu0, hf, hd⟩ := A.func hp h2
  have hs : PureAt p (X s) := mem_pur.1 (by rw [he]; simp)
  have hu : PureAt p (X u) := mem_pur.1 (by rw [he]; simp)
  have e1 := hf _ (C.sq_mem (2 * p))
  have e2 := hf _ (T.off_mem (six_ne_neg p hp))
  simp only [sq_pure_two hp hs, sq_pure_two hp hu] at e1
  have xs := pure_ne T hs
  have xu := pure_ne T hu
  have ys : Y s (-p) ≠ 0 := by
    rw [T.Yn]; simpa using pure_ne A.swap12.tri (A.pur_all hs).1
  refine ⟨X s p / Y s (-p), div_ne_zero xs ys, fun t ht => ?_⟩
  rw [he, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl
  · field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff ys]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ws0 xs) (mul_ne_zero wu0 xu))
    linear_combination (wu * X t p * Y s (-p) * ws * X s p / ws) * 0 +
      (ws * X s p * Y s (-p)) * e1 - (ws * X s p * X s p) * e2

/-- The corrected quadratic rows live on the dense positions. -/
theorem Core.rows (C : Core X Y Z c) : ∃ lam : ZMod 9 → ℂ, ∀ p ∈ six,
    ((pur X p).card = 0 → lam p = 0) ∧
    ((pur X p).card = 2 → lam p ≠ 0 ∧ ∀ t ∈ pur X p, X t p = lam p * Y t (-p)) ∧
    (fun t => sq X c t (2 * p) - lam p * (X t p * Y t (-p))) ∈ NN Z ∧
    ∀ t ∉ dns X, sq X c t (2 * p) - lam p * (X t p * Y t (-p)) = 0 := by
  classical
  have A := C.aligned
  have hex : ∀ p, ∃ l : ℂ, p ∈ six → ((pur X p).card = 0 → l = 0) ∧
      ((pur X p).card = 2 → l ≠ 0 ∧ ∀ t ∈ pur X p, X t p = l * Y t (-p)) := by
    intro p
    by_cases hp : p ∈ six
    · rcases A.doublets hp with h | h
      · exact ⟨0, fun _ => ⟨fun _ => rfl, fun h' => by omega⟩⟩
      · obtain ⟨l, h1, h2⟩ := C.lam_doublet hp h
        exact ⟨l, fun _ => ⟨fun h' => by omega, fun _ => ⟨h1, h2⟩⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose lam hlam using hex
  refine ⟨lam, fun p hp => ⟨(hlam p hp).1, (hlam p hp).2, ?_, fun t ht => ?_⟩⟩
  · exact Submodule.sub_mem _ (C.sq_mem (2 * p))
      (Submodule.smul_mem _ (lam p) (A.tri.off_mem (six_ne_neg p hp)))
  · rw [mem_dns] at ht
    push Not at ht
    obtain ⟨q, hq, hqt⟩ := ht
    have hq1 := mem_pur.1 hqt
    have hcq : (pur X q).card = 2 := (A.doublets hq).resolve_left fun e => by
      rw [card_eq_zero.1 e] at hqt; simp at hqt
    by_cases hpq : p = q ∨ p = -q
    · have hpt : t ∈ pur X p := by
        rcases hpq with rfl | rfl
        · exact hqt
        · rwa [pur_neg]
      have hcp : (pur X p).card = 2 := by
        rcases hpq with rfl | rfl
        · exact hcq
        · rwa [pur_neg]
      rw [sq_pure_two hp (mem_pur.1 hpt)]
      linear_combination X t p * ((hlam p hp).2 hcp).2 t hpt
    · rw [not_or] at hpq
      have inj : ∀ a b : ZMod 9, 2 * a = 2 * b → a = b := by decide
      rw [sq_pure hq1 (two_facts p hp).1 (fun e => hpq.1 (inj _ _ e))
        (fun e => hpq.2 (inj _ _ (by rw [e]; ring))), C.bias hq hcq t hqt, hq1 p hpq.1 hpq.2]
      simp

/-- The rows at the two frequencies of order three. -/
lemma Core.row_three (C : Core X Y Z c) {k : ZMod 9} (hk : k = 3 ∨ k = 6) :
    (fun t => sq X c t k) ∈ NN Z ∧ ∀ t ∉ dns X, sq X c t k = 0 := by
  refine ⟨C.sq_mem k, fun t ht => ?_⟩
  rw [mem_dns] at ht
  push Not at ht
  obtain ⟨q, hq, hqt⟩ := ht
  have hf : ∀ q ∈ six, ∀ k : ZMod 9, (k = 3 ∨ k = 6) → k ≠ 0 ∧ k ≠ 2 * q ∧ k ≠ -(2 * q) ∧ k ∉ six := by
    decide
  obtain ⟨h0, h1, h2, h3⟩ := hf q hq k hk
  rw [sq_pure (mem_pur.1 hqt) h0 h1 h2, C.tri.Xo t k h3, mul_zero]

/-- The chart of a core. -/
structure Core.CC (X Y Z : Fam) (L : Finset (ZMod 9)) (s α β : Fin 11 → ℝ)
    (z a b : ZMod 9 → ℂ) : Prop where
  α0 : ∀ t ∈ dns X, α t ≠ 0
  β0 : ∀ t ∈ dns X, β t ≠ 0
  a0 : ∀ l ∈ L, a l ≠ 0
  b0 : ∀ l ∈ L, b l ≠ 0
  sz : ∀ t ∈ dns X, ∀ l ∈ L, (s t : ℂ) - z l ≠ 0
  zi : ∀ k ∈ L, ∀ l ∈ L, z k = z l → k = l
  nd : ∀ l ∈ L, (pur X l).card = 0 → z (-l) = conj (z l) ∧ a (-l) = conj (a l) ∧ b (-l) = conj (b l)
  db : ∀ l ∈ L, (pur X l).card = 2 → conj (z l) = z l
  hx : ∀ t ∈ dns X, ∀ l ∈ L, X t l = α t * a l / (s t - z l)
  hy : ∀ t ∈ dns X, ∀ l ∈ L, Y t l = β t * b l / (s t - z l)
  inj : ∀ t ∈ dns X, ∀ u ∈ dns X, s t = s u → t = u
  row : ∀ r ∈ NN Z, (∀ t ∉ dns X, r t = 0) → ∃ Q : ℂ[X], Q.natDegree ≤ L.card - 2 ∧
    ∀ t ∈ dns X, r t * ∏ l ∈ L, ((s t : ℂ) - z l) = α t * β t * Q.eval (s t : ℂ)

theorem Aligned.cc (A : Aligned X Y Z) {L : Finset (ZMod 9)} (hL : Labels X L)
    (hc : L.card + (L.filter fun p => (pur X p).card = 2).card = 6) (h3 : 3 ≤ L.card) :
    ∃ s α β z a b, Core.CC X Y Z L s α β z a b := by
  classical
  have T := A.tri
  have P := A.param hL hc
  -- conjugation data
  let σ : ZMod 9 → ZMod 9 := fun l => if (pur X l).card = 0 then -l else l
  have mk : ∀ W : Fam, (∀ t k, W t (-k) = conj (W t k)) → (∀ t ∈ dns X, ∀ k ∈ L, W t k ≠ 0) →
      (∀ p ∈ six, (pur X p).card = 2 → ∃ ξ : ℂ, ∀ t ∉ pur X p, W t (-p) = ξ * W t p) →
      ∃ κ : ZMod 9 → ℂ, ConjData (dns X) L W σ κ ∧ ∀ l, (pur X l).card = 0 → κ l = 1 := by
    intro W Wn Wz hW
    have hex : ∀ l, ∃ k : ℂ, l ∈ L → k ≠ 0 ∧ ((pur X l).card = 0 → k = 1) ∧
        ∀ t ∈ dns X, conj (W t l) = k * W t (σ l) := by
      intro l
      by_cases hl : l ∈ L
      · rcases A.doublets (hL.sub hl) with h | h
        · exact ⟨1, fun _ => ⟨one_ne_zero, fun _ => rfl, fun t _ => by
            simp only [σ, h, ite_true, one_mul, Wn]⟩⟩
        · obtain ⟨ξ, hξ⟩ := hW l (hL.sub hl) h
          have hh : ∀ t ∈ dns X, conj (W t l) = ξ * W t l := fun t ht => by
            rw [← Wn, hξ t (mem_dns.1 ht l (hL.sub hl))]
          by_cases hx : ξ = 0
          · refine ⟨1, fun _ => ⟨one_ne_zero, fun e => by omega, fun t ht => ?_⟩⟩
            exfalso
            have := hh t ht
            rw [hx, zero_mul, map_eq_zero] at this
            exact Wz t ht l hl this
          · exact ⟨ξ, fun _ => ⟨hx, fun e => by omega, fun t ht => by
              have : σ l = l := ite_eq_right (by omega)
              rw [this, hh t ht]⟩⟩
      · exact ⟨1, fun h => absurd h hl⟩
    choose k hk using hex
    refine ⟨fun l => if (pur X l).card = 0 then 1 else k l, ⟨fun l hl => ?_, fun l hl => ?_,
      fun l hl t ht => ?_⟩, fun l h => by simp [h]⟩
    · by_cases h : (pur X l).card = 0
      · simp only [σ, h, ite_true]; exact (hL.neg l hl).2 h
      · simp only [σ, h, ite_false]; exact hl
    · by_cases h : (pur X l).card = 0
      · simp [h]
      · simp only [h, ite_false]; exact (hk l hl).1
    · by_cases h : (pur X l).card = 0
      · simp only [h, ite_true]; rw [(hk l hl).2.2 t ht, (hk l hl).2.1 h]
      · simp only [h, ite_false]; exact (hk l hl).2.2 t ht
  obtain ⟨κ, cX, k1⟩ := mk X T.Xn P.nzX fun p hp h => A.propX hp h
  obtain ⟨κ', cY, k2⟩ := mk Y T.Yn P.nzY fun p hp h => A.propY hp h
  obtain ⟨s, α, β, z, a, b, H⟩ := P.chart h3 cX cY
  refine ⟨s, α, β, z, a, b, ⟨H.α0, H.β0, H.a0, H.b0, H.sz, H.zi, fun l hl h => ?_, fun l hl h => ?_,
    H.hx, H.hy, fun t ht u hu htu => ?_, fun r hr hr0 => ?_⟩⟩
  · have hσ : σ l = -l := ite_eq_left h
    have e1 := H.zc l hl
    have e2 := H.ac l hl
    have e3 := H.bc l hl
    rw [hσ] at e1 e2 e3
    rw [k1 l h, one_mul] at e2
    rw [k2 l h, one_mul] at e3
    exact ⟨e1, e2.symm, e3.symm⟩
  · have hσ : σ l = l := ite_eq_right (by omega)
    have := H.zc l hl
    rw [hσ] at this; exact this.symm
  · -- equal nodes give proportional products
    by_contra hne
    have at0 : (α t : ℂ) ≠ 0 := by exact_mod_cast H.α0 t ht
    have bt0 : (β t : ℂ) ≠ 0 := by exact_mod_cast H.β0 t ht
    have px : ∀ k, X u k * α t = α u * X t k := by
      intro k
      by_cases hk : k ∈ six
      · rcases hL.cov k hk with h | h
        · rw [H.hx t ht k h, H.hx u hu k h, htu]; ring
        · have := congrArg conj (show X u (-k) * α t = α u * X t (-k) by
            rw [H.hx t ht _ h, H.hx u hu _ h, htu]; ring)
          simpa [T.Xn] using this
      · rw [T.Xo u k hk, T.Xo t k hk]; ring
    have py : ∀ k, Y u k * β t = β u * Y t k := by
      intro k
      by_cases hk : k ∈ six
      · rcases hL.cov k hk with h | h
        · rw [H.hy t ht k h, H.hy u hu k h, htu]; ring
        · have := congrArg conj (show Y u (-k) * β t = β u * Y t (-k) by
            rw [H.hy t ht _ h, H.hy u hu _ h, htu]; ring)
          simpa [T.Yn] using this
      · rw [T.Yo u k hk, T.Yo t k hk]; ring
    have h0 := congrFun (T.li (fun j => if j = u then (α t : ℂ) * β t else
      if j = t then -(α u * β u : ℂ) else 0) (by
      ext k l
      simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
        Matrix.zero_apply]
      rw [← sum_subset (subset_univ {u, t}) fun j _ hj => by
        simp only [mem_insert, mem_singleton, not_or] at hj
        simp [hj.1, hj.2], sum_pair (Ne.symm hne)]
      simp only [ite_true, hne, ite_false]
      linear_combination (Y u l * β t) * px k + (α u * X t k) * py l)) u
    simp only [ite_true, Pi.zero_apply] at h0
    exact mul_ne_zero at0 bt0 h0
  · obtain ⟨N, hN, hdim⟩ := A.exists_N0 hL
    obtain ⟨b', hb'⟩ : L.Nonempty := card_pos.1 (by omega)
    obtain ⟨m, hm⟩ := P.expand (N := N) (by omega) (fun k hk l hl hkl => by
      have : (fun t => if t ∈ dns X then X t k * Y t l else 0) = fun t => X t k * Y t l := by
        funext t
        by_cases ht : t ∈ dns X
        · simp [ht]
        · simp only [ht, ite_false]; exact (A.off_zero hL hk hl hkl ht).symm
      rw [this, hN]
      exact ⟨T.off_mem hkl, fun t ht => A.off_zero hL hk hl hkl ht⟩) hb' ((hN r).2 ⟨hr, hr0⟩)
    refine ⟨∑ j ∈ L.erase b', C (m j * a j * b b') * ∏ l ∈ (L.erase b').erase j, (Polynomial.X - C (z l)),
      ?_, fun t ht => ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      refine le_trans (natDegree_C_mul_le _ _) ?_
      refine le_trans (natDegree_prod_le _ _) ?_
      refine le_trans (sum_le_card_nsmul _ _ 1 fun l _ => by
        exact le_of_eq (natDegree_X_sub_C _)) ?_
      rw [card_erase_of_mem hj, card_erase_of_mem hb', smul_eq_mul, mul_one]; omega
    · rw [hm t ht, eval_finsetSum, sum_mul, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := mem_erase.1 hj
      rw [H.hx t ht j hj2, H.hy t ht b' hb', ← mul_prod_erase L _ hb',
        ← mul_prod_erase (L.erase b') _ hj]
      have n1 := H.sz t ht j hj2
      have n2 := H.sz t ht b' hb'
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      field_simp

/-- The correction constant is not a real multiple of the leading coefficient. -/
lemma Core.CC.nonreal {L : Finset (ZMod 9)} {s α β : Fin 11 → ℝ} {z a b : ZMod 9 → ℂ}
    (H : Core.CC X Y Z L s α β z a b) (T : Tri X Y Z) (hL : Labels X L) {p : ZMod 9} (hp : p ∈ L)
    (h2 : (pur X p).card = 2) {l : ℂ} (hl : l ≠ 0) (hd : ∀ t ∈ pur X p, X t p = l * Y t (-p))
    (τ : ℝ) (h : l * conj (b p) = τ * a p) : False := by
  have hp6 := hL.sub hp
  have b0 := H.b0 p hp
  have a0 := H.a0 p hp
  have cb0 : conj (b p) ≠ 0 := by rwa [Ne, map_eq_zero]
  have t0 : (τ : ℂ) ≠ 0 := by
    intro e; rw [e, zero_mul] at h; exact mul_ne_zero hl cb0 h
  have cl : conj l ≠ 0 := by rwa [Ne, map_eq_zero]
  -- `X_p Y_p` is `l` times a real row
  have key : ∀ t, conj l * (X t p * Y t p) = l * (X t (-p) * Y t (-p)) := by
    intro t
    by_cases ht : t ∈ dns X
    · rw [T.Xn, T.Yn, H.hx t ht p hp, H.hy t ht p hp]
      have hz := H.db p hp h2
      have n := H.sz t ht p hp
      simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal, hz]
      have h' := congrArg conj h
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at h'
      rw [div_mul_div_comm, div_mul_div_comm, mul_div_assoc', mul_div_assoc',
        div_left_inj₀ (mul_ne_zero n n)]
      apply mul_left_cancel₀ t0
      linear_combination (α t * β t : ℂ) * ((-(conj l * b p)) * h + (l * conj (b p)) * h')
    · rw [mem_dns] at ht
      push Not at ht
      obtain ⟨q, hq, hqt⟩ := ht
      by_cases hpq : p = q ∨ p = -q
      · have hpt : t ∈ pur X p := by
          rcases hpq with rfl | rfl
          · exact hqt
          · rwa [pur_neg]
        have e := hd t hpt
        have e' := congrArg conj e
        rw [map_mul, ← T.Xn, ← T.Yn, neg_neg] at e'
        rw [e, e']; ring
      · rw [not_or] at hpq
        rw [T.Xn, mem_pur.1 hqt p hpq.1 hpq.2]; simp
  have h1 := T.tens p p p
  have h2 := T.tens (-p) (-p) p
  rw [ite_eq_left ⟨rfl, rfl, hp6⟩] at h1
  rw [ite_eq_right (fun e => six_ne_neg p hp6 e.2.1.symm)] at h2
  have : conj l * ∑ t, X t p * Y t p * Z t p = l * ∑ t, X t (-p) * Y t (-p) * Z t p := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun t _ => by linear_combination Z t p * key t
  rw [h1, h2, mul_one, mul_zero] at this
  exact cl this

end

end MaisO62
