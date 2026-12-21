import MaisO62.Coupled

/-!
# Product rank thirteen is impossible at width fifteen
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {H : ℕ} {x y : Fin H → ZMod 9 → ℂ} {c : Fin H → ℝ}

/-- A residual line is spanned by any of its nonzero members. -/
lemma span_one (hr : rk ℂ (full x y c) univ ≤ rk ℂ (prods x y) univ + 1) {m : OneIn}
    (hm : InL x y c m) (m0 : m ≠ 0) {l : OneIn} (hl : InL x y c l) : ∃ s : ℂ, l = s • m := by
  by_contra hcon
  push Not at hcon
  have h3 : LinearIndependent ℂ ![m, l] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ht : t = 0 := by
      by_contra ht
      apply hcon (-(t⁻¹ * s))
      have : t • l = -(s • m) := eq_neg_of_add_eq_zero_right hst
      rw [neg_smul, mul_smul, ← smul_neg, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [ht, zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.1 hst).resolve_right m0, ht⟩
  have := rk_full_ge (x := x) (y := y) (c := c) ![m, l]
    (by intro a; fin_cases a
        · exact hm
        · exact hl)
    (by
      let g : OneIn →ₗ[ℂ] Matrix (ZMod 9) (ZMod 9) ℂ × OneIn := LinearMap.inr ℂ _ _
      exact h3.map' g (LinearMap.ker_eq_bot.2 (LinearMap.inr_injective)))
  omega

/-- If a block has no bias part in the first input, it has none in the second. -/
lemma Block.bias (E : Exact H x y c) {i : ZMod 9} {B : Finset (Fin H)} (b : Block x y i B)
    (hi : 3 * i ≠ 0)
    (h0 : ∀ j ∈ B, ∀ j' ∈ B, (part x y c B (pt x y i j j')).1 i = 0) : ∀ j ∈ B, c j = 0 := by
  obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts i hi
  have R := E.red
  have key : ∀ j ∈ B, ∀ j' ∈ B, (x j' i * y j' (-i)) * ((c j : ℂ) * x j i)
      = (x j i * y j (-i)) * ((c j' : ℂ) * x j' i) := by
    intro j hj j' hj'
    have := h0 j hj j' hj'
    rw [(b.vals hi _).2.1, sum_pt hj hj' fun a => (c a : ℂ) * x a i] at this
    linear_combination (1 / 2) * this
  intro j0 hj0
  by_contra hc
  have hc0 : (c j0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have x0 := b.xi j0 hj0
  have y0 := b.yi j0 hj0
  have y0' := b.yn R hj0
  have x0' : x j0 (-i) ≠ 0 := by rw [R.x_neg]; simpa using x0
  -- the right factors have a fixed direction
  have e1 : ∀ j ∈ B, (c j : ℂ) * y j0 (-i) = (c j0 : ℂ) * y j (-i) := by
    intro j hj
    apply mul_left_cancel₀ (mul_ne_zero x0 (b.xi j hj))
    linear_combination key j hj j0 hj0
  have e2 : ∀ j ∈ B, (c j : ℂ) * y j0 i = (c j0 : ℂ) * y j i := by
    intro j hj
    have := congrArg conj (e1 j hj)
    rwa [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← R.y_neg, ← R.y_neg,
      neg_neg] at this
  have e3 : ∀ j ∈ B, y j (-i) * y j0 i = y j i * y j0 (-i) := by
    intro j hj
    apply mul_left_cancel₀ hc0
    linear_combination y j0 (-i) * e2 j hj - y j0 i * e1 j hj
  apply b.indep
  refine ⟨(x j0 (-i) * y j0 (-i)) / (x j0 i * y j0 i), fun j hj => ?_⟩
  have cr := b.cross j hj j0 hj0
  have xj := b.xi j hj
  have yj := b.yi j hj
  have e4 : x j i * x j0 (-i) * y j0 (-i) ^ 1 * (y j i * y j0 (-i))
      = x j (-i) * y j i * x j0 i * y j0 (-i) * y j0 (-i) * 1 + 0 := by
    have : (x j i * y j (-i)) * (x j0 (-i) * y j0 i) = x j i * x j0 (-i) * (y j i * y j0 (-i)) := by
      linear_combination x j i * x j0 (-i) * e3 j hj
    rw [this] at cr
    linear_combination y j0 (-i) * cr
  have e5 : x j i * x j0 (-i) = x j (-i) * x j0 i := by
    apply mul_left_cancel₀ (mul_ne_zero yj (mul_ne_zero y0' y0'))
    linear_combination e4
  field_simp
  linear_combination (-(y j (-i) * y j0 i)) * e5 + x j i * x j0 (-i) * e3 j hj

lemma pair_mem : ∀ h i : ZMod 9, 3 * h ≠ 0 → 3 * i ≠ 0 → Disjoint (four4 h) {i, -i} →
    ({i, -i} : Finset (ZMod 9)) = {4 * h, -(4 * h)} := by decide

lemma pair_facts7 : ∀ U : Finset (ZMod 9), Sym U →
    (U.filter fun i => 3 * i ≠ 0).card = 0 → (U.filter fun i => 3 * i = 0).card = 2 →
    ∃ i, i ≠ 0 ∧ 3 * i = 0 ∧ U = {i, -i} := by decide +kernel

lemma k_facts : ∀ h : ZMod 9, 3 * h ≠ 0 →
    3 * (4 * h) ≠ 0 ∧ ¬ Near (4 * h) (3 * h) ∧ 2 * (4 * h) = -h ∧ 2 * (2 * h) = 4 * h ∧
    ¬ Near (4 * h) (2 * h) := by decide

theorem no_thirteen (E : Exact H x y c) (h13 : rk ℂ (prods x y) univ = 13)
    (h14 : rk ℂ (full x y c) univ ≤ 14) : False := by
  classical
  have R := E.red
  have hr : rk ℂ (full x y c) univ ≤ rk ℂ (prods x y) univ + 1 := by omega
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_decomp (K := ℂ) (fam x y) (used x y)
  have hC : ∀ q ∈ P, Comp x y q := fun q hq =>
    ⟨p3 ▸ subset_biUnion_of_mem id hq, p1 q hq, fun d hd => p5 d hd q hq⟩
  have hU : P.biUnion (fun q => q.toRight) = univ.erase (0 : ZMod 9) := by
    ext i
    simp only [mem_biUnion, mem_toRight, mem_erase, mem_univ, and_true]
    rw [← inr_mem_used (x := x) (y := y), ← p3, mem_biUnion]; rfl
  have hdis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p.toRight q.toRight := by
    intro p hp q hq hpq
    rw [disjoint_left]
    intro i h1 h2
    exact disjoint_left.1 (p2 hp hq hpq) (mem_toRight.1 h1) (mem_toRight.1 h2)
  let u : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => (q.toRight.filter fun i => 3 * i ≠ 0).card
  let w : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => (q.toRight.filter fun i => 3 * i = 0).card
  have hu : ∑ q ∈ P, u q = 6 := by
    rw [← card_biUnion fun p hp q hq hpq =>
      disjoint_filter_filter (hdis p hp q hq hpq), ← filter_biUnion, hU]
    decide
  have hw : ∑ q ∈ P, w q = 2 := by
    rw [← card_biUnion fun p hp q hq hpq =>
      disjoint_filter_filter (hdis p hp q hq hpq), ← filter_biUnion, hU]
    decide
  have hsym : ∀ q ∈ P, Sym q.toRight := fun q hq =>
    ⟨fun i hi => mem_toRight.2 (unit_neg_mem R (fun d hd => p5 d hd q hq)
        (inr_mem_used.1 ((hC q hq).sub (mem_toRight.1 hi))) (mem_toRight.1 hi)),
      fun h => (inr_mem_used (x := x) (y := y)).1 ((hC q hq).sub (mem_toRight.1 h)) rfl⟩
  -- numerical type of a component
  have htype : ∀ q ∈ P, q.toRight.card = u q + w q ∧ u q ∈ ({0, 2, 4, 6} : Finset ℕ) ∧
      w q ∈ ({0, 2} : Finset ℕ) ∧ 2 * q.toRight.card ≤ rk ℂ (fam x y) q + 1 ∧
      1 ≤ rk ℂ (fam x y) q := by
    intro q hq
    have hb := (hC q hq).bound
    have hx := card_le_rk x q
    have hy := card_le_rk y q
    obtain ⟨a, ha⟩ := (p1 q hq).1
    exact ⟨pair_facts1 _ (hsym q hq), pair_facts2 _ (hsym q hq), pair_facts3 _ (hsym q hq),
      by omega, rk_pos ha (mem_filter.1 ((hC q hq).sub ha)).2.1⟩
  -- tight single primitive pairs
  let Tt := P.filter fun q => u q = 2 ∧ w q = 0 ∧ rk ℂ (fam x y) q = 3
  have hblock : ∀ q ∈ Tt, ∃ i, 3 * i ≠ 0 ∧ q.toRight = {i, -i} ∧ Block x y i q.toLeft := by
    intro q hq
    obtain ⟨hqP, a, b, d⟩ := mem_filter.1 hq
    obtain ⟨i, hi, hqi⟩ := pair_facts4 _ (hsym q hqP) (by have := (htype q hqP).1; omega) a
    obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts i hi
    exact ⟨i, hi, hqi, Block.of_tight E i0 ine hqi (hC q hqP).sub (p1 q hqP) d (hC q hqP).split⟩
  have hTt : Tt.card ≤ 1 := by
    by_contra hcon
    obtain ⟨q, hq, q', hq', hne⟩ := one_lt_card.1 (show 1 < Tt.card by omega)
    obtain ⟨i, hi, hqi, bi⟩ := hblock q hq
    obtain ⟨i', hi', hqi', bi'⟩ := hblock q' hq'
    have hd := hdis q (mem_filter.1 hq).1 q' (mem_filter.1 hq').1 hne
    rw [hqi, hqi'] at hd
    have h1 : i' ≠ i := fun e => by simp [e] at hd
    have h2 : i' ≠ -i := fun e => by simp [e] at hd
    obtain ⟨l, hl, hl1⟩ := bi.exX E hi
    obtain ⟨l', hl', hl1'⟩ := bi'.exX E hi'
    have toR : ∀ {i l}, At x y c i l → l.1 (2 * i) ≠ 0 → Residual x y c i l := fun hl h =>
      ⟨hl.1, h, fun k a b d e => (hl.2 k (by simp [Near, a, b, d, e])).1⟩
    have hli := residual_indep hi hi' h1 h2 (toR hl hl1) (toR hl' hl1')
    have := rk_full_ge (x := x) (y := y) (c := c) (n := 2) ![l, l']
      (by intro a; fin_cases a
          · exact hl.1
          · exact hl'.1)
      (by convert hli using 1
          funext a; fin_cases a <;> rfl)
    omega
  let ta : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => if q ∈ Tt then 1 else 0
  let ls : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => if 4 ≤ u q then 1 else 0
  have hta : ∑ q ∈ P, ta q = Tt.card := by
    simp only [ta, sum_ite_mem, sum_const, smul_eq_mul, mul_one]
    rw [inter_eq_right.2 (filter_subset _ _)]
  have hls : 4 * ∑ q ∈ P, ls q ≤ ∑ q ∈ P, u q := by
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    simp only [ls]; split_ifs <;> omega
  have hpiece : ∀ q ∈ P, 4 * u q + 3 * w q ≤ 2 * rk ℂ (fam x y) q + 2 * ta q + 2 * ls q ∧
      (4 * u q + 3 * w q = 2 * rk ℂ (fam x y) q + 2 * ta q + 2 * ls q →
        (u q = 0 ∧ w q = 2 ∧ rk ℂ (fam x y) q = 3) ∨ q ∈ Tt ∨
        (u q = 4 ∧ w q = 0 ∧ rk ℂ (fam x y) q = 7) ∨ 6 ≤ u q ∨
        (u q = 2 ∧ ta q = 0)) := by
    intro q hq
    obtain ⟨f1, f2, f3, f4, f5⟩ := htype q hq
    simp only [mem_insert, mem_singleton] at f2 f3
    have hl4 : ls q = if 4 ≤ u q then 1 else 0 := rfl
    by_cases ht : q ∈ Tt
    · obtain ⟨-, a, b, d⟩ := mem_filter.1 ht
      have h1 : ta q = 1 := by simp [ta, ht]
      exact ⟨by omega, fun _ => Or.inr (Or.inl ht)⟩
    · have h1 : ta q = 0 := by simp [ta, ht]
      have h2 : ¬ (u q = 2 ∧ w q = 0 ∧ rk ℂ (fam x y) q = 3) := fun e =>
        ht (mem_filter.2 ⟨hq, e⟩)
      split_ifs at hl4 with h4
      · refine ⟨by omega, fun e => ?_⟩
        rcases f2 with f2 | f2 | f2 | f2 <;> rcases f3 with f3 | f3 <;> omega
      · refine ⟨by omega, fun e => ?_⟩
        rcases f2 with f2 | f2 | f2 | f2 <;> rcases f3 with f3 | f3 <;> omega
  have hsum := sum_le_sum fun q hq => (hpiece q hq).1
  have hsum' := hsum
  simp only [sum_add_distrib, ← mul_sum] at hsum'
  rw [hu, hw, p4, hta] at hsum'
  have hused := rk_used_le R
  have hlsum : ∑ q ∈ P, ls q = 1 := by omega
  have hTt1 : Tt.card = 1 := by omega
  have hequal : ∀ q ∈ P, 4 * u q + 3 * w q = 2 * rk ℂ (fam x y) q + 2 * ta q + 2 * ls q := by
    refine (sum_eq_sum_iff_of_le fun q hq => (hpiece q hq).1).1 ?_
    refine le_antisymm hsum ?_
    simp only [sum_add_distrib, ← mul_sum]
    rw [hu, hw, p4, hta]; omega
  obtain ⟨qk, hqk⟩ := card_pos.1 (by omega : 0 < Tt.card)
  have hqkP := (mem_filter.1 hqk).1
  have uk : u qk = 2 := (mem_filter.1 hqk).2.1
  -- the coupled component
  obtain ⟨q, hq, hq4⟩ : ∃ q ∈ P, 4 ≤ u q := by
    by_contra hcon
    push Not at hcon
    have : ∑ q ∈ P, ls q = 0 := sum_eq_zero fun q hq => by
      have := hcon q hq
      simp only [ls]; rw [ite_eq_right]; omega
    omega
  have hqne : q ≠ qk := fun e => by rw [e] at hq4; omega
  have two_le : ∀ p ∈ P, p ≠ q → p ≠ qk → u p + u q + u qk ≤ 6 := by
    intro p hp h1 h2
    have hss : ({p, q, qk} : Finset _) ⊆ P := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have := sum_le_sum_of_subset (f := u) hss
    rw [hu, sum_insert (by simp [h1, h2]), sum_pair hqne] at this
    omega
  have hqq : u q + u qk ≤ 6 := by
    have hss : ({q, qk} : Finset _) ⊆ P := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have := sum_le_sum_of_subset (f := u) hss
    rwa [hu, sum_pair hqne] at this
  have hqT : q ∉ Tt := fun e => by have := (mem_filter.1 e).2.1; omega
  have hqtype : u q = 4 ∧ w q = 0 ∧ rk ℂ (fam x y) q = 7 := by
    rcases (hpiece q hq).2 (hequal q hq) with h | h | h | h | h
    · omega
    · exact absurd h hqT
    · exact h
    · omega
    · omega
  obtain ⟨h, hh, hqh⟩ := pair_facts5 _ (hsym q hq) hqtype.1 hqtype.2.1
  obtain ⟨i, hi, hqi, bi⟩ := hblock qk hqk
  obtain ⟨k3, kn3, k2, k4, kn2⟩ := k_facts h hh
  have hik : ({i, -i} : Finset (ZMod 9)) = {4 * h, -(4 * h)} := by
    refine pair_mem h i hh hi ?_
    rw [← hqh, ← hqi]; exact hdis q hq qk hqkP hqne
  have bk : Block x y (4 * h) qk.toLeft := by
    obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts _ k3
    exact Block.of_tight E i0 ine (hqi.trans hik) (hC qk hqkP).sub (p1 qk hqkP)
      (mem_filter.1 hqk).2.2.2 (hC qk hqkP).split
  obtain ⟨m, am, m1⟩ := bk.exX E k3
  have m0 : m ≠ 0 := fun e => m1 (by rw [e]; rfl)
  have hline : ∀ l, InL x y c l → ∃ s : ℂ, l = s • m := fun l hl => span_one hr am.1 m0 hl
  have refl0 : ∀ k, m.1 (-k) ≠ 0 → m.1 k ≠ 0 := by
    intro k hk e
    obtain ⟨s, hs⟩ := hline _ (am.1.refl R)
    have := congrFun (congrArg Prod.fst hs) k
    change conj (m.1 (-k)) = s * m.1 k at this
    rw [e, mul_zero] at this
    exact hk ((map_eq_zero _).1 this)
  rw [k2] at m1
  have mh : m.1 h ≠ 0 := refl0 h m1
  -- the second input
  obtain ⟨n, an, n2⟩ := bk.exY E k3
  have m2 : m.2 (2 * -(4 * h)) ≠ 0 := by
    obtain ⟨s, hs⟩ := hline n an.1
    intro e
    apply n2
    rw [hs]
    change s * m.2 _ = 0
    rw [e, mul_zero]
  -- the bias entry
  have mk : m.1 (4 * h) ≠ 0 := by
    intro e
    obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts _ k3
    have cz := bk.bias E k3 fun j hj j' hj' => by
      obtain ⟨s, hs⟩ := hline _ (bk.at_pt E i0 ine hj hj').1
      rw [hs]
      change s * m.1 _ = 0
      rw [e, mul_zero]
    obtain ⟨j, hj, j', hj', hne⟩ := bk.exX' E k3
    obtain ⟨s, hs⟩ := hline _ (bk.at_pt E i0 ine hj hj').1
    have s0 : s ≠ 0 := by
      rintro rfl
      apply hne; rw [hs, zero_smul]; rfl
    have mk2 : m.2 (4 * h) = 0 := by
      have h1 := congrFun (congrArg Prod.snd hs) (4 * h)
      rw [part_snd] at h1
      change _ = s * m.2 _ at h1
      rw [sum_eq_zero] at h1
      · exact (mul_eq_zero.1 h1.symm).resolve_left s0
      · intro a ha
        rw [sq_self k3 (bk.py a ha), cz a ha]
        simp
    have lz : ∀ l, InL x y c l → l.1 (4 * h) = 0 ∧ l.2 (4 * h) = 0 := by
      intro l hl
      obtain ⟨s, hs⟩ := hline l hl
      rw [hs]
      exact ⟨by change s * m.1 _ = 0; rw [e, mul_zero], by change s * m.2 _ = 0; rw [mk2, mul_zero]⟩
    exact no_tight_two E (hC q hq) hh hqh hqtype.2.2 (fun l hl => by rw [k4]; exact (lz l hl).1)
      (fun l hl => by rw [k4]; exact (lz _ hl.swap).2)
  have K : Coupled x y c q h m :=
    ⟨E, hC q hq, hh, hqh, hqtype.2.2, hline, (am.2 _ kn3).1, mh, by rw [k4]; exact mk⟩
  -- every relation has zero one-input part
  have szero : ∀ l, InL x y c l → (∃ k, m.1 k ≠ 0 ∧ l.1 k = 0) → l = 0 := by
    rintro l hl ⟨k, h1, h2⟩
    obtain ⟨s, hs⟩ := hline l hl
    have := congrFun (congrArg Prod.fst hs) k
    rw [h2] at this
    change 0 = s * m.1 k at this
    rw [hs, (mul_eq_zero.1 this.symm).resolve_right h1, zero_smul]
  have := rk_full_eq (x := x) (y := y) (c := c) (fun d h0 => by
    refine part_univ P p2 p3 d ?_ ?_
    · intro j hj
      have hz : prods x y j = 0 := by
        by_contra hne
        exact hj (mem_filter.2 ⟨mem_univ _, hne, by simp⟩)
      have hm : InL x y c (sq x c j, sq y c j) := by
        have := apply_mem_sp (K := ℂ) (f := full x y c) (mem_univ j)
        unfold full at this
        rwa [hz] at this
      rcases prods_eq_zero hz with hx | hy
      · exact szero _ hm ⟨h, mh, congrFun (sq_zero' hx) h⟩
      · obtain ⟨s, hs⟩ := hline _ hm
        have := congrFun (congrArg Prod.snd hs) (2 * -(4 * h))
        change sq y c j _ = s * m.2 _ at this
        rw [sq_zero' hy] at this
        rw [hs, (mul_eq_zero.1 this.symm).resolve_right m2, zero_smul]
    · intro p hp
      have hrel : ∑ j ∈ p.toLeft, d j • prods x y j = 0 := by
        have h1 : ∑ a ∈ used x y, (Sum.elim d 0 : Fin H ⊕ ZMod 9 → ℂ) a • fam x y a = 0 := by
          rw [sum_subset (subset_univ _), Fintype.sum_sum_type]
          · simpa [fam_inl] using h0
          · intro a _ ha
            rcases a with j | k
            · have : fam x y (Sum.inl j) = 0 := by
                by_contra hne
                exact ha (mem_filter.2 ⟨mem_univ _, hne, by simp⟩)
              rw [this, smul_zero]
            · simp
        have h2 := p5 _ h1 p hp
        rw [sum_split] at h2
        simpa [fam_inl] using h2
      have hInL := inL_of_rel (c := c) p.toLeft d hrel
      by_cases e1 : p = q
      · subst e1
        refine szero _ hInL ⟨4 * h, mk, ?_⟩
        rw [part_fst, ← K.kill d hrel]
        refine sum_congr rfl fun j hj => ?_
        congr 1
        -- square coefficient at `4 h`
        obtain ⟨-, -, -, hc4, -, f0, f4, -⟩ := four4_facts h hh
        have hb := (hC p hp).bound
        have hx := card_le_rk x p
        have hy := card_le_rk y p
        have hcard : p.toRight.card = 4 := by rw [hqh, hc4]
        have px : ∀ k ∉ four4 h, x j k = 0 := fun k hk =>
          pure_of_rk x p (by omega) (mem_toLeft.1 hj) (by rwa [hqh])
        rw [← k4, sq, ite_eq_right f0, px _ f4, mul_zero, add_zero, Finset.sum_eq_single (2 * h)]
        · have : 2 * (2 * h) - 2 * h = 2 * h := by ring
          rw [this]; ring
        · intro r _ hri
          by_cases hr4 : r ∈ four4 h
          · by_cases hs4 : 2 * (2 * h) - r ∈ four4 h
            · exact absurd (four4_sum h hh r hr4 hs4) hri
            · rw [px _ hs4, mul_zero]
          · rw [px _ hr4, zero_mul]
        · simp
      by_cases e2 : p = qk
      · subst e2
        exact bk.kill E k3 (fun l hl => hline l hl.1) (by rw [k2]; exact m1) mk m2 d hrel
      · have := two_le p hp e1 e2
        have up : u p = 0 := by omega
        have hpT : p ∉ Tt := fun e => by have := (mem_filter.1 e).2.1; omega
        have ht : u p = 0 ∧ w p = 2 ∧ rk ℂ (fam x y) p = 3 := by
          rcases (hpiece p hp).2 (hequal p hp) with h | h | h | h | h
          · exact h
          · exact absurd h hpT
          · omega
          · omega
          · omega
        obtain ⟨i, i0, hi3, hpi⟩ := pair_facts7 _ (hsym p hp) ht.1 ht.2.1
        have ne_neg : ∀ i : ZMod 9, i ≠ 0 → i ≠ -i := by decide
        have b := Block.of_tight E i0 (ne_neg i i0) hpi (hC p hp).sub (p1 p hp) ht.2.2 (hC p hp).split
        refine szero _ hInL ⟨h, mh, ?_⟩
        rw [part_fst]
        refine sum_eq_zero fun j hj => ?_
        have k1 : h ≠ i := by rintro rfl; exact hh hi3
        have k2' : h ≠ -i := by rintro rfl; exact hh (by rw [mul_neg, hi3, neg_zero])
        have : sq x c j h = 0 := by
          unfold sq
          split_ifs with k0
          · rfl
          rw [b.px j hj h k1 k2', mul_zero, add_zero]
          refine sum_eq_zero fun r _ => ?_
          by_cases hr : r = i ∨ r = -i
          · have := three_facts i r h hi3 hh hr
            rw [not_or] at this
            rw [b.px j hj _ this.1 this.2, mul_zero]
          · rw [not_or] at hr
            rw [b.px j hj _ hr.1 hr.2, zero_mul]
        rw [this, mul_zero])
  have := E.fourteen_le
  omega

/-- Width fifteen leaves only the eleven-product component. -/
theorem IsNet.main (h : IsNet 15) : ∃ (x y : Fin 15 → ZMod 9 → ℂ) (c : Fin 15 → ℝ),
    Exact 15 x y c ∧ ∃ q, Main x y c q := by
  obtain ⟨x, y, c, E, ⟨h1, h2⟩ | h1⟩ := h.remaining
  · exact (no_thirteen E h1 h2.le).elim
  · exact ⟨x, y, c, E, h1⟩

end

end MaisO62
