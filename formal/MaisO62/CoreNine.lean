import MaisO62.CoreFive

/-!
# No core has exactly one doublet
-/

namespace MaisO62

open Finset Polynomial

noncomputable section

local notation "conj" => starRingEnd ℂ
local notation "𝕏" => (Polynomial.X : Polynomial ℂ)

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

/-- As `vanish`, with further zeros off the nodes. -/
lemma vanish' {S : Finset (Fin 11)} {s : Fin 11 → ℝ} (inj : ∀ t ∈ S, ∀ u ∈ S, s t = s u → t = u)
    (E : Finset ℂ) (hE : ∀ t ∈ S, ∀ e ∈ E, (s t : ℂ) ≠ e)
    (p : ℂ[X]) {n : ℕ} (hp : p.natDegree ≤ n) (hn : n < S.card + E.card)
    (h : ∀ t ∈ S, p.eval (s t : ℂ) = 0) (h' : ∀ e ∈ E, p.eval e = 0) : p = 0 := by
  classical
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (S.image (fun t => (s t : ℂ)) ∪ E) ?_ ?_
  · intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      exact h t ht
    · exact h' x hx
  · rw [card_union_of_disjoint, card_image_of_injOn fun t ht u hu e =>
      inj t ht u hu (by exact_mod_cast e)]
    · omega
    · rw [disjoint_left]
      intro x hx hx'
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      exact hE t ht _ hx' rfl

lemma eval_four {Q : ℂ[X]} (h : Q.natDegree ≤ 4) : ∃ q0 q1 q2 q3 q4 : ℂ, ∀ w, Q.eval w
    = q0 + q1 * w + q2 * w ^ 2 + q3 * w ^ 3 + q4 * w ^ 4 := by
  refine ⟨Q.coeff 0, Q.coeff 1, Q.coeff 2, Q.coeff 3, Q.coeff 4, fun w => ?_⟩
  rw [eval_eq_sum_range' (n := 5) (by omega)]
  simp [Finset.sum_range_succ]

lemma eval_three {Q : ℂ[X]} (h : Q.natDegree ≤ 3) : ∃ q0 q1 q2 q3 : ℂ, ∀ w, Q.eval w
    = q0 + q1 * w + q2 * w ^ 2 + q3 * w ^ 3 := by
  refine ⟨Q.coeff 0, Q.coeff 1, Q.coeff 2, Q.coeff 3, fun w => ?_⟩
  rw [eval_eq_sum_range' (n := 4) (by omega)]
  simp [Finset.sum_range_succ]

lemma eval_two {Q : ℂ[X]} (h : Q.natDegree ≤ 2) : ∃ q0 q1 q2 : ℂ, ∀ w, Q.eval w
    = q0 + q1 * w + q2 * w ^ 2 := by
  refine ⟨Q.coeff 0, Q.coeff 1, Q.coeff 2, fun w => ?_⟩
  rw [eval_eq_sum_range' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]

lemma order_three_facts : ∀ p ∈ six, (3 * p = 3 ∨ 3 * p = 6) ∧ 3 * p ≠ 0 ∧ 3 * p ∉ six ∧
    six = {p, -p, 2 * p, -(2 * p), 4 * p, -(4 * p)} ∧ 3 * p - p = 2 * p ∧ 3 * p - -p = 4 * p ∧
    3 * p - 2 * p = p ∧ 3 * p - -(2 * p) = -(4 * p) ∧ 3 * p - 4 * p = -p ∧
    3 * p - -(4 * p) = -(2 * p) := by decide

/-- The quadratic row at a frequency of order three. -/
lemma sq_three (Xo : ∀ t, ∀ k ∉ six, X t k = 0) {p : ZMod 9} (hp : p ∈ six) (t : Fin 11) :
    sq X c t (3 * p) = 2 * (X t p * X t (2 * p) + X t (4 * p) * X t (-p)
      + X t (-(2 * p)) * X t (-(4 * p))) := by
  obtain ⟨-, h0, h1, h2, e1, e2, e3, e4, e5, e6⟩ := order_three_facts p hp
  obtain ⟨-, -, -, d1, d2, d3, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6⟩ := pairs3 p hp
  have hs : ∀ f : ZMod 9 → ℂ, ∑ r ∈ six, f r
      = f p + (f (-p) + (f (2 * p) + (f (-(2 * p)) + (f (4 * p) + f (-(4 * p)))))) := by
    intro f
    rw [h2, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton] <;>
      clear hp e1 e2 e3 e4 e5 e6 h0 h1 h2 <;> simp only [mem_insert, mem_singleton, not_or]
    · exact d3
    · exact ⟨Ne.symm a6, Ne.symm b6⟩
    · exact ⟨d2, Ne.symm a5, Ne.symm b5⟩
    · exact ⟨Ne.symm a2, Ne.symm b2, Ne.symm a4, Ne.symm b4⟩
    · exact ⟨d1, Ne.symm a1, Ne.symm b1, Ne.symm a3, Ne.symm b3⟩
  rw [sq, ite_eq_right h0, Xo t _ h1, mul_zero, add_zero,
    ← sum_subset (subset_univ six) fun r _ hr => by rw [Xo t r hr, zero_mul], hs, e1, e2, e3, e4,
    e5, e6]
  ring

lemma nine_facts : ∀ p ∈ six, 2 * -(4 * p) = p ∧ 4 * -(4 * p) = 2 * p ∧ 7 * -(4 * p) = -p ∧
    2 * (4 * p) = -p ∧ 4 * (4 * p) = -(2 * p) ∧ 7 * (4 * p) = p ∧ -(2 * p) ∈ six ∧ -(4 * p) ∈ six ∧
    -p ∉ ({p, 2 * p, -(2 * p), 4 * p, -(4 * p)} : Finset (ZMod 9)) ∧
    ({p, 2 * p, -(2 * p), 4 * p, -(4 * p)} : Finset (ZMod 9)).card = 5 ∧
    ∀ q ∈ six, q ∈ ({p, 2 * p, -(2 * p), 4 * p, -(4 * p)} : Finset (ZMod 9)) ∨
      -q ∈ ({p, 2 * p, -(2 * p), 4 * p, -(4 * p)} : Finset (ZMod 9)) := by decide

theorem Core.not_one (C0 : Core X Y Z c) {p : ZMod 9} (hp : p ∈ six) (h2 : (pur X p).card = 2)
    (h20 : (pur X (2 * p)).card = 0) (h40 : (pur X (4 * p)).card = 0) : False := by
  classical
  have A := C0.aligned
  have T := A.tri
  obtain ⟨f1, f2, f3, f4, f5, f6, i2', i4', fn, fc, fcov⟩ := nine_facts p hp
  obtain ⟨i2, i4, -, d1, d2, d3, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6⟩ := pairs3 p hp
  set L : Finset (ZMod 9) := {p, 2 * p, -(2 * p), 4 * p, -(4 * p)} with hLdef
  have m0 : p ∈ L := by simp [L]
  have m2 : 2 * p ∈ L := by simp [L]
  have m2' : -(2 * p) ∈ L := by simp [L]
  have m4 : 4 * p ∈ L := by simp [L]
  have m4' : -(4 * p) ∈ L := by simp [L]
  have c2' : (pur X (-(2 * p))).card = 0 := by rw [pur_neg]; exact h20
  have c4' : (pur X (-(4 * p))).card = 0 := by rw [pur_neg]; exact h40
  have cases : ∀ q ∈ L, q = p ∨ q = 2 * p ∨ q = -(2 * p) ∨ q = 4 * p ∨ q = -(4 * p) := by
    intro q hq; simpa [L] using hq
  have hL : Labels X L := by
    refine ⟨fun q hq => ?_, fun q hq => ?_, fcov⟩
    · rcases cases q hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rcases cases q hq with e | e | e | e | e <;> rw [e]
      · exact ⟨fun h => absurd h fn, fun h => by omega⟩
      · exact ⟨fun _ => h20, fun _ => m2'⟩
      · exact ⟨fun _ => c2', fun _ => by rwa [neg_neg]⟩
      · exact ⟨fun _ => h40, fun _ => m4'⟩
      · exact ⟨fun _ => c4', fun _ => by rwa [neg_neg]⟩
  have hf : (L.filter fun q => (pur X q).card = 2) = {p} := by
    ext q
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h1, h3⟩
      rcases cases q h1 with e | e | e | e | e
      · exact e
      all_goals (rw [e] at h3; omega)
    · rintro rfl; exact ⟨m0, h2⟩
  have hprod : ∀ f : ZMod 9 → ℂ, ∏ l ∈ L, f l
      = f p * (f (2 * p) * (f (-(2 * p)) * (f (4 * p) * f (-(4 * p))))) := by
    intro f
    rw [hLdef, prod_insert, prod_insert, prod_insert, prod_insert, prod_singleton] <;>
      simp only [mem_insert, mem_singleton, not_or]
    · exact d3
    · exact ⟨Ne.symm a6, Ne.symm b6⟩
    · exact ⟨d2, Ne.symm a5, Ne.symm b5⟩
    · exact ⟨Ne.symm a1, Ne.symm b1, Ne.symm a3, Ne.symm b3⟩
  obtain ⟨s, α, β, z, a, b, H⟩ := A.cc hL (by rw [hf, fc, card_singleton]) (by rw [fc]; norm_num)
  have hcard : 9 ≤ (dns X).card := by
    have h1 := A.dns_card hL
    have h3 : ∑ q ∈ L, (pur X q).card = 2 := by
      rw [Finset.sum_eq_single p]
      · exact h2
      · intro q hq hqp
        rcases cases q hq with e | e | e | e | e
        · exact absurd e hqp
        all_goals (rw [e]; assumption)
      · exact fun h => absurd m0 h
    omega
  obtain ⟨lam, hlam⟩ := C0.swap.rows
  have hdY : dns Y = dns X := by ext t; simp only [mem_dns, A.pur_Y]
  -- the two quadratic rows of the second factor
  have rowY : ∀ q ∈ six, (pur X q).card = 0 → ∃ q0 q1 q2 q3 : ℂ, ∀ t ∈ dns X,
      (Y t q ^ 2 + 2 * (Y t (4 * q) * Y t (7 * q)) + 2 * c t * Y t (2 * q)) * ∏ l ∈ L, ((s t : ℂ) - z l)
        = α t * β t * (q0 + q1 * s t + q2 * s t ^ 2 + q3 * s t ^ 3) := by
    intro q hq hq0
    obtain ⟨l0, -, hN, h0⟩ := hlam q hq
    rw [l0 (by rw [A.pur_Y]; exact hq0)] at hN h0
    simp only [zero_mul, sub_zero, sq_two T.Yo hq, hdY] at hN h0
    obtain ⟨Q, hQ, hrow⟩ := H.row _ hN h0
    rw [fc] at hQ
    obtain ⟨q0, q1, q2, q3, hq⟩ := eval_three hQ
    exact ⟨q0, q1, q2, q3, fun t ht => by rw [← hq, ← hrow t ht]⟩
  obtain ⟨v0, v1, v2, v3, hV⟩ := rowY _ i4' c4'
  obtain ⟨w0, w1, w2, w3, hW⟩ := rowY _ i4 h40
  rw [f1, f2, f3] at hV
  rw [f4, f5, f6] at hW
  obtain ⟨u0, u1, u2, u3, hU⟩ : ∃ q0 q1 q2 q3 : ℂ, ∀ t ∈ dns X, sq X c t (3 * p) *
      ∏ l ∈ L, ((s t : ℂ) - z l) = α t * β t * (q0 + q1 * s t + q2 * s t ^ 2 + q3 * s t ^ 3) := by
    obtain ⟨hN, h0⟩ := C0.row_three (order_three_facts p hp).1
    obtain ⟨Q, hQ, hrow⟩ := H.row _ hN h0
    rw [fc] at hQ
    obtain ⟨q0, q1, q2, q3, hq⟩ := eval_three hQ
    exact ⟨q0, q1, q2, q3, fun t ht => by rw [← hq, ← hrow t ht]⟩
  simp only [hprod, sq_three T.Xo hp] at hU hV hW
  have hzp := H.db p m0 h2
  have hxn : ∀ t ∈ dns X, X t (-p) = α t * conj (a p) / (s t - z p) := by
    intro t ht
    rw [T.Xn, H.hx t ht p m0, map_div₀, map_mul, map_sub, Complex.conj_ofReal,
      Complex.conj_ofReal, hzp]
  have hyn : ∀ t ∈ dns X, Y t (-p) = β t * conj (b p) / (s t - z p) := by
    intro t ht
    rw [T.Yn, H.hy t ht p m0, map_div₀, map_mul, map_sub, Complex.conj_ofReal,
      Complex.conj_ofReal, hzp]
  have bp0 := H.b0 p m0
  have bpc : conj (b p) ≠ 0 := by rwa [Ne, map_eq_zero]
  have apc : conj (a p) ≠ 0 := by have := H.a0 p m0; rwa [Ne, map_eq_zero]
  have dz : ∀ k ∈ L, ∀ l ∈ L, k ≠ l → z k - z l ≠ 0 := fun k hk l hl h e =>
    h (H.zi k hk l hl (sub_eq_zero.1 e))
  -- names
  have hA2 := H.a0 _ m2
  have hA4 := H.a0 _ m4
  have hB4 := H.b0 _ m4
  have key := vanish' H.inj {z (2 * p), z (-(2 * p))} (by
      intro t ht e he
      rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact sub_ne_zero.1 (H.sz t ht _ m2)
      · exact sub_ne_zero.1 (H.sz t ht _ m2'))
    (C 2 * (C (a p * a (2 * p)) * (𝕏 - C (z (-(2 * p)))) * (𝕏 - C (z (4 * p))) * (𝕏 - C (z (-(4 * p))))
        + C (a (4 * p) * conj (a p)) * (𝕏 - C (z (2 * p))) * (𝕏 - C (z (-(2 * p)))) * (𝕏 - C (z (-(4 * p))))
        + C (a (-(2 * p)) * a (-(4 * p))) * (𝕏 - C (z p)) * (𝕏 - C (z (2 * p))) * (𝕏 - C (z (4 * p))))
      * (C (conj (b p) * b (-(4 * p)) ^ 2) * (𝕏 - C (z p))
            * ((𝕏 - C (z (2 * p))) * (𝕏 - C (z (-(2 * p)))) * (𝕏 - C (z (4 * p)))) ^ 2
          + C (2 * b (2 * p) * conj (b p) ^ 2) * (𝕏 - C (z (2 * p)))
            * ((𝕏 - C (z (-(2 * p)))) * (𝕏 - C (z (4 * p))) * (𝕏 - C (z (-(4 * p))))) ^ 2
          - C (b p * b (4 * p) ^ 2) * (𝕏 - C (z p))
            * ((𝕏 - C (z (2 * p))) * (𝕏 - C (z (-(2 * p)))) * (𝕏 - C (z (-(4 * p))))) ^ 2
          - C (2 * b (-(2 * p)) * b p ^ 2) * (𝕏 - C (z (-(2 * p))))
            * ((𝕏 - C (z (2 * p))) * (𝕏 - C (z (4 * p))) * (𝕏 - C (z (-(4 * p))))) ^ 2)
      - (C u0 + C u1 * 𝕏 + C u2 * 𝕏 ^ 2 + C u3 * 𝕏 ^ 3)
        * (C (conj (b p) * v0 - b p * w0) + C (conj (b p) * v1 - b p * w1) * 𝕏
            + C (conj (b p) * v2 - b p * w2) * 𝕏 ^ 2 + C (conj (b p) * v3 - b p * w3) * 𝕏 ^ 3)
        * ((𝕏 - C (z (2 * p))) * (𝕏 - C (z (-(2 * p)))) * (𝕏 - C (z (4 * p))) * (𝕏 - C (z (-(4 * p))))))
    (n := 10) (by compute_degree) (by
      rw [card_pair (sub_ne_zero.1 (dz _ m2 _ m2' d2))]; omega) (by
      intro t ht
      have e1 := hU t ht
      have e2 := hV t ht
      have e3 := hW t ht
      rw [H.hx t ht _ m0, H.hx t ht _ m2, H.hx t ht _ m4, hxn t ht, H.hx t ht _ m2',
        H.hx t ht _ m4'] at e1
      rw [H.hy t ht _ m0, H.hy t ht _ m2, hyn t ht, H.hy t ht _ m4'] at e2
      rw [H.hy t ht _ m0, H.hy t ht _ m2', hyn t ht, H.hy t ht _ m4] at e3
      have n0 := H.sz t ht _ m0
      have n1 := H.sz t ht _ m2
      have n2 := H.sz t ht _ m2'
      have n3 := H.sz t ht _ m4
      have n4 := H.sz t ht _ m4'
      have na : (α t : ℂ) ≠ 0 := by exact_mod_cast H.α0 t ht
      have nb : (β t : ℂ) ≠ 0 := by exact_mod_cast H.β0 t ht
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      generalize (s t : ℂ) - z p = L0 at *
      generalize (s t : ℂ) - z (2 * p) = L1 at *
      generalize (s t : ℂ) - z (-(2 * p)) = L2 at *
      generalize (s t : ℂ) - z (4 * p) = L3 at *
      generalize (s t : ℂ) - z (-(4 * p)) = L4 at *
      generalize a (2 * p) = A2 at *
      generalize a (-(2 * p)) = A2' at *
      generalize a (4 * p) = A4 at *
      generalize a (-(4 * p)) = A4' at *
      generalize b (2 * p) = B2 at *
      generalize b (-(2 * p)) = B2' at *
      generalize b (4 * p) = B4 at *
      generalize b (-(4 * p)) = B4' at *
      generalize conj (a p) = ac at *
      generalize conj (b p) = bc at *
      generalize a p = ap at *
      generalize b p = bp at *
      -- clear denominators row by row
      have g1 : α t * (2 * (ap * A2 * L2 * L3 * L4 + A4 * ac * L1 * L2 * L4 + A2' * A4' * L0 * L1 * L3))
          = β t * (u0 + u1 * s t + u2 * s t ^ 2 + u3 * s t ^ 3) := by
        apply mul_left_cancel₀ na
        rw [← sub_eq_zero] at e1 ⊢
        rw [← e1]; field_simp
      have g2 : β t * (B4' ^ 2 * L0 * (L1 * L2 * L3) ^ 2 + 2 * B2 * bc * L1 * (L2 * L3 * L4) ^ 2)
            + 2 * c t * bp * (L1 * L2 * L3 * L4) ^ 2
          = α t * (v0 + v1 * s t + v2 * s t ^ 2 + v3 * s t ^ 3) * (L1 * L2 * L3 * L4) := by
        apply mul_left_cancel₀ nb
        have := congrArg (· * (L1 * L2 * L3 * L4)) e2
        rw [← sub_eq_zero] at this ⊢
        rw [← this]; field_simp
      have g3 : β t * (B4 ^ 2 * L0 * (L1 * L2 * L4) ^ 2 + 2 * B2' * bp * L2 * (L1 * L3 * L4) ^ 2)
            + 2 * c t * bc * (L1 * L2 * L3 * L4) ^ 2
          = α t * (w0 + w1 * s t + w2 * s t ^ 2 + w3 * s t ^ 3) * (L1 * L2 * L3 * L4) := by
        apply mul_left_cancel₀ nb
        have := congrArg (· * (L1 * L2 * L3 * L4)) e3
        rw [← sub_eq_zero] at this ⊢
        rw [← this]; field_simp
      apply mul_left_cancel₀ (mul_ne_zero na nb)
      generalize u0 + u1 * (s t : ℂ) + u2 * (s t : ℂ) ^ 2 + u3 * (s t : ℂ) ^ 3 = UU at *
      linear_combination (β t * (bc * (B4' ^ 2 * L0 * (L1 * L2 * L3) ^ 2
          + 2 * B2 * bc * L1 * (L2 * L3 * L4) ^ 2) - bp * (B4 ^ 2 * L0 * (L1 * L2 * L4) ^ 2
          + 2 * B2' * bp * L2 * (L1 * L3 * L4) ^ 2))) * g1 + (β t * UU * bc) * g2
          - (β t * UU * bp) * g3) (by
      intro e he
      rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;>
      · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring)
  have := congrArg (eval (z (4 * p))) key
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero, sub_self, mul_zero,
    zero_mul, add_zero, zero_add, sub_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_neg, neg_eq_zero] at this
  have n0 := dz _ m4 _ m0 a3
  have n1 := dz _ m4 _ m2 a5
  have n2 := dz _ m4 _ m2' a6
  have n3 := dz _ m4 _ m4' d3
  exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hA4 apc) n1) n2) n3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero bp0 (pow_ne_zero 2 hB4)) n0)
      (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero n1 n2) n3))) this

end

end MaisO62
