import MaisO62.Five

/-!
# No core has three doublets
-/

namespace MaisO62

open Finset Polynomial

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

lemma sq_two_facts : ∀ p ∈ six, ∀ r : ZMod 9, r ≠ p → r ≠ 4 * p → r ≠ 7 * p →
    r ∉ six ∨ 2 * p - r ∉ six := by decide

lemma sq_two_dist : ∀ p ∈ six, p ≠ 4 * p ∧ p ≠ 7 * p ∧ 4 * p ≠ 7 * p ∧ 2 * p - p = p ∧
    2 * p - 4 * p = 7 * p ∧ 2 * p - 7 * p = 4 * p ∧ 2 * p ≠ 0 := by decide

/-- The quadratic row at a doubled frequency. -/
lemma sq_two (Xo : ∀ t, ∀ k ∉ six, X t k = 0) {p : ZMod 9} (hp : p ∈ six) (t : Fin 11) :
    sq X c t (2 * p) = X t p ^ 2 + 2 * (X t (4 * p) * X t (7 * p)) + 2 * c t * X t (2 * p) := by
  obtain ⟨d1, d2, d3, e1, e2, e3, e0⟩ := sq_two_dist p hp
  rw [sq, ite_eq_right e0]
  congr 1
  rw [← sum_subset (subset_univ {p, 4 * p, 7 * p}) fun r _ hr => by
    simp only [mem_insert, mem_singleton, not_or] at hr
    rcases sq_two_facts p hp r hr.1 hr.2.1 hr.2.2 with h | h
    · rw [Xo t r h, zero_mul]
    · rw [Xo t _ h, mul_zero]]
  rw [sum_insert (by simp [d1, d2]), sum_insert (by simp [d3]), sum_singleton, e1, e2, e3]
  ring

lemma six_eq : six = {1, 2, 4, 5, 7, 8} := by decide

lemma sq_six (Xo : ∀ t, ∀ k ∉ six, X t k = 0) (t : Fin 11) :
    sq X c t 6 = 2 * (X t 8 * X t 7 + X t 5 * X t 1 + X t 4 * X t 2) := by
  rw [sq, ite_eq_right (by decide), Xo t 6 (by decide), mul_zero, add_zero,
    ← sum_subset (subset_univ six) fun r _ hr => by rw [Xo t r hr, zero_mul], six_eq,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton,
    show (6 : ZMod 9) - 1 = 5 from rfl, show (6 : ZMod 9) - 2 = 4 from rfl,
    show (6 : ZMod 9) - 4 = 2 from rfl, show (6 : ZMod 9) - 5 = 1 from rfl,
    show (6 : ZMod 9) - 7 = 8 from rfl, show (6 : ZMod 9) - 8 = 7 from rfl]
  ring

/-- Number of dense positions. -/
lemma Aligned.dns_card (A : Aligned X Y Z) {L : Finset (ZMod 9)} (hL : Labels X L) :
    11 ≤ (dns X).card + ∑ p ∈ L, (pur X p).card := by
  classical
  have h : (univ : Finset (Fin 11)) ⊆ dns X ∪ L.biUnion (pur X) := by
    intro t _
    rw [mem_union, mem_biUnion]
    by_cases ht : t ∈ dns X
    · exact Or.inl ht
    · right
      rw [A.dns_iff hL] at ht
      push Not at ht
      exact ht
  have h1 := card_le_card h
  rw [card_univ, Fintype.card_fin] at h1
  have h2 := card_union_le (dns X) (L.biUnion (pur X))
  have h3 := card_biUnion_le (s := L) (t := pur X)
  omega

/-- The three representatives. -/
def lab : ZMod 3 → ZMod 9 := fun i => if i = 0 then 1 else if i = 1 then 4 else 7

lemma lab_facts : ∀ i : ZMod 3, lab i ∈ six ∧ 4 * lab i = lab (i + 1) ∧ 7 * lab i = lab (i + 2) ∧
    2 * lab i = -lab (i + 2) ∧ lab i ∈ ({1, 4, 7} : Finset (ZMod 9)) := by decide

lemma lab_inj : ∀ i j : ZMod 3, lab i = lab j → i = j := by decide

theorem Core.not_three (C : Core X Y Z c) (h : ∀ p ∈ six, (pur X p).card = 2) : False := by
  classical
  have A := C.aligned
  have T := A.tri
  let L : Finset (ZMod 9) := {1, 4, 7}
  have hsub : ∀ p ∈ L, p ∈ six := by decide
  have hneg : ∀ p ∈ L, -p ∉ L := by decide
  have hL : Labels X L := ⟨hsub, fun p hp => ⟨fun h' => absurd h' (hneg p hp), fun h' => by
    rw [h p (hsub p hp)] at h'; norm_num at h'⟩, by decide⟩
  have hf : (L.filter fun p => (pur X p).card = 2) = L :=
    filter_true_of_mem fun p hp => h p (hsub p hp)
  have hLc : L.card = 3 := by decide
  obtain ⟨s, α, β, z, a, b, H⟩ := A.cc hL (by rw [hf, hLc]) (by rw [hLc])
  obtain ⟨lam, hlam⟩ := C.rows
  have hcard : 5 ≤ (dns X).card := by
    have h1 := A.dns_card hL
    rw [sum_congr rfl fun p hp => h p (hsub p hp), sum_const, hLc, smul_eq_mul] at h1
    omega
  have hzr : ∀ i, (((z (lab i)).re : ℝ) : ℂ) = z (lab i) := fun i =>
    Complex.conj_eq_iff_re.1 (H.db _ (lab_facts i).2.2.2.2 (h _ (lab_facts i).1))
  have hprod : ∀ i : ZMod 3, ∀ w : ℂ, ∏ l ∈ L, (w - z l)
      = (w - z (lab i)) * ((w - z (lab (i + 1))) * (w - z (lab (i + 2)))) := by
    intro i w
    have e : L = {lab i, lab (i + 1), lab (i + 2)} := by revert i; decide
    obtain ⟨-, -, -, -, c5, c6, c7⟩ := cyc3 i
    rw [e, prod_insert (by
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => c5 (lab_inj _ _ h), fun h => c6 (lab_inj _ _ h)⟩),
      prod_insert (by rw [mem_singleton]; exact fun h => c7 (lab_inj _ _ h)), prod_singleton]
  have lin : ∀ Q : ℂ[X], Q.natDegree ≤ L.card - 2 → ∃ u v : ℂ, ∀ w, Q.eval w = u + v * w := by
    intro Q hQ
    obtain ⟨v, u, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (p := Q) (by omega)
    exact ⟨u, v, fun w => by simp only [eval_add, eval_mul, eval_C, eval_X]; ring⟩
  have at0 : ∀ t ∈ dns X, (α t : ℂ) ≠ 0 := fun t ht => by exact_mod_cast H.α0 t ht
  have bt0 : ∀ t ∈ dns X, (β t : ℂ) ≠ 0 := fun t ht => by exact_mod_cast H.β0 t ht
  -- conjugate coordinates
  have hcx : ∀ i, ∀ t ∈ dns X, X t (-lab i) = α t * conj (a (lab i)) / (s t - z (lab i)) := by
    intro i t ht
    have hm := (lab_facts i).2.2.2.2
    rw [T.Xn, H.hx t ht _ hm, map_div₀, map_mul, map_sub, Complex.conj_ofReal,
      Complex.conj_ofReal, H.db _ hm (h _ (lab_facts i).1)]
  have hcy : ∀ i, ∀ t ∈ dns X, Y t (-lab i) = β t * conj (b (lab i)) / (s t - z (lab i)) := by
    intro i t ht
    have hm := (lab_facts i).2.2.2.2
    rw [T.Yn, H.hy t ht _ hm, map_div₀, map_mul, map_sub, Complex.conj_ofReal,
      Complex.conj_ofReal, H.db _ hm (h _ (lab_facts i).1)]
  refine FiveSys.false (S := dns X) (s := s) (r := fun t => α t / β t) (d := fun t => 2 * c t / β t)
    (z := fun i => (z (lab i)).re) (a := fun i => a (lab i))
    (K := fun i => lam (lab i) * (a (lab i) * conj (b (lab i)))) ⟨hcard, H.inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht i; rw [hzr]; exact H.sz t ht _ (lab_facts i).2.2.2.2
  · intro i j e
    apply lab_inj
    refine H.zi _ (lab_facts i).2.2.2.2 _ (lab_facts j).2.2.2.2 ?_
    rw [← hzr i, ← hzr j]; exact congrArg _ e
  · exact fun i => H.a0 _ (lab_facts i).2.2.2.2
  · intro i τ e
    have hm := (lab_facts i).2.2.2.2
    obtain ⟨l0, hd⟩ := (hlam _ (lab_facts i).1).2.1 (h _ (lab_facts i).1)
    refine H.nonreal T hL hm (h _ (lab_facts i).1) l0 hd τ ?_
    apply mul_left_cancel₀ (H.a0 _ hm)
    linear_combination e
  · intro i
    obtain ⟨h6, f1, f2, f3, hm⟩ := lab_facts i
    obtain ⟨-, -, hN, h0⟩ := hlam _ h6
    obtain ⟨Q, hQ, hrow⟩ := H.row _ hN h0
    obtain ⟨u, v, huv⟩ := lin Q hQ
    refine ⟨u, v, fun t ht => ?_⟩
    have h1 := hrow t ht
    beta_reduce at h1
    rw [sq_two T.Xo h6, f1, f2, f3, hprod i, huv] at h1
    rw [hcx _ t ht, hcy _ t ht, H.hx t ht _ hm, H.hx t ht _ (lab_facts (i + 1)).2.2.2.2,
      H.hx t ht _ (lab_facts (i + 2)).2.2.2.2] at h1
    have n0 := H.sz t ht _ hm
    have n1 := H.sz t ht _ (lab_facts (i + 1)).2.2.2.2
    have n2 := H.sz t ht _ (lab_facts (i + 2)).2.2.2.2
    have na := at0 t ht
    have nb := bt0 t ht
    simp only [hzr]
    push_cast
    generalize (s t : ℂ) - z (lab i) = L0 at *
    generalize (s t : ℂ) - z (lab (i + 1)) = L1 at *
    generalize (s t : ℂ) - z (lab (i + 2)) = L2 at *
    field_simp at h1 ⊢
    linear_combination h1
  · obtain ⟨hN, h0⟩ := C.row_three (Or.inr rfl)
    obtain ⟨Q, hQ, hrow⟩ := H.row _ hN h0
    obtain ⟨u, v, huv⟩ := lin Q hQ
    refine ⟨u / 2, v / 2, fun t ht => ?_⟩
    have h1 := hrow t ht
    simp only [sq_six T.Xo, hprod 0, huv] at h1
    have g8 := hcx 0 t ht
    have g5 := hcx 1 t ht
    have g2 := hcx 2 t ht
    have g1 := H.hx t ht _ (lab_facts 0).2.2.2.2
    have g4 := H.hx t ht _ (lab_facts 1).2.2.2.2
    have g7 := H.hx t ht _ (lab_facts 2).2.2.2.2
    have n0 := H.sz t ht _ (lab_facts 0).2.2.2.2
    have n1 := H.sz t ht _ (lab_facts 1).2.2.2.2
    have n2 := H.sz t ht _ (lab_facts 2).2.2.2.2
    have na := at0 t ht
    have nb := bt0 t ht
    simp only [hzr]
    push_cast
    simp only [show lab 0 = 1 from rfl, show lab 1 = 4 from rfl, show lab 2 = 7 from rfl,
      show (-1 : ZMod 9) = 8 from rfl, show (-4 : ZMod 9) = 5 from rfl,
      show (-7 : ZMod 9) = 2 from rfl, show (0 : ZMod 3) + 1 = 1 from rfl,
      show (0 : ZMod 3) + 2 = 2 from rfl] at *
    rw [g8, g5, g2, g1, g4, g7] at h1
    generalize (s t : ℂ) - z 1 = L0 at *
    generalize (s t : ℂ) - z 4 = L1 at *
    generalize (s t : ℂ) - z 7 = L2 at *
    field_simp at h1 ⊢
    linear_combination h1

end

end MaisO62
