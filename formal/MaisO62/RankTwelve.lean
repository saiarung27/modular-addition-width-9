import MaisO62.Fourier

/-!
# The product rank is at least twelve

The products together with the eight diagonal units split into connected components.
Conjugation keeps opposite units together, so a component holding `n > 0` units has
`n ≥ 2` and rank at least `2 n - 1`.
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

variable {H : ℕ} {x y : Fin H → ZMod 9 → ℂ}

/-- A factor family extended by the coordinate vectors. -/
def ext (x : Fin H → ZMod 9 → ℂ) : Fin H ⊕ ZMod 9 → ZMod 9 → ℂ :=
  Sum.elim x fun i => Pi.single i 1

/-- The family of all products and all diagonal units. -/
abbrev fam (x y : Fin H → ZMod 9 → ℂ) : Fin H ⊕ ZMod 9 → Matrix (ZMod 9) (ZMod 9) ℂ :=
  prods (ext x) (ext y)

/-- Nonzero products and units at nonzero frequencies. -/
def used (x y : Fin H → ZMod 9 → ℂ) : Finset (Fin H ⊕ ZMod 9) :=
  univ.filter fun a => fam x y a ≠ 0 ∧ a ≠ Sum.inr 0

lemma fam_inl (j : Fin H) : fam x y (Sum.inl j) = prods x y j := rfl

lemma fam_inr (i : ZMod 9) : fam x y (Sum.inr i) = Matrix.single i i 1 := by
  ext k l
  simp only [fam, prods, ext, Sum.elim_inr, vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
  by_cases h1 : k = i
  · subst h1
    by_cases h2 : l = k
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

lemma inr_mem_used {i : ZMod 9} : Sum.inr i ∈ used x y ↔ i ≠ 0 := by
  simp only [used, mem_filter, mem_univ, true_and, fam_inr, ne_eq, Sum.inr.injEq]
  refine ⟨fun h => h.2, fun h => ⟨fun h0 => ?_, h⟩⟩
  have := congrFun (congrFun h0 i) i
  simp at this

lemma rk_used_le (R : Reduced H x y) : rk ℂ (fam x y) (used x y) ≤ rk ℂ (prods x y) univ := by
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨a, ha, rfl⟩
  rcases a with j | i
  · exact apply_mem_sp (f := prods x y) (mem_univ j)
  · obtain ⟨h, hh⟩ := R.diag i (inr_mem_used.1 ha)
    rw [fam_inr, ← hh]
    exact sum_mem_sp _ _ _

/-- A product expansion of a diagonal unit is a relation on the used family. -/
lemma relation_of_diag {i : ZMod 9} (hi : i ≠ 0) {h : Fin H → ℂ}
    (hh : ∑ j, h j • prods x y j = Matrix.single i i 1) :
    ∑ a ∈ used x y, (Sum.elim h fun k => if k = i then -1 else 0 : Fin H ⊕ ZMod 9 → ℂ) a •
      fam x y a = 0 := by
  rw [sum_subset (subset_univ (used x y))]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, fam_inl, hh, ite_smul, zero_smul, sum_ite_eq',
      mem_univ, ite_true, fam_inr]
    simp
  · intro a _ ha
    rcases a with j | k
    · have : fam x y (Sum.inl j) = 0 := by
        by_contra h0
        exact ha (mem_filter.2 ⟨mem_univ _, h0, by simp⟩)
      rw [this, smul_zero]
    · have hk : k = 0 := by
        by_contra h0
        exact ha (inr_mem_used.2 h0)
      subst hk
      simp [Ne.symm hi]

lemma Reduced.diag_neg (R : Reduced H x y) {i : ZMod 9} {h : Fin H → ℂ}
    (hh : ∑ j, h j • prods x y j = Matrix.single i i 1) :
    ∑ j, (starRingEnd ℂ) (h j) • prods x y j = Matrix.single (-i) (-i) 1 := by
  ext k l
  have := congrArg (starRingEnd ℂ) (congrFun (congrFun hh (-k)) (-l))
  simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul, map_sum,
    map_mul, R.x_neg, R.y_neg, Complex.conj_conj, Matrix.single_apply] at this ⊢
  rw [this]
  simp only [eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]
  split_ifs <;> simp

/-- A set of indices along which all relations split contains opposite units together. -/
lemma unit_neg_mem (R : Reduced H x y) {q : Finset (Fin H ⊕ ZMod 9)}
    (hq : ∀ c : Fin H ⊕ ZMod 9 → ℂ, ∑ a ∈ used x y, c a • fam x y a = 0 →
      ∑ a ∈ q, c a • fam x y a = 0)
    {i : ZMod 9} (hi : i ≠ 0) (hiq : Sum.inr i ∈ q) : Sum.inr (-i) ∈ q := by
  by_contra hn
  obtain ⟨h, hh⟩ := R.diag i hi
  have h1 := hq _ (relation_of_diag hi hh)
  have h2 := hq _ (relation_of_diag (neg_ne_zero.2 hi) (R.diag_neg hh))
  let g : Fin H ⊕ ZMod 9 → ℂ := Sum.elim (fun j => h j * (x j i * y j i)) fun _ => 0
  have e1 := congrFun (congrFun h1 i) i
  have e2 := congrFun (congrFun h2 (-i)) (-i)
  have f1 : ∑ a ∈ q, (g a + if a = Sum.inr i then -1 else 0) = 0 := by
    rw [Matrix.sum_apply, Matrix.zero_apply] at e1
    refine (sum_congr rfl fun a _ => ?_).trans e1
    rcases a with j | k
    · simp [g, fam_inl, prods, vecMulVec_apply]
    · by_cases hk : k = i
      · subst hk; simp [g, fam_inr]
      · simp [g, fam_inr, hk]
  have f2 : ∑ a ∈ q, ((starRingEnd ℂ) (g a) + if a = Sum.inr (-i) then -1 else 0) = 0 := by
    rw [Matrix.sum_apply, Matrix.zero_apply] at e2
    refine (sum_congr rfl fun a _ => ?_).trans e2
    rcases a with j | k
    · simp [g, fam_inl, prods, vecMulVec_apply, R.x_neg, R.y_neg]
    · by_cases hk : k = -i
      · subst hk; simp [g, fam_inr]
      · simp [g, fam_inr, hk]
  rw [sum_add_distrib, sum_ite_eq' q, ite_eq_left_of_eq_true _ _ (eq_true hiq)] at f1
  rw [sum_add_distrib, sum_ite_eq' q, ite_eq_right_of_eq_false _ _ (eq_false hn), add_zero, ← map_sum] at f2
  rw [(map_eq_zero (starRingEnd ℂ)).1 f2] at f1
  norm_num at f1

/-- Coordinate vectors present in a set of indices bound its factor rank. -/
lemma card_le_rk (z : Fin H → ZMod 9 → ℂ) (q : Finset (Fin H ⊕ ZMod 9)) :
    q.toRight.card ≤ rk ℂ (ext z) q := by
  have hli : LinearIndependent ℂ fun i : q.toRight => (Pi.single i.1 1 : ZMod 9 → ℂ) := by
    have := (Pi.basisFun ℂ (ZMod 9)).linearIndependent
    have h2 := this.comp (fun i : q.toRight => i.1) Subtype.val_injective
    convert h2 using 2 with i
    simp
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_coe] at h1
  rw [← h1]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact apply_mem_sp (f := ext z) (mem_toRight.1 i.2)

theorem Reduced.twelve_le (R : Reduced H x y) : 12 ≤ rk ℂ (prods x y) univ := by
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_decomp (K := ℂ) (fam x y) (used x y)
  have hsub : ∀ q ∈ P, q ⊆ used x y := fun q hq => p3 ▸ subset_biUnion_of_mem id hq
  have hcount : ∑ q ∈ P, q.toRight.card = 8 := by
    have hU : P.biUnion (fun q => q.toRight) = univ.erase (0 : ZMod 9) := by
      ext i
      simp only [mem_biUnion, mem_toRight, mem_erase, mem_univ, and_true]
      rw [← inr_mem_used (x := x) (y := y), ← p3, mem_biUnion]; rfl
    rw [← card_biUnion, hU]
    · decide
    · intro p hp q hq hpq
      change Disjoint p.toRight q.toRight
      rw [disjoint_left]
      intro i h1 h2
      exact disjoint_left.1 (p2 hp hq hpq) (mem_toRight.1 h1) (mem_toRight.1 h2)
  have hpiece : ∀ q ∈ P, 3 * q.toRight.card ≤ 2 * rk ℂ (fam x y) q := by
    intro q hq
    rcases q.toRight.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · simp [h0]
    · have hiq := mem_toRight.1 hi
      have hi0 : i ≠ 0 := inr_mem_used.1 (hsub q hq hiq)
      have hneg := unit_neg_mem R (fun c hc => p5 c hc q hq) hi0 hiq
      have hne : i ≠ -i := by
        have key : ∀ i : ZMod 9, i ≠ 0 → i ≠ -i := by decide
        exact key i hi0
      have h2 : 2 ≤ q.toRight.card := by
        have : ({i, -i} : Finset (ZMod 9)) ⊆ q.toRight := by
          intro k hk
          rcases mem_insert.1 hk with rfl | hk
          · exact hi
          · rw [mem_singleton.1 hk]; exact mem_toRight.2 hneg
        have hc := card_le_card this
        rwa [card_pair hne] at hc
      have hb := (p1 q hq).bound q fun a ha h0 => by
        have := (mem_filter.1 (hsub q hq ha)).2.1
        apply this
        ext k l
        simp [prods, vecMulVec_apply, h0]
      have hx := card_le_rk x q
      have hy := card_le_rk y q
      change _ ≤ rk ℂ (fam x y) q + 1 at hb
      omega
  have := sum_le_sum hpiece
  rw [← mul_sum, ← mul_sum, hcount, p4] at this
  have := rk_used_le R
  omega

/-- A first unconditional lower bound for the width. -/
theorem IsNet.thirteen_le (h : IsNet H) : 13 ≤ H := by
  obtain ⟨x, y, R⟩ := h.reduced
  have := R.twelve_le
  have := R.rank
  omega

end

end MaisO62
