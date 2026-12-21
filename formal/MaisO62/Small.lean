import MaisO62.Ann

/-!
# Readout supports, and the quadratic argument on a joint component
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

/-- A family whose span contains as many coordinate vectors as its rank lives on them. -/
lemma pure_of_span {α : Type*} [DecidableEq α] (f : α → ZMod 9 → ℂ) (s : Finset α)
    (U : Finset (ZMod 9)) (hU : ∀ k ∈ U, (Pi.single k 1 : ZMod 9 → ℂ) ∈ sp ℂ f s)
    (hr : rk ℂ f s ≤ U.card) {a : α} (ha : a ∈ s) {k : ZMod 9} (hk : k ∉ U) : f a k = 0 := by
  let W : Submodule ℂ (ZMod 9 → ℂ) := sp ℂ (fun i => (Pi.single i 1 : ZMod 9 → ℂ)) U
  have hW : W ≤ sp ℂ f s := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hU i hi)
  have hWd : finrank ℂ W = U.card := by
    have h2 := (Pi.basisFun ℂ (ZMod 9)).linearIndependent.comp
      (fun i : U => i.1) Subtype.val_injective
    have h1 := finrank_span_eq_card h2
    rw [Fintype.card_coe] at h1
    rw [← h1]
    have : (fun i => (Pi.single i 1 : ZMod 9 → ℂ)) '' U
        = Set.range ((Pi.basisFun ℂ (ZMod 9)) ∘ fun i : U => i.1) := by
      ext v; simp
    change finrank ℂ (Submodule.span ℂ _) = _
    rw [this]
  have hEq : W = sp ℂ f s := Submodule.eq_of_le_of_finrank_le hW (by rw [hWd]; exact hr)
  have hm : f a ∈ W := hEq ▸ apply_mem_sp ha
  have hker : W ≤ LinearMap.ker (LinearMap.proj k : (ZMod 9 → ℂ) →ₗ[ℂ] ℂ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have : k ≠ i := fun e => hk (e ▸ hi)
    simp [this]
  exact hker hm

lemma Tri.single_mem (T : Tri X Y Z) {i l : ZMod 9} (hi : i ∈ six) (hl : l = i ∨ l = -i) :
    (Pi.single l 1 : ZMod 9 → ℂ) ∈ sp ℂ Y (supp X i) := by
  have hl6 : l ∈ six := by rcases hl with rfl | rfl; exacts [hi, six_neg _ hi]
  have : (Pi.single l 1 : ZMod 9 → ℂ) = ∑ t ∈ supp X i, (X t l * Z t l) • Y t := by
    funext m
    have h1 := T.tens l m l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_subset (subset_univ (supp X i)) fun t _ ht => by
      have h0 : X t i = 0 := by by_contra h; exact ht (mem_supp.2 h)
      have : X t l = 0 := by
        rcases hl with rfl | rfl
        · exact h0
        · rw [T.Xn, h0, map_zero]
      rw [this]; ring]
    rw [sum_congr rfl fun t _ => (by ring : X t l * Z t l * Y t m = X t l * Y t m * Z t l), h1]
    by_cases h : l = m
    · subst h; simp [hl6]
    · simp [h, Ne.symm h]
  rw [this]; exact sum_mem_sp _ _ _

/-- Rank two on a support means pure on that support. -/
lemma Tri.pure_two (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) (h : rk ℂ Y (supp X i) ≤ 2)
    {t : Fin 11} (ht : t ∈ supp X i) {k : ZMod 9} (h1 : k ≠ i) (h2 : k ≠ -i) : Y t k = 0 := by
  refine pure_of_span Y (supp X i) {i, -i} (fun l hl => T.single_mem hi ?_) ?_ ht ?_
  · simpa using hl
  · rw [card_pair (six_ne_neg i hi)]; exact h
  · simp [h1, h2]

/-- Two relations are proportional when the nullity is one. -/
lemma nullity_one {V : Type*} [AddCommGroup V] [Module ℂ V] (G : Fin 11 → V) (S : Finset (Fin 11))
    (hr : S.card ≤ rk ℂ G S + 1) (d d0 : Fin 11 → ℂ) (h : ∑ t ∈ S, d t • G t = 0)
    (h0 : ∑ t ∈ S, d0 t • G t = 0) (t0 : Fin 11) (ht0 : t0 ∈ S) (hn : d0 t0 ≠ 0) :
    ∀ t ∈ S, d t = d t0 / d0 t0 * d0 t := by
  -- remove `t0` from the family without losing rank
  have hsp : sp ℂ G (S.erase t0) = sp ℂ G S := by
    refine le_antisymm (sp_mono G (erase_subset _ _)) (Submodule.span_le.2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    by_cases e : t = t0
    · subst e
      rw [← add_sum_erase S _ ht] at h0
      have : G t = ∑ s ∈ S.erase t, (-(d0 t)⁻¹ * d0 s) • G s := by
        have h1 : d0 t • G t = -∑ s ∈ S.erase t, d0 s • G s := eq_neg_of_add_eq_zero_left h0
        rw [← one_smul ℂ (G t), ← inv_mul_cancel₀ hn, mul_smul, h1, smul_neg, smul_sum,
          ← sum_neg_distrib]
        exact sum_congr rfl fun s _ => by rw [smul_smul, neg_mul, neg_smul]
      rw [this]; exact sum_mem_sp _ _ _
    · exact apply_mem_sp (mem_erase.2 ⟨e, ht⟩)
  have hc : (S.erase t0).card ≤ rk ℂ G (S.erase t0) := by
    rw [card_erase_of_mem ht0]; unfold rk at hr ⊢; rw [hsp]; omega
  set s := d t0 / d0 t0
  have h1 : ∑ t ∈ S.erase t0, (d t - s * d0 t) • G t = 0 := by
    have h2 : ∑ t ∈ S, (d t - s * d0 t) • G t = 0 := by
      simp only [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, h, h0, smul_zero, sub_zero]
    rw [← add_sum_erase S _ ht0] at h2
    have : d t0 - s * d0 t0 = 0 := by simp only [s]; field_simp; ring
    rwa [this, zero_smul, zero_add] at h2
  intro t ht
  by_cases e : t = t0
  · subst e; simp only [s]; field_simp
  · exact sub_eq_zero.1 (li_of_card G _ hc _ h1 t (mem_erase.2 ⟨e, ht⟩))

/-- Combination identity for a single coefficient row of the third factor. -/
lemma Tri.dot (T : Tri X Y Z) (m k : ZMod 9) (hm : m ∈ six) (z : ZMod 9 → ℂ) :
    ∑ t, Z t m * (X t k * (Y t ⬝ᵥ z)) = if k = m then z m else 0 := by
  have h := T.tens k
  simp only [dotProduct, mul_sum]
  rw [sum_comm]
  have : ∀ l, ∑ t, Z t m * (X t k * (Y t l * z l)) = z l * ∑ t, X t k * Y t l * Z t m := by
    intro l; rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  simp only [this, h]
  rw [Finset.sum_eq_single m]
  · by_cases e : k = m
    · subst e; simp [hm]
    · simp [e]
  · intro b _ hb; simp [hb]
  · simp

lemma dot_star (Yn : ∀ t k, Y t (-k) = conj (Y t k)) (t : Fin 11) (z : ZMod 9 → ℂ) :
    conj (Y t ⬝ᵥ z) = Y t ⬝ᵥ fun l => conj (z (-l)) := by
  simp only [dotProduct, map_sum, map_mul, ← Yn]
  rw [← Equiv.sum_comp (Equiv.neg (ZMod 9))]
  simp

/-- Half of the output support bound: the first input is pure on the support. -/
lemma Core.out_aux (C : Core X Y Z c) {i : ZMod 9} (hi : i ∈ six) (h4 : (supp Z i).card ≤ 4)
    (h2 : rk ℂ X (supp Z i) ≤ 2) : False := by
  have T := C.tri
  have TZ : Tri Z X Y := T.swap23.swap12
  have TZ' : Tri Z Y X := TZ.swap23
  have hcount := TZ.count hi
  have hX2 := TZ.two_le hi
  set S := supp Z i with hS
  have hpos := six_ne_neg i hi
  have h3i := mem_six.1 hi
  have hnS : ∀ t ∈ S, Z t (-i) ≠ 0 := fun t ht => by
    rw [T.Zn]; simpa using mem_supp.1 ht
  have offS : ∀ t ∉ S, Z t i = 0 ∧ Z t (-i) = 0 := fun t ht => by
    have h0 : Z t i = 0 := by by_contra h; exact ht (mem_supp.2 h)
    exact ⟨h0, by rw [T.Zn, h0, map_zero]⟩
  have px : ∀ t ∈ S, ∀ k, k ≠ i → k ≠ -i → X t k = 0 := fun t ht k a b =>
    TZ.pure_two hi h2 ht a b
  have xi : ∀ t ∈ S, X t i ≠ 0 := by
    intro t ht h0
    apply T.Xnz t
    funext k
    by_cases a : k = i
    · rw [a, h0]; rfl
    by_cases b : k = -i
    · rw [b, T.Xn, h0, map_zero]; rfl
    exact px t ht k a b
  -- toggling sums between the support and all positions
  have cutS : ∀ m, (m = i ∨ m = -i) → ∀ f : Fin 11 → ℂ,
      ∑ t ∈ S, Z t m * f t = ∑ t, Z t m * f t := by
    intro m hm f
    refine sum_subset (subset_univ S) fun t _ ht => ?_
    rcases hm with rfl | rfl
    · rw [(offS t ht).1, zero_mul]
    · rw [(offS t ht).2, zero_mul]
  obtain ⟨t0, ht0⟩ : S.Nonempty := card_pos.1 (by omega)
  -- the square row is a product row on the support
  obtain ⟨z, hz⟩ : ∃ z : ZMod 9 → ℂ, ∀ t ∈ S, X t i ^ 2 = X t i * (Y t ⬝ᵥ z) := by
    have hG : rk ℂ (fun t => X t i • Y t) S = rk ℂ Y S := by
      unfold rk
      have e : sp ℂ (fun t => X t i • Y t) S = sp ℂ Y S := by
        refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
        · rintro _ ⟨t, ht, rfl⟩
          exact Submodule.smul_mem _ _ (apply_mem_sp ht)
        · rintro _ ⟨t, ht, rfl⟩
          have : Y t = (X t i)⁻¹ • (X t i • Y t) := by
            rw [smul_smul, inv_mul_cancel₀ (xi t ht), one_smul]
          rw [this]
          exact Submodule.smul_mem _ _ (apply_mem_sp (f := fun t => X t i • Y t) ht)
      rw [e]
    obtain ⟨ν, hν⟩ := exists_functional (fun t => X t i • Y t) S (fun t => X t i ^ 2) (by
      intro d hd
      have h0 : ∑ t ∈ S, Z t (-i) • (X t i • Y t) = 0 := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [cutS _ (Or.inr rfl) fun t => X t i * Y t l]
        have := T.tens i l (-i)
        rw [sum_congr rfl fun t _ => (by ring : Z t (-i) * (X t i * Y t l) = X t i * Y t l * Z t (-i)),
          this]
        have : ¬ (i = l ∧ l = -i ∧ i ∈ six) := fun e => hpos (e.1.trans e.2.1)
        simp [this]
      have hp := nullity_one (fun t => X t i • Y t) S (by rw [hG]; omega) d (fun t => Z t (-i))
        hd h0 t0 ht0 (hnS t0 ht0)
      rw [sum_congr rfl fun t ht => by rw [hp t ht, mul_assoc], ← mul_sum,
        cutS _ (Or.inr rfl) fun t => X t i ^ 2]
      have h5 := C.sqX (-i) (2 * i)
      rw [← cutS _ (Or.inr rfl) fun t => sq X c t (2 * i)] at h5
      rw [← cutS _ (Or.inr rfl) fun t => X t i ^ 2,
        sum_congr rfl fun t ht => by rw [← sq_double (c := c) h3i (px t ht)], h5, mul_zero])
    refine ⟨fun l => ν (Pi.single l 1), fun t ht => ?_⟩
    rw [← hν t ht, map_smul, smul_eq_mul]
    congr 1
    conv_lhs => rw [← univ_sum_single (Y t)]
    rw [map_sum, dotProduct]
    refine sum_congr rfl fun l _ => ?_
    have : (Pi.single l (Y t l) : ZMod 9 → ℂ) = Y t l • Pi.single l 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have hx : ∀ t ∈ S, X t i = Y t ⬝ᵥ z := fun t ht =>
    mul_left_cancel₀ (xi t ht) (by rw [← hz t ht]; ring)
  let z' : ZMod 9 → ℂ := fun l => conj (z (-l))
  have hx' : ∀ t ∈ S, X t (-i) = Y t ⬝ᵥ z' := fun t ht => by
    rw [T.Xn, hx t ht, dot_star T.Yn]
  have zi : z i = 0 := by
    have h1 := T.dot i i hi z
    rw [← cutS i (Or.inl rfl) fun t => X t i * (Y t ⬝ᵥ z),
      sum_congr rfl fun t ht => by rw [← hz t ht, ← sq_double (c := c) h3i (px t ht)],
      cutS i (Or.inl rfl) fun t => sq X c t (2 * i), C.sqX] at h1
    simpa using h1.symm
  have zni : z (-i) = 0 := by
    have h1 := T.dot (-i) (-i) (six_neg i hi) z
    have h2 := T.dot (-i) i (six_neg i hi) z'
    rw [← cutS (-i) (Or.inr rfl) fun t => X t (-i) * (Y t ⬝ᵥ z)] at h1
    rw [← cutS (-i) (Or.inr rfl) fun t => X t i * (Y t ⬝ᵥ z')] at h2
    have : ∑ t ∈ S, Z t (-i) * (X t (-i) * (Y t ⬝ᵥ z))
        = ∑ t ∈ S, Z t (-i) * (X t i * (Y t ⬝ᵥ z')) :=
      sum_congr rfl fun t ht => by rw [← hx t ht, ← hx' t ht]; ring
    rw [this, h2] at h1
    simpa [hpos] using h1.symm
  have zi' : z' i = 0 := by simp [z', zni]
  have zni' : z' (-i) = 0 := by simp [z', zi]
  -- the exterior right directions have rank at most one, so `x_i` has fixed phase
  have hY3 : rk ℂ Y S ≤ 3 := by omega
  have hcross : ∀ t ∈ S, X t (-i) * X t0 i = X t i * X t0 (-i) := by
    intro t ht
    have hdep : ¬ LinearIndependent ℂ
        ![(Pi.single i 1 : ZMod 9 → ℂ), Pi.single (-i) 1, Y t, Y t0] := by
      intro hli
      have h1 := finrank_span_eq_card hli
      rw [Fintype.card_fin] at h1
      have h2 : Submodule.span ℂ (Set.range
          ![(Pi.single i 1 : ZMod 9 → ℂ), Pi.single (-i) 1, Y t, Y t0]) ≤ sp ℂ Y S := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, rfl⟩
        fin_cases a
        exacts [TZ'.single_mem hi (Or.inl rfl), TZ'.single_mem hi (Or.inr rfl),
          apply_mem_sp ht, apply_mem_sp ht0]
      have := Submodule.finrank_mono h2
      rw [h1] at this
      unfold rk at hY3
      omega
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, a, ha⟩ := hdep
    rw [Fin.sum_univ_four] at hg
    have hg' : g 0 • (Pi.single i 1 : ZMod 9 → ℂ) + g 1 • Pi.single (-i) 1 + g 2 • Y t + g 3 • Y t0
      = 0 := hg
    have ev : ∀ w : ZMod 9 → ℂ, w i = 0 → w (-i) = 0 →
        g 2 * (Y t ⬝ᵥ w) + g 3 * (Y t0 ⬝ᵥ w) = 0 := by
      intro w w1 w2
      have := congrArg (fun v => v ⬝ᵥ w) hg'
      simpa [add_dotProduct, smul_dotProduct, w1, w2] using this
    have e1 := ev z zi zni
    have e2 := ev z' zi' zni'
    rw [← hx t ht, ← hx t0 ht0] at e1
    rw [← hx' t ht, ← hx' t0 ht0] at e2
    by_cases g2 : g 2 = 0
    · by_cases g3 : g 3 = 0
      · exfalso
        rw [g2, g3, zero_smul, zero_smul, add_zero, add_zero] at hg'
        have a1 := congrFun hg' i
        have a2 := congrFun hg' (-i)
        simp [Pi.single_apply, hpos, Ne.symm hpos] at a1 a2
        fin_cases a
        exacts [ha a1, ha a2, ha g2, ha g3]
      · rw [g2, zero_mul, zero_add] at e1
        exact absurd ((mul_eq_zero.1 e1).resolve_left g3) (xi t0 ht0)
    · apply mul_left_cancel₀ g2
      linear_combination X t0 i * e2 - X t0 (-i) * e1
  -- contradiction with independence of the diagonal rows
  have x0 := xi t0 ht0
  have h1 := T.tens (-i) (-i) (-i)
  have h2 := T.tens i (-i) (-i)
  rw [sum_congr rfl fun t _ => (by ring : X t (-i) * Y t (-i) * Z t (-i)
    = Z t (-i) * (X t (-i) * Y t (-i))), ← cutS _ (Or.inr rfl)] at h1
  rw [sum_congr rfl fun t _ => (by ring : X t i * Y t (-i) * Z t (-i)
    = Z t (-i) * (X t i * Y t (-i))), ← cutS _ (Or.inr rfl)] at h2
  have h3 : X t0 i * ∑ t ∈ S, Z t (-i) * (X t (-i) * Y t (-i))
      = X t0 (-i) * ∑ t ∈ S, Z t (-i) * (X t i * Y t (-i)) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun t ht => by linear_combination (Z t (-i) * Y t (-i)) * hcross t ht
  rw [h1, h2] at h3
  simp [six_neg i hi, hpos, x0] at h3

/-- Every readout support has at least five positions. -/
theorem Core.out_five (C : Core X Y Z c) {i : ZMod 9} (hi : i ∈ six) : 5 ≤ (supp Z i).card := by
  by_contra h
  have TZ : Tri Z X Y := C.tri.swap23.swap12
  have hcount := TZ.count hi
  have h1 := TZ.two_le hi
  have h2 := TZ.swap23.two_le hi
  rcases (by omega : rk ℂ X (supp Z i) ≤ 2 ∨ rk ℂ Y (supp Z i) ≤ 2) with h3 | h3
  · exact C.out_aux hi (by omega) h3
  · exact C.swap.out_aux hi (by omega) h3

lemma Tri.supp_ge (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) : 3 ≤ (supp X i).card := by
  have hcount := T.count hi
  have h1 := T.two_le hi
  have h2 := T.swap23.two_le hi
  omega

end

end MaisO62
