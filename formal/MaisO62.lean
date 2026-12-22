import MaisO62.Final

/-! Checked results. The main theorem is `MaisO62.min_width`. -/

namespace MaisO62

theorem width_bracket : IsNet 16 ∧ ∀ H, IsNet H → 15 ≤ H :=
  ⟨net_sixteen, fun _ h => h.fifteen_le⟩

/-- An intermediate step: what a network of width fifteen would have to look like. In each of its eleven core
products either all entries are nonzero or all three factors live on one common pair. -/
theorem remaining (h : IsNet 15) : ∃ X Y Z c, Core X Y Z c ∧
    ∀ t : Fin 11, (∀ i ∈ six, X t i ≠ 0 ∧ Y t i ≠ 0 ∧ Z t i ≠ 0) ∨
      ∃ l ∈ six, PureAt l (X t) ∧ PureAt l (Y t) ∧ PureAt l (Z t) := by
  obtain ⟨X, Y, Z, c, C⟩ := h.core
  refine ⟨X, Y, Z, c, C, fun t => ?_⟩
  by_cases hd : ∀ i ∈ six, X t i ≠ 0 ∧ Y t i ≠ 0 ∧ Z t i ≠ 0
  · exact Or.inl hd
  · push Not at hd
    obtain ⟨i, hi, h⟩ := hd
    refine Or.inr (C.omission hi ?_)
    by_cases h1 : X t i = 0
    · exact Or.inl h1
    by_cases h2 : Y t i = 0
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (h h1 h2))

end MaisO62

#print axioms MaisO62.width_bracket
#print axioms MaisO62.remaining
#print axioms MaisO62.Aligned.doublets
#print axioms MaisO62.Param.triple
#print axioms MaisO62.Aligned.param
#print axioms MaisO62.Core.not_three
#print axioms MaisO62.Core.not_one
#print axioms MaisO62.Core.not_zero
#print axioms MaisO62.last_case
#print axioms MaisO62.isLeast_sixteen
#print axioms MaisO62.Core.not_two
#print axioms MaisO62.not_isNet_fifteen
#print axioms MaisO62.min_width
#print axioms MaisO62.min_width_explicit
