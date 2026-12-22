import MaisO62.CoreSeven
import MaisO62.Upper

/-!
# The minimum width for addition modulo nine is sixteen
-/

namespace MaisO62

/-- **The exact minimum width is sixteen.** -/
theorem min_width : IsLeast {H | IsNet H} 16 := isLeast_sixteen net_sixteen not_isNet_fifteen

/-- The same statement with every definition written out. -/
theorem min_width_explicit :
    (∃ u v w : Fin 16 → ZMod 9 → ℝ, ∀ a b c : ZMod 9,
      ∑ j, w j c * (u j a + v j b) ^ 2 = if a + b = c then 1 else 0) ∧
    ∀ H : ℕ, H < 16 → ¬ ∃ u v w : Fin H → ZMod 9 → ℝ, ∀ a b c : ZMod 9,
      ∑ j, w j c * (u j a + v j b) ^ 2 = if a + b = c then 1 else 0 :=
  ⟨min_width.1, fun _ hH h => absurd (min_width.2 h) (by omega)⟩

end MaisO62
