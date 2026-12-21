import Mathlib

/-!
# The width question for addition modulo nine

`IsNet H` says that `H` quadratic units with real lookup tables compute the exact
one-hot table of addition modulo nine. There is no free output bias.
-/

namespace MaisO62

open Finset

/-- An exact network with units indexed by `ι`. -/
def IsNetOn (ι : Type) [Fintype ι] : Prop :=
  ∃ u v w : ι → ZMod 9 → ℝ, ∀ a b c : ZMod 9,
    ∑ j, w j c * (u j a + v j b) ^ 2 = if a + b = c then 1 else 0

/-- An exact network of width `H`. -/
def IsNet (H : ℕ) : Prop := IsNetOn (Fin H)

theorem IsNetOn.congr {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (h : IsNetOn ι) : IsNetOn κ := by
  obtain ⟨u, v, w, h⟩ := h
  refine ⟨fun j => u (e.symm j), fun j => v (e.symm j), fun j => w (e.symm j), ?_⟩
  intro a b c
  rw [← h a b c]
  exact Equiv.sum_comp e.symm (fun j => w j c * (u j a + v j b) ^ 2)

/-- Padding by a zero unit. -/
theorem IsNet.succ {H : ℕ} (h : IsNet H) : IsNet (H + 1) := by
  obtain ⟨u, v, w, h⟩ := h
  refine ⟨Fin.cons 0 u, Fin.cons 0 v, Fin.cons 0 w, ?_⟩
  intro a b c
  rw [Fin.sum_univ_succ]
  simpa using h a b c

theorem IsNet.mono {H K : ℕ} (hHK : H ≤ K) (h : IsNet H) : IsNet K := by
  induction hHK with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- The minimum width is sixteen once width fifteen is excluded and sixteen is attained. -/
theorem isLeast_sixteen (h16 : IsNet 16) (h15 : ¬ IsNet 15) :
    IsLeast {H | IsNet H} 16 := by
  refine ⟨h16, fun H hH => ?_⟩
  by_contra hlt
  exact h15 (IsNet.mono (by omega) hH)

end MaisO62
