import MaisO62.CoreEleven

/-!
# What is left: exactly two doublets
-/

namespace MaisO62

open Finset

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

/-- Every core has exactly two doublets; `p` is the pair without one. -/
theorem Core.two (C : Core X Y Z c) : ∃ p ∈ six, (pur X p).card = 0 ∧
    (pur X (2 * p)).card = 2 ∧ (pur X (4 * p)).card = 2 := by
  have A := C.aligned
  have m1 : (1 : ZMod 9) ∈ six := by decide
  have m2 : (2 : ZMod 9) ∈ six := by decide
  have m4 : (4 : ZMod 9) ∈ six := by decide
  have e8 : pur X 8 = pur X 1 := pur_neg X 1
  have e7 : pur X 7 = pur X 2 := pur_neg X 2
  have e5 : pur X 5 = pur X 4 := pur_neg X 4
  have all : ∀ n : ℕ, (pur X 1).card = n → (pur X 2).card = n → (pur X 4).card = n →
      ∀ p ∈ six, (pur X p).card = n := by
    intro n h1 h2 h4 p hp
    rw [six_eq] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h1, h2, h4, by rw [e5, h4], by rw [e7, h2], by rw [e8, h1]]
  have s21 : (2 : ZMod 9) * 1 = 2 := rfl
  have s41 : (4 : ZMod 9) * 1 = 4 := rfl
  have s22 : (2 : ZMod 9) * 2 = 4 := rfl
  have s42 : (4 : ZMod 9) * 2 = 8 := rfl
  have s24 : (2 : ZMod 9) * 4 = 8 := rfl
  have s44 : (4 : ZMod 9) * 4 = 7 := rfl
  rcases A.doublets m1 with h1 | h1 <;> rcases A.doublets m2 with h2 | h2 <;>
    rcases A.doublets m4 with h4 | h4
  · exact (C.not_zero (all 0 h1 h2 h4)).elim
  · exact (C.not_one m4 h4 (by rw [s24, e8, h1]) (by rw [s44, e7, h2])).elim
  · exact (C.not_one m2 h2 (by rw [s22, h4]) (by rw [s42, e8, h1])).elim
  · exact ⟨1, m1, h1, by rw [s21, h2], by rw [s41, h4]⟩
  · exact (C.not_one m1 h1 (by rw [s21, h2]) (by rw [s41, h4])).elim
  · exact ⟨2, m2, h2, by rw [s22, h4], by rw [s42, e8, h1]⟩
  · exact ⟨4, m4, h4, by rw [s24, e8, h1], by rw [s44, e7, h2]⟩
  · exact (C.not_three (all 2 h1 h2 h4)).elim

/-- A network of width fifteen would give a core with exactly two doublets. -/
theorem last_case (h : IsNet 15) : ∃ (X Y Z : Fam) (c : Fin 11 → ℝ), Core X Y Z c ∧
    ∃ p ∈ six, (pur X p).card = 0 ∧ (pur X (2 * p)).card = 2 ∧ (pur X (4 * p)).card = 2 := by
  obtain ⟨X, Y, Z, c, C⟩ := h.core
  exact ⟨X, Y, Z, c, C, C.two⟩

end MaisO62
