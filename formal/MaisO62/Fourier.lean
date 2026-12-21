import MaisO62.Statement
import MaisO62.Connected

/-!
# Fourier reduction

A real network of width `H` gives complex families `x, y` indexed by its units, with
conjugate entries at opposite frequencies. Every nonzero diagonal unit is a combination
of the products, and the constant function costs one further dimension.
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

/-- The standard character of `ZMod 9`. -/
abbrev ψ : AddChar (ZMod 9) ℂ := ZMod.stdAddChar

lemma sum_ψ (k : ZMod 9) : ∑ a, ψ (a * k) = if k = 0 then 9 else 0 := by
  have := AddChar.sum_mulShift (ψ := ψ) k (ZMod.isPrimitive_stdAddChar 9)
  simpa using this

lemma conj_ψ (a : ZMod 9) : (starRingEnd ℂ) (ψ a) = ψ (-a) :=
  (AddChar.map_neg_eq_conj ψ a).symm

/-- Centered Fourier coordinates of a real table. -/
def four (f : ZMod 9 → ℝ) (k : ZMod 9) : ℂ := if k = 0 then 0 else ∑ a, (f a : ℂ) * ψ (a * k)

@[simp] lemma four_zero (f : ZMod 9 → ℝ) : four f 0 = 0 := by simp [four]

lemma four_neg (f : ZMod 9 → ℝ) (k : ZMod 9) : four f (-k) = (starRingEnd ℂ) (four f k) := by
  unfold four
  by_cases hk : k = 0
  · simp [hk]
  · simp only [neg_eq_zero, hk, ite_false, map_sum, map_mul, conj_ψ, Complex.conj_ofReal, mul_neg]

/-- The two-input Fourier coefficient of a squared unit. -/
lemma two_input (f g : ZMod 9 → ℝ) (k l : ZMod 9) (hk : k ≠ 0) (hl : l ≠ 0) :
    ∑ a, ∑ b, ((f a : ℂ) + g b) ^ 2 * (ψ (a * k) * ψ (b * l)) = 2 * (four f k * four g l) := by
  have sk := sum_ψ k
  have sl := sum_ψ l
  rw [ite_eq_right hk] at sk
  rw [ite_eq_right hl] at sl
  have e : ∀ a b, ((f a : ℂ) + g b) ^ 2 * (ψ (a * k) * ψ (b * l))
      = ((f a : ℂ) ^ 2 * ψ (a * k)) * ψ (b * l)
        + 2 * ((f a * ψ (a * k)) * (g b * ψ (b * l)))
        + ψ (a * k) * ((g b : ℂ) ^ 2 * ψ (b * l)) := by intro a b; ring
  simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul, sl, sk, mul_zero, zero_mul, 
    zero_add, add_zero, four, ite_eq_right hk, ite_eq_right hl]

/-- The consequences of an exact network used in the lower bound. -/
structure Reduced (H : ℕ) (x y : Fin H → ZMod 9 → ℂ) : Prop where
  x_zero : ∀ j, x j 0 = 0
  y_zero : ∀ j, y j 0 = 0
  x_neg : ∀ j k, x j (-k) = (starRingEnd ℂ) (x j k)
  y_neg : ∀ j k, y j (-k) = (starRingEnd ℂ) (y j k)
  diag : ∀ i ≠ 0, ∃ h : Fin H → ℂ, ∑ j, h j • prods x y j = Matrix.single i i 1
  rank : rk ℂ (prods x y) univ + 1 ≤ H

theorem IsNet.reduced {H : ℕ} (h : IsNet H) : ∃ x y, Reduced H x y := by
  obtain ⟨u, v, w, h⟩ := h
  have hC : ∀ a b c, ∑ j, (w j c : ℂ) * ((u j a : ℂ) + v j b) ^ 2 = if a + b = c then 1 else 0 := by
    intro a b c
    have := congrArg (fun r : ℝ => (r : ℂ)) (h a b c)
    push_cast at this
    rw [this]; split_ifs <;> simp
  -- readout at one frequency
  have hro : ∀ i a b, ∑ j, (∑ c, (w j c : ℂ) * ψ (-(c * i))) * ((u j a : ℂ) + v j b) ^ 2
      = ψ (-((a + b) * i)) := by
    intro i a b
    calc _ = ∑ c, ψ (-(c * i)) * ∑ j, (w j c : ℂ) * ((u j a : ℂ) + v j b) ^ 2 := by
          simp only [sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun c _ => sum_congr rfl fun j _ => by ring
      _ = _ := by simp [hC]
  let x : Fin H → ZMod 9 → ℂ := fun j => four (u j)
  let y : Fin H → ZMod 9 → ℂ := fun j => four (v j)
  -- coefficient matrices of the readout at one frequency
  have hco : ∀ i k l, k ≠ 0 → l ≠ 0 →
      ∑ j, (∑ c, (w j c : ℂ) * ψ (-(c * i))) * (2 * (x j k * y j l))
        = (if k = i then 9 else 0) * (if l = i then 9 else 0) := by
    intro i k l hk hl
    have e : ∀ m : ZMod 9, ∑ a, ψ (a * m) * ψ (-(a * i)) = if m = i then 9 else 0 := by
      intro m
      have := sum_ψ (m - i)
      simp only [sub_eq_zero] at this
      rw [← this]
      exact sum_congr rfl fun a _ => by rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc _ = ∑ a, ∑ b, ψ (-((a + b) * i)) * (ψ (a * k) * ψ (b * l)) := by
          simp only [← hro, x, y, ← two_input _ _ k l hk hl, mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
          exact sum_congr rfl fun c _ => by ring
      _ = ∑ a, ∑ b, (ψ (a * k) * ψ (-(a * i))) * (ψ (b * l) * ψ (-(b * i))) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          have : -((a + b) * i) = -(a * i) + -(b * i) := by ring
          rw [this, AddChar.map_add_eq_mul]; ring
      _ = _ := by simp only [← mul_sum, ← sum_mul, e]
  refine ⟨x, y, fun j => four_zero _, fun j => four_zero _, fun j k => four_neg _ k,
    fun j k => four_neg _ k, ?_, ?_⟩
  · intro i hi
    refine ⟨fun j => (∑ c, (w j c : ℂ) * ψ (-(c * i))) * (2 / 81), ?_⟩
    ext k l
    simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
      Matrix.single_apply]
    by_cases hk : k = 0
    · subst hk; simp [x, hi]
    by_cases hl : l = 0
    · subst hl; simp [y, hi]
    have := hco i k l hk hl
    calc _ = (∑ j, (∑ c, (w j c : ℂ) * ψ (-(c * i))) * (2 * (x j k * y j l))) / 81 := by
          rw [sum_div]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [this]
          by_cases h1 : k = i
          · subst h1
            by_cases h2 : l = k
            · subst h2; norm_num
            · simp [h2, Ne.symm h2]
          · simp [h1, Ne.symm h1]
  · by_contra hcon
    have hle : Fintype.card (Fin H) ≤ (Set.range (prods x y)).finrank ℂ := by
      have : (Set.range (prods x y)).finrank ℂ = rk ℂ (prods x y) univ := by
        unfold rk sp Set.finrank; rw [coe_univ, Set.image_univ]
      rw [this, Fintype.card_fin]; omega
    have hli := linearIndependent_iff_card_le_finrank_span.2 hle
    have h0 := Fintype.linearIndependent_iff.1 hli (fun j => ∑ c, (w j c : ℂ) * ψ (-(c * 0))) (by
      ext k l
      simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
        Matrix.zero_apply]
      by_cases hk : k = 0
      · subst hk; simp [x]
      by_cases hl : l = 0
      · subst hl; simp [y]
      have := hco 0 k l hk hl
      rw [ite_eq_right hk, zero_mul] at this
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      apply mul_left_cancel₀ h2
      rw [mul_zero, ← this, mul_sum]
      exact sum_congr rfl fun j _ => by ring)
    have := hro 0 0 0
    simp only [h0] at this
    simp at this

end

end MaisO62
