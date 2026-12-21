import MaisO62.RankTwelve

/-!
# The one-input part and the full dimension budget

Each unit also has one-input Fourier coefficients. An exact network makes every diagonal
unit with zero one-input part, and the combined family of two-input and one-input parts
has rank at most `H - 1`.
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

/-- Uncentered Fourier coefficients. -/
def raw (f : ZMod 9 → ℝ) (k : ZMod 9) : ℂ := ∑ a, (f a : ℂ) * ψ (a * k)

lemma four_eq_raw (f : ZMod 9 → ℝ) {k : ZMod 9} (hk : k ≠ 0) : four f k = raw f k := by
  simp [four, raw, hk]

/-- Frequency coefficients of a squared table with bias `c`, for `k ≠ 0`. -/
def sq {H : ℕ} (x : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) (j : Fin H) (k : ZMod 9) : ℂ :=
  if k = 0 then 0 else ∑ r, x j r * x j (k - r) + 2 * (c j : ℂ) * x j k

lemma conv (f : ZMod 9 → ℝ) (k : ZMod 9) :
    ∑ r, raw f r * raw f (k - r) = 9 * ∑ a, (f a : ℂ) ^ 2 * ψ (a * k) := by
  have e : ∀ r, raw f r * raw f (k - r)
      = ∑ a, ∑ b, ((f a : ℂ) * f b * ψ (b * k)) * ψ (r * (a - b)) := by
    intro r
    unfold raw
    rw [sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have : ψ (b * k) * ψ (r * (a - b)) = ψ (a * r) * ψ (b * (k - r)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    linear_combination (-(f a : ℂ) * f b) * this
  simp only [e]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_ψ, sub_eq_zero]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  ring

lemma one_input (f g : ZMod 9 → ℝ) (k : ZMod 9) (hk : k ≠ 0) :
    ∑ a, ∑ b, ((f a : ℂ) + g b) ^ 2 * ψ (a * k)
      = ∑ r, four f r * four f (k - r) + 2 * (((∑ a, f a) + ∑ b, g b : ℝ) : ℂ) * four f k := by
  have h1 : ∑ r, four f r * four f (k - r) = ∑ r, raw f r * raw f (k - r)
      - 2 * raw f 0 * raw f k := by
    have e : ∀ r, four f r * four f (k - r) = raw f r * raw f (k - r)
        - (if r = 0 then raw f 0 * raw f k else 0) - (if r = k then raw f k * raw f 0 else 0) := by
      intro r
      by_cases h0 : r = 0
      · subst h0; simp [Ne.symm hk]
      · by_cases h1 : r = k
        · subst h1; simp [hk]
        · have : k - r ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
          simp [h0, h1, four_eq_raw _ h0, four_eq_raw _ this]
    simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    ring
  have h0 : raw f 0 = ((∑ a, f a : ℝ) : ℂ) := by simp [raw]
  rw [h1, conv, four_eq_raw _ hk, h0]
  have sk := sum_ψ k
  rw [ite_eq_right hk] at sk
  have inner : ∀ a, ∑ b, ((f a : ℂ) + g b) ^ 2 * ψ (a * k)
      = 9 * ((f a : ℂ) ^ 2 * ψ (a * k)) + (f a * ψ (a * k)) * (2 * ∑ b, (g b : ℂ))
        + ψ (a * k) * ∑ b, (g b : ℂ) ^ 2 := by
    intro a
    have e : ∀ b, ((f a : ℂ) + g b) ^ 2 * ψ (a * k)
      = (f a : ℂ) ^ 2 * ψ (a * k) + (f a * ψ (a * k)) * (2 * g b) + ψ (a * k) * (g b : ℂ) ^ 2 := by
      intro b; ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  simp only [inner, sum_add_distrib, ← mul_sum, ← sum_mul, sk, zero_mul, add_zero]
  unfold raw
  push_cast
  ring

lemma sq_four {H : ℕ} (u v : Fin H → ZMod 9 → ℝ) (j : Fin H) (k : ZMod 9) (hk : k ≠ 0) :
    sq (fun j => four (u j)) (fun j => (∑ a, u j a) + ∑ b, v j b) j k
      = ∑ a, ∑ b, ((u j a : ℂ) + v j b) ^ 2 * ψ (a * k) := by
  rw [one_input _ _ _ hk]
  simp only [sq, ite_eq_right hk]

/-- Two-input and one-input parts together. -/
def full {H : ℕ} (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) (j : Fin H) :
    Matrix (ZMod 9) (ZMod 9) ℂ × (ZMod 9 → ℂ) × (ZMod 9 → ℂ) :=
  (prods x y j, sq x c j, sq y c j)

lemma rk_prods_le_full {H : ℕ} (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) :
    rk ℂ (prods x y) univ ≤ rk ℂ (full x y c) univ :=
  rk_map_le (LinearMap.fst ℂ (Matrix (ZMod 9) (ZMod 9) ℂ) ((ZMod 9 → ℂ) × (ZMod 9 → ℂ)))
    (full x y c) univ

/-- All consequences of exactness used below. -/
structure Exact (H : ℕ) (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) : Prop where
  red : Reduced H x y
  diag : ∀ i ≠ 0, ∃ h : Fin H → ℂ, ∑ j, h j • full x y c j = (Matrix.single i i 1, 0, 0)
  rank : rk ℂ (full x y c) univ + 1 ≤ H

/-- Readout coefficients turn the frequency identities into the structure `Exact`. -/
lemma exact_aux {H : ℕ} (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) (R : ZMod 9 → Fin H → ℂ)
    (x0 : ∀ j, x j 0 = 0) (y0 : ∀ j, y j 0 = 0)
    (two : ∀ i k l, k ≠ 0 → l ≠ 0 → ∑ j, R i j * (2 * (x j k * y j l))
      = (if k = i then 9 else 0) * (if l = i then 9 else 0))
    (onex : ∀ i k, k ≠ 0 → ∑ j, R i j * sq x c j k
      = (if k = i then 9 else 0) * (if (0 : ZMod 9) = i then 9 else 0))
    (oney : ∀ i k, k ≠ 0 → ∑ j, R i j * sq y c j k
      = (if (0 : ZMod 9) = i then 9 else 0) * (if k = i then 9 else 0))
    (hR : R 0 ≠ 0) :
    (∀ i ≠ 0, ∑ j, (R i j * (2 / 81)) • full x y c j = (Matrix.single i i 1, 0, 0)) ∧
      rk ℂ (full x y c) univ + 1 ≤ H := by
  have hdiag : ∀ i ≠ 0, ∑ j, (R i j * (2 / 81)) • full x y c j = (Matrix.single i i 1, 0, 0) := by
    intro i hi
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext k l
      simp only [Prod.fst_sum, Prod.smul_fst, full, Matrix.sum_apply, Matrix.smul_apply, prods,
        vecMulVec_apply, smul_eq_mul, Matrix.single_apply]
      by_cases hk : k = 0
      · subst hk; simp [x0, hi]
      by_cases hl : l = 0
      · subst hl; simp [y0, hi]
      have := two i k l hk hl
      calc _ = (∑ j, R i j * (2 * (x j k * y j l))) / 81 := by
            rw [sum_div]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by
            rw [this]
            by_cases h1 : k = i
            · subst h1
              by_cases h2 : l = k
              · subst h2; norm_num
              · simp [h2, Ne.symm h2]
            · simp [h1, Ne.symm h1]
    · ext k
      simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, full, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hk : k = 0
      · subst hk; simp [sq]
      have := onex i k hk
      rw [ite_eq_right (Ne.symm hi), mul_zero] at this
      calc _ = (∑ j, R i j * sq x c j k) * (2 / 81) := by
            rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by rw [this, zero_mul]
    · ext k
      simp only [Prod.snd_sum, Prod.smul_snd, full, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hk : k = 0
      · subst hk; simp [sq]
      have := oney i k hk
      rw [ite_eq_right (Ne.symm hi), zero_mul] at this
      calc _ = (∑ j, R i j * sq y c j k) * (2 / 81) := by
            rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by rw [this, zero_mul]
  have hrank : rk ℂ (full x y c) univ + 1 ≤ H := by
    by_contra hcon
    have hle : Fintype.card (Fin H) ≤ (Set.range (full x y c)).finrank ℂ := by
      have : (Set.range (full x y c)).finrank ℂ = rk ℂ (full x y c) univ := by
        unfold rk sp Set.finrank; rw [coe_univ, Set.image_univ]
      rw [this, Fintype.card_fin]; omega
    have hli := linearIndependent_iff_card_le_finrank_span.2 hle
    have h0 := Fintype.linearIndependent_iff.1 hli (R 0) (by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext k l
        simp only [Prod.fst_sum, Prod.smul_fst, full, Matrix.sum_apply, Matrix.smul_apply, prods,
          vecMulVec_apply, smul_eq_mul, Prod.fst_zero, Matrix.zero_apply]
        by_cases hk : k = 0
        · subst hk; simp [x0]
        by_cases hl : l = 0
        · subst hl; simp [y0]
        have := two 0 k l hk hl
        rw [ite_eq_right hk, zero_mul] at this
        apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
        rw [mul_zero, ← this, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      · ext k
        simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, full,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply]
        by_cases hk : k = 0
        · subst hk; simp [sq]
        rw [onex 0 k hk, ite_eq_right hk, zero_mul]
      · ext k
        simp only [Prod.snd_sum, Prod.smul_snd, full,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply]
        by_cases hk : k = 0
        · subst hk; simp [sq]
        rw [oney 0 k hk, ite_eq_right hk, mul_zero])
    exact hR (funext h0)
  exact ⟨hdiag, hrank⟩

theorem IsNet.exact {H : ℕ} (h : IsNet H) : ∃ x y c, Exact H x y c := by
  obtain ⟨u, v, w, h⟩ := h
  have hC : ∀ a b c, ∑ j, (w j c : ℂ) * ((u j a : ℂ) + v j b) ^ 2 = if a + b = c then 1 else 0 := by
    intro a b c
    have := congrArg (fun r : ℝ => (r : ℂ)) (h a b c)
    push_cast at this
    rw [this]; split_ifs <;> simp
  let R : ZMod 9 → Fin H → ℂ := fun i j => ∑ c, (w j c : ℂ) * ψ (-(c * i))
  have hro : ∀ i a b, ∑ j, R i j * ((u j a : ℂ) + v j b) ^ 2 = ψ (-((a + b) * i)) := by
    intro i a b
    calc _ = ∑ c, ψ (-(c * i)) * ∑ j, (w j c : ℂ) * ((u j a : ℂ) + v j b) ^ 2 := by
          simp only [R, sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun c _ => sum_congr rfl fun j _ => by ring
      _ = _ := by simp [hC]
  let x : Fin H → ZMod 9 → ℂ := fun j => four (u j)
  let y : Fin H → ZMod 9 → ℂ := fun j => four (v j)
  let c : Fin H → ℝ := fun j => (∑ a, u j a) + ∑ b, v j b
  have ort : ∀ m i : ZMod 9, ∑ a, ψ (a * m) * ψ (-(a * i)) = if m = i then 9 else 0 := by
    intro m i
    have := sum_ψ (m - i)
    simp only [sub_eq_zero] at this
    rw [← this]
    exact sum_congr rfl fun a _ => by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  -- integrate the readout identity against a pair of characters
  have hint : ∀ i k l, ∑ j, R i j * ∑ a, ∑ b, ((u j a : ℂ) + v j b) ^ 2 * (ψ (a * k) * ψ (b * l))
      = (if k = i then 9 else 0) * (if l = i then 9 else 0) := by
    intro i k l
    calc _ = ∑ a, ∑ b, ψ (-((a + b) * i)) * (ψ (a * k) * ψ (b * l)) := by
          simp only [← hro, mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
      _ = ∑ a, ∑ b, (ψ (a * k) * ψ (-(a * i))) * (ψ (b * l) * ψ (-(b * i))) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          have : -((a + b) * i) = -(a * i) + -(b * i) := by ring
          rw [this, AddChar.map_add_eq_mul]; ring
      _ = _ := by simp only [← mul_sum, ← sum_mul, ort]
  have two : ∀ i k l, k ≠ 0 → l ≠ 0 → ∑ j, R i j * (2 * (x j k * y j l))
      = (if k = i then 9 else 0) * (if l = i then 9 else 0) := by
    intro i k l hk hl
    rw [← hint]
    exact sum_congr rfl fun j _ => by rw [two_input _ _ k l hk hl]
  have onex : ∀ i k, k ≠ 0 → ∑ j, R i j * sq x c j k
      = (if k = i then 9 else 0) * (if (0 : ZMod 9) = i then 9 else 0) := by
    intro i k hk
    rw [← hint i k 0]
    refine sum_congr rfl fun j _ => ?_
    rw [sq_four u v j k hk]
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
  have oney : ∀ i k, k ≠ 0 → ∑ j, R i j * sq y c j k
      = (if (0 : ZMod 9) = i then 9 else 0) * (if k = i then 9 else 0) := by
    intro i k hk
    rw [← hint i 0 k]
    refine sum_congr rfl fun j _ => ?_
    have hc : c = fun j => (∑ a, v j a) + ∑ b, u j b := funext fun j => add_comm _ _
    rw [hc, sq_four v u j k hk]
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul]
    rw [sum_comm]
    exact congrArg _ (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [add_comm (v j b : ℂ)])
  have hR : R 0 ≠ 0 := by
    intro h0
    have := hro 0 0 0
    simp only [h0, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, neg_zero,
      AddChar.map_zero_eq_one] at this
    exact zero_ne_one this
  obtain ⟨hdiag, hrank⟩ := exact_aux x y c R (fun j => four_zero _) (fun j => four_zero _)
    two onex oney hR
  have hfst := rk_prods_le_full x y c
  have hd : ∀ i ≠ 0, ∃ h : Fin H → ℂ, ∑ j, h j • prods x y j = Matrix.single i i 1 := by
    intro i hi
    refine ⟨fun j => R i j * (2 / 81), ?_⟩
    have := congrArg Prod.fst (hdiag i hi)
    rw [Prod.fst_sum] at this
    exact this
  have hred : Reduced H x y :=
    { x_zero := fun j => four_zero (u j)
      y_zero := fun j => four_zero (v j)
      x_neg := fun j k => four_neg (u j) k
      y_neg := fun j k => four_neg (v j) k
      diag := hd
      rank := by omega }
  exact ⟨x, y, c, hred, fun i hi => ⟨_, hdiag i hi⟩, hrank⟩

end

end MaisO62
