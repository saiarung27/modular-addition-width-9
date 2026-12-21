import MaisO62.Statement

/-! # A network of width sixteen -/

namespace MaisO62

open Finset Real

noncomputable section

/-- The basic angle. -/
def th : ℝ := 2 * π / 9

lemma cos_shift (n : ℕ) : cos ((n + 9 : ℕ) * th) = cos (n * th) := by
  have : ((n + 9 : ℕ) : ℝ) * th = n * th + 2 * π := by unfold th; push_cast; ring
  rw [this, cos_add_two_pi]

lemma cos_refl (n m : ℕ) (h : n + m = 9) : cos (n * th) = cos (m * th) := by
  have h' : (n : ℝ) + m = 9 := by exact_mod_cast h
  have : (n : ℝ) * th = 2 * π - m * th := by
    unfold th
    have : (n : ℝ) = 9 - m := by linarith
    rw [this]; ring
  rw [this, cos_two_pi_sub]

lemma cos3 : cos (3 * th) = -1 / 2 := by
  have : 3 * th = π - π / 3 := by unfold th; ring
  rw [this, cos_pi_sub, cos_pi_div_three]; norm_num

lemma cos_sum : cos th + cos (2 * th) + cos (4 * th) = 0 := by
  have h3 := cos3
  rw [cos_three_mul] at h3
  have h4 : cos (4 * th) = 2 * cos (2 * th) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  rw [h4, cos_two_mul]
  linear_combination 2 * cos th * h3

/-- The sum of the three primitive cosines. -/
def G (n : ℕ) : ℝ := cos ((n : ℕ) * th) + cos ((2 * n : ℕ) * th) + cos ((4 * n : ℕ) * th)

lemma G_shift (n : ℕ) : G (n + 9) = G n := by
  unfold G
  have h2 : 2 * (n + 9) = 2 * n + 9 + 9 := by ring
  have h4 : 4 * (n + 9) = 4 * n + 9 + 9 + 9 + 9 := by ring
  rw [h2, h4]; simp only [cos_shift]

lemma G_val (n : ℕ) (hn : n < 9) :
    G n = if n = 0 then 3 else if n % 3 = 0 then -3 / 2 else 0 := by
  have s := cos_sum
  have h3 := cos3
  have r : ∀ n m : ℕ, n + m = 9 → cos (n * th) = cos (m * th) := cos_refl
  have p : ∀ n : ℕ, cos ((n + 9 : ℕ) * th) = cos (n * th) := cos_shift
  have e5 := r 5 4 rfl
  have e6 := r 6 3 rfl
  have e7 := r 7 2 rfl
  have e8 := r 8 1 rfl
  have e10 := p 1
  have e12 := p 3
  have e14 := p 5
  have e16 := p 7
  have e20 := (p 11).trans (p 2)
  have e24 := (p 15).trans (p 6)
  have e28 := ((p 19).trans (p 10)).trans (p 1)
  have e32 := ((p 23).trans (p 14)).trans (p 5)
  unfold G
  interval_cases n <;> norm_num at * <;> linarith

lemma G_mod (n : ℕ) : G n = G (n % 9) := by
  conv_lhs => rw [← Nat.mod_add_div n 9]
  induction n / 9 with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, G_shift, ih]

abbrev Idx := Fin 3 ⊕ (Fin 3 × Fin 4) ⊕ Unit

def fr : Fin 3 → ℝ := ![1, 2, 4]

def C (k : Fin 3) (a : ZMod 9) : ℝ := cos (fr k * a.val * th)
def S (k : Fin 3) (a : ZMod 9) : ℝ := sin (fr k * a.val * th)

def uu : Idx → ZMod 9 → ℝ
  | .inl j, a => (if a.val % 3 = j.val then 1 else 0) - 1 / 3
  | .inr (.inl (k, s)), a => ![C k a, S k a, C k a, S k a] s
  | .inr (.inr _), _ => 1

def vv : Idx → ZMod 9 → ℝ
  | .inl j, b => (if b.val % 3 = j.val then 1 else 0) - 1 / 2
  | .inr (.inl (k, s)), b => ![C k b, -S k b, S k b, C k b] s
  | .inr (.inr _), _ => 0

def ww : Idx → ZMod 9 → ℝ
  | .inl j, c => if c.val % 3 = 2 * j.val % 3 then 1 / 3 else -1 / 6
  | .inr (.inl (k, s)), c => ![C k c / 9, C k c / 9, S k c / 9, S k c / 9] s
  | .inr (.inr _), c => 1 / 9 - 2 / 9 * ∑ k, (C k c + S k c)

lemma mod3_part (a b c : ℕ) (ha : a < 3) (hb : b < 3) (hc : c < 3) :
    ∑ j : Fin 3, (if c = 2 * j.val % 3 then (1 / 3 : ℝ) else -1 / 6) *
      (((if a = j.val then 1 else 0) - 1 / 3) + ((if b = j.val then 1 else 0) - 1 / 2)) ^ 2
      = if (a + b) % 3 = c then 2 / 9 else -1 / 9 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    simp [Fin.sum_univ_three] <;> norm_num

lemma group (A B D : ℝ) :
    cos D / 9 * (cos A + cos B) ^ 2 + cos D / 9 * (sin A + -sin B) ^ 2 +
      sin D / 9 * (cos A + sin B) ^ 2 + sin D / 9 * (sin A + cos B) ^ 2
      = 2 / 9 * cos (A + B - D) + 2 / 9 * (cos D + sin D) := by
  have hA := sin_sq_add_cos_sq A
  have hB := sin_sq_add_cos_sq B
  rw [cos_sub, cos_add, sin_add]
  linear_combination (cos D / 9 + sin D / 9) * hA + (cos D / 9 + sin D / 9) * hB

lemma cos_diff (k n : ℕ) (a b c : ℕ) (hc : c ≤ 9) (hn : n = a + b + (9 - c)) :
    cos ((k : ℝ) * a * th + k * b * th - k * c * th) = cos ((k * n : ℕ) * th) := by
  have hn' : (n : ℝ) = a + b + (9 - c) := by rw [hn]; push_cast [Nat.cast_sub hc]; ring
  have : ((k * n : ℕ) : ℝ) * th = (k * a * th + k * b * th - k * c * th) + k * (2 * π) := by
    push_cast; rw [hn']; unfold th; ring
  rw [this, cos_add_nat_mul_two_pi]

theorem net_idx : IsNetOn Idx := by
  refine ⟨uu, vv, ww, fun a b c => ?_⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  set n := a.val + b.val + (9 - c.val) with hn
  have key : (a + b = c) ↔ n % 9 = 0 := by
    rw [← (ZMod.val_injective 9).eq_iff, ZMod.val_add]
    omega
  have g1 := cos_diff 1 n _ _ _ hc.le hn
  have g2 := cos_diff 2 n _ _ _ hc.le hn
  have g4 := cos_diff 4 n _ _ _ hc.le hn
  have m3 := mod3_part (a.val % 3) (b.val % 3) (c.val % 3)
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have hG : G n = _ := (G_mod n).trans (G_val _ (Nat.mod_lt _ (by norm_num)))
  have q1 := group (1 * a.val * th) (1 * b.val * th) (1 * c.val * th)
  have q2 := group (2 * a.val * th) (2 * b.val * th) (2 * c.val * th)
  have q4 := group (4 * a.val * th) (4 * b.val * th) (4 * c.val * th)
  have total : ∑ j, ww j c * (uu j a + vv j b) ^ 2
      = (if (a.val % 3 + b.val % 3) % 3 = c.val % 3 then 2 / 9 else -1 / 9)
        + 2 / 9 * G n + 1 / 9 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [uu, vv, ww]
    rw [m3]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Finset.univ_unique, sum_singleton]
    simp only [C, S, fr, Matrix.cons_val]
    unfold G
    push_cast at g1 g2 g4 ⊢
    simp only [one_mul] at *
    linear_combination q1 + q2 + q4 + 2 / 9 * g1 + 2 / 9 * g2 + 2 / 9 * g4
  rw [total, hG]
  by_cases h : a + b = c
  · have h0 := key.1 h
    have h3 : (a.val % 3 + b.val % 3) % 3 = c.val % 3 := by omega
    simp [h, h0, h3]; norm_num
  · have h0 : n % 9 ≠ 0 := fun h' => h (key.2 h')
    by_cases h3 : (a.val % 3 + b.val % 3) % 3 = c.val % 3
    · have : n % 9 % 3 = 0 := by omega
      simp only [h, h0, h3, this, ite_true, ite_false]; norm_num
    · have : n % 9 % 3 ≠ 0 := by omega
      simp only [h, h0, h3, this, ite_false]; norm_num

/-- Sixteen units suffice. -/
theorem net_sixteen : IsNet 16 :=
  net_idx.congr (Fintype.equivFinOfCardEq (by simp [Idx]))

end

end MaisO62
