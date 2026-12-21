import Mathlib

/-! # The two-value argument for one frequency pair -/

namespace MaisO62

open Finset

local notation "conj" => starRingEnd ℂ

/-- Case of the two-value lemma in which the first of two ratios fixes a direction. -/
lemma two_value_aux {β : Type*} [DecidableEq β] (B : Finset β) (p q h t : β → ℂ) (c : β → ℝ)
    {t1 t2 κ : ℂ} (hκ : κ ≠ 0) (hq : ∀ j ∈ B, q j ≠ 0)
    (hp : ∀ j ∈ B, p j = t j * conj (q j))
    (ht : ∀ j ∈ B, t j = t1 ∨ t j = t2) (h12 : t1 ≠ t2)
    (hc : ∀ j ∈ B, t j = t1 → (c j : ℂ) = κ * conj (q j))
    (hD : t1 * conj t2 - conj t1 * t2 ≠ 0)
    (s1 : ∑ j ∈ B, h j * (p j * q j) = 0) (s2 : ∑ j ∈ B, h j * (conj (p j) * conj (q j)) = 0)
    (s3 : ∑ j ∈ B, h j * (p j * conj (q j)) = 0) : ∑ j ∈ B, h j * p j ^ 2 = 0 := by
  classical
  set A := B.filter fun j => t j = t1 with hA
  set D := B.filter fun j => ¬ t j = t1 with hDdef
  have split : ∀ f : β → ℂ, ∑ j ∈ B, f j = ∑ j ∈ A, f j + ∑ j ∈ D, f j := fun f =>
    (sum_filter_add_sum_filter_not B (fun j => t j = t1) f).symm
  have mA : ∀ j ∈ A, j ∈ B ∧ t j = t1 := fun j hj => mem_filter.1 hj
  have mD : ∀ j ∈ D, j ∈ B ∧ t j = t2 := fun j hj =>
    ⟨(mem_filter.1 hj).1, (ht j (mem_filter.1 hj).1).resolve_left (mem_filter.1 hj).2⟩
  let N : β → ℂ := fun j => h j * (q j * conj (q j))
  have e1 : t1 * ∑ j ∈ A, N j + t2 * ∑ j ∈ D, N j = 0 := by
    rw [← s1, split, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [hp j (mA j hj).1, (mA j hj).2]; simp only [N]; ring
    · refine sum_congr rfl fun j hj => ?_
      rw [hp j (mD j hj).1, (mD j hj).2]; simp only [N]; ring
  have e2 : conj t1 * ∑ j ∈ A, N j + conj t2 * ∑ j ∈ D, N j = 0 := by
    rw [← s2, split, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [hp j (mA j hj).1, (mA j hj).2, map_mul, Complex.conj_conj]; simp only [N]; ring
    · refine sum_congr rfl fun j hj => ?_
      rw [hp j (mD j hj).1, (mD j hj).2, map_mul, Complex.conj_conj]; simp only [N]; ring
  have hSA : ∑ j ∈ A, N j = 0 := by
    apply mul_left_cancel₀ hD
    linear_combination conj t2 * e1 - t2 * e2
  have hκ' : conj κ ≠ 0 := by simpa using hκ
  have gA : ∑ j ∈ A, h j * (p j * conj (q j)) = 0 := by
    have : ∀ j ∈ A, h j * (p j * conj (q j)) = (t1 * conj κ / κ) * N j := by
      intro j hj
      have h1 := hc j (mA j hj).1 (mA j hj).2
      have h2 := congrArg conj h1
      rw [Complex.conj_ofReal, map_mul, Complex.conj_conj] at h2
      rw [hp j (mA j hj).1, (mA j hj).2]
      simp only [N]
      field_simp
      linear_combination h j * t1 * conj (q j) * (h2 - h1)
    rw [sum_congr rfl this, ← mul_sum, hSA, mul_zero]
  have gD : ∑ j ∈ D, h j * (p j * conj (q j)) = 0 := by
    rw [split, gA, zero_add] at s3; exact s3
  rw [split]
  have a1 : ∑ j ∈ A, h j * p j ^ 2 = t1 * ∑ j ∈ A, h j * (p j * conj (q j)) := by
    rw [mul_sum]; refine sum_congr rfl fun j hj => ?_
    rw [hp j (mA j hj).1, (mA j hj).2]; ring
  have a2 : ∑ j ∈ D, h j * p j ^ 2 = t2 * ∑ j ∈ D, h j * (p j * conj (q j)) := by
    rw [mul_sum]; refine sum_congr rfl fun j hj => ?_
    rw [hp j (mD j hj).1, (mD j hj).2]; ring
  rw [a1, a2, gA, gD]; ring

/-- **Two-value lemma.** If the squares and the biased rows depend on one extra row modulo the
off-diagonal row, every relation among the products kills the square row. -/
theorem two_value {β : Type*} [DecidableEq β] (B : Finset β) (p q h : β → ℂ) (c : β → ℝ)
    {ε ζ γ δ : ℂ} (hε : ε ≠ 0) (hγ : γ ≠ 0) (hq : ∀ j ∈ B, q j ≠ 0) (hp : ∀ j ∈ B, p j ≠ 0)
    (r1 : ∀ j ∈ B, conj (q j) ^ 2 = ε * p j ^ 2 + ζ * (p j * conj (q j)))
    (r2 : ∀ j ∈ B, (c j : ℂ) * p j = γ * p j ^ 2 + δ * (p j * conj (q j)))
    (hnp : ¬ ∃ ω, ∀ j ∈ B, conj (p j) * conj (q j) = ω * (p j * q j))
    (s1 : ∑ j ∈ B, h j * (p j * q j) = 0) (s2 : ∑ j ∈ B, h j * (conj (p j) * conj (q j)) = 0)
    (s3 : ∑ j ∈ B, h j * (p j * conj (q j)) = 0) : ∑ j ∈ B, h j * p j ^ 2 = 0 := by
  have hq' : ∀ j ∈ B, conj (q j) ≠ 0 := fun j hj => by simpa using hq j hj
  let t : β → ℂ := fun j => p j / conj (q j)
  have pt : ∀ j ∈ B, p j = t j * conj (q j) := fun j hj => (div_mul_cancel₀ _ (hq' j hj)).symm
  have t0 : ∀ j ∈ B, t j ≠ 0 := fun j hj => div_ne_zero (hp j hj) (hq' j hj)
  have quad : ∀ j ∈ B, ε * t j ^ 2 + ζ * t j = 1 := by
    intro j hj
    have := r1 j hj
    rw [pt j hj] at this
    apply mul_right_cancel₀ (pow_ne_zero 2 (hq' j hj))
    linear_combination -this
  have cq : ∀ j ∈ B, (c j : ℂ) = (γ * t j + δ) * conj (q j) := by
    intro j hj
    apply mul_right_cancel₀ (hp j hj)
    rw [r2 j hj]
    linear_combination γ * p j * pt j hj
  by_cases hall : ∃ t0, ∀ j ∈ B, t j = t0
  · obtain ⟨t0, h0⟩ := hall
    have : ∑ j ∈ B, h j * p j ^ 2 = t0 * ∑ j ∈ B, h j * (p j * conj (q j)) := by
      rw [mul_sum]; refine sum_congr rfl fun j hj => ?_
      rw [pt j hj, h0 j hj]; ring
    rw [this, s3, mul_zero]
  have hne : B.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    exact hall ⟨0, by simp [h0]⟩
  obtain ⟨j1, hj1⟩ := hne
  have : ∃ j2 ∈ B, t j2 ≠ t j1 := by
    by_contra hcon
    push Not at hcon
    exact hall ⟨_, hcon⟩
  obtain ⟨j2, hj2, h21⟩ := this
  have hsum : ε * (t j1 + t j2) + ζ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h21)
    linear_combination quad j2 hj2 - quad j1 hj1
  have hval : ∀ j ∈ B, t j = t j1 ∨ t j = t j2 := by
    intro j hj
    have : ε * ((t j - t j1) * (t j - t j2)) = 0 := by
      linear_combination quad j hj - quad j1 hj1 - (t j - t j1) * hsum
    rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hε) with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  have hD : t j1 * conj (t j2) - conj (t j1) * t j2 ≠ 0 := by
    intro h0
    apply hnp
    refine ⟨conj (t j1) / t j1, fun j hj => ?_⟩
    have a1 := t0 j1 hj1
    have key : conj (t j) * t j1 = conj (t j1) * t j := by
      rcases hval j hj with e | e
      · rw [e]
      · rw [e]; linear_combination h0
    rw [pt j hj, map_mul, Complex.conj_conj]
    field_simp
    linear_combination (q j * conj (q j)) * key
  by_cases hκ : γ * t j1 + δ = 0
  · have hκ2 : γ * t j2 + δ ≠ 0 := by
      intro h0
      apply h21
      apply mul_left_cancel₀ hγ
      linear_combination h0 - hκ
    refine two_value_aux B p q h t c hκ2 hq pt (fun j hj => (hval j hj).symm) h21
      (fun j hj e => by rw [← e]; exact cq j hj) ?_ s1 s2 s3
    intro h0; apply hD; linear_combination -h0
  · exact two_value_aux B p q h t c hκ hq pt hval (Ne.symm h21)
      (fun j hj e => by rw [← e]; exact cq j hj) hD s1 s2 s3

end MaisO62
