import MaisO62.Eleven

/-!
# Every core has a doublet
-/

namespace MaisO62

open Finset Polynomial

noncomputable section

local notation "conj" => starRingEnd ℂ
local notation "𝕏" => (Polynomial.X : Polynomial ℂ)

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

/-- The linear factor at a label. -/
def lf (z : ZMod 9 → ℂ) (l : ZMod 9) : ℂ[X] := 𝕏 - C (z l)

lemma lf_deg (z : ZMod 9 → ℂ) (l : ZMod 9) : (lf z l).natDegree ≤ 1 := (natDegree_X_sub_C _).le
@[simp] lemma lf_eval (z : ZMod 9 → ℂ) (l : ZMod 9) (w : ℂ) : (lf z l).eval w = w - z l := by simp [lf]

/-- The cleared quadratic sum at the doubled label. -/
def nn (a z : ZMod 9 → ℂ) (p : ZMod 9) : ℂ[X] :=
  C (a (2 * p))⁻¹ * lf z (2 * p) * ((lf z (8 * p) * lf z (2 * p) * lf z (5 * p)) ^ 2
    * (lf z (4 * p) * lf z (7 * p)) * (C (a p ^ 2) * (lf z (4 * p) * lf z (7 * p))
      + C (2 * (a (4 * p) * a (7 * p))) * lf z p ^ 2))

/-- The common factor. -/
def gg (z : ZMod 9 → ℂ) (p : ZMod 9) : ℂ[X] := lf z (2 * p) * ∏ l ∈ six, lf z l

/-- The two polynomials of the order-three frequencies. -/
def t3 (a z : ZMod 9 → ℂ) : ℂ[X] :=
  C (a 1 * a 2) * (lf z 4 * lf z 5 * lf z 7 * lf z 8)
    + C (a 4 * a 8) * (lf z 1 * lf z 2 * lf z 5 * lf z 7)
    + C (a 7 * a 5) * (lf z 1 * lf z 2 * lf z 4 * lf z 8)
def t6 (a z : ZMod 9 → ℂ) : ℂ[X] :=
  C (a 2 * a 4) * (lf z 1 * lf z 5 * lf z 7 * lf z 8)
    + C (a 8 * a 7) * (lf z 1 * lf z 2 * lf z 4 * lf z 5)
    + C (a 5 * a 1) * (lf z 2 * lf z 4 * lf z 7 * lf z 8)

lemma nn_deg (a z : ZMod 9 → ℂ) (p : ZMod 9) : (nn a z p).natDegree ≤ 11 := by
  unfold nn lf; compute_degree
lemma t3_deg (a z : ZMod 9 → ℂ) : (t3 a z).natDegree ≤ 4 := by unfold t3 lf; compute_degree
lemma t6_deg (a z : ZMod 9 → ℂ) : (t6 a z).natDegree ≤ 4 := by unfold t6 lf; compute_degree
lemma gg_deg (z : ZMod 9 → ℂ) (p : ZMod 9) : (gg z p).natDegree ≤ 7 := by
  refine nd_mul (lf_deg z _) (le_trans (natDegree_prod_le _ _)
    (sum_le_card_nsmul _ _ 1 fun l _ => lf_deg z l)) ?_
  rw [six_card]; norm_num

lemma unit_facts : ∀ p ∈ six, 2 * p ∈ six ∧ 4 * p ∈ six ∧ 5 * p ∈ six ∧ 7 * p ∈ six ∧ 8 * p ∈ six ∧
    p ≠ 2 * p ∧ p ≠ 4 * p ∧ p ≠ 5 * p ∧ p ≠ 7 * p ∧ p ≠ 8 * p ∧
    six = {p, 2 * p, 4 * p, 5 * p, 7 * p, 8 * p} ∧
    p ∉ ({2 * p, 4 * p, 5 * p, 7 * p, 8 * p} : Finset (ZMod 9)) ∧
    2 * p ∉ ({4 * p, 5 * p, 7 * p, 8 * p} : Finset (ZMod 9)) ∧
    4 * p ∉ ({5 * p, 7 * p, 8 * p} : Finset (ZMod 9)) ∧ 5 * p ∉ ({7 * p, 8 * p} : Finset (ZMod 9)) ∧
    7 * p ≠ 8 * p := by decide

lemma prod_six {p : ZMod 9} (hp : p ∈ six) (f : ZMod 9 → ℂ) : ∏ l ∈ six, f l
    = f p * (f (2 * p) * (f (4 * p) * (f (5 * p) * (f (7 * p) * f (8 * p))))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, i1, i2, i3, i4, i5⟩ := unit_facts p hp
  rw [h, prod_insert i1, prod_insert i2, prod_insert i3, prod_insert i4, prod_pair i5]

/-- Relations from proportionality of the two order-three polynomials. -/
lemma t_rel {a z : ZMod 9 → ℂ} (a0 : ∀ l ∈ six, a l ≠ 0)
    (zi : ∀ k ∈ six, ∀ l ∈ six, z k = z l → k = l) {l : ℂ} (h : t6 a z = C l * t3 a z) :
    a 5 * (z 1 - z 2) = l * a 2 * (z 1 - z 5) ∧ a 2 * (z 4 - z 8) = l * a 8 * (z 4 - z 2) ∧
    a 8 * (z 7 - z 5) = l * a 5 * (z 7 - z 8) ∧ a 4 * (z 2 - z 1) = l * a 1 * (z 2 - z 4) ∧
    a 7 * (z 8 - z 4) = l * a 4 * (z 8 - z 7) ∧ a 1 * (z 5 - z 7) = l * a 7 * (z 5 - z 1) := by
  have dz : ∀ k ∈ six, ∀ l ∈ six, k ≠ l → z k - z l ≠ 0 := fun k hk l hl h e =>
    h (zi k hk l hl (sub_eq_zero.1 e))
  have ev : ∀ w, (t6 a z).eval w = l * (t3 a z).eval w := fun w => by rw [h, eval_mul, eval_C]
  simp only [t3, t6, eval_add, eval_mul, eval_C, lf_eval] at ev
  have m1 : (1 : ZMod 9) ∈ six := by decide
  have m2 : (2 : ZMod 9) ∈ six := by decide
  have m4 : (4 : ZMod 9) ∈ six := by decide
  have m5 : (5 : ZMod 9) ∈ six := by decide
  have m7 : (7 : ZMod 9) ∈ six := by decide
  have m8 : (8 : ZMod 9) ∈ six := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (a0 1 m1) (dz 1 m1 4 m4 (by decide)))
      (dz 1 m1 7 m7 (by decide))) (dz 1 m1 8 m8 (by decide)))
    linear_combination ev (z 1)
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (a0 4 m4) (dz 4 m4 1 m1 (by decide)))
      (dz 4 m4 5 m5 (by decide))) (dz 4 m4 7 m7 (by decide)))
    linear_combination ev (z 4)
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (a0 7 m7) (dz 7 m7 1 m1 (by decide)))
      (dz 7 m7 2 m2 (by decide))) (dz 7 m7 4 m4 (by decide)))
    linear_combination ev (z 7)
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (a0 2 m2) (dz 2 m2 5 m5 (by decide)))
      (dz 2 m2 7 m7 (by decide))) (dz 2 m2 8 m8 (by decide)))
    linear_combination ev (z 2)
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (a0 8 m8) (dz 8 m8 1 m1 (by decide)))
      (dz 8 m8 2 m2 (by decide))) (dz 8 m8 5 m5 (by decide)))
    linear_combination ev (z 8)
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (a0 5 m5) (dz 5 m5 2 m2 (by decide)))
      (dz 5 m5 4 m4 (by decide))) (dz 5 m5 8 m8 (by decide)))
    linear_combination ev (z 5)

/-- The final contradiction, once the cubic vanishes identically. -/
lemma eleven_end {a z : ZMod 9 → ℂ} (a0 : ∀ l ∈ six, a l ≠ 0)
    (zi : ∀ k ∈ six, ∀ l ∈ six, z k = z l → k = l) (zc : ∀ l ∈ six, z (-l) = conj (z l))
    (ac : ∀ l ∈ six, a (-l) = conj (a l)) {l : ℂ} (h : t6 a z = C l * t3 a z)
    (hK : ∀ w : ℂ, (z 4 - z 7) * ((w - z 2) * (a 2)⁻¹)
        * (a 1 ^ 2 * ((w - z 4) * (w - z 7)) + 2 * (a 4 * a 7) * (w - z 1) ^ 2)
      + (z 7 - z 1) * ((w - z 8) * (a 8)⁻¹)
        * (a 4 ^ 2 * ((w - z 7) * (w - z 1)) + 2 * (a 7 * a 1) * (w - z 4) ^ 2)
      + (z 1 - z 4) * ((w - z 5) * (a 5)⁻¹)
        * (a 7 ^ 2 * ((w - z 1) * (w - z 4)) + 2 * (a 1 * a 4) * (w - z 7) ^ 2) = 0) : False := by
  obtain ⟨R1, R4, R7, R2, R8, R5⟩ := t_rel a0 zi h
  have dz : ∀ k ∈ six, ∀ l ∈ six, k ≠ l → z k - z l ≠ 0 := fun k hk l hl h e =>
    h (zi k hk l hl (sub_eq_zero.1 e))
  have m1 : (1 : ZMod 9) ∈ six := by decide
  have m2 : (2 : ZMod 9) ∈ six := by decide
  have m4 : (4 : ZMod 9) ∈ six := by decide
  have m5 : (5 : ZMod 9) ∈ six := by decide
  have m7 : (7 : ZMod 9) ∈ six := by decide
  have m8 : (8 : ZMod 9) ∈ six := by decide
  have hl : l * conj l = 1 := by
    have e := congrArg conj R8
    simp only [map_mul, map_sub] at e
    rw [← zc 8 m8, ← zc 4 m4, ← zc 7 m7, ← ac 7 m7, ← ac 4 m4, show (-8 : ZMod 9) = 1 from rfl,
      show (-4 : ZMod 9) = 5 from rfl, show (-7 : ZMod 9) = 2 from rfl] at e
    apply mul_right_cancel₀ (mul_ne_zero (a0 5 m5) (dz 1 m1 2 m2 (by decide)))
    linear_combination -R1 - l * e
  have d14 := dz 1 m1 4 m4 (by decide)
  have d47 := dz 4 m4 7 m7 (by decide)
  have d71 := dz 7 m7 1 m1 (by decide)
  set σ0 := (z 4 - z 7) * (z 7 - z 1) * (a 4 - l * a 1) with hs0
  set σ1 := (z 7 - z 1) * (z 1 - z 4) * (a 7 - l * a 4) with hs1
  set σ2 := (z 1 - z 4) * (z 4 - z 7) * (a 1 - l * a 7) with hs2
  have c01 : a 8 * σ1 = a 2 * σ0 := by
    apply mul_right_cancel₀ (dz 4 m4 8 m8 (by decide))
    have g1 : σ1 * (z 4 - z 8) = l * σ0 * (z 4 - z 2) := by
      rw [hs1, hs0]
      linear_combination ((z 7 - z 1) * (z 1 - z 4)) * (-R8) + (l * (z 4 - z 7) * (z 7 - z 1)) * R2
    linear_combination a 8 * g1 - σ0 * R4
  have c02 : a 5 * σ2 = a 2 * σ0 := by
    apply mul_right_cancel₀ (dz 1 m1 2 m2 (by decide))
    have g1 : σ0 * (z 1 - z 2) = l * σ2 * (z 1 - z 5) := by
      rw [hs2, hs0]
      linear_combination ((z 4 - z 7) * (z 7 - z 1)) * (-R2) + (l * (z 1 - z 4) * (z 4 - z 7)) * R5
    linear_combination σ2 * R1 - a 2 * g1
  have i2 := mul_inv_cancel₀ (a0 2 m2)
  have i8 := mul_inv_cancel₀ (a0 8 m8)
  have i5 := mul_inv_cancel₀ (a0 5 m5)
  refine cubic_false (a 1 * (z 4 - z 7)) (a 4 * (z 7 - z 1)) (a 7 * (z 1 - z 4)) l 1
    (mul_ne_zero (a0 1 m1) d47) (mul_ne_zero (a0 4 m4) d71) (mul_ne_zero (a0 7 m7) d14) one_ne_zero hl
    (fun i => (z 4 - z 7) * (![z 1, z 4, z 7, z 2] i - z 1))
    (fun i => (z 7 - z 1) * (![z 1, z 4, z 7, z 2] i - z 4)) ?_ ?_ ?_ ?_ (fun i => ?_)
  · exact ⟨by simp, mul_ne_zero d71 d14⟩
  · exact ⟨by simp, mul_ne_zero d47 (dz 4 m4 1 m1 (by decide))⟩
  · refine ⟨?_, mul_ne_zero d47 d71⟩
    change (z 4 - z 7) * (z 7 - z 1) + (z 7 - z 1) * (z 7 - z 4) = 0
    ring
  · refine ⟨mul_ne_zero d47 (dz 2 m2 1 m1 (by decide)), mul_ne_zero d71 (dz 2 m2 4 m4 (by decide)), ?_⟩
    change (z 4 - z 7) * (z 2 - z 1) + (z 7 - z 1) * (z 2 - z 4) ≠ 0
    have : (z 4 - z 7) * (z 2 - z 1) + (z 7 - z 1) * (z 2 - z 4) = -((z 1 - z 4) * (z 2 - z 7)) := by ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero d14 (dz 2 m2 7 m7 (by decide)))
  · generalize ![z 1, z 4, z 7, z 2] i = w
    have b0 : a 4 * (z 7 - z 1) * ((z 4 - z 7) * (w - z 1)) - l * (a 1 * (z 4 - z 7)) * ((z 7 - z 1) * (w - z 4))
        = σ0 * (w - z 2) := by
      rw [hs0]; linear_combination ((z 4 - z 7) * (z 7 - z 1)) * R2
    have b1 : a 7 * (z 1 - z 4) * ((z 7 - z 1) * (w - z 4)) - l * (a 4 * (z 7 - z 1)) * ((z 1 - z 4) * (w - z 7))
        = σ1 * (w - z 8) := by
      rw [hs1]; linear_combination ((z 7 - z 1) * (z 1 - z 4)) * R8
    have b2 : a 1 * (z 4 - z 7) * ((z 1 - z 4) * (w - z 7)) - l * (a 7 * (z 1 - z 4)) * ((z 4 - z 7) * (w - z 1))
        = σ2 * (w - z 5) := by
      rw [hs2]; linear_combination ((z 1 - z 4) * (z 4 - z 7)) * R5
    have tt : -((z 4 - z 7) * (w - z 1)) - (z 7 - z 1) * (w - z 4) = (z 1 - z 4) * (w - z 7) := by ring
    simp only [tt, b0, b1, b2, one_mul]
    set PP := (z 4 - z 7) * (z 7 - z 1) * (z 1 - z 4)
    have K := hK w
    have k2 : σ0 = a 2 * σ0 * (a 2)⁻¹ := by linear_combination -σ0 * i2
    have k8 : σ1 = a 2 * σ0 * (a 8)⁻¹ := by linear_combination -σ1 * i8 + (a 8)⁻¹ * c01
    have k5 : σ2 = a 2 * σ0 * (a 5)⁻¹ := by linear_combination -σ2 * i5 + (a 5)⁻¹ * c02
    rw [k8, k5]
    generalize (a 8)⁻¹ = e8 at *
    generalize (a 5)⁻¹ = e5 at *
    generalize (a 2)⁻¹ = e2 at *
    clear_value σ0
    linear_combination ((z 4 - z 7) * (z 7 - z 1) * (z 1 - z 4) * (a 2 * σ0)) * K
      + ((w - z 2) * ((a 1 * (z 4 - z 7)) ^ 2 * ((z 7 - z 1) * (w - z 4)) * ((z 1 - z 4) * (w - z 7))
        + 2 * (a 4 * (z 7 - z 1)) * (a 7 * (z 1 - z 4)) * ((z 4 - z 7) * (w - z 1)) ^ 2)) * k2

theorem Core.not_zero (C0 : Core X Y Z c) (h0 : ∀ p ∈ six, (pur X p).card = 0) : False := by
  classical
  have A := C0.aligned
  have T := A.tri
  have hL : Labels X six := ⟨Subset.rfl, fun p hp => ⟨fun _ => h0 p hp, fun _ => six_neg p hp⟩,
    fun p hp => Or.inl hp⟩
  have hf : (six.filter fun q => (pur X q).card = 2) = ∅ :=
    filter_false_of_mem fun p hp => by rw [h0 p hp]; norm_num
  obtain ⟨s, α, β, z, a, b, H⟩ := A.cc hL (by rw [hf, six_card, card_empty]) (by rw [six_card]; norm_num)
  have hcard : (dns X).card = 11 := by
    have h1 := A.dns_card hL
    rw [sum_eq_zero fun p hp => h0 p hp] at h1
    have h2 := card_le_univ (dns X)
    rw [Fintype.card_fin] at h2
    omega
  have na : ∀ t ∈ dns X, (α t : ℂ) ≠ 0 := fun t ht => by exact_mod_cast H.α0 t ht
  have nb : ∀ t ∈ dns X, (β t : ℂ) ≠ 0 := fun t ht => by exact_mod_cast H.β0 t ht
  have hdY : dns Y = dns X := by ext t; simp only [mem_dns, A.pur_Y]
  let hh : Fin 11 → ℂ := fun t => 2 * c t / β t * (∏ l ∈ six, ((s t : ℂ) - z l)) ^ 2
  -- quadratic rows
  have key : ∀ (W : Fam) (e : ZMod 9 → ℂ) (γ : Fin 11 → ℝ) (Qr : ℂ[X]), (∀ t, ∀ k ∉ six, W t k = 0) →
      (∀ l ∈ six, e l ≠ 0) → ∀ p ∈ six, ∀ t ∈ dns X, (∀ l ∈ six, W t l = γ t * e l / (s t - z l)) →
      sq W c t (2 * p) * ∏ l ∈ six, ((s t : ℂ) - z l) = α t * β t * Qr.eval (s t : ℂ) →
      γ t ^ 2 * (nn e z p).eval (s t : ℂ) + 2 * c t * γ t * (∏ l ∈ six, ((s t : ℂ) - z l)) ^ 2
        = α t * β t * ((C (e (2 * p))⁻¹ * Qr) * gg z p).eval (s t : ℂ) := by
    intro W e γ Qr Wo e0 p hp t ht hW hr
    obtain ⟨i2, i4, i5, i7, i8, -⟩ := unit_facts p hp
    rw [sq_two Wo hp, hW p hp, hW _ i2, hW _ i4, hW _ i7] at hr
    have eg : (gg z p).eval (s t : ℂ) = ((s t : ℂ) - z (2 * p)) * ∏ l ∈ six, ((s t : ℂ) - z l) := by
      simp only [gg, eval_mul, eval_prod, lf_eval]
    rw [eval_mul, eg, eval_mul, eval_C]
    have en := e0 _ i2
    have n1 := H.sz t ht p hp
    have n2 := H.sz t ht _ i2
    have n4 := H.sz t ht _ i4
    have n5 := H.sz t ht _ i5
    have n7 := H.sz t ht _ i7
    have n8 := H.sz t ht _ i8
    simp only [prod_six hp fun l => (s t : ℂ) - z l] at hr ⊢
    simp only [nn, eval_mul, eval_add, eval_pow, eval_C, lf_eval]
    generalize (s t : ℂ) - z p = L1 at *
    generalize (s t : ℂ) - z (2 * p) = L2 at *
    generalize (s t : ℂ) - z (4 * p) = L4 at *
    generalize (s t : ℂ) - z (5 * p) = L5 at *
    generalize (s t : ℂ) - z (7 * p) = L7 at *
    generalize (s t : ℂ) - z (8 * p) = L8 at *
    generalize eval (s t : ℂ) Qr = q at *
    have : α t * β t * ((e (2 * p))⁻¹ * q * (L2 * (L1 * (L2 * (L4 * (L5 * (L7 * L8)))))))
        = (α t * β t * q) * ((e (2 * p))⁻¹ * (L2 * (L1 * (L2 * (L4 * (L5 * (L7 * L8))))))) := by ring
    rw [this, ← hr]
    field_simp
  -- order-three rows
  have key3 : ∀ (W : Fam) (e : ZMod 9 → ℂ) (γ : Fin 11 → ℝ), (∀ t, ∀ k ∉ six, W t k = 0) →
      ∀ t ∈ dns X, (∀ l ∈ six, W t l = γ t * e l / (s t - z l)) →
      sq W c t 3 * ∏ l ∈ six, ((s t : ℂ) - z l) = 2 * γ t ^ 2 * (t3 e z).eval (s t : ℂ) ∧
      sq W c t 6 * ∏ l ∈ six, ((s t : ℂ) - z l) = 2 * γ t ^ 2 * (t6 e z).eval (s t : ℂ) := by
    intro W e γ Wo t ht hW
    have m1 : (1 : ZMod 9) ∈ six := by decide
    have m2 : (2 : ZMod 9) ∈ six := by decide
    have m4 : (4 : ZMod 9) ∈ six := by decide
    have m5 : (5 : ZMod 9) ∈ six := by decide
    have m7 : (7 : ZMod 9) ∈ six := by decide
    have m8 : (8 : ZMod 9) ∈ six := by decide
    have s3 := sq_three (c := c) Wo m1 t
    have s6 := sq_six (c := c) Wo t
    rw [show (3 : ZMod 9) * 1 = 3 from rfl, show (2 : ZMod 9) * 1 = 2 from rfl,
      show (4 : ZMod 9) * 1 = 4 from rfl, show (-1 : ZMod 9) = 8 from rfl,
      show (-2 : ZMod 9) = 7 from rfl, show (-4 : ZMod 9) = 5 from rfl] at s3
    have hp := prod_six m1 fun l => (s t : ℂ) - z l
    rw [show (2 : ZMod 9) * 1 = 2 from rfl, show (4 : ZMod 9) * 1 = 4 from rfl,
      show (5 : ZMod 9) * 1 = 5 from rfl, show (7 : ZMod 9) * 1 = 7 from rfl,
      show (8 : ZMod 9) * 1 = 8 from rfl] at hp
    have n1 := H.sz t ht 1 m1
    have n2 := H.sz t ht 2 m2
    have n4 := H.sz t ht 4 m4
    have n5 := H.sz t ht 5 m5
    have n7 := H.sz t ht 7 m7
    have n8 := H.sz t ht 8 m8
    rw [s3, s6, hp, hW 1 m1, hW 2 m2, hW 4 m4, hW 5 m5, hW 7 m7, hW 8 m8]
    simp only [t3, t6, eval_mul, eval_add, eval_C, lf_eval]
    generalize (s t : ℂ) - z 1 = L1 at *
    generalize (s t : ℂ) - z 2 = L2 at *
    generalize (s t : ℂ) - z 4 = L4 at *
    generalize (s t : ℂ) - z 5 = L5 at *
    generalize (s t : ℂ) - z 7 = L7 at *
    generalize (s t : ℂ) - z 8 = L8 at *
    constructor <;> field_simp <;> ring
  -- extract the polynomials
  have getQ : ∀ (W W' : Fam) (Z' : Fam) (C' : Core W W' Z' c), dns W = dns X → NN Z' = NN Z →
      (∀ p ∈ six, (pur W p).card = 0) → ∃ Q : ZMod 9 → ℂ[X], ∀ p ∈ six, (Q p).natDegree ≤ 4 ∧
        ∀ t ∈ dns X, sq W c t (2 * p) * ∏ l ∈ six, ((s t : ℂ) - z l)
          = α t * β t * (Q p).eval (s t : ℂ) := by
    intro W W' Z' C' hd hN hc
    obtain ⟨lam, hlam⟩ := C'.rows
    have : ∀ p, ∃ Q : ℂ[X], p ∈ six → Q.natDegree ≤ 4 ∧
        ∀ t ∈ dns X, sq W c t (2 * p) * ∏ l ∈ six, ((s t : ℂ) - z l)
          = α t * β t * Q.eval (s t : ℂ) := by
      intro p
      by_cases hp : p ∈ six
      · obtain ⟨l0, -, h1, h2⟩ := hlam p hp
        rw [l0 (hc p hp)] at h1 h2
        simp only [zero_mul, sub_zero, hd, hN] at h1 h2
        obtain ⟨Q, hQ, hr⟩ := H.row _ h1 h2
        rw [six_card] at hQ
        exact ⟨Q, fun _ => ⟨hQ, hr⟩⟩
      · exact ⟨0, fun h => absurd h hp⟩
    choose Q hQ using this
    exact ⟨Q, hQ⟩
  have hcY : ∀ p ∈ six, (pur Y p).card = 0 := fun p hp => by rw [A.pur_Y]; exact h0 p hp
  obtain ⟨Q, hQ⟩ := getQ X Y Z C0 rfl rfl h0
  obtain ⟨V, hV⟩ := getQ Y X Z C0.swap hdY rfl hcY
  have get3 : ∀ (W W' : Fam) (C' : Core W W' Z c), dns W = dns X → ∀ k : ZMod 9, (k = 3 ∨ k = 6) →
      ∃ Q : ℂ[X], Q.natDegree ≤ 4 ∧ ∀ t ∈ dns X, sq W c t k * ∏ l ∈ six, ((s t : ℂ) - z l)
          = α t * β t * Q.eval (s t : ℂ) := by
    intro W W' C' hd k hk
    obtain ⟨h1, h2⟩ := C'.row_three hk
    rw [hd] at h2
    obtain ⟨Q, hQ, hr⟩ := H.row _ h1 h2
    rw [six_card] at hQ
    exact ⟨Q, hQ, hr⟩
  obtain ⟨q3, dq3, hq3⟩ := get3 X Y C0 rfl 3 (Or.inl rfl)
  obtain ⟨q6, dq6, hq6⟩ := get3 X Y C0 rfl 6 (Or.inr rfl)
  obtain ⟨v3, dv3, hv3⟩ := get3 Y X C0.swap hdY 3 (Or.inl rfl)
  obtain ⟨v6, dv6, hv6⟩ := get3 Y X C0.swap hdY 6 (Or.inr rfl)
  let r : Fin 11 → ℂ := fun t => α t / β t
  have dz : ∀ k ∈ six, ∀ l ∈ six, k ≠ l → z k - z l ≠ 0 := fun k hk l hl h e =>
    h (H.zi k hk l hl (sub_eq_zero.1 e))
  have nn_zero : ∀ e : ZMod 9 → ℂ, ∀ p ∈ six, ∀ l ∈ six, l ≠ p → (nn e z p).eval (z l) = 0 := by
    intro e p hp l hl hlp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h6, -⟩ := unit_facts p hp
    rw [h6] at hl
    simp only [mem_insert, mem_singleton] at hl
    simp only [nn, eval_mul, eval_add, eval_pow, eval_C, lf_eval]
    rcases hl with h | h | h | h | h | h
    · exact absurd h hlp
    all_goals (rw [h]; ring)
  have nn_ne : ∀ e : ZMod 9 → ℂ, (∀ l ∈ six, e l ≠ 0) → ∀ p ∈ six, (nn e z p).eval (z p) ≠ 0 := by
    intro e e0 p hp
    obtain ⟨i2, i4, i5, i7, i8, d2, d4, d5, d7, d8, -⟩ := unit_facts p hp
    have g2 := dz p hp _ i2 d2
    have g4 := dz p hp _ i4 d4
    have g5 := dz p hp _ i5 d5
    have g7 := dz p hp _ i7 d7
    have g8 := dz p hp _ i8 d8
    simp only [nn, eval_mul, eval_add, eval_pow, eval_C, lf_eval, sub_self]
    rw [zero_pow two_ne_zero, mul_zero, add_zero]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (e0 _ i2)) g2) (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero g8 g2) g5)) (mul_ne_zero g4 g7))
      (mul_ne_zero (pow_ne_zero 2 (e0 p hp)) (mul_ne_zero g4 g7)))
  have dC : ∀ (k : ℂ) (q : ℂ[X]), q.natDegree ≤ 4 → (C k * q).natDegree ≤ 4 := fun k q hq =>
    nd_mul (m := 0) (natDegree_C _).le hq (by norm_num)
  have ES : ElevSys (dns X) s r hh z (nn a z) (nn b z) (fun p => C (a (2 * p))⁻¹ * Q p)
      (fun p => C (b (2 * p))⁻¹ * V p) (gg z) (fun p => (nn a z p).eval (z p))
      (fun p => (nn b z p).eval (z p)) := by
    refine ⟨hcard, H.inj, fun t ht => div_ne_zero (na t ht) (nb t ht), H.sz, H.zi,
      fun p _ => nn_deg a z p, fun p _ => nn_deg b z p, fun p hp => dC _ _ (hQ p hp).1,
      fun p hp => dC _ _ (hV p hp).1, fun p _ => gg_deg z p, fun p hp l hl => ?_, fun p hp t ht => ?_,
      nn_zero a, nn_zero b, fun _ _ => rfl, fun _ _ => rfl, nn_ne a H.a0, nn_ne b H.b0,
      fun p hp t ht => ?_, fun p hp t ht => ?_⟩
    · simp only [gg, eval_mul, eval_prod, lf_eval]
      rw [show ∏ x ∈ six, (z l - z x) = 0 from prod_eq_zero hl (sub_self _), mul_zero]
    · simp only [gg, eval_mul, eval_prod, lf_eval]
      exact mul_ne_zero (H.sz t ht _ (unit_facts p hp).1) (prod_ne_zero_iff.2 fun l hl => H.sz t ht l hl)
    · have e := key X a α (Q p) T.Xo H.a0 p hp t ht (H.hx t ht) ((hQ p hp).2 t ht)
      have n1 := na t ht
      have n2 := nb t ht
      apply mul_left_cancel₀ (mul_ne_zero n1 n2)
      rw [← e]
      simp only [r, hh]
      field_simp
    · have e := key Y b β (V p) T.Yo H.b0 p hp t ht (H.hy t ht) ((hV p hp).2 t ht)
      have n1 := na t ht
      have n2 := nb t ht
      apply mul_left_cancel₀ (pow_ne_zero 2 n2)
      have : (β t : ℂ) ^ 2 * (r t * ((C (b (2 * p))⁻¹ * V p) * gg z p).eval (s t : ℂ))
          = α t * β t * ((C (b (2 * p))⁻¹ * V p) * gg z p).eval (s t : ℂ) := by
        simp only [r]; field_simp
      rw [this, ← e]
      simp only [hh]
      field_simp
  -- the four pairs
  have pX3 : PairOf (dns X) s r (C (1 / 2) * q3) (t3 a z) := ⟨dC _ _ dq3, t3_deg a z, fun t ht => by
    have e := (key3 X a α T.Xo t ht (H.hx t ht)).1.symm.trans (hq3 t ht)
    have n1 := na t ht
    have n2 := nb t ht
    simp only [r, eval_mul, eval_C]
    field_simp
    apply mul_left_cancel₀ n1; linear_combination e⟩
  have pX6 : PairOf (dns X) s r (C (1 / 2) * q6) (t6 a z) := ⟨dC _ _ dq6, t6_deg a z, fun t ht => by
    have e := (key3 X a α T.Xo t ht (H.hx t ht)).2.symm.trans (hq6 t ht)
    have n1 := na t ht
    have n2 := nb t ht
    simp only [r, eval_mul, eval_C]
    field_simp
    apply mul_left_cancel₀ n1; linear_combination e⟩
  have pY3 : PairOf (dns X) s r (t3 b z) (C (1 / 2) * v3) := ⟨t3_deg b z, dC _ _ dv3, fun t ht => by
    have e := (key3 Y b β T.Yo t ht (H.hy t ht)).1.symm.trans (hv3 t ht)
    have n1 := na t ht
    have n2 := nb t ht
    simp only [r, eval_mul, eval_C]
    field_simp
    apply mul_left_cancel₀ n2; linear_combination -e⟩
  have pY6 : PairOf (dns X) s r (t6 b z) (C (1 / 2) * v6) := ⟨t6_deg b z, dC _ _ dv6, fun t ht => by
    have e := (key3 Y b β T.Yo t ht (H.hy t ht)).2.symm.trans (hv6 t ht)
    have n1 := na t ht
    have n2 := nb t ht
    simp only [r, eval_mul, eval_C]
    field_simp
    apply mul_left_cancel₀ n2; linear_combination -e⟩
  have m1 : (1 : ZMod 9) ∈ six := by decide
  have m2 : (2 : ZMod 9) ∈ six := by decide
  have m4 : (4 : ZMod 9) ∈ six := by decide
  have m5 : (5 : ZMod 9) ∈ six := by decide
  have m7 : (7 : ZMod 9) ∈ six := by decide
  have m8 : (8 : ZMod 9) ∈ six := by decide
  have t3ne : ∀ e : ZMod 9 → ℂ, (∀ l ∈ six, e l ≠ 0) → t3 e z ≠ 0 := by
    intro e e0 h
    have := congrArg (eval (z 1)) h
    simp only [t3, eval_mul, eval_add, eval_C, lf_eval, sub_self, zero_mul, mul_zero, add_zero,
      eval_zero] at this
    exact mul_ne_zero (mul_ne_zero (e0 1 m1) (e0 2 m2)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (dz 1 m1 4 m4 (by decide)) (dz 1 m1 5 m5 (by decide))) (dz 1 m1 7 m7 (by decide)))
      (dz 1 m1 8 m8 (by decide))) this
  have hta := t3ne a H.a0
  have htb := t3ne b H.b0
  obtain ⟨l, -, hl⟩ := ES.pair_prop pX3 pX6 hta
  have hv3ne : C (1 / 2) * v3 ≠ 0 := by
    intro e
    refine htb (vanish H.inj _ (t3_deg b z) (by rw [hcard]; norm_num) fun t ht => ?_)
    rw [← pY3.eq t ht, e, eval_zero, mul_zero]
  obtain ⟨l', hl', -⟩ := ES.pair_prop pY3 pY6 hv3ne
  obtain ⟨κ, hκ1, hκ2⟩ := ES.pair_prop pX3 pY3 hta
  have κ0 : κ ≠ 0 := by
    rintro rfl
    exact htb (by rw [hκ1, C_0, zero_mul])
  -- ratios of residues
  obtain ⟨R1, R4, R7, R2, R8, R5⟩ := t_rel H.a0 H.zi hl
  obtain ⟨R1', R4', R7', R2', R8', R5'⟩ := t_rel H.b0 H.zi hl'
  have l'0 : l' ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_mul] at R1'
    exact mul_ne_zero (H.b0 5 m5) (dz 1 m1 2 m2 (by decide)) R1'
  let u : ZMod 9 → ℂ := fun i => a i / b i
  have hu : ∀ i ∈ six, a i = u i * b i := fun i hi => (div_mul_cancel₀ _ (H.b0 i hi)).symm
  have ratio : ∀ i ∈ six, ∀ j ∈ six, ∀ x y : ℂ, x ≠ 0 → a i * x = l * a j * y → b i * x = l' * b j * y →
      u i * l' = l * u j := by
    intro i hi j hj x y hx e1 e2
    have bi := H.b0 i hi
    have bj := H.b0 j hj
    rw [hu i hi, hu j hj] at e1
    apply mul_right_cancel₀ (mul_ne_zero bi hx)
    linear_combination l' * e1 - l * u j * e2
  have U5 := ratio 5 m5 2 m2 _ _ (dz 1 m1 2 m2 (by decide)) R1 R1'
  have U2 := ratio 2 m2 8 m8 _ _ (dz 4 m4 8 m8 (by decide)) R4 R4'
  have U8 := ratio 8 m8 5 m5 _ _ (dz 7 m7 5 m5 (by decide)) R7 R7'
  have U4 := ratio 4 m4 1 m1 _ _ (dz 2 m2 1 m1 (by decide)) R2 R2'
  have U7 := ratio 7 m7 4 m4 _ _ (dz 8 m8 4 m4 (by decide)) R8 R8'
  have U1 := ratio 1 m1 7 m7 _ _ (dz 5 m5 7 m7 (by decide)) R5 R5'
  have u0 : ∀ i ∈ six, u i ≠ 0 := fun i hi => div_ne_zero (H.a0 i hi) (H.b0 i hi)
  have l0 : l ≠ 0 := by
    rintro rfl
    rw [zero_mul] at U5; exact mul_ne_zero (u0 5 m5) l'0 U5
  have w48 : u 4 * u 8 = u 1 * u 2 := by
    apply mul_right_cancel₀ (mul_ne_zero l0 l'0); linear_combination (l * u 8) * U4 - (l * u 1) * U2
  have w75 : u 7 * u 5 = u 1 * u 2 := by
    apply mul_right_cancel₀ (mul_ne_zero l0 l'0); linear_combination (l * u 7) * U5 - (l * u 2) * U1
  have hsq : ∀ p ∈ six, u (4 * p) * u (7 * p) = u p ^ 2 := by
    have q1 : u 4 * u 7 = u 1 ^ 2 := by
      apply mul_right_cancel₀ (mul_ne_zero l0 l'0); linear_combination (l * u 7) * U4 - (l * u 1) * U1
    have q4 : u 7 * u 1 = u 4 ^ 2 := by
      apply mul_right_cancel₀ (mul_ne_zero l0 l'0); linear_combination (l * u 1) * U7 - (l * u 4) * U4
    have q7 : u 1 * u 4 = u 7 ^ 2 := by
      apply mul_right_cancel₀ (mul_ne_zero l0 l'0); linear_combination (l * u 4) * U1 - (l * u 7) * U7
    have q2 : u 8 * u 5 = u 2 ^ 2 := by
      apply mul_right_cancel₀ (mul_ne_zero l0 l'0); linear_combination (l * u 8) * U5 - (l * u 2) * U2
    have q8 : u 5 * u 2 = u 8 ^ 2 := by
      apply mul_right_cancel₀ (mul_ne_zero l0 l'0); linear_combination (l * u 5) * U2 - (l * u 8) * U8
    have q5 : u 2 * u 8 = u 5 ^ 2 := by
      apply mul_right_cancel₀ (mul_ne_zero l0 l'0); linear_combination (l * u 2) * U8 - (l * u 5) * U5
    intro p hp
    rw [six_eq] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [q1, q2, q4, q5, q7, q8]
  have hnm : ∀ p ∈ six, ∃ k : ℂ, nn b z p = C k * nn a z p := by
    intro p hp
    obtain ⟨i2, i4, i5, i7, i8, -⟩ := unit_facts p hp
    refine ⟨u (2 * p) / u p ^ 2, ?_⟩
    have e1 : (b (2 * p))⁻¹ * b p ^ 2 = u (2 * p) / u p ^ 2 * (a (2 * p))⁻¹ * a p ^ 2 := by
      have := u0 _ i2; have := u0 p hp; have := H.b0 _ i2
      rw [hu p hp, hu _ i2]; field_simp
    have e2 : (b (2 * p))⁻¹ * (2 * (b (4 * p) * b (7 * p)))
        = u (2 * p) / u p ^ 2 * (a (2 * p))⁻¹ * (2 * (a (4 * p) * a (7 * p))) := by
      have := u0 _ i2; have := u0 p hp; have := H.b0 _ i2
      rw [hu _ i4, hu _ i7, hu _ i2, show u (4 * p) * b (4 * p) * (u (7 * p) * b (7 * p))
        = u p ^ 2 * (b (4 * p) * b (7 * p)) by rw [← hsq p hp]; ring]
      field_simp
    have e1' := congrArg C e1
    have e2' := congrArg C e2
    simp only [C_mul] at e1' e2'
    simp only [nn, C_mul]
    linear_combination (lf z (2 * p) * (lf z (8 * p) * lf z (2 * p) * lf z (5 * p)) ^ 2
      * (lf z (4 * p) * lf z (7 * p))) * ((lf z (4 * p) * lf z (7 * p)) * e1' + lf z p ^ 2 * e2')
  have hab : t3 a z = C (u 1 * u 2) * t3 b z := by
    have e1 : a 1 * a 2 = u 1 * u 2 * (b 1 * b 2) := by rw [hu 1 m1, hu 2 m2]; ring
    have e2 : a 4 * a 8 = u 1 * u 2 * (b 4 * b 8) := by rw [hu 4 m4, hu 8 m8, ← w48]; ring
    have e3 : a 7 * a 5 = u 1 * u 2 * (b 7 * b 5) := by rw [hu 7 m7, hu 5 m5, ← w75]; ring
    simp only [t3, e1, e2, e3, C_mul (a := u 1 * u 2)]
    ring
  have μ0 : u 1 * u 2 ≠ 0 := mul_ne_zero (u0 1 m1) (u0 2 m2)
  have hρ : C (1 / 2) * q3 = C (1 / (κ * (u 1 * u 2))) * t3 a z := by
    rw [hab, hκ1, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    have : 1 / (κ * (u 1 * u 2)) * (u 1 * u 2) * κ = 1 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, mul_comm κ, div_self (mul_ne_zero μ0 κ0)]
    rw [this, C_1, one_mul]
  obtain ⟨E, hES, hE4, hE⟩ := ES.exceptional (one_div_ne_zero (mul_ne_zero κ0 μ0)) hta
    (by rw [← hρ]; exact pX3) hnm
  have hEw := hE (fun p => if p = 1 then C (z 4 - z 7) * lf z 1 else if p = 4 then
      C (z 7 - z 1) * lf z 4 else if p = 7 then C (z 1 - z 4) * lf z 7 else 0) (by
    intro p _
    have dl : ∀ (k : ℂ) (i : ZMod 9), (C k * lf z i).natDegree ≤ 1 := fun k i =>
      nd_mul (m := 0) (natDegree_C _).le (lf_deg z i) (by norm_num)
    by_cases p1 : p = 1
    · simp only [p1, ite_true]; exact ⟨dl _ _, by simp⟩
    by_cases p4 : p = 4
    · simp only [p4, show (4 : ZMod 9) ≠ 1 by decide, ite_true, ite_false]; exact ⟨dl _ _, by simp⟩
    by_cases p7 : p = 7
    · simp only [p7, show (7 : ZMod 9) ≠ 1 by decide, show (7 : ZMod 9) ≠ 4 by decide, ite_true,
        ite_false]; exact ⟨dl _ _, by simp⟩
    simp [p1, p4, p7]) (by
    simp only [show (4 : ZMod 9) ≠ 1 by decide, show (7 : ZMod 9) ≠ 1 by decide,
      show (7 : ZMod 9) ≠ 4 by decide, ite_true, ite_false, lf, C_sub]
    ring)
  simp only [show (4 : ZMod 9) ≠ 1 by decide, show (7 : ZMod 9) ≠ 1 by decide,
      show (7 : ZMod 9) ≠ 4 by decide, ite_true, ite_false] at hEw
  refine eleven_end H.a0 H.zi (fun i hi => (H.nd i hi (h0 i hi)).1)
    (fun i hi => (H.nd i hi (h0 i hi)).2.1) hl fun w => ?_
  have hK := vanish (S := E) (fun t ht u hu => H.inj t (hES ht) u (hES hu))
    (C (z 4 - z 7) * ((𝕏 - C (z 2)) * C (a 2)⁻¹)
        * (C (a 1 ^ 2) * ((𝕏 - C (z 4)) * (𝕏 - C (z 7))) + C (2 * (a 4 * a 7)) * (𝕏 - C (z 1)) ^ 2)
      + C (z 7 - z 1) * ((𝕏 - C (z 8)) * C (a 8)⁻¹)
        * (C (a 4 ^ 2) * ((𝕏 - C (z 7)) * (𝕏 - C (z 1))) + C (2 * (a 7 * a 1)) * (𝕏 - C (z 4)) ^ 2)
      + C (z 1 - z 4) * ((𝕏 - C (z 5)) * C (a 5)⁻¹)
        * (C (a 7 ^ 2) * ((𝕏 - C (z 1)) * (𝕏 - C (z 4))) + C (2 * (a 1 * a 4)) * (𝕏 - C (z 7)) ^ 2))
    (n := 3) (by compute_degree) (by omega) (fun t ht => by
      have e := hEw t ht
      have n1 := H.sz t (hES ht) 1 m1
      have n2 := H.sz t (hES ht) 2 m2
      have n4 := H.sz t (hES ht) 4 m4
      have n5 := H.sz t (hES ht) 5 m5
      have n7 := H.sz t (hES ht) 7 m7
      have n8 := H.sz t (hES ht) 8 m8
      simp only [nn, eval_mul, eval_add, eval_pow, eval_C, lf_eval,
        show (2 : ZMod 9) * 1 = 2 from rfl, show (4 : ZMod 9) * 1 = 4 from rfl,
        show (5 : ZMod 9) * 1 = 5 from rfl, show (7 : ZMod 9) * 1 = 7 from rfl,
        show (8 : ZMod 9) * 1 = 8 from rfl, show (2 : ZMod 9) * 4 = 8 from rfl,
        show (4 : ZMod 9) * 4 = 7 from rfl, show (5 : ZMod 9) * 4 = 2 from rfl,
        show (7 : ZMod 9) * 4 = 1 from rfl, show (8 : ZMod 9) * 4 = 5 from rfl,
        show (2 : ZMod 9) * 7 = 5 from rfl, show (4 : ZMod 9) * 7 = 1 from rfl,
        show (5 : ZMod 9) * 7 = 8 from rfl, show (7 : ZMod 9) * 7 = 4 from rfl,
        show (8 : ZMod 9) * 7 = 2 from rfl] at e
      simp only [eval_mul, eval_add, eval_pow, eval_C, eval_sub, eval_X]
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero n8 n2) n5))
        (mul_ne_zero (mul_ne_zero n1 n4) n7))
      linear_combination e)
  have := congrArg (eval w) hK
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_sub, eval_X, eval_zero] at this
  exact this

end

end MaisO62
