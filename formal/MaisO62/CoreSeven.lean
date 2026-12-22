import MaisO62.Last

/-!
# No core has exactly two doublets

Cancelling the bias between the two frequencies `2p` and `-2p`, where `p` is the pair without a
doublet, and multiplying by the order-three polynomial of the second factor gives a polynomial of
degree six with seven zeros. It does not vanish at the nonreal pole.
-/

namespace MaisO62

open Finset Polynomial

noncomputable section

local notation "conj" => starRingEnd ℂ
local notation "𝕏" => (Polynomial.X : Polynomial ℂ)

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

lemma seven_facts : ∀ p ∈ six, 7 * p = -(2 * p) ∧ 2 * -p = -(2 * p) ∧ 4 * -p = -(4 * p) ∧
    7 * -p = 2 * p ∧ -p ∈ six ∧ -(2 * p) ∉ ({p, -p, 2 * p, 4 * p} : Finset (ZMod 9)) ∧
    -(4 * p) ∉ ({p, -p, 2 * p, 4 * p} : Finset (ZMod 9)) ∧
    ({p, -p, 2 * p, 4 * p} : Finset (ZMod 9)).card = 4 ∧
    ∀ q ∈ six, q ∈ ({p, -p, 2 * p, 4 * p} : Finset (ZMod 9)) ∨
      -q ∈ ({p, -p, 2 * p, 4 * p} : Finset (ZMod 9)) := by decide

theorem Core.not_two (C0 : Core X Y Z c) {p : ZMod 9} (hp : p ∈ six) (h0 : (pur X p).card = 0)
    (h2 : (pur X (2 * p)).card = 2) (h4 : (pur X (4 * p)).card = 2) : False := by
  classical
  have A := C0.aligned
  have T := A.tri
  obtain ⟨f1, f2, f3, f4, ip', fn2, fn4, fc, fcov⟩ := seven_facts p hp
  obtain ⟨i2, i4, -, d1, d2, d3, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6⟩ := pairs3 p hp
  set L : Finset (ZMod 9) := {p, -p, 2 * p, 4 * p} with hLdef
  have m0 : p ∈ L := by simp [L]
  have m0' : -p ∈ L := by simp [L]
  have m2 : 2 * p ∈ L := by simp [L]
  have m4 : 4 * p ∈ L := by simp [L]
  have c0' : (pur X (-p)).card = 0 := by rw [pur_neg]; exact h0
  have cases : ∀ q ∈ L, q = p ∨ q = -p ∨ q = 2 * p ∨ q = 4 * p := by
    intro q hq; simpa [L] using hq
  have hL : Labels X L := by
    refine ⟨fun q hq => ?_, fun q hq => ?_, fcov⟩
    · rcases cases q hq with e | e | e | e <;> rw [e] <;> assumption
    · rcases cases q hq with e | e | e | e <;> rw [e]
      · exact ⟨fun _ => h0, fun _ => m0'⟩
      · exact ⟨fun _ => c0', fun _ => by rwa [neg_neg]⟩
      · exact ⟨fun h => absurd h fn2, fun h => by omega⟩
      · exact ⟨fun h => absurd h fn4, fun h => by omega⟩
  have hf : (L.filter fun q => (pur X q).card = 2) = {2 * p, 4 * p} := by
    ext q
    rw [mem_filter, mem_insert (s := {4 * p}), mem_singleton]
    constructor
    · rintro ⟨h1, h3⟩
      rcases cases q h1 with e | e | e | e
      · rw [e] at h3; omega
      · rw [e] at h3; omega
      · exact Or.inl e
      · exact Or.inr e
    · rintro (e | e) <;> rw [e]
      exacts [⟨m2, h2⟩, ⟨m4, h4⟩]
  have hsum : ∀ f : ZMod 9 → ℕ, ∑ l ∈ L, f l = f p + (f (-p) + (f (2 * p) + f (4 * p))) := by
    intro f
    rw [hLdef, sum_insert, sum_insert, sum_pair (Ne.symm a5)] <;>
      simp only [mem_insert, mem_singleton, not_or]
    · exact ⟨Ne.symm a2, Ne.symm a4⟩
    · exact ⟨d1, Ne.symm a1, Ne.symm a3⟩
  have hprod : ∀ f : ZMod 9 → ℂ, ∏ l ∈ L, f l = f p * (f (-p) * (f (2 * p) * f (4 * p))) := by
    intro f
    rw [hLdef, prod_insert, prod_insert, prod_pair (Ne.symm a5)] <;>
      simp only [mem_insert, mem_singleton, not_or]
    · exact ⟨Ne.symm a2, Ne.symm a4⟩
    · exact ⟨d1, Ne.symm a1, Ne.symm a3⟩
  obtain ⟨s, α, β, z, a, b, H⟩ := A.cc hL (by rw [hf, fc, card_pair (Ne.symm a5)])
    (by rw [fc]; norm_num)
  have hcard : 7 ≤ (dns X).card := by
    have h1 := A.dns_card hL
    rw [hsum] at h1
    omega
  have hdY : dns Y = dns X := by ext t; simp only [mem_dns, A.pur_Y]
  obtain ⟨lam, hlam⟩ := C0.rows
  -- the two quadratic rows of the first factor
  have rowX : ∀ q ∈ six, (pur X q).card = 0 → ∃ q0 q1 q2 : ℂ, ∀ t ∈ dns X,
      (X t q ^ 2 + 2 * (X t (4 * q) * X t (7 * q)) + 2 * c t * X t (2 * q)) * ∏ l ∈ L, ((s t : ℂ) - z l)
        = α t * β t * (q0 + q1 * s t + q2 * s t ^ 2) := by
    intro q hq hq0
    obtain ⟨l0, -, hN, h0⟩ := hlam q hq
    rw [l0 hq0] at hN h0
    simp only [zero_mul, sub_zero, sq_two T.Xo hq] at hN h0
    obtain ⟨Q, hQ, hrow⟩ := H.row _ hN h0
    rw [fc] at hQ
    obtain ⟨q0, q1, q2, hq⟩ := eval_two hQ
    exact ⟨q0, q1, q2, fun t ht => by rw [← hq, ← hrow t ht]⟩
  obtain ⟨v0, v1, v2, hV⟩ := rowX _ hp h0
  obtain ⟨w0, w1, w2, hW⟩ := rowX _ ip' c0'
  rw [f1] at hV
  rw [f2, f3, f4] at hW
  obtain ⟨u0, u1, u2, hU⟩ : ∃ q0 q1 q2 : ℂ, ∀ t ∈ dns X, sq Y c t (3 * p) *
      ∏ l ∈ L, ((s t : ℂ) - z l) = α t * β t * (q0 + q1 * s t + q2 * s t ^ 2) := by
    obtain ⟨hN, h0⟩ := C0.swap.row_three (order_three_facts p hp).1
    rw [hdY] at h0
    obtain ⟨Q, hQ, hrow⟩ := H.row _ hN h0
    rw [fc] at hQ
    obtain ⟨q0, q1, q2, hq⟩ := eval_two hQ
    exact ⟨q0, q1, q2, fun t ht => by rw [← hq, ← hrow t ht]⟩
  simp only [hprod, sq_three T.Yo hp] at hU hV hW
  -- opposite coordinates of the doublet pairs
  have hxn : ∀ q ∈ L, (pur X q).card = 2 → ∀ t ∈ dns X,
      X t (-q) = α t * conj (a q) / (s t - z q) := by
    intro q hq hq2 t ht
    rw [T.Xn, H.hx t ht q hq, map_div₀, map_mul, map_sub, Complex.conj_ofReal,
      Complex.conj_ofReal, H.db q hq hq2]
  have hyn : ∀ q ∈ L, (pur X q).card = 2 → ∀ t ∈ dns X,
      Y t (-q) = β t * conj (b q) / (s t - z q) := by
    intro q hq hq2 t ht
    rw [T.Yn, H.hy t ht q hq, map_div₀, map_mul, map_sub, Complex.conj_ofReal,
      Complex.conj_ofReal, H.db q hq hq2]
  have dz : ∀ k ∈ L, ∀ l ∈ L, k ≠ l → z k - z l ≠ 0 := fun k hk l hl h e =>
    h (H.zi k hk l hl (sub_eq_zero.1 e))
  have ac2 : conj (a (2 * p)) ≠ 0 := by have := H.a0 _ m2; rwa [Ne, map_eq_zero]
  have key := vanish H.inj
    (C 2 * (C (b p * b (2 * p)) * (𝕏 - C (z (-p))) * (𝕏 - C (z (4 * p)))
        + C (b (4 * p) * b (-p)) * (𝕏 - C (z p)) * (𝕏 - C (z (2 * p)))
        + C (conj (b (2 * p)) * conj (b (4 * p))) * (𝕏 - C (z p)) * (𝕏 - C (z (-p))))
      * (C (conj (a (2 * p)) * a p ^ 2) * (𝕏 - C (z (2 * p))) * (𝕏 - C (z (4 * p))) * (𝕏 - C (z (-p))) ^ 2
          - C (a (2 * p) * a (-p) ^ 2) * (𝕏 - C (z (2 * p))) * (𝕏 - C (z (4 * p))) * (𝕏 - C (z p)) ^ 2
          + C (2 * a (4 * p) * conj (a (2 * p)) ^ 2 - 2 * conj (a (4 * p)) * a (2 * p) ^ 2)
            * ((𝕏 - C (z p)) * (𝕏 - C (z (-p)))) ^ 2)
      - (C u0 + C u1 * 𝕏 + C u2 * 𝕏 ^ 2)
        * (C (conj (a (2 * p)) * v0 - a (2 * p) * w0) + C (conj (a (2 * p)) * v1 - a (2 * p) * w1) * 𝕏
            + C (conj (a (2 * p)) * v2 - a (2 * p) * w2) * 𝕏 ^ 2)
        * ((𝕏 - C (z p)) * (𝕏 - C (z (-p)))))
    (n := 6) (by compute_degree) (by omega) (by
      intro t ht
      have e1 := hU t ht
      have e2 := hV t ht
      have e3 := hW t ht
      rw [H.hy t ht _ m0, H.hy t ht _ m2, H.hy t ht _ m4, H.hy t ht _ m0', hyn _ m2 h2 t ht,
        hyn _ m4 h4 t ht] at e1
      rw [H.hx t ht _ m0, H.hx t ht _ m4, H.hx t ht _ m2, hxn _ m2 h2 t ht] at e2
      rw [H.hx t ht _ m0', H.hx t ht _ m2, hxn _ m4 h4 t ht, hxn _ m2 h2 t ht] at e3
      have n0 := H.sz t ht _ m0
      have n1 := H.sz t ht _ m0'
      have n2 := H.sz t ht _ m2
      have n4 := H.sz t ht _ m4
      have na : (α t : ℂ) ≠ 0 := by exact_mod_cast H.α0 t ht
      have nb : (β t : ℂ) ≠ 0 := by exact_mod_cast H.β0 t ht
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      generalize (s t : ℂ) - z p = L0 at *
      generalize (s t : ℂ) - z (-p) = L1 at *
      generalize (s t : ℂ) - z (2 * p) = L2 at *
      generalize (s t : ℂ) - z (4 * p) = L4 at *
      generalize conj (a (2 * p)) = A2c at *
      generalize conj (a (4 * p)) = A4c at *
      generalize conj (b (2 * p)) = B2c at *
      generalize conj (b (4 * p)) = B4c at *
      generalize a (2 * p) = A2 at *
      generalize a (4 * p) = A4 at *
      generalize a (-p) = Am at *
      generalize a p = Ap at *
      generalize b (2 * p) = B2 at *
      generalize b (4 * p) = B4 at *
      generalize b (-p) = Bm at *
      generalize b p = Bp at *
      have g1 : β t * (2 * (Bp * B2 * L1 * L4 + B4 * Bm * L0 * L2 + B2c * B4c * L0 * L1))
          = α t * (u0 + u1 * s t + u2 * s t ^ 2) := by
        apply mul_left_cancel₀ nb
        rw [← sub_eq_zero] at e1 ⊢
        rw [← e1]; field_simp
      have g2 : α t * (Ap ^ 2 * L2 * L4 * L1 ^ 2 + 2 * A4 * A2c * (L0 * L1) ^ 2)
            + 2 * c t * A2 * (L0 * L1) ^ 2 * L4
          = β t * (v0 + v1 * s t + v2 * s t ^ 2) * (L0 * L1) := by
        apply mul_left_cancel₀ na
        have := congrArg (· * (L0 * L1)) e2
        rw [← sub_eq_zero] at this ⊢
        rw [← this]; field_simp
      have g3 : α t * (Am ^ 2 * L2 * L4 * L0 ^ 2 + 2 * A4c * A2 * (L0 * L1) ^ 2)
            + 2 * c t * A2c * (L0 * L1) ^ 2 * L4
          = β t * (w0 + w1 * s t + w2 * s t ^ 2) * (L0 * L1) := by
        apply mul_left_cancel₀ na
        have := congrArg (· * (L0 * L1)) e3
        rw [← sub_eq_zero] at this ⊢
        rw [← this]; field_simp
      apply mul_left_cancel₀ (mul_ne_zero na nb)
      generalize u0 + u1 * (s t : ℂ) + u2 * (s t : ℂ) ^ 2 = UU at *
      linear_combination (α t * (A2c * (Ap ^ 2 * L2 * L4 * L1 ^ 2 + 2 * A4 * A2c * (L0 * L1) ^ 2)
          - A2 * (Am ^ 2 * L2 * L4 * L0 ^ 2 + 2 * A4c * A2 * (L0 * L1) ^ 2))) * g1
        + (α t * UU * A2c) * g2 - (α t * UU * A2) * g3)
  have := congrArg (eval (z p)) key
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero, sub_self, mul_zero,
    zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  have n1 := dz _ m0 _ m0' d1
  have n2 := dz _ m0 _ m2 (Ne.symm a1)
  have n4 := dz _ m0 _ m4 (Ne.symm a3)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (H.b0 _ m0) (H.b0 _ m2)) n1) n4))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ac2 (pow_ne_zero 2 (H.a0 _ m0))) n2) n4)
      (pow_ne_zero 2 n1)) this

/-- There is no core. -/
theorem Core.false (C : Core X Y Z c) : False := by
  obtain ⟨p, hp, h0, h2, h4⟩ := C.two
  exact C.not_two hp h0 h2 h4

/-- **No network of width fifteen computes addition modulo nine.** -/
theorem not_isNet_fifteen : ¬ IsNet 15 := by
  intro h
  obtain ⟨X, Y, Z, c, C⟩ := h.core
  exact C.false

end

end MaisO62
