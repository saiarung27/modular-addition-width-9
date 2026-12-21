import MaisO62.Rows

/-!
# Three doublets: the five-node contradiction
-/

namespace MaisO62

open Finset Polynomial

noncomputable section

local notation "conj" => starRingEnd ℂ

/-- A polynomial with more zeros than its degree vanishes. -/
lemma vanish {S : Finset (Fin 11)} {s : Fin 11 → ℝ} (inj : ∀ t ∈ S, ∀ u ∈ S, s t = s u → t = u)
    (p : ℂ[X]) {n : ℕ} (hp : p.natDegree ≤ n) (hn : n < S.card)
    (h : ∀ t ∈ S, p.eval (s t : ℂ) = 0) : p = 0 := by
  classical
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (S.image fun t => (s t : ℂ)) ?_ ?_
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    exact h t ht
  · rw [card_image_of_injOn fun t ht u hu e => inj t ht u hu (by exact_mod_cast e)]
    omega

lemma cyc3 : ∀ i : ZMod 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧
    i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide

/-- The data of the five-node system. -/
structure FiveSys (S : Finset (Fin 11)) (s r d : Fin 11 → ℝ) (z : ZMod 3 → ℝ) (a K : ZMod 3 → ℂ) :
    Prop where
  card : 5 ≤ S.card
  inj : ∀ t ∈ S, ∀ u ∈ S, s t = s u → t = u
  sz : ∀ t ∈ S, ∀ i, (s t : ℂ) - z i ≠ 0
  zi : ∀ i j, z i = z j → i = j
  a0 : ∀ i, a i ≠ 0
  nr : ∀ i, ∀ τ : ℝ, K i ≠ τ * a i ^ 2
  E : ∀ i, ∃ u v : ℂ, ∀ t ∈ S,
    r t * (a i ^ 2 * ((s t - z (i + 1)) * (s t - z (i + 2))) +
      2 * (a (i + 1) * a (i + 2)) * (s t - z i) ^ 2)
      + d t * conj (a (i + 2)) * ((s t - z i) ^ 2 * (s t - z (i + 1)))
      - K i * ((s t - z (i + 1)) * (s t - z (i + 2))) = (u + v * s t) * (s t - z i)
  F : ∃ u v : ℂ, ∀ t ∈ S, r t * (a 0 * conj (a 1) * (s t - z 2) + a 1 * conj (a 2) * (s t - z 0)
      + a 2 * conj (a 0) * (s t - z 1)) = u + v * s t

variable {S : Finset (Fin 11)} {s r d : Fin 11 → ℝ} {z : ZMod 3 → ℝ} {a K : ZMod 3 → ℂ}

lemma FiveSys.zne (H : FiveSys S s r d z a K) {i j : ZMod 3} (h : i ≠ j) : (z i : ℂ) - z j ≠ 0 := by
  intro e; exact h (H.zi i j (by exact_mod_cast sub_eq_zero.1 e))

/-- A common real row cannot have this shape for two consecutive indices. -/
lemma FiveSys.noconst (H : FiveSys S s r d z a K) (m g u v : ZMod 3 → ℂ) (hm : ∀ i, m i ≠ 0)
    (hg : ∀ i, g i ≠ 0)
    (h : ∀ i, ∀ t ∈ S, d t * m i * ((s t - z i) ^ 2 * (s t - z (i + 1)))
      = g i * ((s t - z (i + 1)) * (s t - z (i + 2))) + (u i + v i * s t) * (s t - z i)) : False := by
  have h0 := h 0
  have h1 := h 1
  rw [show (0 : ZMod 3) + 1 = 1 from rfl, show (0 : ZMod 3) + 2 = 2 from rfl] at h0
  rw [show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) + 2 = 0 from rfl] at h1
  have hp := vanish H.inj (n := 4)
    (C (m 1) * (X - C (z 1 : ℂ)) * (X - C (z 2 : ℂ)) * (C (g 0) * (X - C (z 1 : ℂ)) * (X - C (z 2 : ℂ))
      + (C (u 0) + C (v 0) * X) * (X - C (z 0 : ℂ)))
      - C (m 0) * (X - C (z 0 : ℂ)) * (X - C (z 0 : ℂ)) * (C (g 1) * (X - C (z 2 : ℂ)) * (X - C (z 0 : ℂ))
      + (C (u 1) + C (v 1) * X) * (X - C (z 1 : ℂ)))) (by compute_degree) (by have := H.card; omega)
    (by
      intro t ht
      simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
      apply mul_left_cancel₀ (H.sz t ht 1)
      linear_combination -(m 1 * ((s t : ℂ) - z 1) ^ 2 * (s t - z 2)) * h0 t ht
        + (m 0 * ((s t : ℂ) - z 1) * (s t - z 0) ^ 2) * h1 t ht)
  have := congrArg (eval (z 0 : ℂ)) hp
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_zero, sub_self, mul_zero, zero_mul,
    add_zero, sub_zero] at this
  have n1 := H.zne (i := 0) (j := 1) (by decide)
  have n2 := H.zne (i := 0) (j := 2) (by decide)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hm 1) n1) n2)
    (mul_ne_zero (mul_ne_zero (hg 0) n1) n2) this

/-- **The five-node system has no solution.** -/
theorem FiveSys.false (H : FiveSys S s r d z a K) : False := by
  have hc := H.card
  choose u v hE using H.E
  let p : ZMod 3 → ℂ := fun i => a i ^ 2 * a (i + 2) - conj (a i ^ 2 * a (i + 2))
  let e : ZMod 3 → ℂ := fun i => K i * a (i + 2) - conj (K i * a (i + 2))
  let u' : ZMod 3 → ℂ := fun i => u i * a (i + 2) - conj (u i * a (i + 2))
  let v' : ZMod 3 → ℂ := fun i => v i * a (i + 2) - conj (v i * a (i + 2))
  have real_of : ∀ w : ℂ, w - conj w = 0 → ∃ x : ℝ, w = x := fun w h =>
    ⟨w.re, (Complex.conj_eq_iff_re.1 (sub_eq_zero.1 h).symm).symm⟩
  -- the projected equations
  have hG : ∀ i, ∀ t ∈ S, r t * (p i * ((s t - z (i + 1)) * (s t - z (i + 2)))
      + 2 * p (i + 2) * (s t - z i) ^ 2)
      = e i * ((s t - z (i + 1)) * (s t - z (i + 2))) + (u' i + v' i * s t) * (s t - z i) := by
    intro i t ht
    have h1 := hE i t ht
    have h2 := congrArg conj h1
    simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj,
      map_ofNat] at h2
    obtain ⟨-, -, -, c4, -⟩ := cyc3 i
    simp only [p, e, u', v', c4, map_mul, map_pow]
    linear_combination a (i + 2) * h1 - conj (a (i + 2)) * h2
  have hpe : ∀ i, p i = 0 → e i ≠ 0 := by
    intro i hp he
    obtain ⟨x, hx⟩ := real_of _ hp
    obtain ⟨y, hy⟩ := real_of _ he
    have a1 := H.a0 i
    have a2 := H.a0 (i + 2)
    have x0 : (x : ℂ) ≠ 0 := by rw [← hx]; exact mul_ne_zero (pow_ne_zero 2 a1) a2
    refine H.nr i (y / x) ?_
    apply mul_right_cancel₀ (mul_ne_zero a2 x0)
    have hh : (y : ℂ) / x * x = y := div_mul_cancel₀ _ x0
    push_cast
    linear_combination x * hy - y * hx - (a i ^ 2 * a (i + 2)) * hh
  have two : ∀ i, ¬ (p i = 0 ∧ p (i + 2) = 0) := by
    rintro i ⟨h1, h2⟩
    have hp := vanish H.inj (n := 2) (C (e i) * (X - C (z (i + 1) : ℂ)) * (X - C (z (i + 2) : ℂ))
      + (C (u' i) + C (v' i) * X) * (X - C (z i : ℂ))) (by compute_degree) (by omega) (by
        intro t ht
        have := hG i t ht
        rw [h1, h2] at this
        simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
        linear_combination -this)
    have := congrArg (eval (z i : ℂ)) hp
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_zero, sub_self, mul_zero,
      add_zero] at this
    obtain ⟨-, -, -, -, c5, c6, -⟩ := cyc3 i
    exact mul_ne_zero (mul_ne_zero (hpe i h1) (H.zne c5)) (H.zne c6) this
  have pn : ∀ i, p i ≠ 0 := by
    intro i h1
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cyc3 i
    have pj : p (i + 1) ≠ 0 := fun h => two (i + 1) ⟨h, by rw [c2]; exact h1⟩
    have hp := vanish H.inj (n := 3) (C (2 * p (i + 2)) * (X - C (z i : ℂ)) *
        (C (e (i + 1)) * (X - C (z (i + 2) : ℂ)) * (X - C (z i : ℂ))
          + (C (u' (i + 1)) + C (v' (i + 1)) * X) * (X - C (z (i + 1) : ℂ)))
        - C (p (i + 1)) * (X - C (z (i + 2) : ℂ)) *
        (C (e i) * (X - C (z (i + 1) : ℂ)) * (X - C (z (i + 2) : ℂ))
          + (C (u' i) + C (v' i) * X) * (X - C (z i : ℂ)))) (by compute_degree) (by omega) (by
        intro t ht
        have g1 := hG i t ht
        have g2 := hG (i + 1) t ht
        rw [c1, c2, h1] at g2
        rw [h1] at g1
        simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
        linear_combination (p (i + 1) * ((s t : ℂ) - z (i + 2))) * g1
          - (2 * p (i + 2) * ((s t : ℂ) - z i)) * g2)
    have := congrArg (eval (z i : ℂ)) hp
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_zero, sub_self, mul_zero,
      add_zero, zero_mul, zero_sub, neg_eq_zero] at this
    exact mul_ne_zero (mul_ne_zero pj (H.zne c6))
      (mul_ne_zero (mul_ne_zero (hpe i h1) (H.zne c5)) (H.zne c6)) this
  -- the three quadratics have no common zero
  have noA : ∀ w : ℂ, ¬ ∀ i, p i * ((w - z (i + 1)) * (w - z (i + 2)))
      + 2 * p (i + 2) * (w - z i) ^ 2 = 0 := by
    intro w hw
    have nz : ∀ i, w - z i ≠ 0 := by
      intro i h
      have h1 := hw i
      obtain ⟨-, -, -, -, c5, c6, -⟩ := cyc3 i
      have hw' : w = z i := sub_eq_zero.1 h
      rw [h, hw'] at h1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1
      exact mul_ne_zero (pn i) (mul_ne_zero (H.zne c5) (H.zne c6)) h1
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    rw [show (0 : ZMod 3) + 1 = 1 from rfl, show (0 : ZMod 3) + 2 = 2 from rfl] at h0
    rw [show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) + 2 = 0 from rfl] at h1
    rw [show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) + 2 = 1 from rfl] at h2
    have n0 := nz 0
    have n1 := nz 1
    have n2 := nz 2
    have p0 := pn 0
    have p1 := pn 1
    have p2 := pn 2
    generalize w - (z 0 : ℂ) = L0 at *
    generalize w - (z 1 : ℂ) = L1 at *
    generalize w - (z 2 : ℂ) = L2 at *
    generalize p 0 = q0 at *
    generalize p 1 = q1 at *
    generalize p 2 = q2 at *
    have k0 : q0 * (L0 * L1 * L2) = -2 * q2 * L0 ^ 3 := by linear_combination L0 * h0
    have k1 : q1 * (L0 * L1 * L2) = -2 * q0 * L1 ^ 3 := by linear_combination L1 * h1
    have k2 : q2 * (L0 * L1 * L2) = -2 * q1 * L2 ^ 3 := by linear_combination L2 * h2
    have : 9 * (q0 * q1 * q2 * (L0 * L1 * L2) ^ 3) = 0 := by
      have := congrArg₂ (· * ·) (congrArg₂ (· * ·) k0 k1) k2
      linear_combination this
    have h9 : q0 * q1 * q2 * (L0 * L1 * L2) ^ 3 ≠ 0 := 
      mul_ne_zero (mul_ne_zero (mul_ne_zero p0 p1) p2)
        (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero n0 n1) n2))
    exact h9 ((mul_eq_zero.1 this).resolve_left (by norm_num))
  obtain ⟨Q0, Q1, hF⟩ := H.F
  set c0 := a 0 * conj (a 1) with hc0
  set c1 := a 1 * conj (a 2) with hc1
  set c2 := a 2 * conj (a 0) with hc2
  set P1 := c0 + c1 + c2 with hP1
  set P0 := -(c0 * z 2 + c1 * z 0 + c2 * z 1) with hP0
  have hF' : ∀ t ∈ S, r t * (P0 + P1 * s t) = Q0 + Q1 * s t := by
    intro t ht; rw [← hF t ht]; ring
  -- `B i * P = A i * Q` as polynomials
  have hAB : ∀ i, (C (p i) * (X - C (z (i + 1) : ℂ)) * (X - C (z (i + 2) : ℂ))
      + C (2 * p (i + 2)) * (X - C (z i : ℂ)) * (X - C (z i : ℂ))) * (C Q0 + C Q1 * X)
      - (C (e i) * (X - C (z (i + 1) : ℂ)) * (X - C (z (i + 2) : ℂ))
        + (C (u' i) + C (v' i) * X) * (X - C (z i : ℂ))) * (C P0 + C P1 * X) = 0 := by
    intro i
    refine vanish H.inj (n := 3) _ (by compute_degree) (by omega) fun t ht => ?_
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
    linear_combination (P0 + P1 * s t) * hG i t ht - (p i * ((s t - z (i + 1)) * (s t - z (i + 2)))
      + 2 * p (i + 2) * (s t - z i) ^ 2) * hF' t ht
  have hABw : ∀ i, ∀ w : ℂ, (p i * ((w - z (i + 1)) * (w - z (i + 2)))
      + 2 * p (i + 2) * (w - z i) ^ 2) * (Q0 + Q1 * w)
      = (e i * ((w - z (i + 1)) * (w - z (i + 2))) + (u' i + v' i * w) * (w - z i))
        * (P0 + P1 * w) := by
    intro i w
    have := congrArg (eval w) (hAB i)
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_zero] at this
    linear_combination this
  obtain ⟨t0, ht0⟩ : S.Nonempty := card_pos.1 (by omega)
  by_cases hP : P0 = 0 ∧ P1 = 0
  · -- the products `a i ^ 2 * conj (a (i+1) * a (i+2))` are real
    obtain ⟨hz0, hz1⟩ := hP
    have hX : ∀ i, a i ^ 2 * conj (a (i + 1) * a (i + 2))
        = conj (a i ^ 2 * conj (a (i + 1) * a (i + 2))) := by
      -- the relation between consecutive coefficients
      have rel : ∀ i, a i * conj (a (i + 1)) * ((z (i + 2) : ℂ) - z i)
          = -(a (i + 2) * conj (a i)) * ((z (i + 1) : ℂ) - z i) := by
        have r0 : c0 * ((z 2 : ℂ) - z 0) = -c2 * ((z 1 : ℂ) - z 0) := by
          linear_combination -hz0 + hP0 - z 0 * hz1 + z 0 * hP1
        have r1 : c1 * ((z 0 : ℂ) - z 1) = -c0 * ((z 2 : ℂ) - z 1) := by
          linear_combination -hz0 + hP0 - z 1 * hz1 + z 1 * hP1
        have r2 : c2 * ((z 1 : ℂ) - z 2) = -c1 * ((z 0 : ℂ) - z 2) := by
          linear_combination -hz0 + hP0 - z 2 * hz1 + z 2 * hP1
        intro i
        fin_cases i
        · exact r0
        · exact r1
        · exact r2
      intro i
      have h1 := rel i
      have h2 := congrArg conj h1
      simp only [map_mul, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_conj] at h2
      obtain ⟨-, -, -, -, c5, c6, -⟩ := cyc3 i
      apply mul_right_cancel₀ (H.zne (Ne.symm c6))
      simp only [map_mul, map_pow, Complex.conj_conj]
      linear_combination (a i * conj (a (i + 2))) * h1 - (conj (a i) * a (i + 2)) * h2
    refine H.noconst (fun i => -p i) (fun i => K i * conj (a i ^ 2) - conj (K i * conj (a i ^ 2)))
      (fun i => u i * conj (a i ^ 2) - conj (u i * conj (a i ^ 2)))
      (fun i => v i * conj (a i ^ 2) - conj (v i * conj (a i ^ 2)))
      (fun i => neg_ne_zero.2 (pn i)) (fun i hi => ?_) (fun i t ht => ?_)
    · obtain ⟨y, hy⟩ := real_of _ hi
      have a1 := H.a0 i
      have hn : ((Complex.normSq (a i ^ 2) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Complex.normSq_pos.2 (pow_ne_zero 2 a1)).ne'
      have hm := Complex.mul_conj (a i ^ 2)
      have hh := div_mul_cancel₀ (y : ℂ) hn
      refine H.nr i (y / Complex.normSq (a i ^ 2)) ?_
      apply mul_right_cancel₀ hn
      push_cast
      linear_combination (a i ^ 2) * hy - K i * hm - (a i ^ 2) * hh
    · have h1 := hE i t ht
      have h2 := congrArg conj h1
      simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj,
        map_ofNat] at h2
      have h3 := hX i
      simp only [map_mul, map_pow, Complex.conj_conj] at h3
      simp only [p, map_mul, map_pow, Complex.conj_conj]
      linear_combination (conj (a i) ^ 2) * h1 - (a i ^ 2) * h2
        + 2 * r t * ((s t : ℂ) - z i) ^ 2 * h3
  by_cases hD : P0 * Q1 - P1 * Q0 = 0
  · -- the ratio is constant
    obtain ⟨κ, k0, k1⟩ : ∃ κ, Q0 = κ * P0 ∧ Q1 = κ * P1 := by
      by_cases h1 : P1 = 0
      · have h0 : P0 ≠ 0 := fun h => hP ⟨h, h1⟩
        refine ⟨Q0 / P0, (div_mul_cancel₀ _ h0).symm, ?_⟩
        rw [h1, zero_mul, sub_zero] at hD
        rw [h1, mul_zero]; exact (mul_eq_zero.1 hD).resolve_left h0
      · refine ⟨Q1 / P1, ?_, (div_mul_cancel₀ _ h1).symm⟩
        field_simp
        linear_combination -hD
    have hB : ∀ i, ∀ w : ℂ, e i * ((w - z (i + 1)) * (w - z (i + 2))) + (u' i + v' i * w) * (w - z i)
        = κ * (p i * ((w - z (i + 1)) * (w - z (i + 2))) + 2 * p (i + 2) * (w - z i) ^ 2) := by
      intro i w
      have hpoly : (C κ * (C (p i) * (X - C (z (i + 1) : ℂ)) * (X - C (z (i + 2) : ℂ))
          + C (2 * p (i + 2)) * (X - C (z i : ℂ)) * (X - C (z i : ℂ)))
          - (C (e i) * (X - C (z (i + 1) : ℂ)) * (X - C (z (i + 2) : ℂ))
            + (C (u' i) + C (v' i) * X) * (X - C (z i : ℂ)))) * (C P0 + C P1 * X) = 0 := by
        rw [← hAB i, k0, k1]
        simp only [map_mul]
        ring
      have hPne : (C P0 + C P1 * X : ℂ[X]) ≠ 0 := by
        intro h
        apply hP
        constructor
        · simpa using congrArg (fun q : ℂ[X] => q.coeff 0) h
        · simpa using congrArg (fun q : ℂ[X] => q.coeff 1) h
      have := congrArg (eval w) ((mul_eq_zero.1 hpoly).resolve_right hPne)
      simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_zero] at this
      linear_combination -this
    have hr : ∀ t ∈ S, (r t : ℂ) = κ := by
      intro t ht
      obtain ⟨i, hi⟩ := not_forall.1 (noA (s t))
      apply mul_right_cancel₀ hi
      rw [hG i t ht, hB i (s t)]
    refine H.noconst (fun i => conj (a (i + 2))) (fun i => K i - r t0 * a i ^ 2)
      (fun i => u i + 2 * r t0 * (a (i + 1) * a (i + 2)) * z i)
      (fun i => v i - 2 * r t0 * (a (i + 1) * a (i + 2)))
      (fun i => by simpa using H.a0 (i + 2)) (fun i hi => H.nr i (r t0) (sub_eq_zero.1 hi))
      (fun i t ht => ?_)
    have h1 := hE i t ht
    rw [hr t ht, ← hr t0 ht0] at h1
    linear_combination h1
  · by_cases h1 : P1 = 0
    · -- zero at infinity
      have h0 : P0 ≠ 0 := fun h => hP ⟨h, h1⟩
      have q1 : Q1 ≠ 0 := fun h => hD (by rw [h, h1]; ring)
      have lead : ∀ i, p i + 2 * p (i + 2) = 0 := by
        intro i
        have e0 := hABw i 0
        have e1 := hABw i 1
        have e2 := hABw i 2
        have e3 := hABw i 3
        rw [h1] at e0 e1 e2 e3
        apply (mul_eq_zero.1 (?_ : (6 * Q1) * (p i + 2 * p (i + 2)) = 0)).resolve_left
          (mul_ne_zero (by norm_num) q1)
        linear_combination e3 - 3 * e2 + 3 * e1 - e0
      have l0 := lead 0
      have l1 := lead 1
      have l2 := lead 2
      rw [show (0 : ZMod 3) + 2 = 2 from rfl] at l0
      rw [show (1 : ZMod 3) + 2 = 0 from rfl] at l1
      rw [show (2 : ZMod 3) + 2 = 1 from rfl] at l2
      apply pn 0
      linear_combination (1 / 9 : ℂ) * l0 - (2 / 9 : ℂ) * l2 + (4 / 9 : ℂ) * l1
    · refine noA (-P0 / P1) fun i => ?_
      have hw : P0 + P1 * (-P0 / P1) = 0 := by field_simp; ring
      have hq : Q0 + Q1 * (-P0 / P1) ≠ 0 := by
        intro h
        apply hD
        have hh := div_mul_cancel₀ (-P0) h1
        linear_combination -P1 * h + Q1 * hh
      have := hABw i (-P0 / P1)
      rw [hw, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hq

end

end MaisO62
