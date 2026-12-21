import MaisO62.CoreNine

/-!
# No doublets: the eleven-node contradiction
-/

namespace MaisO62

open Finset Polynomial

noncomputable section

local notation "conj" => starRingEnd ℂ

lemma nd_mul {p q : ℂ[X]} {m n k : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (h : m + n ≤ k) : (p * q).natDegree ≤ k :=
  le_trans natDegree_mul_le (by omega)

lemma nd_sub {p q : ℂ[X]} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p - q).natDegree ≤ k :=
  le_trans (natDegree_sub_le_of_le hp hq) (max_self k).le

lemma nd_add {p q : ℂ[X]} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p + q).natDegree ≤ k := natDegree_add_le_of_degree_le hp hq

/-- The system shared by the two sides at eleven nodes and six poles. -/
structure ElevSys (S : Finset (Fin 11)) (s : Fin 11 → ℝ) (r h : Fin 11 → ℂ) (z : ZMod 9 → ℂ)
    (n m Q V : ZMod 9 → ℂ[X]) (G : ZMod 9 → ℂ[X]) (ν μ : ZMod 9 → ℂ) : Prop where
  card : S.card = 11
  inj : ∀ t ∈ S, ∀ u ∈ S, s t = s u → t = u
  r0 : ∀ t ∈ S, r t ≠ 0
  sz : ∀ t ∈ S, ∀ l ∈ six, (s t : ℂ) - z l ≠ 0
  zi : ∀ k ∈ six, ∀ l ∈ six, z k = z l → k = l
  dn : ∀ p ∈ six, (n p).natDegree ≤ 11
  dm : ∀ p ∈ six, (m p).natDegree ≤ 11
  dQ : ∀ p ∈ six, (Q p).natDegree ≤ 4
  dV : ∀ p ∈ six, (V p).natDegree ≤ 4
  dG : ∀ p ∈ six, (G p).natDegree ≤ 7
  Gz : ∀ p ∈ six, ∀ l ∈ six, (G p).eval (z l) = 0
  Gs : ∀ p ∈ six, ∀ t ∈ S, (G p).eval (s t : ℂ) ≠ 0
  nz : ∀ p ∈ six, ∀ l ∈ six, l ≠ p → (n p).eval (z l) = 0
  mz : ∀ p ∈ six, ∀ l ∈ six, l ≠ p → (m p).eval (z l) = 0
  ne : ∀ p ∈ six, (n p).eval (z p) = ν p
  me : ∀ p ∈ six, (m p).eval (z p) = μ p
  ν0 : ∀ p ∈ six, ν p ≠ 0
  μ0 : ∀ p ∈ six, μ p ≠ 0
  EX : ∀ p ∈ six, ∀ t ∈ S, r t * (n p).eval (s t : ℂ) + h t = (Q p * G p).eval (s t : ℂ)
  EY : ∀ p ∈ six, ∀ t ∈ S, (m p).eval (s t : ℂ) + h t = r t * (V p * G p).eval (s t : ℂ)

/-- A pair of polynomials of degree at most four whose ratio is `r` at the nodes. -/
structure PairOf (S : Finset (Fin 11)) (s : Fin 11 → ℝ) (r : Fin 11 → ℂ) (A B : ℂ[X]) : Prop where
  dA : A.natDegree ≤ 4
  dB : B.natDegree ≤ 4
  eq : ∀ t ∈ S, r t * B.eval (s t : ℂ) = A.eval (s t : ℂ)

variable {S : Finset (Fin 11)} {s : Fin 11 → ℝ} {r h : Fin 11 → ℂ} {z : ZMod 9 → ℂ}
  {n m Q V G : ZMod 9 → ℂ[X]} {ν μ : ZMod 9 → ℂ}

lemma ElevSys.poles (H : ElevSys S s r h z n m Q V G ν μ) (E : Finset (ZMod 9)) (hE : E ⊆ six) :
    (E.image z).card = E.card ∧ ∀ t ∈ S, ∀ e ∈ E.image z, (s t : ℂ) ≠ e := by
  refine ⟨card_image_of_injOn fun k hk l hl e => H.zi k (hE hk) l (hE hl) e, ?_⟩
  intro t ht e he
  obtain ⟨l, hl, rfl⟩ := mem_image.1 he
  exact sub_ne_zero.1 (H.sz t ht l (hE hl))

/-- A pair whose numerator vanishes at a pole is zero. -/
lemma ElevSys.pair_zero (H : ElevSys S s r h z n m Q V G ν μ) {A B : ℂ[X]}
    (P : PairOf S s r A B) {l : ZMod 9} (hl : l ∈ six) (h0 : A.eval (z l) = 0) : A = 0 ∧ B = 0 := by
  classical
  have all : ∀ j ∈ six, A.eval (z j) = 0 := by
    intro j hj
    by_cases hjl : j = l
    · rw [hjl, h0]
    obtain ⟨c1, c2⟩ := H.poles (six.erase j) (erase_subset _ _)
    have hW := vanish' H.inj ((six.erase j).image z) c2
      (A * (n l - n j) - B * (Q l * G l - Q j * G j)) (n := 15)
      (nd_sub (nd_mul P.dA (nd_sub (H.dn l hl) (H.dn j hj)) (by norm_num))
        (nd_mul P.dB (nd_sub (nd_mul (H.dQ l hl) (H.dG l hl) le_rfl)
          (nd_mul (H.dQ j hj) (H.dG j hj) le_rfl)) (by norm_num)))
      (by rw [c1, card_erase_of_mem hj, H.card, six_card]; norm_num)
      (fun t ht => by
        have e1 := H.EX l hl t ht
        have e2 := H.EX j hj t ht
        have e3 := P.eq t ht
        rw [eval_sub, eval_mul, eval_mul, eval_sub, eval_sub, ← e1, ← e2, ← e3]; ring)
      (fun e he => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        obtain ⟨hi1, hi2⟩ := mem_erase.1 hi
        have g1 := H.Gz l hl i hi2
        have g2 := H.Gz j hj i hi2
        simp only [eval_sub, eval_mul, g1, g2, H.nz j hj i hi2 hi1, mul_zero, sub_zero]
        by_cases hil : i = l
        · rw [hil, h0, zero_mul]
        · rw [H.nz l hl i hi2 hil, mul_zero])
    have := congrArg (eval (z j)) hW
    simp only [eval_sub, eval_mul, H.Gz l hl j hj, H.Gz j hj j hj, H.nz l hl j hj hjl, H.ne j hj,
      mul_zero, sub_zero, zero_sub, eval_zero, mul_neg, neg_eq_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (H.ν0 j hj)
  obtain ⟨c1, c2⟩ := H.poles six Subset.rfl
  have hA : A = 0 := vanish' (S := ∅) (s := s) (by simp) (six.image z) (by simp) A P.dA
    (by rw [c1, six_card]; norm_num) (by simp) (fun e he => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he; exact all i hi)
  refine ⟨hA, vanish H.inj B P.dB (by rw [H.card]; norm_num) fun t ht => ?_⟩
  have := P.eq t ht
  rw [hA, eval_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (H.r0 t ht)

lemma one_six : (1 : ZMod 9) ∈ six := by decide

/-- All pairs are proportional. -/
lemma ElevSys.pair_prop (H : ElevSys S s r h z n m Q V G ν μ) {A B A' B' : ℂ[X]}
    (P : PairOf S s r A B) (P' : PairOf S s r A' B') (hB : B ≠ 0) :
    ∃ κ : ℂ, A' = C κ * A ∧ B' = C κ * B := by
  have hA : A.eval (z 1) ≠ 0 := fun e => hB (H.pair_zero P one_six e).2
  refine ⟨A'.eval (z 1) / A.eval (z 1), ?_⟩
  have := H.pair_zero (A := A' - C (A'.eval (z 1) / A.eval (z 1)) * A)
    (B := B' - C (A'.eval (z 1) / A.eval (z 1)) * B)
    ⟨nd_sub P'.dA (nd_mul (m := 0) (natDegree_C _).le P.dA (by norm_num)),
      nd_sub P'.dB (nd_mul (m := 0) (natDegree_C _).le P.dB (by norm_num)), fun t ht => by
        have e1 := P.eq t ht
        have e2 := P'.eq t ht
        simp only [eval_sub, eval_mul, eval_C]
        rw [← e1, ← e2]; ring⟩ one_six (by
      simp only [eval_sub, eval_mul, eval_C]; field_simp; ring)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- If one pair has constant ratio `ρ`, exactly four nodes are exceptional and the two sides are
proportional; the exceptional nodes satisfy a cubic-type relation. -/
theorem ElevSys.exceptional (H : ElevSys S s r h z n m Q V G ν μ) {B : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0)
    (hB : B ≠ 0) (P : PairOf S s r (C ρ * B) B) (hnm : ∀ p ∈ six, ∃ k : ℂ, m p = C k * n p) :
    ∃ E ⊆ S, 4 ≤ E.card ∧ ∀ w : ZMod 9 → ℂ[X],
      (∀ p ∈ six, (w p).natDegree ≤ 1 ∧ (w p).eval (z p) = 0) → w 1 + w 4 + w 7 = 0 →
      ∀ t ∈ E, (w 1 * n 1 + w 4 * n 4 + w 7 * n 7).eval (s t : ℂ) = 0 := by
  classical
  set E := S.filter fun t => r t ≠ ρ with hE
  have hBE : ∀ t ∈ E, B.eval (s t : ℂ) = 0 := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    have := P.eq t h1
    rw [eval_mul, eval_C] at this
    exact (mul_eq_zero.1 (show (r t - ρ) * B.eval (s t : ℂ) = 0 by linear_combination this)).resolve_left
      (sub_ne_zero.2 h2)
  have hinjE : ∀ t ∈ E, ∀ u ∈ E, s t = s u → t = u := fun t ht u hu =>
    H.inj t (mem_filter.1 ht).1 u (mem_filter.1 hu).1
  have hle : E.card ≤ 4 := by
    by_contra hc
    exact hB (vanish hinjE B P.dB (by omega) hBE)
  have hge : 4 ≤ E.card := by
    by_contra hc
    let Pr : ℂ[X] := ∏ t ∈ E, (X - C (s t : ℂ))
    have hPrd : Pr.natDegree ≤ 3 := by
      refine le_trans (natDegree_prod_le _ _) (le_trans (sum_le_card_nsmul _ _ 1 fun l _ =>
        le_of_eq (natDegree_X_sub_C _)) ?_)
      rw [smul_eq_mul, mul_one]; omega
    have hPr0 : Pr ≠ 0 := prod_ne_zero_iff.2 fun t _ => X_sub_C_ne_zero _
    have mk : ∀ W : ℂ[X], W.natDegree ≤ 1 → PairOf S s r (C ρ * (W * Pr)) (W * Pr) := by
      intro W hW
      have d : (W * Pr).natDegree ≤ 4 := nd_mul hW hPrd (by norm_num)
      refine ⟨nd_mul (m := 0) (natDegree_C _).le d (by norm_num), d, fun t ht => ?_⟩
      by_cases htE : t ∈ E
      · have : Pr.eval (s t : ℂ) = 0 := by
          rw [eval_prod]; exact prod_eq_zero htE (by simp)
        simp only [eval_mul, this, mul_zero]
      · have : r t = ρ := by by_contra h'; exact htE (mem_filter.2 ⟨ht, h'⟩)
        rw [this]; simp only [eval_mul, eval_C]
    obtain ⟨κ, -, k2⟩ := H.pair_prop (mk 1 (by simp)) (mk X natDegree_X_le) (by simpa using hPr0)
    rw [one_mul] at k2
    have := mul_right_cancel₀ hPr0 k2
    have := congrArg natDegree this
    simp at this
  refine ⟨E, filter_subset _ _, hge, ?_⟩
  -- the two families have matching leading values
  have lead : ∀ p ∈ six, ρ * ν p = μ p := by
    intro p hp
    obtain ⟨c1, c2⟩ := H.poles (six.erase p) (erase_subset _ _)
    have hW := vanish' H.inj ((six.erase p).image z) c2
      ((C ρ * B * n p - B * (Q p * G p)) - (B * m p - C ρ * B * (V p * G p))) (n := 15)
      (nd_sub (nd_sub (nd_mul P.dA (H.dn p hp) (by norm_num))
          (nd_mul P.dB (nd_mul (H.dQ p hp) (H.dG p hp) le_rfl) (by norm_num)))
        (nd_sub (nd_mul P.dB (H.dm p hp) (by norm_num))
          (nd_mul P.dA (nd_mul (H.dV p hp) (H.dG p hp) le_rfl) (by norm_num))))
      (by rw [c1, card_erase_of_mem hp, H.card, six_card]; norm_num)
      (fun t ht => by
        have e1 := H.EX p hp t ht
        have e2 := H.EY p hp t ht
        have e3 := P.eq t ht
        have e4 : (C ρ * B).eval (s t : ℂ) = ρ * B.eval (s t : ℂ) := by rw [eval_mul, eval_C]
        rw [e4] at e3
        rw [eval_sub, eval_sub, eval_sub, eval_mul, eval_mul (p := B), eval_mul (p := B), eval_mul (p := (C ρ * B)), ← e1, e4]
        linear_combination (B.eval (s t : ℂ)) * (-e2) + (V p * G p).eval (s t : ℂ) * (-e3)
          + (n p).eval (s t : ℂ) * (-e3) + 0 * e1)
      (fun e he => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        obtain ⟨hi1, hi2⟩ := mem_erase.1 hi
        simp only [eval_sub, eval_mul, H.Gz p hp i hi2, H.nz p hp i hi2 hi1, H.mz p hp i hi2 hi1,
          mul_zero, sub_zero])
    have := congrArg (eval (z p)) hW
    simp only [eval_sub, eval_mul, eval_C, H.Gz p hp p hp, H.ne p hp, H.me p hp, mul_zero, sub_zero,
      eval_zero] at this
    have hBp : B.eval (z p) ≠ 0 := fun e => hB (H.pair_zero P hp (by rw [eval_mul, e, mul_zero])).2
    apply mul_left_cancel₀ hBp
    linear_combination this
  have hmn : ∀ p ∈ six, m p = C ρ * n p := by
    intro p hp
    obtain ⟨k, hk⟩ := hnm p hp
    have h1 := lead p hp
    rw [← H.me p hp, hk, eval_mul, eval_C, H.ne p hp] at h1
    rw [hk, ← mul_right_cancel₀ (H.ν0 p hp) h1]
  have hord : (S \ E).card ≥ 7 := by
    have h5 := card_sdiff_add_card_eq_card (show E ⊆ S from filter_subset _ _)
    rw [H.card] at h5; omega
  have hSE : ∀ t ∈ S \ E, t ∈ S ∧ r t = ρ := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_sdiff.1 ht
    exact ⟨h1, by by_contra h'; exact h2 (mem_filter.2 ⟨h1, h'⟩)⟩
  have hinjO : ∀ t ∈ S \ E, ∀ u ∈ S \ E, s t = s u → t = u := fun t ht u hu =>
    H.inj t (hSE t ht).1 u (hSE u hu).1
  have hQV : ∀ p ∈ six, Q p = C ρ * V p := by
    intro p hp
    refine sub_eq_zero.1 (vanish hinjO _ (n := 4) (nd_sub (H.dQ p hp)
      (nd_mul (m := 0) (natDegree_C _).le (H.dV p hp) (by norm_num))) (by omega) fun t ht => ?_)
    obtain ⟨h1, h2⟩ := hSE t ht
    have e1 := H.EX p hp t h1
    have e2 := H.EY p hp t h1
    rw [hmn p hp] at e2
    rw [h2] at e1 e2
    simp only [eval_mul, eval_C] at e1 e2
    apply mul_right_cancel₀ (H.Gs p hp t h1)
    simp only [eval_sub, eval_mul, eval_C]
    linear_combination e2 - e1
  -- the combination of degree twelve with thirteen zeros
  intro w hw hsum t ht
  obtain ⟨c1, c2⟩ := H.poles six Subset.rfl
  have i4 : (4 : ZMod 9) ∈ six := by decide
  have i7 : (7 : ZMod 9) ∈ six := by decide
  have hsE : ∀ x : ℂ, (w 1).eval x + (w 4).eval x + (w 7).eval x = 0 := by
    intro x; rw [← eval_add, ← eval_add, hsum, eval_zero]
  have hterm : ∀ p ∈ six, (w p * (n p - V p * G p)).natDegree ≤ 12 := fun p hp =>
    nd_mul (hw p hp).1 (nd_sub (H.dn p hp) (nd_mul (H.dV p hp) (H.dG p hp) le_rfl)) (by norm_num)
  have hW := vanish' hinjO (six.image z) (fun t ht => c2 t (hSE t ht).1)
    (w 1 * (n 1 - V 1 * G 1) + w 4 * (n 4 - V 4 * G 4) + w 7 * (n 7 - V 7 * G 7)) (n := 12)
    (nd_add (nd_add (hterm 1 one_six) (hterm 4 i4)) (hterm 7 i7))
    (by rw [c1, six_card]; omega)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hSE t ht
      have key : ∀ p ∈ six, ρ * ((n p).eval (s t : ℂ) - (V p * G p).eval (s t : ℂ)) = -h t := by
        intro p hp
        have e2 := H.EY p hp t h1
        rw [hmn p hp, h2, eval_mul, eval_C] at e2
        linear_combination e2
      apply mul_left_cancel₀ hρ
      rw [eval_add, eval_add, eval_mul, eval_mul (p := (w 4)), eval_mul (p := (w 7)), eval_sub, eval_sub, eval_sub]
      linear_combination (w 1).eval (s t : ℂ) * key 1 one_six + (w 4).eval (s t : ℂ) * key 4 i4
        + (w 7).eval (s t : ℂ) * key 7 i7 - h t * hsE (s t))
    (fun e he => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      have key : ∀ p ∈ six, (w p * (n p - V p * G p)).eval (z i) = 0 := by
        intro p hp
        rw [eval_mul, eval_sub, eval_mul, H.Gz p hp i hi, mul_zero, sub_zero]
        by_cases hip : i = p
        · rw [hip, (hw p hp).2, zero_mul]
        · rw [H.nz p hp i hi hip, mul_zero]
      rw [eval_add, eval_add, key 1 one_six, key 4 i4, key 7 i7]; ring)
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  have hneg : ∀ p ∈ six, (V p * G p).eval (s t : ℂ) = -(n p).eval (s t : ℂ) := by
    intro p hp
    have e1 := H.EX p hp t h1
    have e2 := H.EY p hp t h1
    rw [hmn p hp] at e2
    rw [hQV p hp] at e1
    simp only [eval_mul, eval_C] at e1 e2 ⊢
    apply mul_left_cancel₀ (sub_ne_zero.2 h2)
    linear_combination e1 - e2
  have := congrArg (eval (s t : ℂ)) hW
  rw [eval_add, eval_add, eval_mul, eval_mul (p := (w 4)), eval_mul (p := (w 7)), eval_sub, eval_sub, eval_sub,
    hneg 1 one_six, hneg 4 i4, hneg 7 i7, eval_zero] at this
  rw [eval_add, eval_add, eval_mul, eval_mul (p := (w 4)), eval_mul (p := (w 7))]
  linear_combination (1 / 2 : ℂ) * this

/-- **The cubic obstruction.** -/
lemma cubic_false (p0 p1 p2 l d : ℂ) (h0 : p0 ≠ 0) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hd : d ≠ 0)
    (hl : l * conj l = 1)
    (T0 T1 : Fin 4 → ℂ)
    (t0 : T0 0 = 0 ∧ T1 0 ≠ 0) (t1 : T1 1 = 0 ∧ T0 1 ≠ 0) (t2 : T0 2 + T1 2 = 0 ∧ T0 2 ≠ 0)
    (t3 : T0 3 ≠ 0 ∧ T1 3 ≠ 0 ∧ T0 3 + T1 3 ≠ 0)
    (hC : ∀ i, d * ((p1 * T0 i - l * p0 * T1 i)
          * (p0 ^ 2 * T1 i * (-T0 i - T1 i) + 2 * p1 * p2 * T0 i ^ 2)
        + (p2 * T1 i - l * p1 * (-T0 i - T1 i))
          * (p1 ^ 2 * (-T0 i - T1 i) * T0 i + 2 * p2 * p0 * T1 i ^ 2)
        + (p0 * (-T0 i - T1 i) - l * p2 * T0 i)
          * (p2 ^ 2 * T0 i * T1 i + 2 * p0 * p1 * (-T0 i - T1 i) ^ 2)) = 0) : False := by
  have hC' := fun i => (mul_eq_zero.1 (hC i)).resolve_left hd
  have g0 := hC' 0
  have g1 := hC' 1
  have g2 := hC' 2
  have g3 := hC' 3
  have e01 : l * p0 ^ 2 + 2 * l * p1 * p2 - 2 * p0 * p1 + 2 * p2 ^ 2 = 0 := by
    apply (mul_eq_zero.1 (?_ : (p0 * T1 0 ^ 3) * _ = 0)).resolve_left
      (mul_ne_zero h0 (pow_ne_zero 3 t0.2))
    rw [t0.1] at g0; linear_combination g0
  have e10 : 2 * l * p0 * p2 + l * p1 ^ 2 + 2 * p0 ^ 2 - 2 * p1 * p2 = 0 := by
    apply (mul_eq_zero.1 (?_ : (p1 * T0 1 ^ 3) * _ = 0)).resolve_left
      (mul_ne_zero h1 (pow_ne_zero 3 t1.2))
    rw [t1.1] at g1; linear_combination -g1
  have e11 : 2 * l * p0 * p1 + l * p2 ^ 2 - 2 * p0 * p2 + 2 * p1 ^ 2 = 0 := by
    apply (mul_eq_zero.1 (?_ : (p2 * T0 2 ^ 3) * _ = 0)).resolve_left
      (mul_ne_zero h2 (pow_ne_zero 3 t2.2))
    have : T1 2 = -T0 2 := by linear_combination t2.1
    rw [this] at g2; linear_combination g2
  have e3 : l * p0 ^ 3 - l * p1 ^ 3 - 7 * p0 ^ 2 * p1 - p0 * p2 ^ 2 - p1 ^ 2 * p2 = 0 := by
    obtain ⟨n0, n1, n2⟩ := t3
    generalize T0 3 = x at *
    generalize T1 3 = y at *
    apply (mul_eq_zero.1 (?_ : (x * y * (x + y)) * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero n0 n1) n2)
    linear_combination g3 + (x ^ 2 * y - y ^ 3) * p0 * e01 + (x ^ 3 + x ^ 2 * y) * p1 * e10
      + x ^ 2 * y * p2 * e11
  have h8 : l ^ 3 + 8 = 0 := by
    apply (mul_eq_zero.1 (?_ : (-18 * p0 ^ 4) * (l ^ 3 + 8) = 0)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 4 h0))
    linear_combination
      (-(-8 * (2 * p1 * p2 - p2 ^ 2 * l ^ 2 + 6 * p0 * p2 * l - 9 * p0 ^ 2))) * e10
      + (2 * (2 * p1 * p2 * l ^ 2 - 18 * p0 * p1 * l - 6 * p2 ^ 2 * l + 16 * p0 * p2 - 9 * l ^ 2 * p0 ^ 2)) * e01
      + (-(-8 * p2 * (3 * p2 + 2 * l ^ 2 * p0))) * e11 + (16 * p2) * e3
  have n1 : Complex.normSq l = 1 := by exact_mod_cast (Complex.mul_conj l).symm.trans hl
  have h3 : l ^ 3 = -8 := by linear_combination h8
  have := congrArg Complex.normSq h3
  rw [map_pow, n1] at this
  norm_num at this

end

end MaisO62
