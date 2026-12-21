import MaisO62.Small

/-!
# The quadratic argument on a tight joint component
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

/-- A real product without off-diagonal entries vanishes. -/
lemma fam_diag_zero {P Q : Fam} (Pn : ∀ t k, P t (-k) = conj (P t k)) (t : Fin 11)
    (P0 : P t 0 = 0) (h : ∀ k l, k ≠ l → P t k * Q t l = 0) : prods P Q t = 0 := by
  by_contra hne
  have : ∃ k l, P t k * Q t l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (by ext k l; simpa [prods, vecMulVec_apply] using hcon k l)
  obtain ⟨k, l, hkl⟩ := this
  have hxk := left_ne_zero_of_mul hkl
  have hyl := right_ne_zero_of_mul hkl
  by_cases e : k = l
  · subst e
    have k0 : k ≠ 0 := by rintro rfl; exact hxk P0
    have ne_neg : ∀ i : ZMod 9, i ≠ 0 → -i ≠ i := by decide
    have := h (-k) k (ne_neg k k0)
    rw [Pn] at this
    exact mul_ne_zero (by simpa using hxk) hyl this
  · exact hkl (h k l e)

lemma quad_facts : ∀ k ∈ six, 2 * k ∈ six ∧ 4 * k ∈ six ∧
    Js (2 * k) = {k, -k, 4 * k, -(4 * k)} ∧ k ≠ -k ∧ k ≠ 4 * k ∧ k ≠ -(4 * k) ∧ -k ≠ 4 * k ∧
    -k ≠ -(4 * k) ∧ 4 * k ≠ -(4 * k) ∧ 0 ∉ Js (2 * k) ∧ 2 * k ∉ Js (2 * k) ∧ 2 * k ≠ 0 := by decide

lemma sum_Js {k : ZMod 9} (hk : k ∈ six) (f : ZMod 9 → ℂ) (hf : ∀ l ∉ Js (2 * k), f l = 0) :
    ∑ l, f l = f k + f (-k) + f (4 * k) + f (-(4 * k)) := by
  obtain ⟨-, -, hJ, a1, a2, a3, a4, a5, a6, -⟩ := quad_facts k hk
  rw [← sum_subset (subset_univ (Js (2 * k))) fun l _ hl => hf l hl, hJ]
  rw [sum_insert (by simp [a1, a2, a3]), sum_insert (by simp [a4, a5]), sum_pair a6]
  ring

lemma quad_freq : ∀ k ∈ six, 2 * k - -k ∉ six ∧ 2 * k - 4 * k = -(2 * k) ∧
    2 * k - -(4 * k) ∉ six := by decide

/-- Where the coordinate at `±2k` vanishes, the square at `2k` is the square of the `k` entry. -/
lemma sq_cut {P : Fam} (Pn : ∀ t k, P t (-k) = conj (P t k)) (Po : ∀ t, ∀ k ∉ six, P t k = 0)
    {k : ZMod 9} (hk : k ∈ six) {t : Fin 11} (h0 : P t (2 * k) = 0) :
    sq P c t (2 * k) = P t k ^ 2 := by
  obtain ⟨-, -, hJ, -, -, -, -, -, -, -, -, k0⟩ := quad_facts k hk
  obtain ⟨b1, b2, b3⟩ := quad_freq k hk
  have hn : P t (-(2 * k)) = 0 := by rw [Pn, h0, map_zero]
  have hoff : ∀ l ∉ Js (2 * k), P t l = 0 := by
    intro l hl
    by_cases h6 : l ∈ six
    · rcases (Js_facts (2 * k) (quad_facts k hk).1).2.2.2.2 l h6 hl with rfl | rfl
      exacts [h0, hn]
    · exact Po t l h6
  rw [sq, ite_eq_right k0, h0, mul_zero, add_zero,
    sum_Js hk _ fun l hl => by rw [hoff l hl, zero_mul], Po t _ b1, b2, hn, Po t _ b3]
  have : 2 * k - k = k := by ring
  rw [this]; ring

/-- One half of the quadratic argument, for either ordering of the two inputs. -/
lemma quad_half {P Q : Fam} {k : ZMod 9} (hk : k ∈ six) (A : Finset (Fin 11))
    (Pn : ∀ t l, P t (-l) = conj (P t l)) (Qn : ∀ t l, Q t (-l) = conj (Q t l))
    (Po : ∀ t ∈ A, ∀ l ∉ Js (2 * k), P t l = 0) (Qo : ∀ t ∈ A, ∀ l ∉ Js (2 * k), Q t l = 0)
    (nz : ∀ t ∈ A, prods P Q t ≠ 0) (V : Submodule ℂ (ZMod 9 → ℂ))
    (tr : ∀ v ∈ V, ∀ w : ZMod 9 → ZMod 9 → ℂ,
      (∀ t ∈ A, ∑ a, ∑ b, w a b * (P t a * Q t b) = 0) → ∑ a, w a a * v a = 0)
    (hproj : ∀ a b : ℂ, ∃ v ∈ V, v k = a ∧ v (-k) = b)
    (hc : Conn ℂ (fam P Q) (A.disjSum (Js (2 * k))))
    (hr : rk ℂ (fam P Q) (A.disjSum (Js (2 * k))) ≤ 7)
    (hsq : ∀ d : Fin 11 ⊕ ZMod 9 → ℂ, ∑ a ∈ A.disjSum (Js (2 * k)), d a • fam P Q a = 0 →
      ∑ t ∈ A, d (Sum.inl t) * P t k ^ 2 = 0) :
    ∃ α β : ℂ, ∀ t ∈ A, P t k = α * Q t (4 * k) + β * Q t (-(4 * k)) := by
  classical
  obtain ⟨i6, j6, hJ, a1, a2, a3, a4, a5, a6, J0, iJ, -⟩ := quad_facts k hk
  obtain ⟨hJc, -⟩ := Js_facts (2 * k) i6
  set K := A.disjSum (Js (2 * k)) with hK
  set j := 4 * k with hj
  have kJ : k ∈ Js (2 * k) := by rw [hJ]; simp
  have nkJ : -k ∈ Js (2 * k) := by rw [hJ]; simp
  have Kr : K.toRight = Js (2 * k) := by ext; simp [K]
  have inK : ∀ l ∈ Js (2 * k), Sum.inr l ∈ K := fun l hl => by simp [K, hl]
  have ilK : ∀ t, Sum.inl t ∈ K ↔ t ∈ A := fun t => by simp [K]
  have hQ4 : 4 ≤ rk ℂ (ext Q) K := by
    have := card_le_rk Q K; rwa [Kr, hJc] at this
  have P0n : ∀ t, P t k = 0 → P t (-k) = 0 := fun t h => by rw [Pn, h, map_zero]
  let T := K.filter fun a => ext P a k = 0
  have hT : ∀ a, a ∈ T ↔ a ∈ K ∧ ext P a k = 0 := fun a => mem_filter
  have uT : ∀ l ∈ (Js (2 * k)).erase k, Sum.inr l ∈ T := by
    intro l hl
    obtain ⟨l1, l2⟩ := mem_erase.1 hl
    exact (hT _).2 ⟨inK l l2, by rw [ext_inr]; simp [Ne.symm l1]⟩
  have hTs : T ≠ K := by
    intro e
    have := ((hT _).1 (e ▸ inK k kJ)).2
    rw [ext_inr] at this; simp at this
  have hTc : 3 ≤ rk ℂ (ext P) T := by
    refine le_trans ?_ (card_le_rk P T)
    have : (Js (2 * k)).erase k ⊆ T.toRight := fun l hl => mem_toRight.2 (uT l hl)
    have := card_le_card this
    rw [card_erase_of_mem kJ, hJc] at this
    exact this
  have hPnz : ∀ a ∈ K, ext P a ≠ 0 := by
    intro a ha h0
    rcases a with t | l
    · apply nz t ((ilK t).1 ha)
      have : P t = 0 := h0
      ext a b; simp [prods, vecMulVec_apply, this]
    · have := congrFun h0 l
      simp [ext] at this
  obtain ⟨z, hz⟩ := hc.row k hPnz hT hTs (by
      change rk ℂ (fam P Q) K ≤ _; omega)
    (Sum.elim (fun t => P t k ^ 2) fun _ => 0) (by
      intro d hd
      rw [hK, sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
      exact hsq d hd)
    (by
      intro a ha
      have := ((hT a).1 ha).2
      rcases a with t | l
      · change P t k = 0 at this
        simp [this]
      · rfl)
  have zk : z k = 0 := by
    have := hz _ (inK k kJ)
    rw [ext_inr] at this
    simp only [Sum.elim_inr, ite_true, one_mul] at this
    rw [this]
    simp [dotProduct, ext, Pi.single_apply]
  have hS : ∀ t ∈ A, P t k ≠ 0 → P t k = Q t ⬝ᵥ z := fun t ht h0 => by
    have : P t k ^ 2 = P t k * (Q t ⬝ᵥ z) := hz _ ((ilK t).2 ht)
    exact mul_left_cancel₀ h0 (by rw [← this]; ring)
  let z' : ZMod 9 → ℂ := fun l => conj (z (-l))
  have hS' : ∀ t ∈ A, P t k ≠ 0 → P t (-k) = Q t ⬝ᵥ z' := fun t ht h0 => by
    rw [Pn, hS t ht h0, dot_star Qn]
  have bil : ∀ (m : ZMod 9) (u : ZMod 9 → ℂ) (t : Fin 11),
      ∑ a, ∑ b, (if a = m then u b else 0) * (P t a * Q t b) = P t m * (Q t ⬝ᵥ u) := by
    intro m u t
    rw [Finset.sum_eq_single m]
    · simp only [ite_true, dotProduct, mul_sum]; exact sum_congr rfl fun l _ => by ring
    · intro a _ ha; simp [ha]
    · simp
  have znk : z (-k) = 0 := by
    obtain ⟨v, hv, v1, v2⟩ := hproj 0 1
    have := tr v hv (fun a b => (if a = -k then z b else 0) - if a = k then z' b else 0) (by
      intro t ht
      simp only [sub_mul, sum_sub_distrib]
      rw [bil, bil]
      by_cases h0 : P t k = 0
      · rw [h0, P0n t h0]; ring
      · rw [← hS t ht h0, ← hS' t ht h0]; ring)
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, v1,
      v2] at this
    simpa using this
  have hdot : ∀ t ∈ A, ∀ u : ZMod 9 → ℂ, u k = 0 → u (-k) = 0 →
      Q t ⬝ᵥ u = u j * Q t j + u (-j) * Q t (-j) := by
    intro t ht u u1 u2
    rw [dotProduct, sum_Js hk _ fun l hl => by rw [Qo t ht l hl, zero_mul], u1, u2]; ring
  -- right factors away from `T` have rank four
  have hYS : 4 ≤ rk ℂ (ext Q) (K \ T) := by
    have mS : ∀ t ∈ A, P t k ≠ 0 → Sum.inl t ∈ K \ T := fun t ht h0 =>
      mem_sdiff.2 ⟨(ilK t).2 ht, fun h => h0 ((hT _).1 h).2⟩
    have mk : Sum.inr k ∈ K \ T := mem_sdiff.2 ⟨inK k kJ, fun e => by
      have := ((hT _).1 e).2
      rw [ext_inr] at this; simp at this⟩
    have hall : ∀ l ∈ Js (2 * k), (Pi.single l 1 : ZMod 9 → ℂ) ∈ sp ℂ (ext Q) (K \ T) := by
      intro l hl
      by_contra hn
      obtain ⟨φ, p0, hφ⟩ := Submodule.exists_le_ker_of_notMem hn
      let w : ZMod 9 → ℂ := fun l => φ (Pi.single l 1)
      have hw : ∀ t ∈ A, P t k ≠ 0 → Q t ⬝ᵥ w = 0 := by
        intro t ht h0
        have h1 : φ (Q t) = 0 := hφ (apply_mem_sp (f := ext Q) (mS t ht h0))
        rw [← h1]
        conv_rhs => rw [← univ_sum_single (Q t)]
        rw [map_sum, dotProduct]
        refine sum_congr rfl fun l _ => ?_
        have : (Pi.single l (Q t l) : ZMod 9 → ℂ) = Q t l • Pi.single l 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul, smul_eq_mul]
      have wk : w k = 0 := hφ (apply_mem_sp (f := ext Q) mk)
      have wnk : w (-k) = 0 := by
        obtain ⟨v, hv, v1, v2⟩ := hproj 0 1
        have := tr v hv (fun a b => if a = -k then w b else 0) (by
          intro t ht
          rw [bil]
          by_cases h0 : P t k = 0
          · rw [P0n t h0, zero_mul]
          · rw [hw t ht h0, mul_zero])
        simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, v2, mul_one] at this
        exact this
      have hw2 : ∀ t ∈ A, P t k ≠ 0 → w j * Q t j + w (-j) * Q t (-j) = 0 := fun t ht h0 => by
        rw [← hdot t ht w wk wnk, hw t ht h0]
      have wne : w j ≠ 0 ∨ w (-j) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply p0
        change w l = 0
        rw [hJ] at hl
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl
        exacts [wk, wnk, hcon.1, hcon.2]
      have z'k : z' k = 0 := by simp [z', znk]
      have z'nk : z' (-k) = 0 := by simp [z', zk]
      let a := z (-j) * w j - z j * w (-j)
      let b := z' (-j) * w j - z' j * w (-j)
      have prop : ∀ t ∈ A, b * P t k = a * P t (-k) := by
        intro t ht
        by_cases h0 : P t k = 0
        · rw [h0, P0n t h0]; ring
        have e1 := (hS t ht h0).trans (hdot t ht z zk znk)
        have e2 := (hS' t ht h0).trans (hdot t ht z' z'k z'nk)
        have e3 := hw2 t ht h0
        rw [e1, e2]
        simp only [a, b]
        rcases wne with hne | hne
        · apply mul_left_cancel₀ hne
          linear_combination (w j * (z' (-j) * z j - z (-j) * z' j)) * e3
        · apply mul_left_cancel₀ hne
          linear_combination (w (-j) * (z' (-j) * z j - z (-j) * z' j)) * e3
      have pw : ∀ m, ∀ t ∈ A, ∑ p, ∑ q, ((if p = k then (if q = m then b else 0) else 0)
          - (if p = -k then (if q = m then a else 0) else 0)) * (P t p * Q t q) = 0 := by
        intro m t ht
        simp only [sub_mul, sum_sub_distrib]
        rw [bil k (fun q => if q = m then b else 0), bil (-k) fun q => if q = m then a else 0]
        simp only [dotProduct, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        linear_combination Q t m * prop t ht
      have b0 : b = 0 := by
        obtain ⟨v, hv, v1, v2⟩ := hproj 1 0
        have := tr v hv _ (pw k)
        simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
          v1, v2] at this
        simpa using this
      have a0 : a = 0 := by
        obtain ⟨v, hv, v1, v2⟩ := hproj 0 1
        have := tr v hv _ (pw (-k))
        simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
          v1, v2] at this
        simpa using this
      have xall : ∀ t ∈ A, P t k = 0 := by
        intro t ht
        by_contra h0
        apply h0
        have e1 := (hS t ht h0).trans (hdot t ht z zk znk)
        have e3 := hw2 t ht h0
        rw [e1]
        rcases wne with hne | hne
        · apply mul_left_cancel₀ hne
          simp only [a] at a0
          linear_combination z j * e3 + Q t (-j) * a0
        · apply mul_left_cancel₀ hne
          simp only [a] at a0
          linear_combination z (-j) * e3 - Q t j * a0
      obtain ⟨v, hv, v1, v2⟩ := hproj 1 0
      have := tr v hv (fun p q => if p = k then (if q = k then 1 else 0) else 0) (by
        intro t ht
        rw [bil k fun q => if q = k then 1 else 0, xall t ht, zero_mul])
      simp [v1] at this
    have h1 : sp ℂ (fun l => (Pi.single l 1 : ZMod 9 → ℂ)) (Js (2 * k)) ≤ sp ℂ (ext Q) (K \ T) :=
      Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hall l hl)
    refine le_trans ?_ (Submodule.finrank_mono h1)
    have := card_le_rk Q ((Js (2 * k)).map ⟨Sum.inr, Sum.inr_injective⟩)
    have e1 : ((Js (2 * k)).map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 11 ⊕ ZMod 9)).toRight
        = Js (2 * k) := by ext l; simp
    have e2 : rk ℂ (ext Q) ((Js (2 * k)).map ⟨Sum.inr, Sum.inr_injective⟩)
        = finrank ℂ (sp ℂ (fun l => (Pi.single l 1 : ZMod 9 → ℂ)) (Js (2 * k))) := by
      unfold rk sp
      rw [coe_map, Set.image_image]; rfl
    rwa [e1, hJc, e2] at this
  have hTr : rk ℂ (fam P Q) T ≤ 3 := by
    have := rk_contract (u := ext P) (v := ext Q) k hT
    change rk ℂ (fam P Q) T + _ ≤ rk ℂ (fam P Q) K at this
    omega
  have hnT : ∀ t ∈ A, P t k ≠ 0 := by
    intro t ht h0
    apply nz t ht
    refine fam_diag_zero Pn t (Po t ht 0 J0) fun a b hab => ?_
    have h2 := rk_off (x := P) (y := Q) (T := T) (en a b) ((Js (2 * k)).erase k) uT (by
      intro l _
      rw [en_single]
      have : ¬ (l = a ∧ l = b) := fun e => hab (e.1.symm.trans e.2)
      simp [this])
    rw [card_erase_of_mem kJ, hJc] at h2
    by_contra hne
    have := rk_pos (K := ℂ) (f := fun x => en a b (fam P Q x))
      ((hT (Sum.inl t)).2 ⟨(ilK t).2 ht, h0⟩) hne
    omega
  exact ⟨z j, z (-j), fun t ht => (hS t ht (hnT t ht)).trans (hdot t ht z zk znk)⟩

/-- A tight joint component with enough diagonals contradicts the square rows. -/
theorem Core.quad (C : Core X Y Z c) {k : ZMod 9} (hk : k ∈ six)
    (hc : Conn ℂ (fam X Y) (joint X Z (2 * k))) (hr : rk ℂ (fam X Y) (joint X Z (2 * k)) ≤ 7)
    (hdim : 3 ≤ finrank ℂ (AnnM Z (supp X (2 * k))))
    (hproj : ∀ a b : ℂ, ∃ v ∈ AnnM Z (supp X (2 * k)), v k = a ∧ v (-k) = b) : False := by
  have T := C.tri
  obtain ⟨i6, j6, hJ, a1, a2, a3, a4, a5, a6, J0, iJ, -⟩ := quad_facts k hk
  obtain ⟨hJc, hJs, -, niJ, hJ5⟩ := Js_facts (2 * k) i6
  obtain ⟨b1, b2, b3⟩ := T.joint_bound i6 hc
  have Xo : ∀ t ∈ act X Z (2 * k), ∀ l ∉ Js (2 * k), X t l = 0 := fun t ht l hl =>
    pure_of_rk X (joint X Z (2 * k)) (by rw [joint_right, hJc]; omega) (by simpa)
      (by rwa [joint_right])
  have Yo : ∀ t ∈ act X Z (2 * k), ∀ l ∉ Js (2 * k), Y t l = 0 := fun t ht l hl =>
    pure_of_rk Y (joint X Z (2 * k)) (by rw [joint_right, hJc]; omega) (by simpa)
      (by rwa [joint_right])
  have hsq : ∀ (P : Fam), (∀ t k, P t (-k) = conj (P t k)) → (∀ t, ∀ k ∉ six, P t k = 0) →
      (∀ t ∈ act X Z (2 * k), P t (2 * k) = 0) → (∀ m l, ∑ t, Z t m * sq P c t l = 0) →
      ∀ d : Fin 11 ⊕ ZMod 9 → ℂ, ∑ a ∈ joint X Z (2 * k), d a • fam X Y a = 0 →
        ∑ t ∈ act X Z (2 * k), d (Sum.inl t) * P t k ^ 2 = 0 := by
    intro P Pn Po P0 Ps d hd
    obtain ⟨u1, u2⟩ := T.rel_joint i6 d hd
    set u := res (Js (2 * k)) fun k => d (Sum.inr k)
    have : ∑ t, (Z t ⬝ᵥ u) * sq P c t (2 * k) = 0 := by
      simp only [dotProduct, sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun m _ => ?_
      rw [sum_congr rfl fun t _ => (by ring : Z t m * u m * sq P c t (2 * k)
        = u m * (Z t m * sq P c t (2 * k))), ← mul_sum, Ps, mul_zero]
    rw [← neg_eq_zero, ← this, ← sum_neg_distrib,
      ← sum_subset (subset_univ (act X Z (2 * k))) fun t _ ht => by rw [act_zero ht u1, zero_mul]]
    exact sum_congr rfl fun t ht => by rw [u2 t ht, sq_cut Pn Po hk (P0 t ht)]; ring
  have nz : ∀ t ∈ act X Z (2 * k), prods X Y t ≠ 0 := fun t _ => T.nz t
  obtain ⟨α, β, h1⟩ := quad_half hk _ T.Xn T.Yn Xo Yo nz _
    (fun v hv w hw => T.transfer hv w hw) hproj hc hr
    (hsq X T.Xn T.Xo (fun t ht => (mem_act.1 ht).1) C.sqX)
  obtain ⟨α', β', h2⟩ := quad_half hk _ T.Yn T.Xn Yo Xo (fun t ht h0 => nz t ht (by
      have := sum_transpose_eq_zero {t} (fun _ => 1) Y X
      simp only [sum_singleton, one_smul] at this
      exact this.2 h0)) _
    (fun v hv w hw => by
      have := T.transfer hv (fun a b => w b a) (by
        intro t ht
        rw [sum_comm, ← hw t ht]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring)
      exact this)
    hproj hc.swap (by
      have := rk_transpose (act X Z (2 * k) |>.disjSum (Js (2 * k))) (ext X) (ext Y)
      change rk ℂ (prods (ext Y) (ext X)) _ ≤ 7
      rw [this]; exact hr)
    (fun d hd => hsq Y T.Yn T.Yo (fun t ht => Yo t ht _ iJ) C.sqY d
      ((sum_transpose_eq_zero _ _ _ _).1 hd))
  set j := 4 * k with hj
  -- the two product formulas bound the space of diagonals
  have bil2 : ∀ (p q r s : ℂ) (m : ZMod 9) (t : Fin 11),
      ∑ a, ∑ b, ((if a = m ∧ b = m then 1 else 0)
        - ((if a = j then r else 0) + (if a = -j then s else 0))
          * ((if b = j then p else 0) + (if b = -j then q else 0))) * (X t a * Y t b)
        = X t m * Y t m - (r * X t j + s * X t (-j)) * (p * Y t j + q * Y t (-j)) := by
    intro p q r s m t
    simp only [sub_mul, sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single m, Finset.sum_eq_single m]
      · simp
      · intro l _ hl; simp [hl]
      · simp
      · intro a _ ha; exact sum_eq_zero fun l _ => by simp [ha]
      · simp
    · have e1 : ∀ a b, ((if a = j then r else 0) + (if a = -j then s else 0))
          * ((if b = j then p else 0) + (if b = -j then q else 0)) * (X t a * Y t b)
          = (((if a = j then r else 0) + (if a = -j then s else 0)) * X t a)
            * (((if b = j then p else 0) + (if b = -j then q else 0)) * Y t b) := by
        intro a b; ring
      simp only [e1, ← mul_sum, ← sum_mul]
      congr 1 <;> simp [add_mul, sum_add_distrib]
  have trc : ∀ (p q r s : ℂ) (m : ZMod 9), m ≠ j → m ≠ -j →
      (∀ t ∈ act X Z (2 * k), X t m * Y t m
        = (r * X t j + s * X t (-j)) * (p * Y t j + q * Y t (-j))) →
      ∀ v ∈ AnnM Z (supp X (2 * k)), v m = r * p * v j + s * q * v (-j) := by
    intro p q r s m _ _ h v hv
    have := T.transfer hv _ (fun t ht => by rw [bil2 p q r s m t, h t ht, sub_self])
    have e : ∑ a, ((if a = m ∧ a = m then 1 else 0)
        - ((if a = j then r else 0) + (if a = -j then s else 0))
          * ((if a = j then p else 0) + (if a = -j then q else 0))) * v a
        = v m - (r * p * v j + s * q * v (-j)) := by
      simp only [sub_mul, sum_sub_distrib, and_self]
      congr 1
      · simp
      · rw [← sum_subset (subset_univ {j, -j}) (by
          intro a _ ha
          simp only [mem_insert, mem_singleton, not_or] at ha
          simp [ha.1, ha.2]), sum_pair a6]
        simp [a6, Ne.symm a6]
    rw [e] at this
    exact sub_eq_zero.1 this
  have f1 := trc α β α' β' k a2 a3 fun t ht => by rw [h1 t ht, h2 t ht]; ring
  have f2 := trc (conj β) (conj α) (conj β') (conj α') (-k) a4 a5 fun t ht => by
    have e1 := congrArg conj (h1 t ht)
    have e2 := congrArg conj (h2 t ht)
    simp only [map_add, map_mul, ← T.Xn, ← T.Yn, neg_neg] at e1 e2
    rw [e1, e2]; ring
  let g : (ZMod 9 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi ![LinearMap.proj j, LinearMap.proj (-j)]
  obtain ⟨v, hv, v0, hg⟩ := exists_kill (AnnM Z (supp X (2 * k))) g (by omega)
  have g0 : v j = 0 := congrFun hg 0
  have g1 : v (-j) = 0 := congrFun hg 1
  apply v0
  have h3 := ann_Js T i6 hv
  funext l
  rw [← h3]
  by_cases hl : l ∈ Js (2 * k)
  · simp only [res, hl, ite_true]
    rw [hJ] at hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · rw [f1 v hv, g0, g1]; simp
    · rw [f2 v hv, g0, g1]; simp
    · exact g0
    · exact g1
  · simp [res, hl]

end

end MaisO62
