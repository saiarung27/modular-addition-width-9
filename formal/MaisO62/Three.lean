import MaisO62.Six

/-!
# Minimum support three is impossible
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

lemma three_freq : ∀ k ∈ six, -(3 * k) ∉ six ∧ -(3 * k) - k = -(4 * k) ∧ -(3 * k) - -k = -(2 * k) ∧
    -(3 * k) - 4 * k = 2 * k ∧ -(3 * k) - -(4 * k) = k ∧ -(3 * k) ≠ 0 ∧
    (∀ l ∈ six, l = k ∨ l = -k ∨ l = 4 * k ∨ l = -(4 * k) ∨ l = 2 * k ∨ l = -(2 * k)) ∧
    2 * k ≠ k ∧ 2 * k ≠ -k ∧ 2 * k ≠ 4 * k ∧ 2 * k ≠ -(4 * k) ∧ 2 * k ≠ -(2 * k) ∧
    -(2 * k) ≠ k ∧ -(2 * k) ≠ -k ∧ -(2 * k) ≠ 4 * k ∧ -(2 * k) ≠ -(4 * k) := by decide

lemma sq_cross {P : Fam} (Pn : ∀ t k, P t (-k) = conj (P t k)) (Po : ∀ t, ∀ k ∉ six, P t k = 0)
    {k : ZMod 9} (hk : k ∈ six) {t : Fin 11} (h0 : P t (2 * k) = 0) :
    sq P c t (-(3 * k)) = 2 * (P t k * P t (-(4 * k))) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := three_freq k hk
  have hn : P t (-(2 * k)) = 0 := by rw [Pn, h0, map_zero]
  have hoff : ∀ l ∉ Js (2 * k), P t l = 0 := by
    intro l hl
    by_cases h6 : l ∈ six
    · rcases (Js_facts (2 * k) (quad_facts k hk).1).2.2.2.2 l h6 hl with rfl | rfl
      exacts [h0, hn]
    · exact Po t l h6
  rw [sq, ite_eq_right b6, Po t _ b1, mul_zero, add_zero,
    sum_Js hk _ fun l hl => by rw [hoff l hl, zero_mul], b2, b3, b4, b5, hn, h0]
  ring

/-- Minimum support three is impossible. -/
theorem Core.no_three (C : Core X Y Z c) {k : ZMod 9} (hk : k ∈ six)
    (h3 : (supp X (2 * k)).card = 3) : False := by
  classical
  have T := C.tri
  obtain ⟨i6, j6, hJ, a1, a2, a3, a4, a5, a6, J0, iJ, -⟩ := quad_facts k hk
  obtain ⟨-, -, -, -, -, -, h6lab, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := three_freq k hk
  obtain ⟨hJc, hJs, -, niJ, hJ5⟩ := Js_facts (2 * k) i6
  set i := 2 * k with hi
  set j := 4 * k with hj
  have hcount := T.count i6
  have r1 := T.two_le i6
  have r2 := T.swap23.two_le i6
  have dZ := finrank_ann T.Zo (supp X i)
  have hd : 4 ≤ finrank ℂ (AnnM Z (supp X i)) := by omega
  have hc := T.conn_whole i6 (n := 5) hd (fun k hk => C.out_five hk) (by omega)
  obtain ⟨b1, b2, b3⟩ := T.joint_bound i6 hc
  obtain ⟨r3, r4⟩ := T.joint_rank i6
  have hone : ∀ l ∈ Js i, ee l ∈ AnnM Z (supp X i) := fun l hl => T.on_one i6 hd hl
  have kJ : k ∈ Js i := by rw [hJ]; simp
  have nkJ : -k ∈ Js i := by rw [hJ]; simp
  have jJ : j ∈ Js i := by rw [hJ]; simp
  have njJ : -j ∈ Js i := by rw [hJ]; simp
  -- a tight component is excluded by the quadratic argument
  have hr8 : 8 ≤ rk ℂ (fam X Y) (joint X Z i) := by
    by_contra hlt
    refine C.quad hk hc (Nat.le_of_lt_succ (not_le.1 hlt)) (le_trans (by norm_num) hd) fun a b => ?_
    refine ⟨a • ee k + b • ee (-k), Submodule.add_mem _
      (Submodule.smul_mem _ _ (hone k kJ)) (Submodule.smul_mem _ _ (hone _ nkJ)), ?_, ?_⟩
    · simp [Pi.single_apply, a1]
    · simp [Pi.single_apply, Ne.symm a1]
  set A := act X Z i with hA
  have hall : ∀ t, X t i = 0 → t ∈ A := by
    intro t ht
    by_contra hn
    have := r4 ⟨t, ht, hn⟩
    omega
  have Xi : ∀ t ∈ A, X t i = 0 := fun t ht => (mem_act.1 ht).1
  have Xni : ∀ t ∈ A, X t (-i) = 0 := fun t ht => by rw [T.Xn, Xi t ht, map_zero]
  have pY : ∀ t ∈ supp X i, ∀ l, l ≠ i → l ≠ -i → Y t l = 0 := fun t ht l a b =>
    T.pure_two i6 (by omega) ht a b
  -- the sixth right direction occurs away from the support
  obtain ⟨t1, ht1, hy1⟩ : ∃ t ∈ A, Y t i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ t ∈ A, Z t i = 0 := by
      intro t ht
      have h1 : ∑ s, (if s ∈ A then Z s i else 0) • prods X Y s = 0 := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
          Matrix.zero_apply]
        by_cases hb : b = i ∨ b = -i
        · refine sum_eq_zero fun s _ => ?_
          by_cases hs : s ∈ A
          · have : Y s b = 0 := by
              rcases hb with rfl | rfl
              · exact hcon s hs
              · rw [T.Yn, hcon s hs, map_zero]
            rw [this]; ring
          · simp [hs]
        · rw [not_or] at hb
          have h2 := T.tens a b i
          have : ¬ (a = b ∧ b = i ∧ a ∈ six) := fun e => hb.1 e.2.1
          rw [ite_eq_right this] at h2
          rw [← h2]
          refine sum_congr rfl fun s _ => ?_
          by_cases hs : s ∈ A
          · simp only [hs, ite_true]; ring
          · have : s ∈ supp X i := mem_supp.2 fun e => hs (hall s e)
            rw [pY s this b hb.1 hb.2]; ring
      have := congrFun (T.li _ h1) t
      simpa [ht] using this
    have hsub : supp Z i ⊆ supp X i := by
      intro t ht
      rw [mem_supp]; intro h0
      exact (mem_supp.1 ht) (hz t (hall t h0))
    have := card_le_card hsub
    have := C.out_five i6
    omega
  -- the right factors at `±i` have one direction on `A`
  have units_mem : ∀ l ∈ Js i, ee l ∈ sp ℂ (ext Y) (joint X Z i) := fun l hl =>
    apply_mem_sp (f := ext Y) (a := Sum.inr l) (by simpa)
  have hYle : rk ℂ (ext Y) (joint X Z i) ≤ 5 := by omega
  set ω := Y t1 (-i) / Y t1 i with hω
  have hYω : ∀ t ∈ A, Y t (-i) = ω * Y t i := by
    intro t ht
    by_contra hne
    have hcr : Y t (-i) * Y t1 i - Y t i * Y t1 (-i) ≠ 0 := by
      intro e; apply hne; rw [hω]; field_simp; linear_combination e
    have hli : LinearIndependent ℂ ![ee k, ee (-k), ee j, ee (-j), Y t1, Y t] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_six] at hg
      have ev : ∀ l, g 0 * ee k l + g 1 * ee (-k) l + g 2 * ee j l + g 3 * ee (-j) l
          + g 4 * Y t1 l + g 5 * Y t l = 0 := fun l => congrFun hg l
      have e1 := ev i
      have e2 := ev (-i)
      simp only [Pi.single_apply, c1, c2, c3, c4, c6, c7, c8, c9, ite_false, mul_zero,
        zero_add] at e1 e2
      have g5 : g 5 = 0 := by
        apply (mul_eq_zero.1 (?_ : g 5 * _ = 0)).resolve_right hcr
        linear_combination Y t1 i * e2 - Y t1 (-i) * e1
      have g4 : g 4 = 0 := by
        rw [g5, zero_mul, add_zero] at e1
        exact (mul_eq_zero.1 e1).resolve_right hy1
      have g0 : g 0 = 0 := by simpa [Pi.single_apply, a1, a2, a3, g4, g5] using ev k
      have g1 : g 1 = 0 := by
        simpa [Pi.single_apply, Ne.symm a1, a4, a5, g4, g5] using ev (-k)
      have g2 : g 2 = 0 := by
        simpa [Pi.single_apply, Ne.symm a2, Ne.symm a4, a6, g4, g5] using ev j
      have g3 : g 3 = 0 := by
        simpa [Pi.single_apply, Ne.symm a3, Ne.symm a5, Ne.symm a6, g4, g5] using ev (-j)
      intro a; fin_cases a
      exacts [g0, g1, g2, g3, g4, g5]
    have h1 := finrank_span_eq_card hli
    rw [Fintype.card_fin] at h1
    have h2 : Submodule.span ℂ (Set.range ![ee k, ee (-k), ee j, ee (-j), Y t1, Y t])
        ≤ sp ℂ (ext Y) (joint X Z i) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      fin_cases a
      exacts [units_mem k kJ, units_mem _ nkJ, units_mem j jJ, units_mem _ njJ,
        apply_mem_sp (f := ext Y) (a := Sum.inl t1) (by simpa),
        apply_mem_sp (f := ext Y) (a := Sum.inl t) (by simpa)]
    have := Submodule.finrank_mono h2
    rw [h1] at this
    unfold rk at hYle
    omega
  have ω0 : ω ≠ 0 := div_ne_zero (by rw [T.Yn]; simpa using hy1) hy1
  have hD : ∀ t ∈ A, ∀ v : ZMod 9 → ℂ, Y t ⬝ᵥ v = Y t k * v k + Y t (-k) * v (-k) + Y t j * v j
      + Y t (-j) * v (-j) + Y t i * (v i + ω * v (-i)) := by
    intro t ht v
    rw [dotProduct, ← sum_subset (subset_univ ({k, -k, j, -j, i, -i} : Finset (ZMod 9)))
      fun l _ hl => by
        have : l ∉ six := by
          intro h6
          apply hl
          simp only [mem_insert, mem_singleton]
          exact h6lab l h6
        rw [T.Yo t l this, zero_mul]]
    rw [sum_insert (by simp [a1, a2, a3, Ne.symm c1, Ne.symm c6]),
      sum_insert (by simp [a4, a5, Ne.symm c2, Ne.symm c7]),
      sum_insert (by simp [a6, Ne.symm c3, Ne.symm c8]),
      sum_insert (by simp [Ne.symm c4, Ne.symm c9]), sum_pair c5, hYω t ht]
    ring
  -- bilinear identities on `A` vanish on the exterior diagonal
  have kill : ∀ u : ZMod 9 → ZMod 9 → ℂ, (∀ t ∈ A, ∑ m, X t m * (Y t ⬝ᵥ u m) = 0) →
      ∀ l ∈ Js i, u l l = 0 := by
    intro u hu l hl
    have := T.transfer (hone l hl) u (by
      intro t ht
      rw [← hu t ht]
      refine sum_congr rfl fun m _ => ?_
      rw [dotProduct, mul_sum]; exact sum_congr rfl fun b _ => by ring)
    simpa [Pi.single_apply] using this
  have kill3 : ∀ (a b d : ZMod 9) (va vb vd : ZMod 9 → ℂ), a ≠ b → a ≠ d → b ≠ d →
      (∀ t ∈ A, X t a * (Y t ⬝ᵥ va) + X t b * (Y t ⬝ᵥ vb) + X t d * (Y t ⬝ᵥ vd) = 0) →
      (a ∈ Js i → va a = 0) ∧ (b ∈ Js i → vb b = 0) ∧ (d ∈ Js i → vd d = 0) := by
    intro a b d va vb vd hab had hbd h
    have := kill (fun m => if m = a then va else if m = b then vb else if m = d then vd else 0) (by
      intro t ht
      rw [← h t ht, ← sum_subset (subset_univ ({a, b, d} : Finset (ZMod 9))) (by
        intro m _ hm
        simp only [mem_insert, mem_singleton, not_or] at hm
        simp [hm.1, hm.2.1, hm.2.2]),
        sum_insert (by simp [hab, had]), sum_pair hbd]
      simp [Ne.symm hab, Ne.symm had, Ne.symm hbd, add_assoc])
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simpa using this a h
    · simpa [Ne.symm hab] using this b h
    · simpa [Ne.symm had, Ne.symm hbd] using this d h
  have kill2 : ∀ (a b : ZMod 9) (va vb : ZMod 9 → ℂ), a ≠ b →
      (∀ t ∈ A, X t a * (Y t ⬝ᵥ va) + X t b * (Y t ⬝ᵥ vb) = 0) →
      (a ∈ Js i → va a = 0) ∧ (b ∈ Js i → vb b = 0) := by
    intro a b va vb hab h
    have := kill (fun m => if m = a then va else if m = b then vb else 0) (by
      intro t ht
      rw [← h t ht, ← sum_subset (subset_univ ({a, b} : Finset (ZMod 9))) (by
        intro m _ hm
        simp only [mem_insert, mem_singleton, not_or] at hm
        simp [hm.1, hm.2]), sum_pair hab]
      simp [Ne.symm hab])
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa using this a h
    · simpa [Ne.symm hab] using this b h
  have indepX : ∀ p q : ℂ, (∀ t ∈ A, p * X t k + q * X t (-k) = 0) → p = 0 ∧ q = 0 := by
    intro p q h
    have h1 := kill2 k (-k) (p • ee k) (q • ee k) a1 (fun t ht => by
      simp only [dotProduct_smul, dot_ee, smul_eq_mul]
      linear_combination Y t k * h t ht)
    have h2 := kill2 k (-k) (p • ee (-k)) (q • ee (-k)) a1 (fun t ht => by
      simp only [dotProduct_smul, dot_ee, smul_eq_mul]
      linear_combination Y t (-k) * h t ht)
    exact ⟨by simpa using h1.1 kJ, by simpa using h2.2 nkJ⟩
  -- the two square rows
  let Kt := (joint X Z i).filter fun a => ext X a k = 0
  have hKt : ∀ a, a ∈ Kt ↔ a ∈ joint X Z i ∧ ext X a k = 0 := fun a => mem_filter
  have uT : ∀ l ∈ (Js i).erase k, Sum.inr l ∈ Kt := by
    intro l hl
    obtain ⟨l1, l2⟩ := mem_erase.1 hl
    exact (hKt _).2 ⟨by simpa, by rw [ext_inr]; simp [Ne.symm l1]⟩
  have mk : Sum.inr k ∈ joint X Z i \ Kt := mem_sdiff.2 ⟨by simpa, fun e => by
    have := ((hKt _).1 e).2
    rw [ext_inr] at this; simp at this⟩
  have hTs : Kt ≠ joint X Z i := fun e => (mem_sdiff.1 mk).2 (by rw [e]; exact (mem_sdiff.1 mk).1)
  have hTc : 3 ≤ rk ℂ (ext X) Kt := by
    refine le_trans ?_ (card_le_rk X Kt)
    have : (Js i).erase k ⊆ Kt.toRight := fun l hl => mem_toRight.2 (uT l hl)
    have := card_le_card this
    rw [card_erase_of_mem kJ, hJc] at this
    exact this
  have hY5 : 5 ≤ rk ℂ (ext Y) (joint X Z i) := by
    have hli : LinearIndependent ℂ ![ee k, ee (-k), ee j, ee (-j), Y t1] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_five] at hg
      have ev : ∀ l, g 0 * ee k l + g 1 * ee (-k) l + g 2 * ee j l + g 3 * ee (-j) l
          + g 4 * Y t1 l = 0 := fun l => congrFun hg l
      have e1 := ev i
      simp only [Pi.single_apply, c1, c2, c3, c4, ite_false, mul_zero, zero_add] at e1
      have g4 : g 4 = 0 := (mul_eq_zero.1 e1).resolve_right hy1
      have g0 : g 0 = 0 := by simpa [Pi.single_apply, a1, a2, a3, g4] using ev k
      have g1 : g 1 = 0 := by simpa [Pi.single_apply, Ne.symm a1, a4, a5, g4] using ev (-k)
      have g2 : g 2 = 0 := by
        simpa [Pi.single_apply, Ne.symm a2, Ne.symm a4, a6, g4] using ev j
      have g3 : g 3 = 0 := by
        simpa [Pi.single_apply, Ne.symm a3, Ne.symm a5, Ne.symm a6, g4] using ev (-j)
      intro a; fin_cases a
      exacts [g0, g1, g2, g3, g4]
    have h1 := finrank_span_eq_card hli
    rw [Fintype.card_fin] at h1
    refine h1.symm.le.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩
    fin_cases a
    exacts [units_mem k kJ, units_mem _ nkJ, units_mem j jJ, units_mem _ njJ,
      apply_mem_sp (f := ext Y) (a := Sum.inl t1) (by simpa)]
  have hrow : ∀ r : Fin 11 → ℂ, (∀ t ∈ A, X t k = 0 → r t = 0) →
      (∀ f : ZMod 9, (∀ t ∈ A, r t = sq X c t f) → ∃ z : ZMod 9 → ℂ, z k = 0 ∧
        ∀ t ∈ A, r t = X t k * (Y t ⬝ᵥ z)) := by
    intro r h0 f hf
    obtain ⟨z, hz⟩ := hc.row k (fun a _ h => by
        rcases a with t | l
        · exact T.Xnz t h
        · have := congrFun h l
          simp [ext] at this) hKt hTs (by
        change rk ℂ (fam X Y) (joint X Z i) ≤ _; omega)
      (Sum.elim r fun _ => 0) (by
        intro d hd
        obtain ⟨u1, u2⟩ := T.rel_joint i6 d hd
        set u := res (Js i) fun k => d (Sum.inr k)
        rw [sum_split, joint_left, joint_right]
        simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
        have : ∑ t, (Z t ⬝ᵥ u) * sq X c t f = 0 := by
          simp only [dotProduct, sum_mul]
          rw [sum_comm]
          refine sum_eq_zero fun m _ => ?_
          rw [sum_congr rfl fun t _ => (by ring : Z t m * u m * sq X c t f
            = u m * (Z t m * sq X c t f)), ← mul_sum, C.sqX, mul_zero]
        rw [← neg_eq_zero, ← this, ← sum_neg_distrib,
          ← sum_subset (subset_univ (act X Z i)) fun t _ ht => by rw [act_zero ht u1, zero_mul]]
        exact sum_congr rfl fun t ht => by rw [u2 t ht, hf t ht]; ring)
      (by
        intro a ha
        obtain ⟨h1, h2⟩ := (hKt a).1 ha
        rcases a with t | l
        · exact h0 t (by simpa using h1) h2
        · rfl)
    refine ⟨z, ?_, fun t ht => hz (Sum.inl t) (by simpa)⟩
    have := hz (Sum.inr k) (by simpa)
    rw [ext_inr] at this
    simp only [Sum.elim_inr, ite_true, one_mul] at this
    rw [this]
    simp [dotProduct, ext, Pi.single_apply]
  obtain ⟨z, zk, hz⟩ := hrow (fun t => X t k ^ 2) (fun t _ h => by simp [h]) (2 * k)
    fun t ht => (sq_cut T.Xn T.Xo hk (Xi t ht)).symm
  obtain ⟨w, wk, hw⟩ := hrow (fun t => 2 * (X t k * X t (-j))) (fun t _ h => by simp [h]) (-(3 * k))
    fun t ht => (sq_cross T.Xn T.Xo hk (Xi t ht)).symm
  have X0n : ∀ t, X t k = 0 → X t (-k) = 0 := fun t h => by rw [T.Xn, h, map_zero]
  have hxz : ∀ t ∈ A, X t k ≠ 0 → X t k = Y t ⬝ᵥ z := fun t ht h0 =>
    mul_left_cancel₀ h0 (by rw [← hz t ht]; ring)
  have hxw : ∀ t ∈ A, X t k ≠ 0 → 2 * X t (-j) = Y t ⬝ᵥ w := fun t ht h0 =>
    mul_left_cancel₀ h0 (by rw [← hw t ht]; ring)
  let z' : ZMod 9 → ℂ := fun l => conj (z (-l))
  have hxz' : ∀ t ∈ A, X t k ≠ 0 → X t (-k) = Y t ⬝ᵥ z' := fun t ht h0 => by
    rw [T.Xn, hxz t ht h0, dot_star T.Yn]
  have znk : z (-k) = 0 := by
    have := kill2 (-k) k z (-z') (Ne.symm a1) (fun t ht => by
      rw [dotProduct_neg]
      by_cases h0 : X t k = 0
      · rw [h0, X0n t h0]; ring
      · rw [← hxz t ht h0, ← hxz' t ht h0]; ring)
    exact this.1 nkJ
  have z'k : z' k = 0 := by simp [z', znk]
  have z'nk : z' (-k) = 0 := by simp [z', zk]
  obtain ⟨tu, htu, hxu⟩ : ∃ t ∈ A, X t k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := indepX 1 0 fun t ht => by rw [hcon t ht]; ring
    exact one_ne_zero this.1
  by_cases hW : ∀ t ∈ A, X t k ≠ 0
  · -- the coordinate at `k` never vanishes on `A`
    have e1 := kill2 (-j) k (2 • z) (-w) (Ne.symm a3) (fun t ht => by
      rw [dotProduct_neg, ← hxw t ht (hW t ht), dotProduct_smul, ← hxz t ht (hW t ht)]
      simp only [nsmul_eq_mul]; push_cast; ring)
    have e2 := kill2 (-j) (-k) (2 • z') (-w) (Ne.symm a5) (fun t ht => by
      rw [dotProduct_neg, ← hxw t ht (hW t ht), dotProduct_smul, ← hxz' t ht (hW t ht)]
      simp only [nsmul_eq_mul]; push_cast; ring)
    have znj : z (-j) = 0 := by simpa using e1.1 njJ
    have zj : z j = 0 := by simpa [z'] using e2.1 njJ
    have z'j : z' j = 0 := by simp [z', znj]
    have z'nj : z' (-j) = 0 := by simp [z', zj]
    have := indepX (z' i + ω * z' (-i)) (-(z i + ω * z (-i))) (fun t ht => by
      rw [hxz t ht (hW t ht), hxz' t ht (hW t ht), hD t ht, hD t ht, zk, znk, zj, znj, z'k, z'nk,
        z'j, z'nj]; ring)
    apply hW tu htu
    rw [hxz tu htu hxu, hD tu htu, zk, znk, zj, znj, neg_eq_zero.1 this.2]; ring
  · push Not at hW
    obtain ⟨tw, htw, hxw0⟩ := hW
    -- rank of the right factors where the coordinate is nonzero
    have mU : ∀ t ∈ A, X t k ≠ 0 → Sum.inl t ∈ joint X Z i \ Kt := fun t ht h0 =>
      mem_sdiff.2 ⟨by simpa, fun h => h0 ((hKt _).1 h).2⟩
    have mW : ∀ t ∈ A, X t k = 0 → Sum.inl t ∈ Kt := fun t ht h0 => (hKt _).2 ⟨by simpa, h0⟩
    have hcon := rk_contract (u := ext X) (v := ext Y) k hKt
    change rk ℂ (fam X Y) Kt + _ ≤ rk ℂ (fam X Y) (joint X Z i) at hcon
    have hnk : ee (-k) ∈ sp ℂ (ext Y) (joint X Z i \ Kt) := by
      have : ee (-k) = ∑ t ∈ A, ((Z t ⬝ᵥ ee (-k)) * X t (-k)) • Y t := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sum_subset (subset_univ A) fun t _ ht => by rw [act_zero ht (hone _ nkJ)]; ring]
        have := T.comb (ee (-k)) (-k) l
        rw [sum_congr rfl fun t _ => by rw [mul_assoc], this]
        by_cases e : -k = l
        · subst e; simp [six_neg k hk]
        · simp [e, Ne.symm e]
      rw [this]
      refine Submodule.sum_mem _ fun t ht => ?_
      by_cases h0 : X t k = 0
      · rw [X0n t h0, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (apply_mem_sp (f := ext Y) (mU t ht h0))
    have hk0 : ee k ∈ sp ℂ (ext Y) (joint X Z i \ Kt) := apply_mem_sp (f := ext Y) mk
    obtain ⟨s1, hs1, s2, hs2, hx1, hx2, hcr⟩ : ∃ s1 ∈ A, ∃ s2 ∈ A, X s1 k ≠ 0 ∧ X s2 k ≠ 0 ∧
        X s1 k * X s2 (-k) - X s1 (-k) * X s2 k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := indepX (X tu (-k)) (-X tu k) (fun t ht => by
        by_cases h0 : X t k = 0
        · rw [h0, X0n t h0]; ring
        · linear_combination hcon t ht tu htu h0 hxu)
      exact hxu (neg_eq_zero.1 this.2)
    have hY4 : 4 ≤ rk ℂ (ext Y) (joint X Z i \ Kt) := by
      have hli : LinearIndependent ℂ ![ee k, ee (-k), Y s1, Y s2] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_four] at hg
        have hg' : g 0 • ee k + g 1 • ee (-k) + g 2 • Y s1 + g 3 • Y s2 = 0 := hg
        have ev : ∀ v : ZMod 9 → ℂ, v k = 0 → v (-k) = 0 →
            g 2 * (Y s1 ⬝ᵥ v) + g 3 * (Y s2 ⬝ᵥ v) = 0 := by
          intro v v1 v2
          have := congrArg (fun u => u ⬝ᵥ v) hg'
          simpa [add_dotProduct, smul_dotProduct, v1, v2] using this
        have e1 := ev z zk znk
        have e2 := ev z' z'k z'nk
        rw [← hxz s1 hs1 hx1, ← hxz s2 hs2 hx2] at e1
        rw [← hxz' s1 hs1 hx1, ← hxz' s2 hs2 hx2] at e2
        have g2 : g 2 = 0 := by
          apply (mul_eq_zero.1 (?_ : g 2 * _ = 0)).resolve_right hcr
          linear_combination X s2 (-k) * e1 - X s2 k * e2
        have g3 : g 3 = 0 := by
          rw [g2, zero_mul, zero_add] at e1
          exact (mul_eq_zero.1 e1).resolve_right hx2
        rw [g2, g3, zero_smul, zero_smul, add_zero, add_zero] at hg'
        have g0 : g 0 = 0 := by simpa [Pi.single_apply, a1] using congrFun hg' k
        have g1 : g 1 = 0 := by simpa [Pi.single_apply, Ne.symm a1] using congrFun hg' (-k)
        intro a; fin_cases a
        exacts [g0, g1, g2, g3]
      have h1 := finrank_span_eq_card hli
      rw [Fintype.card_fin] at h1
      refine h1.symm.le.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
      rintro _ ⟨a, rfl⟩
      fin_cases a
      exacts [hk0, hnk, apply_mem_sp (f := ext Y) (mU s1 hs1 hx1),
        apply_mem_sp (f := ext Y) (mU s2 hs2 hx2)]
    have hKt4 : rk ℂ (fam X Y) Kt ≤ ((Js i).erase k).card + 1 := by
      rw [card_erase_of_mem kJ, hJc]; omega
    have eoff : ∀ a b, a ≠ b → ∀ t ∈ (Js i).erase k, en a b (Matrix.single t t 1) = 0 := by
      intro a b hab t _
      rw [en_single]
      have : ¬ (t = a ∧ t = b) := fun e => hab (e.1.symm.trans e.2)
      simp [this]
    -- a functional on right factors vanishing where the coordinate is nonzero
    have hW4 : 4 ≤ rk ℂ (fam X Y) Kt := by
      by_contra hlt
      apply T.nz tw
      refine fam_diag_zero T.Xn tw (T.Xo tw 0 (by decide)) fun a b hab => ?_
      have h2 := rk_off (x := X) (y := Y) (T := Kt) (en a b) ((Js i).erase k) uT (eoff a b hab)
      rw [card_erase_of_mem kJ, hJc] at h2
      by_contra hne
      have := rk_pos (K := ℂ) (f := fun x => en a b (fam X Y x)) (mW tw htw hxw0) hne
      omega
    obtain ⟨u, uk, hu0, hune⟩ : ∃ u : ZMod 9 → ℂ, u k = 0 ∧ (∀ t ∈ A, X t k ≠ 0 → Y t ⬝ᵥ u = 0) ∧
        ¬ (u j = 0 ∧ u (-j) = 0 ∧ u i + ω * u (-i) = 0) := by
      have hlt : sp ℂ (ext Y) (joint X Z i \ Kt) < sp ℂ (ext Y) (joint X Z i) := by
        refine lt_of_le_of_ne (sp_mono _ sdiff_subset) fun e => ?_
        have : rk ℂ (ext Y) (joint X Z i \ Kt) = rk ℂ (ext Y) (joint X Z i) := by
          unfold rk; rw [e]
        omega
      obtain ⟨v, hv, hvn⟩ := exists_mem_notMem_of_lt hlt
      obtain ⟨φ, p0, hφ⟩ := Submodule.exists_le_ker_of_notMem hvn
      have dotφ : ∀ y : ZMod 9 → ℂ, φ y = y ⬝ᵥ fun l => φ (ee l) := by
        intro y
        conv_lhs => rw [← univ_sum_single y]
        rw [map_sum, dotProduct]
        refine sum_congr rfl fun l _ => ?_
        have : (Pi.single l (y l) : ZMod 9 → ℂ) = y l • Pi.single l 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul, smul_eq_mul]
      refine ⟨fun l => φ (ee l), hφ hk0, fun t ht h0 => ?_, ?_⟩
      · rw [← dotφ]; exact hφ (apply_mem_sp (f := ext Y) (mU t ht h0))
      · rintro ⟨h1, h2, h3⟩
        change φ (ee j) = 0 at h1
        change φ (ee (-j)) = 0 at h2
        change φ (ee i) + ω * φ (ee (-i)) = 0 at h3
        apply p0
        have : sp ℂ (ext Y) (joint X Z i) ≤ LinearMap.ker φ := Submodule.span_le.2 (by
          rintro _ ⟨a, ha, rfl⟩
          change φ _ = 0
          rcases a with t | l
          · change φ (Y t) = 0
            rw [dotφ, hD t (by simpa using ha)]
            change Y t k * φ (ee k) + Y t (-k) * φ (ee (-k)) + Y t j * φ (ee j)
              + Y t (-j) * φ (ee (-j)) + Y t i * (φ (ee i) + ω * φ (ee (-i))) = 0
            rw [h1, h2, h3, show φ (ee k) = 0 from hφ hk0, show φ (ee (-k)) = 0 from hφ hnk]; ring
          · have hl : l ∈ Js i := by simpa using ha
            change φ (ee l) = 0
            rw [hJ] at hl
            simp only [mem_insert, mem_singleton] at hl
            rcases hl with rfl | rfl | rfl | rfl
            exacts [hφ hk0, hφ hnk, h1, h2])
        exact this hv
    have unk : u (-k) = 0 := by
      have := kill2 (-k) k u 0 (Ne.symm a1) (fun t ht => by
        rw [dotProduct_zero, mul_zero, add_zero]
        by_cases h0 : X t k = 0
        · rw [X0n t h0, zero_mul]
        · rw [hu0 t ht h0, mul_zero])
      exact this.1 nkJ
    have hDu : ∀ t ∈ A, Y t ⬝ᵥ u = u j * Y t j + u (-j) * Y t (-j)
        + (u i + ω * u (-i)) * Y t i := fun t ht => by rw [hD t ht, uk, unk]; ring
    -- products away from the coordinate are pure at `±j` on the left
    have Xoff : ∀ t ∈ A, X t k = 0 → ∀ l, l ≠ j → l ≠ -j → X t l = 0 := by
      intro t ht h0 l l1 l2
      by_cases h6 : l ∈ six
      · rcases h6lab l h6 with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [h0, X0n t h0, absurd rfl l1, absurd rfl l2, Xi t ht, Xni t ht]
      · exact T.Xo t l h6
    have Xjne : ∀ t ∈ A, X t k = 0 → X t j ≠ 0 := by
      intro t ht h0 h1
      apply T.Xnz t
      funext l
      by_cases l1 : l = j
      · rw [l1, h1]; rfl
      by_cases l2 : l = -j
      · rw [l2, T.Xn, h1, map_zero]; rfl
      exact Xoff t ht h0 l l1 l2
    have r1' : ∀ a b a' b', a ≠ b → a' ≠ b' → ∀ t ∈ A, X t k = 0 → ∀ t' ∈ A, X t' k = 0 →
        (X t a * Y t b) * (X t' a' * Y t' b') = (X t a' * Y t b') * (X t' a * Y t' b) := by
      intro a b a' b' hab hab' t ht h0 t' ht' h0'
      exact rank_one _ uT hKt4 (en a b) (en a' b') (eoff a b hab) (eoff a' b' hab')
        (mW t ht h0) (mW t' ht' h0')
    -- and on the right
    have Ypure : ∀ t ∈ A, X t k = 0 → ∀ l, l ≠ j → l ≠ -j → Y t l = 0 := by
      intro t0 ht0 h00 l0 l1 l2
      by_contra hy0
      have xj0 := Xjne t0 ht0 h00
      have xnj0 : X t0 (-j) ≠ 0 := by rw [T.Xn]; simpa using xj0
      have R0 : X t0 j * Y t0 l0 ≠ 0 := mul_ne_zero xj0 hy0
      have yne : ∀ t ∈ A, X t k = 0 → Y t l0 ≠ 0 := by
        intro t ht h0 hy
        apply T.nz t
        refine fam_diag_zero T.Xn t (T.Xo t 0 (by decide)) fun a b hab => ?_
        have := r1' a b j l0 hab (Ne.symm l1) t ht h0 t0 ht0 h00
        rw [hy, mul_zero, zero_mul] at this
        exact (mul_eq_zero.1 this).resolve_right R0
      have xprop : ∀ t ∈ A, X t k = 0 → X t (-j) * X t0 j = X t j * X t0 (-j) := by
        intro t ht h0
        have := r1' (-j) l0 j l0 (Ne.symm l2) (Ne.symm l1) t ht h0 t0 ht0 h00
        apply mul_left_cancel₀ (mul_ne_zero (yne t ht h0) hy0)
        linear_combination this
      have yprop : ∀ t ∈ A, X t k = 0 → ∀ l, Y t l * Y t0 l0 = Y t l0 * Y t0 l := by
        intro t ht h0 l
        by_cases hl : l = j
        · subst hl
          have h1 := r1' (-j) j j l0 (Ne.symm a6) (Ne.symm l1) t ht h0 t0 ht0 h00
          have h2 := xprop t ht h0
          have xj := Xjne t ht h0
          apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero xj xnj0) xj0)
          linear_combination xj0 * 0 + X t0 j * h1 - X t0 j * Y t j * Y t0 l0 * h2
        · have h1 := r1' j l j l0 (Ne.symm hl) (Ne.symm l1) t ht h0 t0 ht0 h00
          apply mul_left_cancel₀ (mul_ne_zero (Xjne t ht h0) xj0)
          linear_combination h1
      have uprop : ∀ t ∈ A, X t k = 0 → (Y t ⬝ᵥ u) * Y t0 l0 = Y t l0 * (Y t0 ⬝ᵥ u) := by
        intro t ht h0
        simp only [dotProduct, sum_mul, mul_sum]
        exact sum_congr rfl fun l _ => by linear_combination u l * yprop t ht h0 l
      by_cases hyu : Y t0 ⬝ᵥ u = 0
      · -- the functional vanishes everywhere
        have hzero : ∀ t ∈ A, Y t ⬝ᵥ u = 0 := by
          intro t ht
          by_cases h0 : X t k = 0
          · have := uprop t ht h0
            rw [hyu, mul_zero] at this
            exact (mul_eq_zero.1 this).resolve_right hy0
          · exact hu0 t ht h0
        have h1 := kill2 j (-j) u u a6 fun t ht => by rw [hzero t ht]; ring
        apply hune
        refine ⟨h1.1 jJ, h1.2 njJ, ?_⟩
        have h2 := hzero t1 ht1
        rw [hDu t1 ht1, h1.1 jJ, h1.2 njJ] at h2
        have h3 : (u i + ω * u (-i)) * Y t1 i = 0 := by linear_combination h2
        exact (mul_eq_zero.1 h3).resolve_right hy1
      · have h1 := kill2 j (-j) (X t0 (-j) • u) (-(X t0 j • u)) a6 (fun t ht => by
          rw [dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          by_cases h0 : X t k = 0
          · linear_combination (-(Y t ⬝ᵥ u)) * xprop t ht h0
          · rw [hu0 t ht h0]; ring)
        have uj : u j = 0 := by
          have := h1.1 jJ
          simpa [xnj0] using this
        have unj : u (-j) = 0 := by
          have := h1.2 njJ
          simpa [xj0] using this
        have us : u i + ω * u (-i) ≠ 0 := fun e => hune ⟨uj, unj, e⟩
        have hyi0 : Y t0 i ≠ 0 := by
          intro e; apply hyu; rw [hDu t0 ht0, uj, unj, e]; ring
        -- only one product is left, and it is inactive
        have hsing : ∀ t ∈ A, X t k = 0 → t = t0 := by
          intro t ht h0
          by_contra hne
          have h2 : ∑ s, (Pi.single t (X t0 j * Y t0 l0) - Pi.single t0 (X t j * Y t l0) :
              Fin 11 → ℂ) s • prods X Y s = 0 := by
            simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul,
              zero_smul, sum_ite_eq', mem_univ, ite_true]
            ext a b
            simp only [Matrix.sub_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
              Matrix.zero_apply]
            have hy := yprop t ht h0 b
            by_cases a7 : a = j
            · rw [a7]; linear_combination X t0 j * X t j * hy
            by_cases a8 : a = -j
            · rw [a8]
              have hx := xprop t ht h0
              linear_combination Y t0 l0 * Y t b * hx + X t j * X t0 (-j) * hy
            · rw [Xoff t ht h0 a a7 a8, Xoff t0 ht0 h00 a a7 a8]; ring
          have h3 := congrFun (T.li _ h2) t
          simp [Ne.symm hne, hne] at h3
          rcases h3 with h3 | h3
          · exact xj0 h3
          · exact hy0 h3
        have hYU : ∀ t ∈ A, t ≠ t0 → Y t i = 0 := by
          intro t ht hne
          have h0 : X t k ≠ 0 := fun e => hne (hsing t ht e)
          have := hu0 t ht h0
          rw [hDu t ht, uj, unj] at this
          have h3 : (u i + ω * u (-i)) * Y t i = 0 := by linear_combination this
          exact (mul_eq_zero.1 h3).resolve_left us
        obtain ⟨-, v, hv, hne⟩ := mem_act.1 ht0
        apply hne
        have h2 := T.comb v j i
        have : ¬ (j = i ∧ j ∈ six) := fun e => c3 e.1.symm
        rw [ite_eq_right this, Finset.sum_eq_single t0] at h2
        · exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero xj0 hyi0)
        · intro t _ hne
          by_cases ht : t ∈ A
          · rw [hYU t ht hne]; ring
          · rw [act_zero ht hv]; ring
        · simp
    -- invert the three rows
    have hYi0 : ∀ t ∈ A, X t k = 0 → Y t i = 0 := fun t ht h0 => Ypure t ht h0 i c3 c4
    let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![u j, u (-j), u i + ω * u (-i)],
      ![z j, z (-j), z i + ω * z (-i)], ![z' j, z' (-j), z' i + ω * z' (-i)]]
    let yv : Fin 11 → Fin 3 → ℂ := fun t => ![Y t j, Y t (-j), Y t i]
    have hM : ∀ t ∈ A, X t k ≠ 0 → M *ᵥ yv t = ![0, X t k, X t (-k)] := by
      intro t ht h0
      have e1 := hu0 t ht h0
      have e2 := hxz t ht h0
      have e3 := hxz' t ht h0
      rw [hDu t ht] at e1
      rw [hD t ht, zk, znk] at e2
      rw [hD t ht, z'k, z'nk] at e3
      funext a
      change ∑ b, M a b * yv t b = _
      rw [Fin.sum_univ_three]
      fin_cases a
      · change u j * Y t j + u (-j) * Y t (-j) + (u i + ω * u (-i)) * Y t i = 0
        linear_combination e1
      · change z j * Y t j + z (-j) * Y t (-j) + (z i + ω * z (-i)) * Y t i = X t k
        linear_combination -e2
      · change z' j * Y t j + z' (-j) * Y t (-j) + (z' i + ω * z' (-i)) * Y t i = X t (-k)
        linear_combination -e3
    have hdet : M.det ≠ 0 := by
      intro h0
      obtain ⟨g, hg0, hg⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
      have h1 := indepX (g 1) (g 2) (fun t ht => by
        by_cases hx0 : X t k = 0
        · rw [hx0, X0n t hx0]; ring
        have h2 : g ⬝ᵥ (M *ᵥ yv t) = 0 := by rw [dotProduct_mulVec, hg, zero_dotProduct]
        rw [hM t ht hx0] at h2
        simp [dotProduct, Fin.sum_univ_three] at h2
        exact h2)
      have g0 : g 0 ≠ 0 := by
        intro e; apply hg0; funext a; fin_cases a
        exacts [e, h1.1, h1.2]
      apply hune
      have h3 := fun a => congrFun hg a
      have q0 := h3 0
      have q1 := h3 1
      have q2 := h3 2
      simp [M, vecMul, dotProduct, Fin.sum_univ_three, h1.1, h1.2, g0] at q0 q1 q2
      exact ⟨q0, q1, q2⟩
    have hinv : ∀ t ∈ A, X t k ≠ 0 → ∀ a, yv t a = M⁻¹ a 1 * X t k + M⁻¹ a 2 * X t (-k) := by
      intro t ht h0 a
      have h1 : M⁻¹ *ᵥ (M *ᵥ yv t) = yv t := by
        rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hdet), one_mulVec]
      rw [hM t ht h0] at h1
      rw [← h1]
      simp [mulVec, dotProduct, Fin.sum_univ_three]
    set P := M⁻¹ 2 1 with hP
    set Q := M⁻¹ 2 2 with hQ
    have hYiPQ : ∀ t ∈ A, Y t i = P * X t k + Q * X t (-k) := by
      intro t ht
      by_cases h0 : X t k = 0
      · rw [h0, X0n t h0, hYi0 t ht h0]; ring
      · exact hinv t ht h0 2
    have Q0 : Q ≠ 0 := by
      intro e
      have h1 := indepX (ω * P) (-conj P) (fun t ht => by
        have h2 := hYiPQ t ht
        have h3 := congrArg conj h2
        rw [e] at h2
        rw [e, map_add, map_mul, map_mul, ← T.Yn, ← T.Xn, map_zero, hYω t ht] at h3
        linear_combination -ω * h2 + h3)
      have P0 : P = 0 := (mul_eq_zero.1 h1.1).resolve_left ω0
      apply hy1
      rw [hYiPQ t1 ht1, P0, e]; ring
    -- the coordinate at `-j` in terms of those at `±k`
    set p := w j * M⁻¹ 0 1 + w (-j) * M⁻¹ 1 1 + (w i + ω * w (-i)) * M⁻¹ 2 1 with hp
    set r := w j * M⁻¹ 0 2 + w (-j) * M⁻¹ 1 2 + (w i + ω * w (-i)) * M⁻¹ 2 2 with hr
    have hxj : ∀ t ∈ A, X t k ≠ 0 →
        2 * X t (-j) = w (-k) * Y t (-k) + p * X t k + r * X t (-k) := by
      intro t ht h0
      have e0 : Y t j = _ := hinv t ht h0 0
      have e1 : Y t (-j) = _ := hinv t ht h0 1
      have e2 : Y t i = _ := hinv t ht h0 2
      rw [hxw t ht h0, hD t ht, wk, e0, e1, e2, hp, hr]; ring
    have wnk : w (-k) = 0 := by
      have h1 := kill3 (-j) k (-k) ((2 : ℂ) • ee i) (-(w (-k) * P) • ee (-k) - p • ee i)
        (-(w (-k) * Q) • ee (-k) - r • ee i) (Ne.symm a3) (Ne.symm a5) a1 (fun t ht => by
          simp only [dotProduct_smul, dotProduct_sub, dot_ee, smul_eq_mul]
          by_cases h0 : X t k = 0
          · rw [h0, X0n t h0, hYi0 t ht h0]; ring
          · linear_combination Y t i * hxj t ht h0 + w (-k) * Y t (-k) * hYiPQ t ht)
      have h2 := h1.2.2 nkJ
      have h3 : w (-k) * Q = 0 := by simpa [Pi.single_apply, Ne.symm c2] using h2
      exact (mul_eq_zero.1 h3).resolve_right Q0
    have hYk0 : ∀ t ∈ A, X t k = 0 → Y t k = 0 ∧ Y t (-k) = 0 := fun t ht h0 =>
      ⟨Ypure t ht h0 k a2 a3, Ypure t ht h0 (-k) a4 a5⟩
    have p0 : p = 0 := by
      have h1 := kill3 (-j) k (-k) ((2 : ℂ) • ee k) (-(p • ee k)) (-(r • ee k)) (Ne.symm a3)
        (Ne.symm a5) a1 (fun t ht => by
          simp only [dotProduct_smul, dotProduct_neg, dot_ee, smul_eq_mul]
          by_cases h0 : X t k = 0
          · rw [h0, X0n t h0, (hYk0 t ht h0).1]; ring
          · have := hxj t ht h0
            rw [wnk] at this
            linear_combination Y t k * this)
      simpa using h1.2.1 kJ
    have r0 : r = 0 := by
      have h1 := kill3 (-j) k (-k) ((2 : ℂ) • ee (-k)) (-(p • ee (-k))) (-(r • ee (-k))) (Ne.symm a3)
        (Ne.symm a5) a1 (fun t ht => by
          simp only [dotProduct_smul, dotProduct_neg, dot_ee, smul_eq_mul]
          by_cases h0 : X t k = 0
          · rw [h0, X0n t h0, (hYk0 t ht h0).2]; ring
          · have := hxj t ht h0
            rw [wnk] at this
            linear_combination Y t (-k) * this)
      simpa using h1.2.2 nkJ
    have hXU : ∀ t ∈ A, X t k ≠ 0 → ∀ l, l ≠ k → l ≠ -k → X t l = 0 := by
      intro t ht h0 l l1 l2
      have xnj : X t (-j) = 0 := by
        have := hxj t ht h0
        rw [wnk, p0, r0] at this
        have h2 : (2 : ℂ) * X t (-j) = 0 := by linear_combination this
        exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
      have xj : X t j = 0 := by
        have := congrArg conj xnj
        rwa [← T.Xn, neg_neg, map_zero] at this
      by_cases h6 : l ∈ six
      · rcases h6lab l h6 with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [absurd rfl l1, absurd rfl l2, xj, xnj, Xi t ht, Xni t ht]
      · exact T.Xo t l h6
    -- the pair `±k` splits off
    let B := (joint X Z i).filter fun a => ext X a k ≠ 0 ∨ ext X a (-k) ≠ 0
    have hB : B ⊆ joint X Z i := filter_subset _ _
    have hkB : Sum.inr k ∈ B := mem_filter.2 ⟨by simpa, Or.inl (by rw [ext_inr]; simp)⟩
    have hjB : Sum.inr j ∉ B := by
      intro h
      have := (mem_filter.1 h).2
      rw [ext_inr, ext_inr] at this
      simp [a2, a4] at this
    obtain ⟨e, he1, he2⟩ := hc.2 B hB ⟨_, hkB⟩ (fun e => hjB (by rw [e]; simpa))
    apply he2
    have hBz : ∀ a ∈ B, ∀ l, l ≠ k → l ≠ -k → ext X a l = 0 := by
      intro a ha l l1 l2
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      rcases a with t | s
      · have ht : t ∈ A := by simpa using h1
        have h0 : X t k ≠ 0 := by
          intro e; rcases h2 with h | h
          · exact h e
          · exact h (X0n t e)
        exact hXU t ht h0 l l1 l2
      · rw [ext_inr, ext_inr] at h2
        rw [ext_inr]
        have : s = k ∨ s = -k := by
          rcases h2 with h | h
          · exact Or.inl (by_contra fun e => h (by simp [Ne.symm e]))
          · exact Or.inr (by_contra fun e => h (by simp [Ne.symm e]))
        rcases this with e | e
        · rw [e]; simp [l1]
        · rw [e]; simp [l2]
    ext a b
    rw [Matrix.sum_apply, Matrix.zero_apply]
    by_cases ha : a = k ∨ a = -k
    · have h1 := congrFun (congrFun he1 a) b
      rw [Matrix.sum_apply, Matrix.zero_apply, ← sum_sdiff hB] at h1
      rw [sum_eq_zero (s := joint X Z i \ B)] at h1
      · rwa [zero_add] at h1
      · intro s hs
        obtain ⟨s1, s2⟩ := mem_sdiff.1 hs
        have : ¬ (ext X s k ≠ 0 ∨ ext X s (-k) ≠ 0) := fun e => s2 (mem_filter.2 ⟨s1, e⟩)
        push Not at this
        have h3 : ext X s a = 0 := by rcases ha with e | e <;> rw [e]; exacts [this.1, this.2]
        simp [prods, vecMulVec_apply, h3]
    · rw [not_or] at ha
      exact sum_eq_zero fun s hs => by
        simp [prods, vecMulVec_apply, hBz s hs a ha.1 ha.2]

/-- All supports have at least six positions. -/
theorem Core.all_six (C : Core X Y Z c) : (∀ k ∈ six, 6 ≤ (supp X k).card) ∧
    (∀ k ∈ six, 6 ≤ (supp Y k).card) ∧ ∀ k ∈ six, 6 ≤ (supp Z k).card := by
  have h4 : ∀ {X Y Z : Fam}, Core X Y Z c → ∀ k ∈ six, 4 ≤ (supp X k).card := by
    intro X Y Z C k hk
    have h1 := C.tri.supp_ge hk
    have h2 : (supp X k).card ≠ 3 := by
      intro h
      obtain ⟨a, b⟩ := six_half k hk
      exact C.no_three a (by rwa [b])
    omega
  have h5 : ∀ {X Y Z : Fam}, Core X Y Z c → ∀ k ∈ six, 5 ≤ (supp X k).card := by
    intro X Y Z C k hk
    have h1 := h4 C k hk
    have h2 : (supp X k).card ≠ 4 := fun h => C.no_four (h4 C.swap) hk h
    omega
  have key := fun k hk => C.six_le (h5 C) (h5 C.swap) (i := k) hk
  exact ⟨fun k hk => (key k hk).1, fun k hk => (key k hk).2.1, fun k hk => (key k hk).2.2⟩

/-- **Part II and Part III combined.** -/
theorem Core.omission (C : Core X Y Z c) {i : ZMod 9} (hi : i ∈ six) {t : Fin 11}
    (h : X t i = 0 ∨ Y t i = 0 ∨ Z t i = 0) :
    ∃ l ∈ six, PureAt l (X t) ∧ PureAt l (Y t) ∧ PureAt l (Z t) := by
  obtain ⟨h1, h2, h3⟩ := C.all_six
  rcases h with h | h | h
  · exact C.tri.omission h1 h2 h3 hi h
  · obtain ⟨l, hl, a, b, d⟩ := C.tri.swap12.omission h2 h1 h3 hi h
    exact ⟨l, hl, b, a, d⟩
  · obtain ⟨l, hl, a, b, d⟩ := C.tri.swap23.swap12.omission h3 h1 h2 hi h
    exact ⟨l, hl, b, d, a⟩

end

end MaisO62
