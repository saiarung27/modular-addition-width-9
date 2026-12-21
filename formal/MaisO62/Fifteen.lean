import MaisO62.OneInput

/-!
# At least fifteen units

A tight component holding a single pair `±i` with `3 i ≠ 0` forces a nonzero one-input
residual at frequency `2 i`. Two such components give two independent residuals. Counting
components then gives rank at least fourteen for the full family.
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

variable {H : ℕ} {x y : Fin H → ZMod 9 → ℂ} {c : Fin H → ℝ}

/-- Independent kernel vectors lower the rank. -/
lemma rk_map_add_le {V W α : Type*} [DecidableEq α] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (g : V →ₗ[ℂ] W) (f : α → V) (s : Finset α) {n : ℕ} (v : Fin n → V)
    (hv : ∀ a, v a ∈ sp ℂ f s) (hg : ∀ a, g (v a) = 0) (hli : LinearIndependent ℂ v) :
    rk ℂ (fun a => g (f a)) s + n ≤ rk ℂ f s := by
  have h := rk_map_add g f s
  let v' : Fin n → LinearMap.ker (g.domRestrict (sp ℂ f s)) := fun a => ⟨⟨v a, hv a⟩, hg a⟩
  have hli' : LinearIndependent ℂ v' := by
    let p : LinearMap.ker (g.domRestrict (sp ℂ f s)) →ₗ[ℂ] V :=
      (sp ℂ f s).subtype ∘ₗ Submodule.subtype _
    exact LinearIndependent.of_comp p hli
  have := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

/-- If the factor rank equals the number of units, the factor lives on their coordinates. -/
lemma pure_of_rk (z : Fin H → ZMod 9 → ℂ) (q : Finset (Fin H ⊕ ZMod 9))
    (h : rk ℂ (ext z) q ≤ q.toRight.card) {j : Fin H} (hj : Sum.inl j ∈ q) {k : ZMod 9}
    (hk : k ∉ q.toRight) : z j k = 0 := by
  let W : Submodule ℂ (ZMod 9 → ℂ) := sp ℂ (fun i => (Pi.single i 1 : ZMod 9 → ℂ)) q.toRight
  have hW : W ≤ sp ℂ (ext z) q := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact apply_mem_sp (f := ext z) (mem_toRight.1 hi)
  have hWd : finrank ℂ W = q.toRight.card := by
    have hli : LinearIndependent ℂ fun i : q.toRight => (Pi.single i.1 1 : ZMod 9 → ℂ) := by
      have h2 := (Pi.basisFun ℂ (ZMod 9)).linearIndependent.comp
        (fun i : q.toRight => i.1) Subtype.val_injective
      convert h2 using 2 with i
      simp
    have h1 := finrank_span_eq_card hli
    rw [Fintype.card_coe] at h1
    rw [← h1]
    have : W = Submodule.span ℂ (Set.range fun i : q.toRight => (Pi.single i.1 1 : ZMod 9 → ℂ)) := by
      change Submodule.span ℂ _ = _
      congr 1
      ext v; simp
    rw [this]
  have hEq : W = sp ℂ (ext z) q := Submodule.eq_of_le_of_finrank_le hW (by rw [hWd]; exact h)
  have hm : ext z (Sum.inl j) ∈ W := hEq ▸ apply_mem_sp hj
  have hker : W ≤ LinearMap.ker (LinearMap.proj k : (ZMod 9 → ℂ) →ₗ[ℂ] ℂ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have : k ≠ i := fun e => hk (e ▸ hi)
    simp [this]
  exact hker hm

/-- The arithmetic facts about a frequency not divisible by three. -/
lemma freq_facts : ∀ i : ZMod 9, 3 * i ≠ 0 →
    i ≠ 0 ∧ i ≠ -i ∧ 2 * i ≠ 0 ∧ 2 * i ≠ i ∧ 2 * i ≠ -i ∧ 2 * i - -i ≠ i ∧ 2 * i - -i ≠ -i := by
  decide

/-- Square coefficients of a unit supported on one pair. -/
lemma sq_double {j : Fin H} {i : ZMod 9} (hi : 3 * i ≠ 0)
    (hp : ∀ k, k ≠ i → k ≠ -i → x j k = 0) : sq x c j (2 * i) = x j i ^ 2 := by
  obtain ⟨-, -, h2, h3, h4, h5, h6⟩ := freq_facts i hi
  rw [sq, ite_eq_right h2, hp _ h3 h4, mul_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · have : 2 * i - i = i := by ring
    rw [this]; ring
  · intro r _ hr
    by_cases hr' : r = -i
    · rw [hr', hp _ h5 h6, mul_zero]
    · rw [hp _ hr hr', zero_mul]
  · simp

lemma sq_far {j : Fin H} {i k : ZMod 9} (hp : ∀ k, k ≠ i → k ≠ -i → x j k = 0)
    (h1 : k ≠ i) (h2 : k ≠ -i) (h3 : k ≠ 2 * i) (h4 : k ≠ -(2 * i)) : sq x c j k = 0 := by
  unfold sq
  split_ifs with h0
  · rfl
  rw [hp _ h1 h2, mul_zero, add_zero]
  refine sum_eq_zero fun r _ => ?_
  by_cases hr : r = i
  · subst hr
    rw [hp (k - r) (fun e => h3 (by linear_combination e)) (fun e => h0 (by linear_combination e)),
      mul_zero]
  by_cases hr' : r = -i
  · subst hr'
    rw [hp (k - -i) (fun e => h0 (by linear_combination e)) (fun e => h4 (by linear_combination e)),
      mul_zero]
  rw [hp _ hr hr', zero_mul]

/-- A residual attached to the frequency `i`. -/
def Residual (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) (i : ZMod 9)
    (l : (ZMod 9 → ℂ) × (ZMod 9 → ℂ)) : Prop :=
  ((0, l) : Matrix (ZMod 9) (ZMod 9) ℂ × _) ∈ sp ℂ (full x y c) univ ∧ l.1 (2 * i) ≠ 0 ∧
    ∀ k, k ≠ i → k ≠ -i → k ≠ 2 * i → k ≠ -(2 * i) → l.1 k = 0

/-- A combination with diagonal two-input part on one pair can be corrected to a residual. -/
lemma Exact.correct (E : Exact H x y c) {i : ZMod 9} (hi : i ≠ 0) (h : Fin H → ℂ) (p q : ℂ)
    (hh : ∑ j, h j • prods x y j = p • Matrix.single i i 1 + q • Matrix.single (-i) (-i) 1) :
    ((0, (∑ j, h j • sq x c j, ∑ j, h j • sq y c j)) : Matrix (ZMod 9) (ZMod 9) ℂ × _)
      ∈ sp ℂ (full x y c) univ := by
  obtain ⟨a, ha⟩ := E.diag i hi
  obtain ⟨b, hb⟩ := E.diag (-i) (neg_ne_zero.2 hi)
  have hsum : ∑ j, h j • full x y c j
      = (∑ j, h j • prods x y j, (∑ j, h j • sq x c j, ∑ j, h j • sq y c j)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum, Prod.fst_sum]; rfl
    · rw [Prod.snd_sum, Prod.snd_sum]; rfl
  have m1 : ∑ j, h j • full x y c j ∈ sp ℂ (full x y c) univ := sum_mem_sp _ _ _
  have m2 : (Matrix.single i i (1 : ℂ), (0, 0)) ∈ sp ℂ (full x y c) univ := ha ▸ sum_mem_sp _ _ _
  have m3 : (Matrix.single (-i) (-i) (1 : ℂ), (0, 0)) ∈ sp ℂ (full x y c) univ :=
    hb ▸ sum_mem_sp _ _ _
  have := Submodule.sub_mem _ (Submodule.sub_mem _ m1 (Submodule.smul_mem _ p m2))
    (Submodule.smul_mem _ q m3)
  rw [hsum, hh] at this
  convert this using 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · simp

/-- A tight single-pair component gives a residual. -/
lemma tight_single (E : Exact H x y c) {q : Finset (Fin H ⊕ ZMod 9)} {i : ZMod 9}
    (hi : 3 * i ≠ 0) (hq : q.toRight = {i, -i}) (hsub : q ⊆ used x y)
    (hc : Conn ℂ (fam x y) q) (hr : rk ℂ (fam x y) q = 3)
    (hsplit : ∀ d : Fin H ⊕ ZMod 9 → ℂ, ∑ a ∈ used x y, d a • fam x y a = 0 →
      ∑ a ∈ q, d a • fam x y a = 0) :
    ∃ l, Residual x y c i l := by
  obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts i hi
  have hcard : q.toRight.card = 2 := by rw [hq, card_pair ine]
  have hb := hc.bound q fun a ha h0 => by
    apply (mem_filter.1 (hsub ha)).2.1
    ext k l
    simp [prods, vecMulVec_apply, h0]
  change _ ≤ rk ℂ (fam x y) q + 1 at hb
  have hx := card_le_rk x q
  have hy := card_le_rk y q
  have px : ∀ j, Sum.inl j ∈ q → ∀ k, k ≠ i → k ≠ -i → x j k = 0 := fun j hj k h1 h2 =>
    pure_of_rk x q (by omega) hj (by rw [hq]; simp [h1, h2])
  have py : ∀ j, Sum.inl j ∈ q → ∀ k, k ≠ i → k ≠ -i → y j k = 0 := fun j hj k h1 h2 =>
    pure_of_rk y q (by omega) hj (by rw [hq]; simp [h1, h2])
  have xn : ∀ j, x j (-i) = (starRingEnd ℂ) (x j i) := fun j => E.red.x_neg j i
  have yn : ∀ j, y j (-i) = (starRingEnd ℂ) (y j i) := fun j => E.red.y_neg j i
  have nz : ∀ j, Sum.inl j ∈ q → x j i ≠ 0 ∧ y j i ≠ 0 := by
    intro j hj
    have hne := (mem_filter.1 (hsub hj)).2.1
    constructor
    · intro h0
      apply hne
      have : x j = 0 := by
        funext k
        by_cases h1 : k = i
        · rw [h1, h0]; rfl
        by_cases h2 : k = -i
        · rw [h2, xn, h0, map_zero]; rfl
        exact px j hj k h1 h2
      ext k l
      simp [fam_inl, prods, vecMulVec_apply, this]
    · intro h0
      apply hne
      have : y j = 0 := by
        funext k
        by_cases h1 : k = i
        · rw [h1, h0]; rfl
        by_cases h2 : k = -i
        · rw [h2, yn, h0, map_zero]; rfl
        exact py j hj k h1 h2
      ext k l
      simp [fam_inl, prods, vecMulVec_apply, this]
  -- the off-diagonal entries have rank one
  let g : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun M => (M i (-i), M (-i) i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : ∀ M, g M = (M i (-i), M (-i) i) := fun _ => rfl
  have mi : Sum.inr i ∈ q := mem_toRight.1 (by rw [hq]; simp)
  have mni : Sum.inr (-i) ∈ q := mem_toRight.1 (by rw [hq]; simp)
  have hoff := rk_map_add_le g (fam x y) q ![fam x y (Sum.inr i), fam x y (Sum.inr (-i))]
    (by intro a; fin_cases a
        · exact apply_mem_sp mi
        · exact apply_mem_sp mni)
    (by intro a; fin_cases a
        · change g (fam x y (Sum.inr _)) = 0
          rw [hg, fam_inr]; simp [ine, Ne.symm ine]
        · change g (fam x y (Sum.inr _)) = 0
          rw [hg, fam_inr]; simp [ine, Ne.symm ine])
    (by rw [LinearIndependent.pair_iff]
        intro s t hst
        have e1 := congrFun (congrFun hst i) i
        have e2 := congrFun (congrFun hst (-i)) (-i)
        simp [fam_inr, ine, Ne.symm ine] at e1 e2
        exact ⟨e1, e2⟩)
  have hcross : ∀ j j', Sum.inl j ∈ q → Sum.inl j' ∈ q →
      (x j i * y j (-i)) * (x j' (-i) * y j' i) = (x j (-i) * y j i) * (x j' i * y j' (-i)) := by
    intro j j' hj hj'
    have h1 : finrank ℂ (sp ℂ (fun a => g (fam x y a)) q) ≤ 1 := by
      change rk ℂ (fun a => g (fam x y a)) q ≤ 1; omega
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h1
    obtain ⟨s, hs⟩ := hv ⟨g (fam x y (Sum.inl j)), apply_mem_sp (f := fun a => g (fam x y a)) hj⟩
    obtain ⟨t, ht⟩ := hv ⟨g (fam x y (Sum.inl j')), apply_mem_sp (f := fun a => g (fam x y a)) hj'⟩
    have hs := congrArg Subtype.val hs
    have ht := congrArg Subtype.val ht
    have s1 : s * v.1.1 = x j i * y j (-i) := congrArg Prod.fst hs
    have s2 : s * v.1.2 = x j (-i) * y j i := congrArg Prod.snd hs
    have t1 : t * v.1.1 = x j' i * y j' (-i) := congrArg Prod.fst ht
    have t2 : t * v.1.2 = x j' (-i) * y j' i := congrArg Prod.snd ht
    rw [← s1, ← s2, ← t1, ← t2]; ring
  -- the squares are not proportional to the off-diagonal row
  have hex : ∃ j j', Sum.inl j ∈ q ∧ Sum.inl j' ∈ q ∧
      x j i ^ 2 * (x j' i * y j' (-i)) - x j' i ^ 2 * (x j i * y j (-i)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h, hh⟩ := E.red.diag i i0
    have h1 := hsplit _ (relation_of_diag i0 hh)
    let S : ℂ → ℂ := id
    have e1 := congrFun (congrFun h1 i) i
    have e2 := congrFun (congrFun h1 (-i)) (-i)
    rw [Matrix.sum_apply, Matrix.zero_apply] at e1 e2
    -- choose a reference unit
    have hne : ∃ j, Sum.inl j ∈ q := by
      by_contra hno
      push Not at hno
      have : ∑ a ∈ q, ((Sum.elim h fun k => if k = i then -1 else 0 : Fin H ⊕ ZMod 9 → ℂ) a •
          fam x y a) i i = -1 := by
        rw [Finset.sum_eq_single (Sum.inr i)]
        · simp [fam_inr]
        · intro b hb hbi
          rcases b with j | k
          · exact absurd hb (hno j)
          · have : k ≠ i := fun e => hbi (by rw [e])
            simp [this]
        · exact fun hn => absurd mi hn
      rw [this] at e1
      norm_num at e1
    obtain ⟨j0, hj0⟩ := hne
    obtain ⟨x0, y0⟩ := nz j0 hj0
    have yc0 : y j0 (-i) ≠ 0 := by rw [yn]; simpa using y0
    set κ := x j0 i / y j0 (-i) with hκ
    have hprop : ∀ j, Sum.inl j ∈ q → x j i = κ * y j (-i) := by
      intro j hj
      have := hcon j j0 hj hj0
      have xj := (nz j hj).1
      rw [hκ]; field_simp
      apply mul_left_cancel₀ (mul_ne_zero xj x0)
      linear_combination this
    have κ0 : κ ≠ 0 := div_ne_zero x0 yc0
    let w : Fin H ⊕ ZMod 9 → ℂ := Sum.elim (fun j => h j * (y j i * y j (-i))) fun _ => 0
    have f1 : ∑ a ∈ q, (κ * w a + if a = Sum.inr i then -1 else 0) = 0 := by
      refine (sum_congr rfl fun a ha => ?_).trans e1
      rcases a with j | k
      · simp only [w, Sum.elim_inl, Matrix.smul_apply, fam_inl, prods, vecMulVec_apply, smul_eq_mul,
          reduceCtorEq, ite_false, add_zero, hprop j ha]
        ring
      · by_cases hk : k = i
        · subst hk; simp [w, fam_inr]
        · simp [w, fam_inr, hk]
    have f2 : ∑ a ∈ q, ((starRingEnd ℂ) κ * w a) = 0 := by
      refine (sum_congr rfl fun a ha => ?_).trans e2
      rcases a with j | k
      · simp only [w, Sum.elim_inl, Matrix.smul_apply, fam_inl, prods, vecMulVec_apply, smul_eq_mul]
        rw [xn, hprop j ha, map_mul, yn, Complex.conj_conj]
        ring
      · by_cases hk : k = i
        · subst hk; simp [w, fam_inr, ine]
        · simp [w, fam_inr, hk]
    rw [← mul_sum] at f2
    have hw : ∑ a ∈ q, w a = 0 := (mul_eq_zero.1 f2).resolve_left (by simpa using κ0)
    rw [sum_add_distrib, ← mul_sum, hw, sum_ite_eq' q, ite_eq_left_of_eq_true _ _ (eq_true mi)] at f1
    norm_num at f1
  obtain ⟨j, j', hj, hj', hne⟩ := hex
  let h : Fin H → ℂ := Pi.single j (x j' i * y j' (-i)) - Pi.single j' (x j i * y j (-i))
  have hs : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (f : Fin H → V),
      ∑ a, h a • f a = (x j' i * y j' (-i)) • f j - (x j i * y j (-i)) • f j' := by
    intro V _ _ f
    simp only [h, Pi.sub_apply, sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul, zero_smul,
      sum_ite_eq', mem_univ, ite_true]
  refine ⟨(∑ a, h a • sq x c a, ∑ a, h a • sq y c a), ?_, ?_, ?_⟩
  · refine E.correct i0 h
      ((x j' i * y j' (-i)) * (x j i * y j i) - (x j i * y j (-i)) * (x j' i * y j' i))
      ((x j' i * y j' (-i)) * (x j (-i) * y j (-i)) - (x j i * y j (-i)) * (x j' (-i) * y j' (-i))) ?_
    rw [hs]
    have hcr := hcross j j' hj hj'
    ext k l
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, prods, vecMulVec_apply,
      smul_eq_mul, Matrix.single_apply]
    by_cases k1 : k = i
    · subst k1
      by_cases l1 : l = k
      · subst l1; simp [Ne.symm ine]
      by_cases l2 : l = -k
      · subst l2; simp [ine, Ne.symm ine]; ring
      · simp [py j hj l l1 l2, py j' hj' l l1 l2, Ne.symm l1, Ne.symm l2]
    by_cases k2 : k = -i
    · subst k2
      by_cases l1 : l = i
      · subst l1; simp [ine, Ne.symm ine]; linear_combination -hcr
      by_cases l2 : l = -i
      · subst l2; simp [ine]
      · simp [py j hj l l1 l2, py j' hj' l l1 l2, Ne.symm l1, Ne.symm l2]
    · simp [px j hj k k1 k2, px j' hj' k k1 k2, Ne.symm k1, Ne.symm k2]
  · rw [hs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq_double hi (px j hj),
      sq_double hi (px j' hj')]
    intro h0; apply hne; linear_combination h0
  · intro k h1 h2 h3 h4
    simp only [hs, Pi.sub_apply, Pi.smul_apply, sq_far (px j hj) h1 h2 h3 h4,
      sq_far (px j' hj') h1 h2 h3 h4, smul_zero, sub_zero]

/-- Residuals for different pairs are independent. -/
lemma residual_indep {i i' : ZMod 9} (hi : 3 * i ≠ 0) (hi' : 3 * i' ≠ 0) (h1 : i' ≠ i)
    (h2 : i' ≠ -i) {l l' : (ZMod 9 → ℂ) × (ZMod 9 → ℂ)} (hl : Residual x y c i l)
    (hl' : Residual x y c i' l') :
    LinearIndependent ℂ ![((0, l) : Matrix (ZMod 9) (ZMod 9) ℂ × _), (0, l')] := by
  have key : ∀ i i' : ZMod 9, 3 * i ≠ 0 → 3 * i' ≠ 0 → i' ≠ i → i' ≠ -i →
      (2 * i ≠ i' ∧ 2 * i ≠ -i' ∧ 2 * i ≠ 2 * i' ∧ 2 * i ≠ -(2 * i')) ∨
      (2 * i' ≠ i ∧ 2 * i' ≠ -i ∧ 2 * i' ≠ 2 * i ∧ 2 * i' ≠ -(2 * i)) := by decide
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e : ∀ k, s * l.1 k + t * l'.1 k = 0 := fun k =>
    congrFun (congrArg (fun p => p.2.1) hst) k
  rcases key i i' hi hi' h1 h2 with ⟨a, b, d, f⟩ | ⟨a, b, d, f⟩
  · have hs : s = 0 := by
      have := e (2 * i)
      rw [hl'.2.2 _ a b d f, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hl.2.1
    have := e (2 * i')
    rw [hs, zero_mul, zero_add] at this
    exact ⟨hs, (mul_eq_zero.1 this).resolve_right hl'.2.1⟩
  · have ht : t = 0 := by
      have := e (2 * i')
      rw [hl.2.2 _ a b d f, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right hl'.2.1
    have := e (2 * i)
    rw [ht, zero_mul, add_zero] at this
    exact ⟨(mul_eq_zero.1 this).resolve_right hl.2.1, ht⟩

/-- Residuals raise the full rank above the product rank. -/
lemma rk_full_ge {n : ℕ} (v : Fin n → (ZMod 9 → ℂ) × (ZMod 9 → ℂ))
    (hv : ∀ a, ((0, v a) : Matrix (ZMod 9) (ZMod 9) ℂ × _) ∈ sp ℂ (full x y c) univ)
    (hli : LinearIndependent ℂ fun a => ((0, v a) : Matrix (ZMod 9) (ZMod 9) ℂ × _)) :
    rk ℂ (prods x y) univ + n ≤ rk ℂ (full x y c) univ :=
  rk_map_add_le (LinearMap.fst ℂ (Matrix (ZMod 9) (ZMod 9) ℂ) ((ZMod 9 → ℂ) × (ZMod 9 → ℂ)))
    (full x y c) univ (fun a => (0, v a)) hv (fun _ => rfl) hli

/-- Sets of nonzero frequencies closed under negation. -/
def Sym (U : Finset (ZMod 9)) : Prop := (∀ i ∈ U, -i ∈ U) ∧ 0 ∉ U

instance : DecidablePred Sym := fun U => by unfold Sym; infer_instance

lemma pair_facts1 : ∀ U : Finset (ZMod 9), Sym U →
    U.card = (U.filter fun i => 3 * i ≠ 0).card + (U.filter fun i => 3 * i = 0).card := by
  decide +kernel

lemma pair_facts2 : ∀ U : Finset (ZMod 9), Sym U →
    (U.filter fun i => 3 * i ≠ 0).card ∈ ({0, 2, 4, 6} : Finset ℕ) := by
  decide +kernel

lemma pair_facts3 : ∀ U : Finset (ZMod 9), Sym U →
    (U.filter fun i => 3 * i = 0).card ∈ ({0, 2} : Finset ℕ) := by
  decide +kernel

lemma pair_facts4 : ∀ U : Finset (ZMod 9), Sym U → U.card = 2 →
    (U.filter fun i => 3 * i ≠ 0).card = 2 → ∃ i, 3 * i ≠ 0 ∧ U = {i, -i} := by
  decide +kernel

theorem Exact.fourteen_le (E : Exact H x y c) : 14 ≤ rk ℂ (full x y c) univ := by
  classical
  have R := E.red
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_decomp (K := ℂ) (fam x y) (used x y)
  have hsub : ∀ q ∈ P, q ⊆ used x y := fun q hq => p3 ▸ subset_biUnion_of_mem id hq
  have hU : P.biUnion (fun q => q.toRight) = univ.erase (0 : ZMod 9) := by
    ext i
    simp only [mem_biUnion, mem_toRight, mem_erase, mem_univ, and_true]
    rw [← inr_mem_used (x := x) (y := y), ← p3, mem_biUnion]; rfl
  have hdis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p.toRight q.toRight := by
    intro p hp q hq hpq
    rw [disjoint_left]
    intro i h1 h2
    exact disjoint_left.1 (p2 hp hq hpq) (mem_toRight.1 h1) (mem_toRight.1 h2)
  let u : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => (q.toRight.filter fun i => 3 * i ≠ 0).card
  let w : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => (q.toRight.filter fun i => 3 * i = 0).card
  have hu : ∑ q ∈ P, u q = 6 := by
    rw [← card_biUnion fun p hp q hq hpq =>
      disjoint_filter_filter (hdis p hp q hq hpq), ← filter_biUnion, hU]
    decide
  have hw : ∑ q ∈ P, w q = 2 := by
    rw [← card_biUnion fun p hp q hq hpq =>
      disjoint_filter_filter (hdis p hp q hq hpq), ← filter_biUnion, hU]
    decide
  let Tt : Finset (Finset (Fin H ⊕ ZMod 9)) :=
    P.filter fun q => rk ℂ (fam x y) q = 3 ∧ ∃ i, 3 * i ≠ 0 ∧ q.toRight = {i, -i}
  let ta : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => if q ∈ Tt then 1 else 0
  let ls : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => if 4 ≤ u q then 1 else 0
  have hls : 4 * ∑ q ∈ P, ls q ≤ ∑ q ∈ P, u q := by
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    simp only [ls]; split_ifs <;> omega
  have hta : ∑ q ∈ P, ta q = Tt.card := by
    simp only [ta, sum_ite_mem, sum_const, smul_eq_mul, mul_one]
    rw [inter_eq_right.2 (filter_subset _ _)]
  have hpiece : ∀ q ∈ P, 4 * u q + 3 * w q ≤ 2 * rk ℂ (fam x y) q + 2 * ta q + 2 * ls q := by
    intro q hq
    have hcl : ∀ i ∈ q.toRight, -i ∈ q.toRight := fun i hi => mem_toRight.2
      (unit_neg_mem R (fun d hd => p5 d hd q hq)
        (inr_mem_used.1 (hsub q hq (mem_toRight.1 hi))) (mem_toRight.1 hi))
    have h0 : (0 : ZMod 9) ∉ q.toRight := fun h =>
      (inr_mem_used (x := x) (y := y)).1 (hsub q hq (mem_toRight.1 h)) rfl
    have hsym : Sym q.toRight := ⟨hcl, h0⟩
    have f1 := pair_facts1 _ hsym
    have f2 := pair_facts2 _ hsym
    have f3 := pair_facts3 _ hsym
    have f4 := pair_facts4 _ hsym
    have hb := (p1 q hq).bound q fun a ha h0 => by
      apply (mem_filter.1 (hsub q hq ha)).2.1
      ext k l
      simp [prods, vecMulVec_apply, h0]
    change _ ≤ rk ℂ (fam x y) q + 1 at hb
    have hx := card_le_rk x q
    have hy := card_le_rk y q
    change q.toRight.card = u q + w q at f1
    change u q ∈ _ at f2
    change w q ∈ _ at f3
    change q.toRight.card = 2 → u q = 2 → _ at f4
    simp only [mem_insert, mem_singleton] at f2 f3
    have htight : u q = 2 → w q = 0 → rk ℂ (fam x y) q = 3 → ta q = 1 := by
      intro a b d
      have : q ∈ Tt := mem_filter.2 ⟨hq, d, f4 (by omega) a⟩
      simp [ta, this]
    have hl4 : 4 ≤ u q → ls q = 1 := fun h => by simp [ls, h]
    by_cases ht : u q = 2 ∧ w q = 0 ∧ rk ℂ (fam x y) q = 3
    · have := htight ht.1 ht.2.1 ht.2.2
      omega
    · by_cases h4 : 4 ≤ u q
      · have := hl4 h4
        omega
      · omega
  have hsum := sum_le_sum hpiece
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [hu, hw, p4, hta] at hsum
  have hr := rk_used_le R
  have h12 := R.twelve_le
  -- residuals
  have hres : ∀ q ∈ Tt, ∃ i, 3 * i ≠ 0 ∧ q.toRight = {i, -i} ∧ ∃ l, Residual x y c i l := by
    intro q hq
    obtain ⟨hqP, h3, i, hi, hqi⟩ := mem_filter.1 hq
    exact ⟨i, hi, hqi, tight_single E hi hqi (hsub q hqP) (p1 q hqP) h3
      fun d hd => p5 d hd q hqP⟩
  rcases Nat.lt_or_ge Tt.card 2 with h2 | h2
  · rcases Nat.eq_zero_or_pos Tt.card with h0 | h1
    · have := rk_prods_le_full x y c
      omega
    · obtain ⟨q, hq⟩ := card_pos.1 h1
      obtain ⟨i, hi, -, l, hl⟩ := hres q hq
      have := rk_full_ge (x := x) (y := y) (c := c) (n := 1) (fun _ => l) (fun _ => hl.1) (by
        rw [linearIndependent_unique_iff]
        intro h0
        exact hl.2.1 (congrFun (congrArg (fun p => p.2.1) h0) (2 * i)))
      omega
  · obtain ⟨q, hq, q', hq', hne⟩ := one_lt_card.1 (show 1 < Tt.card by omega)
    obtain ⟨i, hi, hqi, l, hl⟩ := hres q hq
    obtain ⟨i', hi', hqi', l', hl'⟩ := hres q' hq'
    have hd := hdis q (mem_filter.1 hq).1 q' (mem_filter.1 hq').1 hne
    rw [hqi, hqi'] at hd
    have h1 : i' ≠ i := fun e => by simp [e] at hd
    have h2 : i' ≠ -i := fun e => by simp [e] at hd
    have hli := residual_indep hi hi' h1 h2 hl hl'
    have := rk_full_ge (x := x) (y := y) (c := c) (n := 2) ![l, l']
      (by intro a; fin_cases a
          · exact hl.1
          · exact hl'.1)
      (by convert hli using 1
          funext a; fin_cases a <;> rfl)
    omega

/-- Every exact network for addition modulo nine has at least fifteen units. -/
theorem IsNet.fifteen_le (h : IsNet H) : 15 ≤ H := by
  obtain ⟨x, y, c, E⟩ := h.exact
  have := E.fourteen_le
  have := E.rank
  omega

end

end MaisO62
