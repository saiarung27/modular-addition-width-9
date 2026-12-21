import MaisO62.Fifteen
import MaisO62.TwoValue

/-!
# Residual space and tight single-pair blocks
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

variable {H : ℕ} {x y : Fin H → ZMod 9 → ℂ} {c : Fin H → ℝ}

abbrev OneIn := (ZMod 9 → ℂ) × (ZMod 9 → ℂ)

/-- Residual one-input parts. -/
def InL (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) (l : OneIn) : Prop :=
  ((0, l) : Matrix (ZMod 9) (ZMod 9) ℂ × OneIn) ∈ sp ℂ (full x y c) univ

/-- One-input part of a combination over a finite set of units. -/
def part (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) (B : Finset (Fin H)) (h : Fin H → ℂ) : OneIn :=
  (∑ j ∈ B, h j • sq x c j, ∑ j ∈ B, h j • sq y c j)

lemma part_fst (B : Finset (Fin H)) (h : Fin H → ℂ) (k : ZMod 9) :
    (part x y c B h).1 k = ∑ j ∈ B, h j * sq x c j k := by
  simp [part, Finset.sum_apply]

lemma part_snd (B : Finset (Fin H)) (h : Fin H → ℂ) (k : ZMod 9) :
    (part x y c B h).2 k = ∑ j ∈ B, h j * sq y c j k := by
  simp [part, Finset.sum_apply]

lemma sum_full (B : Finset (Fin H)) (h : Fin H → ℂ) :
    ∑ j ∈ B, h j • full x y c j = (∑ j ∈ B, h j • prods x y j, part x y c B h) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum, Prod.fst_sum]; rfl
  · rw [Prod.snd_sum, Prod.snd_sum]; rfl

lemma inL_of_rel (B : Finset (Fin H)) (h : Fin H → ℂ) (h0 : ∑ j ∈ B, h j • prods x y j = 0) :
    InL x y c (part x y c B h) := by
  have : ∑ j ∈ B, h j • full x y c j ∈ sp ℂ (full x y c) univ :=
    sp_mono _ (subset_univ B) (sum_mem_sp _ _ _)
  rwa [sum_full, h0] at this

/-- Combinations with diagonal two-input part also have one-input part in the residual space. -/
lemma Exact.inL_of_diag (E : Exact H x y c) (B : Finset (Fin H)) (h : Fin H → ℂ) (d : ZMod 9 → ℂ)
    (d0 : d 0 = 0) (h0 : ∑ j ∈ B, h j • prods x y j = ∑ i, d i • Matrix.single i i 1) :
    InL x y c (part x y c B h) := by
  have m1 : ∑ j ∈ B, h j • full x y c j ∈ sp ℂ (full x y c) univ :=
    sp_mono _ (subset_univ B) (sum_mem_sp _ _ _)
  have m2 : ∑ i, d i • ((Matrix.single i i (1 : ℂ), (0, 0)) :
      Matrix (ZMod 9) (ZMod 9) ℂ × OneIn) ∈ sp ℂ (full x y c) univ := by
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i = 0
    · rw [hi, d0, zero_smul]; exact Submodule.zero_mem _
    · obtain ⟨a, ha⟩ := E.diag i hi
      exact Submodule.smul_mem _ _ (ha ▸ sum_mem_sp _ _ _)
  have := Submodule.sub_mem _ m1 m2
  rw [sum_full, h0] at this
  unfold InL
  convert this using 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Prod.fst_sum]
  · simp [Prod.snd_sum]

lemma Reduced.sq_x_neg (R : Reduced H x y) (j : Fin H) (k : ZMod 9) :
    sq x c j (-k) = (starRingEnd ℂ) (sq x c j k) := by
  unfold sq
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right (neg_ne_zero.2 hk), ite_eq_right hk]
  simp only [map_add, map_sum, map_mul, Complex.conj_ofReal, map_ofNat, ← R.x_neg]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (ZMod 9))]
  refine sum_congr rfl fun r _ => ?_
  simp only [Equiv.neg_apply]
  congr 2; ring

lemma Reduced.sq_y_neg (R : Reduced H x y) (j : Fin H) (k : ZMod 9) :
    sq y c j (-k) = (starRingEnd ℂ) (sq y c j k) := by
  unfold sq
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right (neg_ne_zero.2 hk), ite_eq_right hk]
  simp only [map_add, map_sum, map_mul, Complex.conj_ofReal, map_ofNat, ← R.y_neg]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (ZMod 9))]
  refine sum_congr rfl fun r _ => ?_
  simp only [Equiv.neg_apply]
  congr 2; ring

/-- Conjugate reflection. -/
def refl (l : OneIn) : OneIn :=
  (fun k => (starRingEnd ℂ) (l.1 (-k)), fun k => (starRingEnd ℂ) (l.2 (-k)))

lemma InL.refl (R : Reduced H x y) {l : OneIn} (hl : InL x y c l) : InL x y c (refl l) := by
  obtain ⟨h, hh⟩ := mem_sp.1 hl
  rw [sum_full] at hh
  have h1 : ∑ j, h j • prods x y j = 0 := congrArg Prod.fst hh
  have h2 : part x y c univ h = l := congrArg Prod.snd hh
  have h3 : ∑ j, (starRingEnd ℂ) (h j) • prods x y j = 0 := by
    ext a b
    have := congrArg (starRingEnd ℂ) (congrFun (congrFun h1 (-a)) (-b))
    simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul, map_sum,
      map_mul, R.x_neg, R.y_neg, Complex.conj_conj, Matrix.zero_apply, map_zero] at this ⊢
    exact this
  have := inL_of_rel (c := c) univ _ h3
  convert this using 1
  rw [← h2]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · rw [part_fst]
    simp only [MaisO62.refl, part_fst, map_sum, map_mul, ← R.sq_x_neg, neg_neg]
  · rw [part_snd]
    simp only [MaisO62.refl, part_snd, map_sum, map_mul, ← R.sq_y_neg, neg_neg]

/-- Units supported on one pair, with the relations that follow from tightness. -/
structure Block (x y : Fin H → ZMod 9 → ℂ) (i : ZMod 9) (B : Finset (Fin H)) : Prop where
  px : ∀ j ∈ B, ∀ k, k ≠ i → k ≠ -i → x j k = 0
  py : ∀ j ∈ B, ∀ k, k ≠ i → k ≠ -i → y j k = 0
  xi : ∀ j ∈ B, x j i ≠ 0
  yi : ∀ j ∈ B, y j i ≠ 0
  cross : ∀ j ∈ B, ∀ j' ∈ B,
    (x j i * y j (-i)) * (x j' (-i) * y j' i) = (x j (-i) * y j i) * (x j' i * y j' (-i))
  indep : ¬ ∃ ω, ∀ j ∈ B, x j (-i) * y j (-i) = ω * (x j i * y j i)

/-- Splitting a sum over a set of units and coordinate vectors. -/
lemma sum_split {V : Type*} [AddCommMonoid V] (q : Finset (Fin H ⊕ ZMod 9))
    (f : Fin H ⊕ ZMod 9 → V) :
    ∑ a ∈ q, f a = ∑ j ∈ q.toLeft, f (Sum.inl j) + ∑ i ∈ q.toRight, f (Sum.inr i) := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := q)]
  exact sum_disjSum _ _ _

/-- Every diagonal unit of a component is a combination of its own products. -/
lemma expand (R : Reduced H x y) {q : Finset (Fin H ⊕ ZMod 9)}
    (hq : ∀ d : Fin H ⊕ ZMod 9 → ℂ, ∑ a ∈ used x y, d a • fam x y a = 0 →
      ∑ a ∈ q, d a • fam x y a = 0)
    {i : ZMod 9} (hi : i ≠ 0) (hiq : Sum.inr i ∈ q) :
    ∃ h : Fin H → ℂ, ∑ j ∈ q.toLeft, h j • prods x y j = Matrix.single i i 1 := by
  obtain ⟨h, hh⟩ := R.diag i hi
  have h1 := hq _ (relation_of_diag hi hh)
  rw [sum_split] at h1
  refine ⟨h, ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, fam_inl, fam_inr, ite_smul, zero_smul, sum_ite_eq',
    mem_toRight, hiq, ite_true] at h1
  rw [neg_smul, one_smul, add_neg_eq_zero] at h1
  exact h1

lemma Block.of_tight (E : Exact H x y c) {q : Finset (Fin H ⊕ ZMod 9)} {i : ZMod 9}
    (i0 : i ≠ 0) (ine : i ≠ -i) (hq : q.toRight = {i, -i}) (hsub : q ⊆ used x y)
    (hc : Conn ℂ (fam x y) q) (hr : rk ℂ (fam x y) q = 3)
    (hsplit : ∀ d : Fin H ⊕ ZMod 9 → ℂ, ∑ a ∈ used x y, d a • fam x y a = 0 →
      ∑ a ∈ q, d a • fam x y a = 0) :
    Block x y i q.toLeft := by
  have hcard : q.toRight.card = 2 := by rw [hq, card_pair ine]
  have hb := hc.bound q fun a ha h0 => by
    apply (mem_filter.1 (hsub ha)).2.1
    ext k l
    simp [prods, vecMulVec_apply, h0]
  change _ ≤ rk ℂ (fam x y) q + 1 at hb
  have hx := card_le_rk x q
  have hy := card_le_rk y q
  have px : ∀ j ∈ q.toLeft, ∀ k, k ≠ i → k ≠ -i → x j k = 0 := fun j hj k h1 h2 =>
    pure_of_rk x q (by omega) (mem_toLeft.1 hj) (by rw [hq]; simp [h1, h2])
  have py : ∀ j ∈ q.toLeft, ∀ k, k ≠ i → k ≠ -i → y j k = 0 := fun j hj k h1 h2 =>
    pure_of_rk y q (by omega) (mem_toLeft.1 hj) (by rw [hq]; simp [h1, h2])
  have xn : ∀ j, x j (-i) = (starRingEnd ℂ) (x j i) := fun j => E.red.x_neg j i
  have yn : ∀ j, y j (-i) = (starRingEnd ℂ) (y j i) := fun j => E.red.y_neg j i
  have nzx : ∀ j ∈ q.toLeft, x j i ≠ 0 := by
    intro j hj h0
    apply (mem_filter.1 (hsub (mem_toLeft.1 hj))).2.1
    have : x j = 0 := by
      funext k
      by_cases h1 : k = i
      · rw [h1, h0]; rfl
      by_cases h2 : k = -i
      · rw [h2, xn, h0, map_zero]; rfl
      exact px j hj k h1 h2
    ext k l
    simp [fam_inl, prods, vecMulVec_apply, this]
  have nzy : ∀ j ∈ q.toLeft, y j i ≠ 0 := by
    intro j hj h0
    apply (mem_filter.1 (hsub (mem_toLeft.1 hj))).2.1
    have : y j = 0 := by
      funext k
      by_cases h1 : k = i
      · rw [h1, h0]; rfl
      by_cases h2 : k = -i
      · rw [h2, yn, h0, map_zero]; rfl
      exact py j hj k h1 h2
    ext k l
    simp [fam_inl, prods, vecMulVec_apply, this]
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
          rw [hg, fam_inr]; simp [ine]
        · change g (fam x y (Sum.inr _)) = 0
          rw [hg, fam_inr]; simp [Ne.symm ine])
    (by rw [LinearIndependent.pair_iff]
        intro s t hst
        have e1 := congrFun (congrFun hst i) i
        have e2 := congrFun (congrFun hst (-i)) (-i)
        simp [fam_inr, ine, Ne.symm ine] at e1 e2
        exact ⟨e1, e2⟩)
  refine ⟨px, py, nzx, nzy, ?_, ?_⟩
  · intro j hj j' hj'
    have h1 : finrank ℂ (sp ℂ (fun a => g (fam x y a)) q) ≤ 1 := by
      change rk ℂ (fun a => g (fam x y a)) q ≤ 1; omega
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h1
    obtain ⟨s, hs⟩ := hv ⟨g (fam x y (Sum.inl j)),
      apply_mem_sp (f := fun a => g (fam x y a)) (mem_toLeft.1 hj)⟩
    obtain ⟨t, ht⟩ := hv ⟨g (fam x y (Sum.inl j')),
      apply_mem_sp (f := fun a => g (fam x y a)) (mem_toLeft.1 hj')⟩
    have hs := congrArg Subtype.val hs
    have ht := congrArg Subtype.val ht
    have s1 : s * v.1.1 = x j i * y j (-i) := congrArg Prod.fst hs
    have s2 : s * v.1.2 = x j (-i) * y j i := congrArg Prod.snd hs
    have t1 : t * v.1.1 = x j' i * y j' (-i) := congrArg Prod.fst ht
    have t2 : t * v.1.2 = x j' (-i) * y j' i := congrArg Prod.snd ht
    rw [← s1, ← s2, ← t1, ← t2]; ring
  · rintro ⟨ω, hω⟩
    obtain ⟨h, hh⟩ := expand E.red hsplit i0 mi
    obtain ⟨h', hh'⟩ := expand E.red hsplit (neg_ne_zero.2 i0) mni
    have a1 := congrFun (congrFun hh i) i
    have a2 := congrFun (congrFun hh (-i)) (-i)
    simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul] at a1 a2
    rw [Matrix.single_apply_same] at a1
    rw [Matrix.single_apply_of_row_ne ine] at a2
    have b1 := congrFun (congrFun hh' i) i
    have b2 := congrFun (congrFun hh' (-i)) (-i)
    simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul] at b1 b2
    rw [Matrix.single_apply_same] at b2
    rw [Matrix.single_apply_of_row_ne (Ne.symm ine)] at b1
    have key : ∀ d : Fin H → ℂ, ∑ j ∈ q.toLeft, d j * (x j (-i) * y j (-i))
        = ω * ∑ j ∈ q.toLeft, d j * (x j i * y j i) := by
      intro d
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by rw [hω j hj]; ring
    rw [key, b1, mul_zero] at b2
    exact zero_ne_one b2

/-- Frequencies reached by the square of a unit supported on `±i`. -/
def Near (i k : ZMod 9) : Prop := k = i ∨ k = -i ∨ k = 2 * i ∨ k = -(2 * i)

instance (i k : ZMod 9) : Decidable (Near i k) := by unfold Near; infer_instance

/-- Residuals attached to the frequency `i`, in both inputs. -/
def At (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) (i : ZMod 9) (l : OneIn) : Prop :=
  InL x y c l ∧ ∀ k, ¬ Near i k → l.1 k = 0 ∧ l.2 k = 0

variable {i : ZMod 9} {B : Finset (Fin H)}

lemma Block.part_far (b : Block x y i B) (h : Fin H → ℂ) {k : ZMod 9} (hk : ¬ Near i k) :
    (part x y c B h).1 k = 0 ∧ (part x y c B h).2 k = 0 := by
  simp only [Near, not_or] at hk
  obtain ⟨h1, h2, h3, h4⟩ := hk
  rw [part_fst, part_snd]
  exact ⟨sum_eq_zero fun j hj => by rw [sq_far (b.px j hj) h1 h2 h3 h4, mul_zero],
    sum_eq_zero fun j hj => by rw [sq_far (b.py j hj) h1 h2 h3 h4, mul_zero]⟩

/-- Combinations in a block without off-diagonal part give residuals at `i`. -/
lemma Block.at_of_off (E : Exact H x y c) (b : Block x y i B) (i0 : i ≠ 0) (ine : i ≠ -i)
    (h : Fin H → ℂ) (h1 : ∑ j ∈ B, h j * (x j i * y j (-i)) = 0)
    (h2 : ∑ j ∈ B, h j * (x j (-i) * y j i) = 0) : At x y c i (part x y c B h) := by
  refine ⟨?_, fun k hk => b.part_far h hk⟩
  let M := ∑ j ∈ B, h j • prods x y j
  have hM : ∀ k l, M k l = ∑ j ∈ B, h j * (x j k * y j l) := by
    intro k l
    simp [M, Matrix.sum_apply, prods, vecMulVec_apply]
  refine E.inL_of_diag B h (fun k => M k k) ?_ ?_
  · change M 0 0 = 0
    rw [hM]; exact sum_eq_zero fun j _ => by rw [E.red.x_zero]; ring
  · change M = _
    ext k l
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hkl : k = l
    · subst hkl
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hm; simp [hm]
      · simp
    · have hr : ∑ m, M m m * Matrix.single m m (1 : ℂ) k l = 0 := by
        refine sum_eq_zero fun m _ => ?_
        by_cases hm : m = k
        · subst hm; simp [hkl]
        · simp [hm]
      rw [hr, hM]
      by_cases k1 : k = i
      · by_cases l2 : l = -i
        · rw [k1, l2]; exact h1
        · exact sum_eq_zero fun j hj => by
            rw [b.py j hj l (fun e => hkl (k1.trans e.symm)) l2]; ring
      by_cases k2 : k = -i
      · by_cases l1 : l = i
        · rw [k2, l1]; exact h2
        · exact sum_eq_zero fun j hj => by
            rw [b.py j hj l l1 (fun e => hkl (k2.trans e.symm))]; ring
      · exact sum_eq_zero fun j hj => by rw [b.px j hj k k1 k2]; ring

lemma freq_more : ∀ i : ZMod 9, 3 * i ≠ 0 → (0 ≠ i ∧ 0 ≠ -i ∧ i - -i ≠ i ∧ i - -i ≠ -i) ∧
    3 * (-i) ≠ 0 := by decide

lemma sq_self {j : Fin H} (hi : 3 * i ≠ 0) (hp : ∀ k, k ≠ i → k ≠ -i → x j k = 0) :
    sq x c j i = 2 * (c j : ℂ) * x j i := by
  obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := freq_more i hi
  rw [sq, ite_eq_right (Ne.symm a1), add_eq_right]
  refine sum_eq_zero fun r _ => ?_
  by_cases h1 : r = i
  · rw [h1, sub_self, hp 0 a1 a2, mul_zero]
  by_cases h2 : r = -i
  · rw [h2, hp _ a3 a4, mul_zero]
  rw [hp r h1 h2, zero_mul]

/-- The three coefficients of a block combination that matter. -/
lemma Block.vals (b : Block x y i B) (hi : 3 * i ≠ 0) (h : Fin H → ℂ) :
    (part x y c B h).1 (2 * i) = ∑ j ∈ B, h j * x j i ^ 2 ∧
    (part x y c B h).1 i = 2 * ∑ j ∈ B, h j * ((c j : ℂ) * x j i) ∧
    (part x y c B h).2 (2 * -i) = ∑ j ∈ B, h j * y j (-i) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [part_fst]
    exact sum_congr rfl fun j hj => by rw [sq_double hi (b.px j hj)]
  · rw [part_fst, mul_sum]
    exact sum_congr rfl fun j hj => by rw [sq_self hi (b.px j hj)]; ring
  · rw [part_snd]
    refine sum_congr rfl fun j hj => ?_
    rw [sq_double (freq_more i hi).2 fun k h1 h2 => b.py j hj k (by rwa [neg_neg] at h2) h1]

/-- Two-point combination that cancels the off-diagonal row. -/
def pt (x y : Fin H → ZMod 9 → ℂ) (i : ZMod 9) (j j' : Fin H) : Fin H → ℂ :=
  Pi.single j (x j' i * y j' (-i)) - Pi.single j' (x j i * y j (-i))

lemma sum_pt {j j' : Fin H} (hj : j ∈ B) (hj' : j' ∈ B) (f : Fin H → ℂ) :
    ∑ a ∈ B, pt x y i j j' a * f a
      = (x j' i * y j' (-i)) * f j - (x j i * y j (-i)) * f j' := by
  simp only [pt, Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
    sum_ite_eq', hj, hj', ite_true]

lemma Block.at_pt (E : Exact H x y c) (b : Block x y i B) (i0 : i ≠ 0) (ine : i ≠ -i)
    {j j' : Fin H} (hj : j ∈ B) (hj' : j' ∈ B) : At x y c i (part x y c B (pt x y i j j')) := by
  refine b.at_of_off E i0 ine _ ?_ ?_
  · rw [sum_pt hj hj' fun a => x a i * y a (-i)]; ring
  · rw [sum_pt hj hj' fun a => x a (-i) * y a i]
    linear_combination -b.cross j hj j' hj'

/-- The two inputs of a block are not conjugate-proportional. -/
lemma Block.notprop (R : Reduced H x y) (b : Block x y i B) {κ : ℂ} (hκ : κ ≠ 0)
    (h : ∀ j ∈ B, x j i = κ * y j (-i)) : False := by
  apply b.indep
  refine ⟨(starRingEnd ℂ) κ / κ, fun j hj => ?_⟩
  have e := congrArg (starRingEnd ℂ) (h j hj)
  rw [map_mul, ← R.x_neg, ← R.y_neg, neg_neg] at e
  rw [e, h j hj]; field_simp

lemma Block.yn (R : Reduced H x y) (b : Block x y i B) {j : Fin H} (hj : j ∈ B) :
    y j (-i) ≠ 0 := by rw [R.y_neg]; simpa using b.yi j hj

/-- A block has a residual that is nonzero at `2 i` in the first input. -/
lemma Block.exX' (E : Exact H x y c) (b : Block x y i B) (hi : 3 * i ≠ 0) :
    ∃ j ∈ B, ∃ j' ∈ B, (part x y c B (pt x y i j j')).1 (2 * i) ≠ 0 := by
  obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts i hi
  by_contra hcon
  push Not at hcon
  have key : ∀ j ∈ B, ∀ j' ∈ B, (x j' i * y j' (-i)) * x j i ^ 2
      - (x j i * y j (-i)) * x j' i ^ 2 = 0 := by
    intro j hj j' hj'
    have := hcon j hj j' hj'
    rwa [(b.vals hi _).1, sum_pt hj hj' fun a => x a i ^ 2] at this
  rcases B.eq_empty_or_nonempty with rfl | ⟨j0, h0⟩
  · exact b.indep ⟨0, by simp⟩
  have x0 := b.xi j0 h0
  have y0 := b.yn E.red h0
  refine b.notprop E.red (div_ne_zero x0 y0) fun j hj => ?_
  have xj := b.xi j hj
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero x0 xj)
  linear_combination key j hj j0 h0

/-- The same for the second input. -/
lemma Block.exY' (E : Exact H x y c) (b : Block x y i B) (hi : 3 * i ≠ 0) :
    ∃ j ∈ B, ∃ j' ∈ B, (part x y c B (pt x y i j j')).2 (2 * -i) ≠ 0 := by
  obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts i hi
  by_contra hcon
  push Not at hcon
  have key : ∀ j ∈ B, ∀ j' ∈ B, (x j' i * y j' (-i)) * y j (-i) ^ 2
      - (x j i * y j (-i)) * y j' (-i) ^ 2 = 0 := by
    intro j hj j' hj'
    have := hcon j hj j' hj'
    rwa [(b.vals hi _).2.2, sum_pt hj hj' fun a => y a (-i) ^ 2] at this
  rcases B.eq_empty_or_nonempty with rfl | ⟨j0, h0⟩
  · exact b.indep ⟨0, by simp⟩
  have x0 := b.xi j0 h0
  have y0 := b.yn E.red h0
  refine b.notprop E.red (div_ne_zero x0 y0) fun j hj => ?_
  have yj := b.yn E.red hj
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero y0 yj)
  linear_combination -key j hj j0 h0

lemma Block.exX (E : Exact H x y c) (b : Block x y i B) (hi : 3 * i ≠ 0) :
    ∃ l, At x y c i l ∧ l.1 (2 * i) ≠ 0 := by
  obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts i hi
  obtain ⟨j, hj, j', hj', h⟩ := b.exX' E hi
  exact ⟨_, b.at_pt E i0 ine hj hj', h⟩

lemma Block.exY (E : Exact H x y c) (b : Block x y i B) (hi : 3 * i ≠ 0) :
    ∃ l, At x y c i l ∧ l.2 (2 * -i) ≠ 0 := by
  obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts i hi
  obtain ⟨j, hj, j', hj', h⟩ := b.exY' E hi
  exact ⟨_, b.at_pt E i0 ine hj hj', h⟩

/-- If residuals at `i` lie on one line with the right nonzero entries, relations inside the
block have no one-input part. -/
theorem Block.kill (E : Exact H x y c) (b : Block x y i B) (hi : 3 * i ≠ 0) {m : OneIn}
    (hm : ∀ l, At x y c i l → ∃ s : ℂ, l = s • m) (m1 : m.1 (2 * i) ≠ 0) (m2 : m.1 i ≠ 0)
    (m3 : m.2 (2 * -i) ≠ 0) (h : Fin H → ℂ) (h0 : ∑ j ∈ B, h j • prods x y j = 0) :
    part x y c B h = 0 := by
  obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts i hi
  have ent : ∀ k l, ∑ j ∈ B, h j * (x j k * y j l) = 0 := by
    intro k l
    have := congrFun (congrFun h0 k) l
    simpa [Matrix.sum_apply, prods, vecMulVec_apply] using this
  rcases B.eq_empty_or_nonempty with rfl | ⟨j0, hj0⟩
  · simp [part]
  have x0 := b.xi j0 hj0
  have y0 := b.yn E.red hj0
  have g0 := mul_ne_zero x0 y0
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have rows : ∀ j ∈ B, ∃ s : ℂ,
      (x j0 i * y j0 (-i)) * x j i ^ 2 - (x j i * y j (-i)) * x j0 i ^ 2 = s * m.1 (2 * i) ∧
      2 * ((x j0 i * y j0 (-i)) * ((c j : ℂ) * x j i)
        - (x j i * y j (-i)) * ((c j0 : ℂ) * x j0 i)) = s * m.1 i ∧
      (x j0 i * y j0 (-i)) * y j (-i) ^ 2 - (x j i * y j (-i)) * y j0 (-i) ^ 2
        = s * m.2 (2 * -i) := by
    intro j hj
    obtain ⟨s, hs⟩ := hm _ (b.at_pt E i0 ine hj hj0)
    obtain ⟨v1, v2, v3⟩ := b.vals (c := c) hi (pt x y i j j0)
    rw [sum_pt hj hj0 fun a => x a i ^ 2, hs] at v1
    rw [sum_pt hj hj0 fun a => (c a : ℂ) * x a i, hs] at v2
    rw [sum_pt hj hj0 fun a => y a (-i) ^ 2, hs] at v3
    exact ⟨s, v1.symm, v2.symm, v3.symm⟩
  have cy : ∀ j, (starRingEnd ℂ) (y j i) = y j (-i) := fun j => (E.red.y_neg j i).symm
  have cx : ∀ j, (starRingEnd ℂ) (x j i) = x j (-i) := fun j => (E.red.x_neg j i).symm
  have h2 : ∑ j ∈ B, h j * x j i ^ 2 = 0 := by
    refine two_value B (fun j => x j i) (fun j => y j i) h c
      (ε := m.2 (2 * -i) / m.1 (2 * i))
      (ζ := (y j0 (-i) ^ 2 - m.2 (2 * -i) / m.1 (2 * i) * x j0 i ^ 2) / (x j0 i * y j0 (-i)))
      (γ := m.1 i / (2 * m.1 (2 * i)))
      (δ := ((c j0 : ℂ) * x j0 i - m.1 i / (2 * m.1 (2 * i)) * x j0 i ^ 2) / (x j0 i * y j0 (-i)))
      (div_ne_zero m3 m1) (div_ne_zero m2 (mul_ne_zero two m1)) b.yi b.xi ?_ ?_ ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨s, v1, -, v3⟩ := rows j hj
      simp only [cy]
      field_simp
      linear_combination m.1 (2 * i) * v3 - m.2 (2 * -i) * v1
    · intro j hj
      obtain ⟨s, v1, v2, -⟩ := rows j hj
      simp only [cy]
      field_simp
      apply mul_left_cancel₀ x0
      linear_combination m.1 (2 * i) * v2 - m.1 i * v1
    · simp only [cx, cy]; exact b.indep
    · exact ent i i
    · simp only [cx, cy]; exact ent (-i) (-i)
    · simp only [cy]; exact ent i (-i)
  obtain ⟨s, hs⟩ := hm _ ⟨inL_of_rel (c := c) B h h0, fun k hk => b.part_far h hk⟩
  have v := (b.vals (c := c) hi h).1
  rw [h2, hs] at v
  have s0 : s = 0 := (mul_eq_zero.1 v).resolve_right m1
  rw [hs, s0, zero_smul]

end

end MaisO62
