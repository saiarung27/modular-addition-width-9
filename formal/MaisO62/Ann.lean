import MaisO62.Count

/-!
# Diagonals produced away from a support, and the joint component
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam}

/-- Coefficient vectors on the primitive units annihilated by the third factor on `S`. -/
def AnnM (Z : Fam) (S : Finset (Fin 11)) : Submodule ℂ (ZMod 9 → ℂ) where
  carrier := {v | (∀ k ∉ six, v k = 0) ∧ ∀ t ∈ S, Z t ⬝ᵥ v = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => dotProduct_zero _⟩
  add_mem' := fun {a b} ha hb => ⟨fun k hk => by simp [ha.1 k hk, hb.1 k hk],
    fun t ht => by rw [dotProduct_add, ha.2 t ht, hb.2 t ht, add_zero]⟩
  smul_mem' := fun r a ha => ⟨fun k hk => by simp [ha.1 k hk],
    fun t ht => by rw [dotProduct_smul, ha.2 t ht, smul_zero]⟩

lemma mem_AnnM {S : Finset (Fin 11)} {v : ZMod 9 → ℂ} :
    v ∈ AnnM Z S ↔ (∀ k ∉ six, v k = 0) ∧ ∀ t ∈ S, Z t ⬝ᵥ v = 0 := Iff.rfl

/-- The combination with coefficients `Z t ⬝ v` is the diagonal matrix of `v`. -/
lemma Tri.comb (T : Tri X Y Z) (v : ZMod 9 → ℂ) (k l : ZMod 9) :
    ∑ t, (Z t ⬝ᵥ v) * (X t k * Y t l) = if k = l ∧ k ∈ six then v k else 0 := by
  simp only [dotProduct, sum_mul]
  rw [sum_comm]
  have : ∀ m, ∑ t, Z t m * v m * (X t k * Y t l) = v m * ∑ t, X t k * Y t l * Z t m := by
    intro m; rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  simp only [this, T.tens]
  rw [Finset.sum_eq_single l]
  · by_cases h : k = l
    · subst h; by_cases h6 : k ∈ six <;> simp [h6]
    · simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma Tri.ann_self (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) {v : ZMod 9 → ℂ}
    (hv : v ∈ AnnM Z (supp X i)) : v i = 0 := by
  have h := T.comb v i i
  rw [sum_eq_zero] at h
  · simpa [hi] using h.symm
  · intro t _
    by_cases ht : X t i = 0
    · rw [ht]; ring
    · rw [hv.2 t (mem_supp.2 ht), zero_mul]

lemma supp_neg (Xn : ∀ t k, X t (-k) = conj (X t k)) (i : ZMod 9) : supp X (-i) = supp X i := by
  ext t; simp [Xn]

lemma Tri.ann_neg (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) {v : ZMod 9 → ℂ}
    (hv : v ∈ AnnM Z (supp X i)) : v (-i) = 0 :=
  T.ann_self (six_neg i hi) (by rwa [supp_neg T.Xn])

/-- Conjugate reflection preserves the annihilator. -/
lemma ann_star (Zn : ∀ t k, Z t (-k) = conj (Z t k)) {S : Finset (Fin 11)} {v : ZMod 9 → ℂ}
    (hv : v ∈ AnnM Z S) : (fun k => conj (v (-k))) ∈ AnnM Z S := by
  refine ⟨fun k hk => ?_, fun t ht => ?_⟩
  · have : -k ∉ six := fun h => hk (by have := six_neg _ h; rwa [neg_neg] at this)
    simp [hv.1 _ this]
  · have h := congrArg conj (hv.2 t ht)
    rw [map_zero] at h
    rw [← h]
    simp only [dotProduct, map_sum, map_mul, ← Zn]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod 9))]
    simp

/-- Dimension of the annihilator. -/
lemma finrank_ann (Zo : ∀ t, ∀ k ∉ six, Z t k = 0) (S : Finset (Fin 11)) :
    finrank ℂ (AnnM Z S) + rk ℂ Z S = 6 := by
  classical
  let N : Matrix S six ℂ := Matrix.of fun t l => Z t.1 l.1
  let ρ : (ZMod 9 → ℂ) →ₗ[ℂ] (six → ℂ) := LinearMap.funLeft ℂ ℂ (fun l : six => l.1)
  have hρ : ∀ v l, ρ v l = v l.1 := fun _ _ => rfl
  have h1 : rk ℂ Z S = N.rank := by
    have h2 := rk_ker_eq ρ Z S ⊥ (by simp [Submodule.zero_mem]) (by
      intro v hv h0
      have hoff : sp ℂ Z S ≤ AnnM (fun _ => 0) ∅ := Submodule.span_le.2 (by
        rintro _ ⟨t, _, rfl⟩; exact ⟨Zo t, by simp⟩)
      rw [Submodule.mem_bot]
      funext k
      by_cases hk : k ∈ six
      · exact congrFun h0 ⟨k, hk⟩
      · exact (hoff hv).1 k hk)
    rw [finrank_bot, add_zero] at h2
    rw [← h2, ← Matrix.finrank_span_range_row N]
    have : Set.range N.row = (fun t => ρ (Z t)) '' S := by
      ext v; constructor
      · rintro ⟨t, rfl⟩; exact ⟨t.1, t.2, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
    rw [this]; rfl
  let e : AnnM Z S ≃ₗ[ℂ] LinearMap.ker N.mulVecLin :=
    { toFun := fun v => ⟨ρ v.1, by
        rw [LinearMap.mem_ker]; funext t
        have := v.2.2 t.1 t.2
        change ∑ l : six, Z t.1 l.1 * v.1 l.1 = 0
        rw [Finset.sum_coe_sort six fun l => Z t.1 l * v.1 l, ← this]
        exact sum_subset (subset_univ six) fun l _ hl => by rw [Zo _ l hl, zero_mul]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun k => if h : k ∈ six then w.1 ⟨k, h⟩ else 0, fun k hk => by simp [hk],
        fun t ht => by
          have := congrFun (LinearMap.mem_ker.1 w.2) ⟨t, ht⟩
          change ∑ l : six, Z t l.1 * w.1 l = 0 at this
          refine Eq.trans ?_ this
          rw [dotProduct, ← sum_subset (subset_univ six) fun l _ hl => by simp [hl],
            ← Finset.sum_coe_sort six]
          exact sum_congr rfl fun l _ => by simp⟩
      left_inv := fun v => by
        apply Subtype.ext; funext k
        by_cases hk : k ∈ six
        · simp [hk, hρ]
        · simp [hk, v.2.1 k hk]
      right_inv := fun w => by
        apply Subtype.ext; funext l
        simp [hρ] }
  have h3 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    six_card] at h3
  rw [e.finrank_eq, h1]; omega

/-- More dimensions than conditions leave a nonzero vector. -/
lemma exists_kill {V : Type*} [AddCommGroup V] [Module ℂ V] (A : Submodule ℂ V)
    [FiniteDimensional ℂ A] {n : ℕ} (g : V →ₗ[ℂ] (Fin n → ℂ)) (h : n < finrank ℂ A) :
    ∃ v ∈ A, v ≠ 0 ∧ g v = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict A)
  have h2 : finrank ℂ (LinearMap.range (g.domRestrict A)) ≤ n := by
    have := Submodule.finrank_le (LinearMap.range (g.domRestrict A))
    rwa [finrank_fin_fun] at this
  have : 0 < finrank ℂ (LinearMap.ker (g.domRestrict A)) := by omega
  obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).1 this
  exact ⟨w.1.1, w.1.2, fun h0 => hw (Subtype.ext (Subtype.ext h0)), w.2⟩

/-! ### Exterior labels and the joint component -/

/-- The four labels away from `±i`. -/
def Js (i : ZMod 9) : Finset (ZMod 9) := six.filter fun k => k ≠ i ∧ k ≠ -i

lemma Js_facts : ∀ i ∈ six, (Js i).card = 4 ∧ Js i ⊆ six.erase i ∧ -i ∈ six.erase i ∧ -i ∉ Js i ∧
    ∀ k ∈ six, k ∉ Js i → k = i ∨ k = -i := by decide

lemma Js_neg : ∀ i ∈ six, ∀ k ∈ Js i, -k ∈ Js i := by decide

/-- Restriction of a vector to a set of labels. -/
def res (A : Finset (ZMod 9)) (v : ZMod 9 → ℂ) : ZMod 9 → ℂ := fun k => if k ∈ A then v k else 0

lemma dot_res (z v : ZMod 9 → ℂ) (A : Finset (ZMod 9)) :
    z ⬝ᵥ v = z ⬝ᵥ res A v + z ⬝ᵥ res Aᶜ v := by
  rw [← dotProduct_add]; congr 1; funext k
  by_cases hk : k ∈ A <;> simp [res, hk]

/-- Positions outside the support that take part in diagonal combinations. -/
def act (X Z : Fam) (i : ZMod 9) : Finset (Fin 11) := by
  classical
  exact univ.filter fun t => X t i = 0 ∧ ∃ v ∈ AnnM Z (supp X i), Z t ⬝ᵥ v ≠ 0

lemma mem_act {i : ZMod 9} {t : Fin 11} :
    t ∈ act X Z i ↔ X t i = 0 ∧ ∃ v ∈ AnnM Z (supp X i), Z t ⬝ᵥ v ≠ 0 := by
  simp [act]

/-- The active products together with the four exterior units. -/
def joint (X Z : Fam) (i : ZMod 9) : Finset (Fin 11 ⊕ ZMod 9) := (act X Z i).disjSum (Js i)

@[simp] lemma inl_mem_joint {i : ZMod 9} {t : Fin 11} :
    Sum.inl t ∈ joint X Z i ↔ t ∈ act X Z i := by simp [joint]
@[simp] lemma inr_mem_joint {i k : ZMod 9} :
    Sum.inr k ∈ joint X Z i ↔ k ∈ Js i := by simp [joint]
lemma joint_left (i : ZMod 9) : (joint X Z i).toLeft = act X Z i := by ext; simp
lemma joint_right (i : ZMod 9) : (joint X Z i).toRight = Js i := by ext; simp

lemma act_zero {i : ZMod 9} {t : Fin 11} (ht : t ∉ act X Z i) {v : ZMod 9 → ℂ}
    (hv : v ∈ AnnM Z (supp X i)) : Z t ⬝ᵥ v = 0 := by
  by_contra h
  by_cases hx : X t i = 0
  · exact ht (mem_act.2 ⟨hx, v, hv, h⟩)
  · exact h (hv.2 t (mem_supp.2 hx))

/-- Bilinear forms vanishing on active products vanish on all produced diagonals. -/
lemma Tri.transfer (T : Tri X Y Z) {i : ZMod 9} {v : ZMod 9 → ℂ}
    (hv : v ∈ AnnM Z (supp X i)) (w : ZMod 9 → ZMod 9 → ℂ)
    (hw : ∀ t ∈ act X Z i, ∑ k, ∑ l, w k l * (X t k * Y t l) = 0) :
    ∑ k, w k k * v k = 0 := by
  have h1 : ∑ t, (Z t ⬝ᵥ v) * ∑ k, ∑ l, w k l * (X t k * Y t l) = 0 := by
    refine sum_eq_zero fun t _ => ?_
    by_cases ht : t ∈ act X Z i
    · rw [hw t ht, mul_zero]
    · rw [act_zero ht hv, zero_mul]
  have h2 : ∑ t, (Z t ⬝ᵥ v) * ∑ k, ∑ l, w k l * (X t k * Y t l)
      = ∑ k, ∑ l, w k l * ∑ t, (Z t ⬝ᵥ v) * (X t k * Y t l) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
  rw [h2] at h1
  rw [← h1]
  refine sum_congr rfl fun k _ => ?_
  simp only [T.comb]
  rw [Finset.sum_eq_single k]
  · by_cases hk : k ∈ six
    · simp [hk]
    · simp [hk, hv.1 k hk]
  · intro l _ hl; simp [Ne.symm hl]
  · simp

/-- Relations among active products and exterior units come from the annihilator. -/
lemma Tri.rel_joint (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) (d : Fin 11 ⊕ ZMod 9 → ℂ)
    (hd : ∑ a ∈ joint X Z i, d a • fam X Y a = 0) :
    res (Js i) (fun k => d (Sum.inr k)) ∈ AnnM Z (supp X i) ∧
      ∀ t ∈ act X Z i, d (Sum.inl t) = -(Z t ⬝ᵥ res (Js i) fun k => d (Sum.inr k)) := by
  classical
  obtain ⟨-, hJ, -, -, -⟩ := Js_facts i hi
  have hJ6 : ∀ k ∈ Js i, k ∈ six := fun k hk => (mem_erase.1 (hJ hk)).2
  let d' : Fin 11 ⊕ ZMod 9 → ℂ := Sum.elim (fun t => if t ∈ act X Z i then d (Sum.inl t) else 0)
    (res (Js i) fun k => d (Sum.inr k))
  have h1 : ∑ a ∈ Qs, d' a • fam X Y a = 0 := by
    rw [sum_split, joint_left, joint_right] at hd
    rw [sum_split, Qs_left, Qs_right, ← hd]
    simp only [d', Sum.elim_inl, Sum.elim_inr, res, ite_smul, zero_smul, sum_ite_mem, univ_inter]
    rw [inter_eq_right.2 hJ6]
  have h2 := T.rel d' h1
  have h3 : ∀ t, ∑ l ∈ six, d' (Sum.inr l) * Z t l
      = Z t ⬝ᵥ res (Js i) fun k => d (Sum.inr k) := by
    intro t
    rw [dotProduct, ← sum_subset (subset_univ six) fun l _ hl => by rw [T.Zo t l hl, zero_mul]]
    exact sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨⟨fun k hk => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · have : k ∉ Js i := fun h => hk (hJ6 k h)
    simp [res, this]
  · have := h2 t
    rw [h3] at this
    have hna : t ∉ act X Z i := fun h => (mem_supp.1 ht) (mem_act.1 h).1
    simp only [d', Sum.elim_inl, hna, ite_false] at this
    exact neg_eq_zero.1 this.symm
  · have := h2 t
    rw [h3] at this
    simpa only [d', Sum.elim_inl, ht, ite_true] using this

lemma ann_Js (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) {v : ZMod 9 → ℂ}
    (hv : v ∈ AnnM Z (supp X i)) : res (Js i) v = v := by
  obtain ⟨-, -, -, -, h5⟩ := Js_facts i hi
  funext k
  by_cases hk : k ∈ Js i
  · simp [res, hk]
  · simp only [res, hk, ite_false]
    by_cases h6 : k ∈ six
    · rcases h5 k h6 hk with rfl | rfl
      · exact (T.ann_self hi hv).symm
      · exact (T.ann_neg hi hv).symm
    · exact (hv.1 k h6).symm

/-- The converse: every annihilated vector gives a relation. -/
lemma Tri.joint_rel (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) {v : ZMod 9 → ℂ}
    (hv : v ∈ AnnM Z (supp X i)) :
    ∑ a ∈ joint X Z i, (Sum.elim (fun t => -(Z t ⬝ᵥ v)) v : Fin 11 ⊕ ZMod 9 → ℂ) a • fam X Y a
      = 0 := by
  rw [sum_split, joint_left, joint_right]
  simp only [Sum.elim_inl, Sum.elim_inr, fam_inl, fam_inr]
  ext k l
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply,
    smul_eq_mul, Matrix.zero_apply, Matrix.single_apply]
  have h1 := T.comb v k l
  rw [← sum_subset (subset_univ (act X Z i)) fun t _ ht => by rw [act_zero ht hv, zero_mul]] at h1
  have h2 : ∑ t ∈ act X Z i, -(Z t ⬝ᵥ v) * (X t k * Y t l)
      = -∑ t ∈ act X Z i, (Z t ⬝ᵥ v) * (X t k * Y t l) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ => by ring
  rw [h2, h1]
  have hv' := congrFun (ann_Js T hi hv) k
  by_cases hkl : k = l
  · subst hkl
    by_cases hk : k ∈ Js i
    · have h6 : k ∈ six := (mem_erase.1 ((Js_facts i hi).2.1 hk)).2
      rw [Finset.sum_eq_single k]
      · simp [h6]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hk h
    · have v0 : v k = 0 := by rw [← hv']; simp [res, hk]
      rw [sum_eq_zero]
      · simp [v0]
      · intro b hb
        have : b ≠ k := by rintro rfl; exact hk hb
        simp [this]
  · rw [sum_eq_zero]
    · simp [hkl]
    · intro b _
      have : ¬ (b = k ∧ b = l) := fun e => hkl (e.1.symm.trans e.2)
      simp [this]

/-- The joint component is connected unless the exterior labels split. -/
theorem Tri.joint_conn (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six)
    (hsep : ∀ A ⊆ Js i, A.Nonempty → A ≠ Js i →
      (∀ v ∈ AnnM Z (supp X i), res A v ∈ AnnM Z (supp X i) ∧ res Aᶜ v ∈ AnnM Z (supp X i)) →
      (∀ t, X t i = 0 → (∀ v ∈ AnnM Z (supp X i), Z t ⬝ᵥ res A v = 0) ∨
        (∀ v ∈ AnnM Z (supp X i), Z t ⬝ᵥ res Aᶜ v = 0)) → False) :
    Conn ℂ (fam X Y) (joint X Z i) := by
  classical
  obtain ⟨hJc, hJ, -, -, -⟩ := Js_facts i hi
  have hJne : (Js i).Nonempty := card_pos.1 (by omega)
  refine ⟨by obtain ⟨k, hk⟩ := hJne; exact ⟨Sum.inr k, by simpa⟩, fun A hA h1 h2 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hAr : A.toRight ⊆ Js i := fun k hk => inr_mem_joint.1 (hA (mem_toRight.1 hk))
  have hAl : A.toLeft ⊆ act X Z i := fun k hk => inl_mem_joint.1 (hA (mem_toLeft.1 hk))
  -- a split relation gives the restricted vector again
  have key : ∀ v ∈ AnnM Z (supp X i), res A.toRight v ∈ AnnM Z (supp X i) ∧
      ∀ t ∈ act X Z i, (if t ∈ A.toLeft then Z t ⬝ᵥ v else 0) = Z t ⬝ᵥ res A.toRight v := by
    intro v hv
    have h3 := hcon _ (T.joint_rel hi hv)
    have h4 : ∑ a ∈ joint X Z i, (if a ∈ A then
        (Sum.elim (fun t => -(Z t ⬝ᵥ v)) v : Fin 11 ⊕ ZMod 9 → ℂ) a else 0) • fam X Y a = 0 := by
      simp only [ite_smul, zero_smul]
      rw [sum_ite_mem, inter_eq_right.2 hA]; exact h3
    obtain ⟨a1, a2⟩ := T.rel_joint hi _ h4
    have e : (res (Js i) fun k => if (Sum.inr k : Fin 11 ⊕ ZMod 9) ∈ A then
        (Sum.elim (fun t => -(Z t ⬝ᵥ v)) v : Fin 11 ⊕ ZMod 9 → ℂ) (Sum.inr k) else 0)
        = res A.toRight v := by
      funext k
      by_cases hk : k ∈ A.toRight
      · have hk' := mem_toRight.1 hk
        simp [res, hAr hk, hk, hk']
      · have hk' : (Sum.inr k : Fin 11 ⊕ ZMod 9) ∉ A := fun h => hk (mem_toRight.2 h)
        simp [res, hk, hk']
    rw [e] at a1 a2
    refine ⟨a1, fun t ht => ?_⟩
    have := a2 t ht
    by_cases hA' : (Sum.inl t : Fin 11 ⊕ ZMod 9) ∈ A
    · simp only [hA', ite_true, Sum.elim_inl, neg_inj] at this
      simp [mem_toLeft, hA', this]
    · simp only [hA', ite_false] at this
      simp [mem_toLeft, hA', neg_eq_zero.1 this.symm]
  have rv : ∀ v, res (A.toRight)ᶜ v = v - res A.toRight v := by
    intro v; funext k
    by_cases hk : k ∈ A.toRight <;> simp [res, hk]
  by_cases hr1 : A.toRight = ∅
  · -- only products
    obtain ⟨a, ha⟩ := h1
    rcases a with t | k
    · have ht := hAl (mem_toLeft.2 ha)
      obtain ⟨-, v, hv, hne⟩ := mem_act.1 ht
      have := (key v hv).2 t ht
      rw [hr1] at this
      have e0 : res ∅ v = 0 := by funext k; simp [res]
      rw [e0, dotProduct_zero] at this
      simp only [mem_toLeft, ha, ite_true] at this
      exact hne this
    · have : k ∈ A.toRight := mem_toRight.2 ha
      rw [hr1] at this; simp at this
  by_cases hr2 : A.toRight = Js i
  · -- all units, a product is missing
    apply h2
    refine Subset.antisymm hA fun a ha => ?_
    rcases a with t | k
    · by_contra hn
      have ht := inl_mem_joint.1 ha
      obtain ⟨-, v, hv, hne⟩ := mem_act.1 ht
      have := (key v hv).2 t ht
      rw [hr2, ann_Js T hi hv] at this
      simp only [mem_toLeft, hn, ite_false] at this
      exact hne this.symm
    · exact mem_toRight.1 (by rw [hr2]; exact inr_mem_joint.1 ha)
  refine hsep A.toRight hAr (Finset.ne_empty_iff_nonempty.1 hr1) hr2 (fun v hv => ⟨(key v hv).1, ?_⟩)
    fun t htx => ?_
  · rw [rv]; exact Submodule.sub_mem _ hv (key v hv).1
  · by_cases ht : t ∈ act X Z i
    · by_cases hA' : t ∈ A.toLeft
      · right; intro v hv
        have := (key v hv).2 t ht
        rw [ite_eq_left hA'] at this
        rw [rv, dotProduct_sub, this, sub_self]
      · left; intro v hv
        have := (key v hv).2 t ht
        rw [ite_eq_right hA'] at this
        exact this.symm
    · left; intro v hv; exact act_zero ht (key v hv).1

/-- Rank of the joint component, with room for the unit at `-i` and any inactive product. -/
lemma Tri.joint_rank (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) :
    rk ℂ (fam X Y) (joint X Z i) + rk ℂ Y (supp X i) ≤ 10 ∧
      ((∃ t, X t i = 0 ∧ t ∉ act X Z i) →
        rk ℂ (fam X Y) (joint X Z i) + rk ℂ Y (supp X i) ≤ 9) := by
  classical
  obtain ⟨hJc, hJ, hni, hniJ, -⟩ := Js_facts i hi
  -- rank of the cut
  have hcon := rk_contract (u := ext X) (v := ext Y) (s := Qs) (T := cut X i) i fun _ => mem_cut
  have h11 := T.rk_eq
  change rk ℂ (fam X Y) (cut X i) + _ ≤ rk ℂ (fam X Y) Qs at hcon
  have hYS : rk ℂ Y (supp X i) ≤ rk ℂ (ext Y) (Qs \ cut X i) := by
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    refine apply_mem_sp (f := ext Y) (a := Sum.inl t) (mem_sdiff.2 ⟨by simp, fun h => ?_⟩)
    exact mem_supp.1 (mem_coe.1 ht) (inl_mem_cut.1 h)
  let K1 := insert (Sum.inr (-i)) (joint X Z i)
  have hsub1 : K1 ⊆ cut X i := by
    intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · exact inr_mem_cut.2 hni
    · rcases a with t | k
      · exact inl_mem_cut.2 (mem_act.1 (inl_mem_joint.1 ha)).1
      · exact inr_mem_cut.2 (hJ (inr_mem_joint.1 ha))
  have hs1 : sp ℂ (fam X Y) (joint X Z i) < sp ℂ (fam X Y) K1 := by
    refine lt_of_le_of_ne (sp_mono _ (subset_insert _ _)) fun e => ?_
    have h1 : fam X Y (Sum.inr (-i)) ∈ sp ℂ (fam X Y) (joint X Z i) := by
      rw [e]; exact apply_mem_sp (mem_insert_self _ _)
    have h2 : sp ℂ (fam X Y) (joint X Z i) ≤ LinearMap.ker (en (-i) (-i)) :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        rcases a with t | k
        · change X t (-i) * Y t (-i) = 0
          rw [T.Xn, (mem_act.1 (inl_mem_joint.1 ha)).1]; simp
        · change en (-i) (-i) (fam X Y (Sum.inr k)) = 0
          have : k ≠ -i := by rintro rfl; exact hniJ (inr_mem_joint.1 ha)
          rw [fam_inr, en_single]; simp [this])
    have h3 : en (-i) (-i) (fam X Y (Sum.inr (-i))) = 0 := h2 h1
    rw [fam_inr, en_single] at h3; simp at h3
  have r1 : rk ℂ (fam X Y) (joint X Z i) < rk ℂ (fam X Y) K1 :=
    Submodule.finrank_lt_finrank_of_lt hs1
  have r2 := rk_mono (K := ℂ) (fam X Y) hsub1
  refine ⟨by omega, ?_⟩
  rintro ⟨t, ht, hta⟩
  have hs2 : sp ℂ (fam X Y) K1 < sp ℂ (fam X Y) (cut X i) := by
    refine lt_of_le_of_ne (sp_mono _ hsub1) fun e => ?_
    have h1 : fam X Y (Sum.inl t) ∈ sp ℂ (fam X Y) K1 := by
      rw [e]; exact apply_mem_sp (inl_mem_cut.2 ht)
    obtain ⟨d, hd⟩ := mem_sp.1 h1
    have hnK : Sum.inr (-i) ∉ joint X Z i := fun h => hniJ (inr_mem_joint.1 h)
    rw [sum_insert hnK] at hd
    -- the coefficient of the unit at `-i` vanishes
    have hd0 : d (Sum.inr (-i)) = 0 := by
      have h2 := congrArg (en (-i) (-i)) hd
      rw [map_add, map_smul, map_sum, sum_eq_zero, add_zero, fam_inr, en_single] at h2
      · have h3 : en (-i) (-i) (fam X Y (Sum.inl t)) = 0 := by
          change X t (-i) * Y t (-i) = 0
          rw [T.Xn, ht]; simp
        rw [h3] at h2; simpa using h2
      · intro a ha
        rw [map_smul]
        rcases a with s | k
        · have : en (-i) (-i) (fam X Y (Sum.inl s)) = 0 := by
            change X s (-i) * Y s (-i) = 0
            rw [T.Xn, (mem_act.1 (inl_mem_joint.1 ha)).1]; simp
          rw [this, smul_zero]
        · have : k ≠ -i := by rintro rfl; exact hnK ha
          rw [fam_inr, en_single]; simp [this]
    rw [hd0, zero_smul, zero_add] at hd
    -- a full relation with coefficient `-1` at `t`
    let d' : Fin 11 ⊕ ZMod 9 → ℂ := fun a =>
      (if a ∈ joint X Z i then d a else 0) - if a = Sum.inl t then 1 else 0
    have hJ6 : joint X Z i ⊆ Qs := by
      intro a ha
      rcases a with s | k
      · simp
      · exact (inr_mem_Qs k).2 (mem_erase.1 (hJ (inr_mem_joint.1 ha))).2
    have h4 : ∑ a ∈ Qs, d' a • fam X Y a = 0 := by
      simp only [d', sub_smul, sum_sub_distrib, ite_smul, zero_smul, one_smul]
      rw [sum_ite_mem, inter_eq_right.2 hJ6, hd, sum_ite_eq', ite_eq_left (inl_mem_Qs t), sub_self]
    have h5 := T.rel d' h4
    let v : ZMod 9 → ℂ := res (Js i) fun k => d (Sum.inr k)
    have h6 : ∀ s, ∑ l ∈ six, d' (Sum.inr l) * Z s l = Z s ⬝ᵥ v := by
      intro s
      rw [dotProduct, ← sum_subset (subset_univ six) fun l _ hl => by rw [T.Zo s l hl, zero_mul]]
      refine sum_congr rfl fun l _ => ?_
      by_cases hl : l ∈ Js i <;> simp [d', v, res, hl, mul_comm]
    have hv : v ∈ AnnM Z (supp X i) := by
      refine ⟨fun k hk => ?_, fun s hs => ?_⟩
      · have : k ∉ Js i := fun h => hk (mem_erase.1 (hJ h)).2
        simp [v, res, this]
      · have h7 := h5 s
        rw [h6] at h7
        have n1 : s ∉ act X Z i := fun h => (mem_supp.1 hs) (mem_act.1 h).1
        have n2 : s ≠ t := by rintro rfl; exact (mem_supp.1 hs) ht
        have : d' (Sum.inl s) = 0 := by simp [d', n1, n2]
        rw [this] at h7
        exact neg_eq_zero.1 h7.symm
    have h8 := h5 t
    rw [h6, act_zero hta hv] at h8
    simp [d', hta] at h8
  have r3 : rk ℂ (fam X Y) K1 < rk ℂ (fam X Y) (cut X i) :=
    Submodule.finrank_lt_finrank_of_lt hs2
  omega

/-- A connected joint component costs at least seven. -/
lemma Tri.joint_bound (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six)
    (hc : Conn ℂ (fam X Y) (joint X Z i)) :
    rk ℂ (ext X) (joint X Z i) + rk ℂ (ext Y) (joint X Z i) ≤ rk ℂ (fam X Y) (joint X Z i) + 1 ∧
      4 ≤ rk ℂ (ext X) (joint X Z i) ∧ 4 ≤ rk ℂ (ext Y) (joint X Z i) := by
  have hJ := (Js_facts i hi).1
  have h1 := card_le_rk X (joint X Z i)
  have h2 := card_le_rk Y (joint X Z i)
  rw [joint_right, hJ] at h1 h2
  refine ⟨hc.bound _ fun a _ h => ?_, h1, h2⟩
  rcases a with t | k
  · exact T.Xnz t h
  · have := congrFun h k
    simp [ext] at this

/-- `e_i` is in the span of either other factor on a support. -/
lemma Tri.two_le (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) : 2 ≤ rk ℂ Y (supp X i) := by
  have hm : ∀ l, (l = i ∨ l = -i) → (Pi.single l 1 : ZMod 9 → ℂ) ∈ sp ℂ Y (supp X i) := by
    intro l hl
    have hl6 : l ∈ six := by rcases hl with rfl | rfl; exacts [hi, six_neg _ hi]
    have : (Pi.single l 1 : ZMod 9 → ℂ) = ∑ t ∈ supp X i, (X t l * Z t l) • Y t := by
      funext m
      have h1 := T.tens l m l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_subset (subset_univ (supp X i)) fun t _ ht => by
        have h0 : X t i = 0 := by by_contra h; exact ht (mem_supp.2 h)
        have : X t l = 0 := by
          rcases hl with rfl | rfl
          · exact h0
          · rw [T.Xn, h0, map_zero]
        rw [this]; ring]
      rw [sum_congr rfl fun t _ => (by ring : X t l * Z t l * Y t m = X t l * Y t m * Z t l), h1]
      by_cases h : l = m
      · subst h; simp [hl6]
      · simp [h, Ne.symm h]
    rw [this]; exact sum_mem_sp _ _ _
  have hli : LinearIndependent ℂ ![(Pi.single i 1 : ZMod 9 → ℂ), Pi.single (-i) 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ne := six_ne_neg i hi
    have e1 := congrFun hst i
    have e2 := congrFun hst (-i)
    simp [Pi.single_apply, ne, Ne.symm ne] at e1 e2
    exact ⟨e1, e2⟩
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  refine h1.symm.le.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
  rintro _ ⟨a, rfl⟩
  fin_cases a
  exacts [hm i (Or.inl rfl), hm (-i) (Or.inr rfl)]

lemma supp_card (X : Fam) (i : ZMod 9) :
    (univ.filter fun t => X t i = 0).card + (supp X i).card = 11 := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 11))) (fun t => X t i = 0)
  rw [card_univ, Fintype.card_fin] at this
  exact this

end

end MaisO62
