import MaisO62.RankThirteenOut

/-!
# The eleven-product core and its third factor
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

abbrev Fam := Fin 11 → ZMod 9 → ℂ

/-- All eleven products together with the six primitive units. -/
def Qs : Finset (Fin 11 ⊕ ZMod 9) := univ.disjSum six

@[simp] lemma inl_mem_Qs (t : Fin 11) : (Sum.inl t : Fin 11 ⊕ ZMod 9) ∈ Qs := by simp [Qs]
@[simp] lemma inr_mem_Qs (i : ZMod 9) : (Sum.inr i : Fin 11 ⊕ ZMod 9) ∈ Qs ↔ i ∈ six := by
  simp [Qs]

lemma Qs_right : Qs.toRight = six := by ext; simp
lemma Qs_left : Qs.toLeft = univ := by ext; simp
lemma six_card : six.card = 6 := by decide
lemma six_neg : ∀ i ∈ six, -i ∈ six := by decide
lemma six_ne_neg : ∀ i ∈ six, i ≠ -i := by decide
lemma six_ne_zero : ∀ i ∈ six, i ≠ 0 := by decide
lemma mem_six {i : ZMod 9} : i ∈ six ↔ 3 * i ≠ 0 := by simp [six]

/-- The symmetric tensor identity with its nondegeneracy, for an ordered triple of factors. -/
structure Tri (X Y Z : Fam) : Prop where
  Xn : ∀ t k, X t (-k) = conj (X t k)
  Yn : ∀ t k, Y t (-k) = conj (Y t k)
  Zn : ∀ t k, Z t (-k) = conj (Z t k)
  Xo : ∀ t, ∀ k ∉ six, X t k = 0
  Yo : ∀ t, ∀ k ∉ six, Y t k = 0
  Zo : ∀ t, ∀ k ∉ six, Z t k = 0
  tens : ∀ k l m, ∑ t, X t k * Y t l * Z t m = if k = l ∧ l = m ∧ k ∈ six then 1 else 0
  li : ∀ d : Fin 11 → ℂ, ∑ t, d t • prods X Y t = 0 → d = 0
  conn : Conn ℂ (fam X Y) Qs

/-- The core: input factors with their square constraints. -/
structure Core (X Y Z : Fam) (c : Fin 11 → ℝ) : Prop where
  tri : Tri X Y Z
  sqX : ∀ m k, ∑ t, Z t m * sq X c t k = 0
  sqY : ∀ m k, ∑ t, Z t m * sq Y c t k = 0

variable {X Y Z : Fam}

lemma Tri.unit (T : Tri X Y Z) {m : ZMod 9} (hm : m ∈ six) :
    ∑ t, Z t m • prods X Y t = Matrix.single m m 1 := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
    Matrix.single_apply]
  have := T.tens k l m
  rw [sum_congr rfl fun t _ => by rw [mul_comm]] at this
  rw [this]
  by_cases h1 : m = k
  · subst h1
    by_cases h2 : m = l
    · subst h2; simp [hm]
    · simp [h2, Ne.symm h2]
  · by_cases h2 : m = l
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h2]

/-- Coefficients of a relation on the products are determined by those on the units. -/
lemma Tri.rel (T : Tri X Y Z) (d : Fin 11 ⊕ ZMod 9 → ℂ) (h : ∑ a ∈ Qs, d a • fam X Y a = 0)
    (t : Fin 11) : d (Sum.inl t) = -∑ l ∈ six, d (Sum.inr l) * Z t l := by
  rw [sum_split, Qs_left, Qs_right] at h
  simp only [fam_inl, fam_inr] at h
  have h1 : ∑ t, (d (Sum.inl t) + ∑ l ∈ six, d (Sum.inr l) * Z t l) • prods X Y t = 0 := by
    simp only [add_smul, sum_add_distrib, sum_smul]
    rw [sum_comm (s := univ) (t := six)]
    rw [← h]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    rw [← T.unit hl, smul_sum]
    exact sum_congr rfl fun t _ => by rw [mul_smul]
  have := congrFun (T.li _ h1) t
  exact eq_neg_of_add_eq_zero_left this

lemma Tri.nz (T : Tri X Y Z) (t : Fin 11) : prods X Y t ≠ 0 := by
  intro h
  have := congrFun (T.li (Pi.single t 1) (by
    rw [Finset.sum_eq_single t]
    · simp [h]
    · intro b _ hb; simp [hb]
    · simp)) t
  simp at this

lemma Tri.Xnz (T : Tri X Y Z) (t : Fin 11) : X t ≠ 0 := fun h => T.nz t (by
  ext k l; simp [prods, vecMulVec_apply, h])

lemma Tri.ext_nz (T : Tri X Y Z) : ∀ a ∈ Qs, ext X a ≠ 0 := by
  intro a _ h
  rcases a with t | k
  · exact T.Xnz t h
  · have := congrFun h k
    simp [ext] at this

theorem Tri.swap12 (T : Tri X Y Z) : Tri Y X Z where
  Xn := T.Yn
  Yn := T.Xn
  Zn := T.Zn
  Xo := T.Yo
  Yo := T.Xo
  Zo := T.Zo
  tens := fun k l m => by
    have := T.tens l k m
    rw [sum_congr rfl fun t _ => by rw [mul_comm (X t l)]] at this
    rw [this]
    by_cases h : k = l
    · subst h; rfl
    · simp [h, Ne.symm h]
  li := fun d h => T.li d ((sum_transpose_eq_zero _ _ _ _).1 h)
  conn := T.conn.swap

lemma li_of_rk {X Y : Fam} (h : 11 ≤ rk ℂ (prods X Y) univ) (d : Fin 11 → ℂ)
    (hd : ∑ t, d t • prods X Y t = 0) : d = 0 := by
  have hle : Fintype.card (Fin 11) ≤ (Set.range (prods X Y)).finrank ℂ := by
    have : (Set.range (prods X Y)).finrank ℂ = rk ℂ (prods X Y) univ := by
      unfold rk sp Set.finrank; rw [coe_univ, Set.image_univ]
    rw [this, Fintype.card_fin]; exact h
  exact funext (Fintype.linearIndependent_iff.1
    (linearIndependent_iff_card_le_finrank_span.2 hle) d hd)

lemma rk_Qs_ge (X : Fam) : 6 ≤ rk ℂ (ext X) Qs := by
  have := card_le_rk X Qs
  rwa [Qs_right, six_card] at this

/-- Lemma A: any two of the three factors have the same properties. -/
theorem Tri.swap23 (T : Tri X Y Z) : Tri X Z Y := by
  classical
  have tens' : ∀ k l m, ∑ t, X t k * Z t l * Y t m
      = if k = l ∧ l = m ∧ k ∈ six then 1 else 0 := by
    intro k l m
    have := T.tens k m l
    rw [sum_congr rfl fun t _ => by rw [mul_right_comm]] at this
    rw [this]
    by_cases h : l = m
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hconn : Conn ℂ (fam X Z) Qs := by
    refine ⟨T.conn.1, fun A hA h1 h2 => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he1, he2⟩ := T.conn.2 A hA h1 h2
    apply he2
    have Ar : ∀ k, Sum.inr k ∈ A → k ∈ six := fun k hk => (inr_mem_Qs k).1 (hA hk)
    -- partial tensor over `A`
    have part : ∀ a b l, l ∈ six → ∑ t ∈ A.toLeft, X t a * Y t l * Z t b
        = if a = l ∧ b = l ∧ Sum.inr l ∈ A then 1 else 0 := by
      intro a b l hl
      have h3 := hcon (Sum.elim (fun t => Y t l) fun k => if k = l then -1 else 0) (by
        rw [sum_split, Qs_left, Qs_right]
        ext a b
        simp only [Sum.elim_inl, Sum.elim_inr, fam_inl, fam_inr, ite_smul, zero_smul, sum_ite_eq',
          hl, ite_true, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, prods,
          vecMulVec_apply, smul_eq_mul, Matrix.zero_apply, Matrix.single_apply]
        have := tens' a b l
        rw [sum_congr rfl fun t _ => by rw [mul_comm]] at this
        rw [this]
        by_cases e1 : l = a
        · subst e1
          by_cases e2 : l = b
          · subst e2; simp [hl]
          · simp [e2, Ne.symm e2]
        · by_cases e2 : l = b
          · subst e2; simp [e1, Ne.symm e1]
          · simp [e1, Ne.symm e2])
      have h4 := congrFun (congrFun h3 a) b
      rw [sum_split] at h4
      simp only [Sum.elim_inl, Sum.elim_inr, fam_inl, fam_inr, ite_smul, zero_smul, sum_ite_eq',
        mem_toRight, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, prods,
        vecMulVec_apply, smul_eq_mul, Matrix.zero_apply] at h4
      have h5 : ∑ t ∈ A.toLeft, X t a * Y t l * Z t b = ∑ t ∈ A.toLeft, Y t l * (X t a * Z t b) :=
        sum_congr rfl fun t _ => by ring
      rw [h5, eq_neg_of_add_eq_zero_left h4]
      by_cases hlA : Sum.inr l ∈ A
      · simp only [hlA, ite_true, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, and_true]
        by_cases e1 : a = l
        · subst e1
          by_cases e2 : b = a
          · subst e2; simp
          · simp [e2, Ne.symm e2]
        · simp [e1, Ne.symm e1]
      · simp [hlA]
    ext a l
    rw [sum_split]
    simp only [fam_inl, fam_inr, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, prods,
      vecMulVec_apply, smul_eq_mul, Matrix.zero_apply]
    by_cases hl : l ∈ six
    · have h6 : ∑ t ∈ A.toLeft, e (Sum.inl t) * (X t a * Y t l)
          = -∑ m ∈ six, e (Sum.inr m) * ∑ t ∈ A.toLeft, X t a * Y t l * Z t m := by
        simp only [mul_sum]
        rw [sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun t _ => ?_
        rw [T.rel e he1 t, neg_mul, sum_mul]
        congr 1
        exact sum_congr rfl fun m _ => by ring
      rw [h6]
      simp only [part a _ l hl]
      by_cases hal : a = l
      · subst hal
        by_cases haA : Sum.inr a ∈ A
        · rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
          · simp [haA]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (mem_toRight.2 haA) h
          · intro b _ hb; simp [hb]
          · intro h; exact absurd hl h
        · rw [sum_eq_zero, sum_eq_zero]
          · simp
          · intro b hb
            have : b ≠ a := by rintro rfl; exact haA (mem_toRight.1 hb)
            simp [this]
          · intro b _; simp [haA]
      · rw [sum_eq_zero, sum_eq_zero]
        · simp
        · intro b _
          have : ¬ (b = a ∧ b = l) := fun e => hal (e.1.symm.trans e.2)
          simp [Matrix.single_apply, this]
        · intro b _; simp [hal]
    · rw [sum_eq_zero, sum_eq_zero]
      · simp
      · intro b hb
        have : ¬ (b = a ∧ b = l) := fun e => hl (e.2 ▸ Ar b (mem_toRight.1 hb))
        simp [Matrix.single_apply, this]
      · intro t _; rw [T.Yo t l hl]; ring
  have hrk : 11 ≤ rk ℂ (prods X Z) univ := by
    have h1 := hconn.bound Qs T.ext_nz
    have h2 := rk_Qs_ge X
    have h3 := rk_Qs_ge Z
    have h4 : rk ℂ (fam X Z) Qs ≤ rk ℂ (prods X Z) univ := by
      refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
      rintro _ ⟨a, ha, rfl⟩
      rcases a with t | k
      · exact apply_mem_sp (f := prods X Z) (mem_univ t)
      · have hk := (inr_mem_Qs k).1 ha
        have : fam X Z (Sum.inr k) = ∑ t, Y t k • prods X Z t := by
          rw [fam_inr]
          ext a b
          simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
            Matrix.single_apply]
          have := tens' a b k
          rw [sum_congr rfl fun t _ => by rw [mul_comm]] at this
          rw [this]
          by_cases e1 : k = a
          · subst e1
            by_cases e2 : k = b
            · subst e2; simp [hk]
            · simp [e2, Ne.symm e2]
          · by_cases e2 : k = b
            · subst e2; simp [e1, Ne.symm e1]
            · simp [e1, Ne.symm e2]
        rw [this]
        exact sum_mem_sp _ _ _
    change _ ≤ rk ℂ (fam X Z) Qs + 1 at h1
    omega
  exact ⟨T.Xn, T.Zn, T.Yn, T.Xo, T.Zo, T.Yo, tens', li_of_rk hrk, hconn⟩

theorem Core.swap {c : Fin 11 → ℝ} (C : Core X Y Z c) : Core Y X Z c :=
  ⟨C.tri.swap12, C.sqY, C.sqX⟩

lemma Tri.rk_eq (T : Tri X Y Z) : rk ℂ (fam X Y) Qs = 11 := by
  apply le_antisymm
  · have h1 : rk ℂ (fam X Y) Qs ≤ rk ℂ (prods X Y) univ := by
      refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
      rintro _ ⟨a, ha, rfl⟩
      rcases a with t | k
      · exact apply_mem_sp (f := prods X Y) (mem_univ t)
      · rw [fam_inr, ← T.unit ((inr_mem_Qs k).1 ha)]; exact sum_mem_sp _ _ _
    refine h1.trans ?_
    have := finrank_span_finset_le_card (R := ℂ) (univ.image (prods X Y))
    rw [coe_image] at this
    exact this.trans (card_image_le.trans (by simp))
  · have h1 := T.conn.bound Qs T.ext_nz
    have h2 := rk_Qs_ge X
    have h3 := rk_Qs_ge Y
    change _ ≤ rk ℂ (fam X Y) Qs + 1 at h1
    omega

/-! ### Building the core -/

/-- A subfamily that is a basis of the span. -/
lemma exists_basis {α V : Type*} [DecidableEq α] [AddCommGroup V] [Module ℂ V] (f : α → V)
    (s : Finset α) : ∃ t ⊆ s, sp ℂ f t = sp ℂ f s ∧ t.card = rk ℂ f s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, rfl, by simp [rk_empty]⟩
  | insert a s ha ih =>
    obtain ⟨t, h1, h2, h3⟩ := ih
    by_cases hm : f a ∈ sp ℂ f s
    · have e : sp ℂ f (insert a s) = sp ℂ f s := by
        refine le_antisymm (Submodule.span_le.2 ?_) (sp_mono f (subset_insert _ _))
        rintro _ ⟨b, hb, rfl⟩
        rcases mem_insert.1 (mem_coe.1 hb) with rfl | hb
        · exact hm
        · exact apply_mem_sp hb
      exact ⟨t, h1.trans (subset_insert _ _), h2.trans e.symm, by unfold rk; rw [e]; exact h3⟩
    · have hat : a ∉ t := fun h => ha (h1 h)
      refine ⟨insert a t, insert_subset_insert _ h1, ?_, ?_⟩
      · rw [insert_eq, insert_eq, sp_union, sp_union, h2]
      · rw [card_insert_of_notMem hat, h3]
        apply le_antisymm
        · have hlt : sp ℂ f s < sp ℂ f (insert a s) := by
            refine lt_of_le_of_ne (sp_mono f (subset_insert _ _)) fun e => hm ?_
            rw [e]; exact apply_mem_sp (mem_insert_self _ _)
          exact Submodule.finrank_lt_finrank_of_lt hlt
        · have h4 := rk_union_le (K := ℂ) f {a} s
          have h5 : rk ℂ f {a} ≤ 1 := by
            have := finrank_span_finset_le_card (R := ℂ) ({f a} : Finset V)
            rw [card_singleton, coe_singleton] at this
            unfold rk sp
            rw [coe_singleton, Set.image_singleton]
            exact this
          rw [← insert_eq] at h4
          omega

lemma li_of_card {α V : Type*} [DecidableEq α] [AddCommGroup V] [Module ℂ V] (f : α → V)
    (t : Finset α) (h : t.card ≤ rk ℂ f t) (d : α → ℂ) (hd : ∑ a ∈ t, d a • f a = 0) :
    ∀ a ∈ t, d a = 0 := by
  have hli : LinearIndependent ℂ fun a : t => f a := by
    refine linearIndependent_iff_card_le_finrank_span.2 ?_
    have : Set.range (fun a : t => f a) = f '' t := by ext v; simp
    unfold Set.finrank
    rw [this, Fintype.card_coe]; exact h
  have := Fintype.linearIndependent_iff.1 hli (fun a => d a) (by
    rw [Finset.sum_coe_sort t fun a => d a • f a]; exact hd)
  exact fun a ha => this ⟨a, ha⟩

lemma Conn.comap {α β V : Type*} [DecidableEq α] [DecidableEq β] [AddCommGroup V] [Module ℂ V]
    {F : β → V} (e : α ↪ β) {s : Finset α} (h : Conn ℂ F (s.map e)) : Conn ℂ (F ∘ e) s := by
  refine ⟨map_nonempty.1 h.1, fun A hA h1 h2 => ?_⟩
  obtain ⟨d, hd1, hd2⟩ := h.2 (A.map e) (map_subset_map.2 hA) (h1.map) (fun E => h2
    (map_injective e E))
  exact ⟨d ∘ e, by rw [sum_map] at hd1; exact hd1, by rw [sum_map] at hd2; exact hd2⟩

/-- Discarding units outside a basis of products keeps all consequences of exactness. -/
lemma Exact.basis {x y : Fin 15 → ZMod 9 → ℂ} {c : Fin 15 → ℝ} (E : Exact 15 x y c)
    (h14 : rk ℂ (prods x y) univ = 14) : ∃ x' y', Exact 15 x' y' c ∧
      rk ℂ (prods x' y') univ = 14 ∧ ∀ d : Fin 15 → ℂ, (∀ j, prods x' y' j = 0 → d j = 0) →
        ∑ j, d j • prods x' y' j = 0 → d = 0 := by
  classical
  have R := E.red
  have hf : rk ℂ (full x y c) univ ≤ 14 := by have := E.rank; omega
  have hL : ∀ l, InL x y c l → l = 0 := fun l => noL_of_rank (by omega)
  obtain ⟨t, -, ht, hc⟩ := exists_basis (prods x y) univ
  let x' : Fin 15 → ZMod 9 → ℂ := fun j => if j ∈ t then x j else 0
  let y' : Fin 15 → ZMod 9 → ℂ := fun j => if j ∈ t then y j else 0
  have hx1 : ∀ j ∈ t, x' j = x j := fun j hj => ite_eq_left hj
  have hy1 : ∀ j ∈ t, y' j = y j := fun j hj => ite_eq_left hj
  have hx0 : ∀ j ∉ t, x' j = 0 := fun j hj => ite_eq_right hj
  have hy0 : ∀ j ∉ t, y' j = 0 := fun j hj => ite_eq_right hj
  have pr1 : ∀ j ∈ t, prods x' y' j = prods x y j := fun j hj => by
    simp only [prods, hx1 j hj, hy1 j hj]
  have pr0 : ∀ j ∉ t, prods x' y' j = 0 := fun j hj => by
    ext k l; simp [prods, vecMulVec_apply, hx0 j hj]
  have f1 : ∀ j ∈ t, full x' y' c j = full x y c j := fun j hj => by
    have s1 : sq x' c j = sq x c j := by funext k; simp only [sq, hx1 j hj]
    have s2 : sq y' c j = sq y c j := by funext k; simp only [sq, hy1 j hj]
    simp only [full, pr1 j hj, s1, s2]
  have f0 : ∀ j ∉ t, full x' y' c j = 0 := fun j hj => by
    simp only [full, pr0 j hj, sq_zero' (hx0 j hj), sq_zero' (hy0 j hj)]; rfl
  have spf : sp ℂ (full x' y' c) univ ≤ sp ℂ (full x y c) univ := Submodule.span_le.2 (by
    rintro _ ⟨j, -, rfl⟩
    by_cases hj : j ∈ t
    · rw [f1 j hj]; exact apply_mem_sp (mem_univ j)
    · rw [f0 j hj]; exact Submodule.zero_mem _)
  have spp : sp ℂ (prods x' y') univ = sp ℂ (prods x y) univ := by
    rw [← ht]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, -, rfl⟩
      by_cases hj : j ∈ t
      · rw [pr1 j hj]; exact apply_mem_sp hj
      · rw [pr0 j hj]; exact Submodule.zero_mem _
    · rintro _ ⟨j, hj, rfl⟩
      rw [← pr1 j hj]; exact apply_mem_sp (mem_univ j)
  have rf : rk ℂ (full x' y' c) univ ≤ 14 := (Submodule.finrank_mono spf).trans hf
  have rp : rk ℂ (prods x' y') univ = 14 := by unfold rk at h14 ⊢; rw [spp]; exact h14
  have hdiag : ∀ i ≠ 0, ∃ h : Fin 15 → ℂ,
      ∑ j, h j • full x' y' c j = (Matrix.single i i 1, 0, 0) := by
    intro i hi
    have hm : Matrix.single i i (1 : ℂ) ∈ sp ℂ (prods x y) t := by
      rw [ht]; obtain ⟨h, hh⟩ := R.diag i hi
      rw [← hh]; exact sum_mem_sp _ _ _
    obtain ⟨h, hh⟩ := mem_sp.1 hm
    refine ⟨h, ?_⟩
    have h1 : ∑ j, h j • full x' y' c j = ∑ j ∈ t, h j • full x y c j := by
      rw [← sum_subset (subset_univ t) fun j _ hj => by rw [f0 j hj, smul_zero]]
      exact sum_congr rfl fun j hj => by rw [f1 j hj]
    have h2 := hL _ (E.inL_of_diag t h (Pi.single i 1) (by simp [Ne.symm hi]) (by
      rw [hh, Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp))
    rw [h1, sum_full, hh, h2]; rfl
  refine ⟨x', y', ⟨⟨?_, ?_, ?_, ?_, fun i hi => ?_, by omega⟩, hdiag, by omega⟩, rp, ?_⟩
  · intro j; by_cases hj : j ∈ t
    · rw [hx1 j hj, R.x_zero]
    · rw [hx0 j hj]; rfl
  · intro j; by_cases hj : j ∈ t
    · rw [hy1 j hj, R.y_zero]
    · rw [hy0 j hj]; rfl
  · intro j k; by_cases hj : j ∈ t
    · rw [hx1 j hj, R.x_neg]
    · rw [hx0 j hj]; simp
  · intro j k; by_cases hj : j ∈ t
    · rw [hy1 j hj, R.y_neg]
    · rw [hy0 j hj]; simp
  · obtain ⟨h, hh⟩ := hdiag i hi
    rw [sum_full] at hh
    exact ⟨h, congrArg Prod.fst hh⟩
  · intro d hd hs
    funext j
    by_cases hj : j ∈ t
    · refine li_of_card (prods x y) t ?_ d ?_ j hj
      · rw [hc]; unfold rk; rw [ht]
      · rw [← hs, ← sum_subset (subset_univ t) fun j _ hj => by rw [pr0 j hj, smul_zero]]
        exact sum_congr rfl fun j hj => by rw [pr1 j hj]
    · exact hd j (pr0 j hj)

theorem IsNet.core (h : IsNet 15) : ∃ X Y Z c, Core X Y Z c := by
  classical
  obtain ⟨x0, y0, c, E0, hq0⟩ := h.main
  have h14 : rk ℂ (prods x0 y0) univ = 14 := by
    have h1 := E0.rank
    have h2 := E0.fourteen_le
    obtain ⟨q, M⟩ := hq0
    have h3 := rk_full_eq (x := x0) (y := y0) (c := c) fun d hd => M.noL _ (inL_of_rel univ d hd)
    have h4 := rk_prods_le_full x0 y0 c
    omega
  obtain ⟨x, y, E, h14, hli⟩ := E0.basis h14
  have R := E.red
  obtain ⟨q, M⟩ := E.main_of_fourteen h14 (by have := E.rank; omega)
  have C := M.comp
  set B := q.toLeft with hB
  have hnz : ∀ j ∈ B, prods x y j ≠ 0 := fun j hj => (mem_filter.1 (C.sub (mem_toLeft.1 hj))).2.1
  have hliB : ∀ d : Fin 15 → ℂ, ∑ j ∈ B, d j • prods x y j = 0 → ∀ j ∈ B, d j = 0 := by
    intro d hd j hj
    have := congrFun (hli (fun j => if j ∈ B then d j else 0) (by
      intro j h0
      by_cases hj : j ∈ B
      · exact absurd h0 (hnz j hj)
      · simp [hj]) (by
      simp only [ite_smul, zero_smul, sum_ite_mem, univ_inter]; exact hd)) j
    simpa [hj] using this
  have i6 : ∀ i ∈ six, i ≠ 0 ∧ Sum.inr i ∈ q := fun i hi =>
    ⟨six_ne_zero i hi, mem_toRight.1 (by rw [M.units]; exact hi)⟩
  have hBc : B.card = 11 := by
    have e : sp ℂ (fam x y) q = sp ℂ (prods x y) B := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨a, ha, rfl⟩
        rcases a with j | i
        · exact apply_mem_sp (f := prods x y) (mem_toLeft.2 ha)
        · have hi : i ∈ six := by rw [← M.units]; exact mem_toRight.2 ha
          obtain ⟨h, hh⟩ := expand R C.split (i6 i hi).1 ha
          rw [fam_inr, ← hh]; exact sum_mem_sp _ _ _
      · rintro _ ⟨j, hj, rfl⟩
        exact apply_mem_sp (f := fam x y) (mem_toLeft.1 hj)
    have h1 : rk ℂ (prods x y) B = 11 := by
      have := M.rank; unfold rk at this ⊢; rw [← e]; exact this
    have h2 : LinearIndependent ℂ fun j : B => prods x y j := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have := hliB (fun a => if h : a ∈ B then g ⟨a, h⟩ else 0) (by
        rw [← Finset.sum_coe_sort B, ← hg]
        exact sum_congr rfl fun a _ => by simp) j j.2
      simpa using this
    have h3 := finrank_span_eq_card h2
    rw [Fintype.card_coe] at h3
    rw [← h3, ← h1]
    have : Set.range (fun j : B => prods x y j) = prods x y '' B := by ext v; simp
    unfold rk sp
    rw [this]
  have hb := C.bound
  have hx := card_le_rk x q
  have hy := card_le_rk y q
  rw [M.rank] at hb
  rw [M.units, six_card] at hx hy
  have px : ∀ j ∈ B, ∀ k ∉ six, x j k = 0 := fun j hj k hk =>
    pure_of_rk x q (by rw [M.units, six_card]; omega) (mem_toLeft.1 hj) (by rwa [M.units])
  have py : ∀ j ∈ B, ∀ k ∉ six, y j k = 0 := fun j hj k hk =>
    pure_of_rk y q (by rw [M.units, six_card]; omega) (mem_toLeft.1 hj) (by rwa [M.units])
  -- readout coefficients
  have hex : ∀ i : ZMod 9, ∃ h : Fin 15 → ℂ, i ∈ six →
      ∑ j ∈ B, h j • prods x y j = Matrix.single i i 1 := by
    intro i
    by_cases hi : i ∈ six
    · obtain ⟨h, hh⟩ := expand R C.split (i6 i hi).1 (i6 i hi).2
      exact ⟨h, fun _ => hh⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hr using hex
  let e : Fin 11 ≃ B := (B.equivFinOfCardEq hBc).symm
  let X : Fam := fun t => x (e t)
  let Y : Fam := fun t => y (e t)
  let Z : Fam := fun t i => if i ∈ six then r i (e t) else 0
  have sumB : ∀ {V : Type} [AddCommMonoid V] (f : Fin 15 → V), ∑ t, f (e t) = ∑ j ∈ B, f j := by
    intro V _ f
    rw [← Finset.sum_coe_sort B]
    exact Equiv.sum_comp e fun j : B => f j
  have hZs : ∀ m ∈ six, ∑ t, Z t m • prods X Y t = Matrix.single m m 1 := by
    intro m hm
    rw [← hr m hm, ← sumB]
    exact sum_congr rfl fun t _ => by simp only [Z, hm, ite_true]; rfl
  have hli' : ∀ d : Fin 11 → ℂ, ∑ t, d t • prods X Y t = 0 → d = 0 := by
    intro d hd
    funext t
    have := hliB (fun j => if h : j ∈ B then d (e.symm ⟨j, h⟩) else 0) (by
      rw [← sumB, ← hd]
      exact sum_congr rfl fun t _ => by simp; rfl) (e t) (e t).2
    simpa using this
  have hZn : ∀ t k, Z t (-k) = conj (Z t k) := by
    intro t k
    by_cases hk : k ∈ six
    · have h1 : ∑ t, (Z t (-k) - conj (Z t k)) • prods X Y t = 0 := by
        simp only [sub_smul, sum_sub_distrib]
        rw [hZs _ (six_neg k hk), sub_eq_zero]
        symm
        have h2 := hZs k hk
        ext a b
        have := congrArg conj (congrFun (congrFun h2 (-a)) (-b))
        simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
          map_sum, map_mul, Matrix.single_apply] at this ⊢
        have ex : ∀ t a, conj (X t (-a)) = X t a := fun t a => by
          change conj (x _ (-a)) = x _ a; rw [R.x_neg, Complex.conj_conj]
        have ey : ∀ t a, conj (Y t (-a)) = Y t a := fun t a => by
          change conj (y _ (-a)) = y _ a; rw [R.y_neg, Complex.conj_conj]
        simp only [ex, ey] at this
        rw [this]
        simp only [eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]
        split_ifs <;> simp
      exact sub_eq_zero.1 (congrFun (hli' _ h1) t)
    · have : -k ∉ six := fun h => hk (by have := six_neg _ h; rwa [neg_neg] at this)
      simp [Z, hk, this]
  refine ⟨X, Y, Z, fun t => c (e t), ⟨fun t k => R.x_neg _ k, fun t k => R.y_neg _ k, hZn,
    fun t k hk => px _ (e t).2 k hk, fun t k hk => py _ (e t).2 k hk,
    fun t k hk => by simp [Z, hk], ?_, hli', ?_⟩, ?_, ?_⟩
  · intro k l m
    by_cases hm : m ∈ six
    · have := congrFun (congrFun (hZs m hm) k) l
      simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
        Matrix.single_apply] at this
      rw [sum_congr rfl fun t _ => by rw [mul_comm], this]
      by_cases e1 : m = k
      · subst e1
        by_cases e2 : m = l
        · subst e2; simp [hm]
        · simp [e2, Ne.symm e2]
      · by_cases e2 : m = l
        · subst e2; simp [e1, Ne.symm e1]
        · simp [e1, Ne.symm e2]
    · have : ¬ (k = l ∧ l = m ∧ k ∈ six) := fun h => hm (h.2.1 ▸ h.1 ▸ h.2.2)
      rw [ite_eq_right this]
      exact sum_eq_zero fun t _ => by simp [Z, hm]
  · let em : Fin 11 ⊕ ZMod 9 ↪ Fin 15 ⊕ ZMod 9 :=
      ⟨Sum.map (fun t => (e t : Fin 15)) id, Function.Injective.sumMap
        (Subtype.val_injective.comp e.injective) Function.injective_id⟩
    have hq : Qs.map em = q := by
      ext a
      rw [mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rcases b with t | k
        · exact mem_toLeft.1 (e t).2
        · exact (i6 k ((inr_mem_Qs k).1 hb)).2
      · intro ha
        rcases a with j | k
        · refine ⟨Sum.inl (e.symm ⟨j, mem_toLeft.2 ha⟩), by simp, ?_⟩
          change Sum.inl (e (e.symm _) : Fin 15) = _
          rw [Equiv.apply_symm_apply]
        · exact ⟨Sum.inr k, (inr_mem_Qs k).2 (by rw [← M.units]; exact mem_toRight.2 ha), rfl⟩
    have := Conn.comap em (F := fam x y) (s := Qs) (by rw [hq]; exact C.conn)
    convert this using 1
    funext a
    rcases a with t | k
    · rfl
    · change fam X Y (Sum.inr k) = fam x y (Sum.inr k)
      rw [fam_inr, fam_inr]
  · intro m k
    by_cases hm : m ∈ six
    · have h1 := M.noL _ (E.inL_of_diag B (r m) (Pi.single m 1) (by
        simp [Ne.symm (six_ne_zero m hm)]) (by
        rw [hr m hm, Finset.sum_eq_single m]
        · simp
        · intro b _ hb; simp [hb]
        · simp))
      have h2 := congrFun (congrArg Prod.fst h1) k
      rw [part_fst, ← sumB] at h2
      refine Eq.trans ?_ h2
      exact sum_congr rfl fun t _ => by simp only [Z, hm, ite_true]; rfl
    · exact sum_eq_zero fun t _ => by simp [Z, hm]
  · intro m k
    by_cases hm : m ∈ six
    · have h1 := M.noL _ (E.inL_of_diag B (r m) (Pi.single m 1) (by
        simp [Ne.symm (six_ne_zero m hm)]) (by
        rw [hr m hm, Finset.sum_eq_single m]
        · simp
        · intro b _ hb; simp [hb]
        · simp))
      have h2 := congrFun (congrArg Prod.snd h1) k
      rw [part_snd, ← sumB] at h2
      refine Eq.trans ?_ h2
      exact sum_congr rfl fun t _ => by simp only [Z, hm, ite_true]; rfl
    · exact sum_eq_zero fun t _ => by simp [Z, hm]

end

end MaisO62
