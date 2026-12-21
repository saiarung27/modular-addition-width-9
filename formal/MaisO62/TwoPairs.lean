import MaisO62.RankTwelveOut
import MaisO62.Support

/-!
# Two primitive pairs in a tight component need a residual
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

variable {H : ℕ} {x y : Fin H → ZMod 9 → ℂ} {c : Fin H → ℝ}

/-! ### Exchanging the two inputs -/

lemma sum_transpose {α : Type*} (s : Finset α) (d : α → ℂ) (u v : α → ZMod 9 → ℂ) :
    ∑ a ∈ s, d a • prods v u a = (∑ a ∈ s, d a • prods u v a)ᵀ := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, transpose_apply, prods, vecMulVec_apply,
    smul_eq_mul]
  exact sum_congr rfl fun a _ => by ring

lemma sum_transpose_eq_zero {α : Type*} (s : Finset α) (d : α → ℂ) (u v : α → ZMod 9 → ℂ) :
    ∑ a ∈ s, d a • prods v u a = 0 ↔ ∑ a ∈ s, d a • prods u v a = 0 := by
  rw [sum_transpose, transpose_eq_zero]

lemma rk_transpose {α : Type*} [DecidableEq α] (s : Finset α) (u v : α → ZMod 9 → ℂ) :
    rk ℂ (prods v u) s = rk ℂ (prods u v) s := by
  have key : ∀ u v : α → ZMod 9 → ℂ, rk ℂ (prods v u) s ≤ rk ℂ (prods u v) s := by
    intro u v
    have h := rk_map_le (transposeLinearEquiv (ZMod 9) (ZMod 9) ℂ ℂ).toLinearMap (prods u v) s
    have e : (fun a => (transposeLinearEquiv (ZMod 9) (ZMod 9) ℂ ℂ).toLinearMap (prods u v a))
        = prods v u := by
      funext a; ext k l
      simp [prods, vecMulVec_apply, mul_comm]
    rwa [e] at h
  exact le_antisymm (key u v) (key v u)

lemma Conn.swap {α : Type*} [DecidableEq α] {s : Finset α} {u v : α → ZMod 9 → ℂ}
    (h : Conn ℂ (prods u v) s) : Conn ℂ (prods v u) s := by
  refine ⟨h.1, fun A hA hA1 hA2 => ?_⟩
  obtain ⟨d, h1, h2⟩ := h.2 A hA hA1 hA2
  exact ⟨d, (sum_transpose_eq_zero _ _ _ _).2 h1, fun h3 =>
    h2 ((sum_transpose_eq_zero _ _ _ _).1 h3)⟩

lemma used_swap : used y x = used x y := by
  ext a
  simp only [used, mem_filter, mem_univ, true_and]
  have : fam y x a = (fam x y a)ᵀ := by
    ext k l; simp [fam, prods, vecMulVec_apply, mul_comm]
  rw [this, ne_eq, transpose_eq_zero]

theorem Exact.swap (E : Exact H x y c) : Exact H y x c := by
  have R := E.red
  have hr : rk ℂ (full y x c) univ ≤ rk ℂ (full x y c) univ := by
    let g : Matrix (ZMod 9) (ZMod 9) ℂ × OneIn →ₗ[ℂ] Matrix (ZMod 9) (ZMod 9) ℂ × OneIn :=
      { toFun := fun p => (p.1ᵀ, (p.2.2, p.2.1))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h := rk_map_le g (full x y c) univ
    have e : (fun a => g (full x y c a)) = full y x c := by
      funext a
      refine Prod.ext ?_ rfl
      ext k l
      change x a l * y a k = y a k * x a l
      ring
    rwa [e] at h
  refine ⟨⟨R.y_zero, R.x_zero, R.y_neg, R.x_neg, fun i hi => ?_, ?_⟩, fun i hi => ?_, ?_⟩
  · obtain ⟨h, hh⟩ := R.diag i hi
    exact ⟨h, by rw [sum_transpose, hh]; simp⟩
  · rw [rk_transpose]; exact R.rank
  · obtain ⟨h, hh⟩ := E.diag i hi
    refine ⟨h, ?_⟩
    rw [sum_full] at hh ⊢
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg (fun p => p.2.1) hh
    have h3 := congrArg (fun p => p.2.2) hh
    refine Prod.ext ?_ (Prod.ext h3 h2)
    change ∑ j, h j • prods y x j = _
    rw [sum_transpose]
    change (∑ j, h j • prods x y j) = _ at h1
    rw [h1]; simp
  · have := E.rank; omega

/-- A connected component of the family of products and units. -/
structure Comp (x y : Fin H → ZMod 9 → ℂ) (q : Finset (Fin H ⊕ ZMod 9)) : Prop where
  sub : q ⊆ used x y
  conn : Conn ℂ (fam x y) q
  split : ∀ d : Fin H ⊕ ZMod 9 → ℂ, ∑ a ∈ used x y, d a • fam x y a = 0 →
      ∑ a ∈ q, d a • fam x y a = 0

lemma Comp.swap {q : Finset (Fin H ⊕ ZMod 9)} (C : Comp x y q) : Comp y x q :=
  ⟨by rw [used_swap]; exact C.sub, C.conn.swap, fun d hd => by
    rw [used_swap] at hd
    exact (sum_transpose_eq_zero _ _ _ _).2 (C.split d ((sum_transpose_eq_zero _ _ _ _).1 hd))⟩

variable {q : Finset (Fin H ⊕ ZMod 9)}

lemma Comp.left_ne (C : Comp x y q) : ∀ a ∈ q, ext x a ≠ 0 := fun a ha h0 => by
  apply (mem_filter.1 (C.sub ha)).2.1
  ext k l
  simp [prods, vecMulVec_apply, h0]

lemma Comp.bound (C : Comp x y q) : rk ℂ (ext x) q + rk ℂ (ext y) q ≤ rk ℂ (fam x y) q + 1 :=
  C.conn.bound q C.left_ne

/-- Entries of the expansion of a diagonal unit. -/
lemma Comp.entries (R : Reduced H x y) (C : Comp x y q) {i : ZMod 9} (hi : i ≠ 0)
    (hiq : Sum.inr i ∈ q) : ∃ h : Fin H → ℂ, ∀ k l, ∑ j ∈ q.toLeft, h j * (x j k * y j l)
      = if k = i ∧ l = i then 1 else 0 := by
  obtain ⟨h, hh⟩ := expand R C.split hi hiq
  refine ⟨h, fun k l => ?_⟩
  have := congrFun (congrFun hh k) l
  simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
    Matrix.single_apply] at this
  rw [this]
  simp only [eq_comm]

/-- A bilinear identity that holds on all products of a component holds on its units. -/
lemma Comp.transfer (R : Reduced H x y) (C : Comp x y q) {i : ZMod 9} (hi : i ≠ 0)
    (hiq : Sum.inr i ∈ q) (w : ZMod 9 → ZMod 9 → ℂ)
    (hw : ∀ j ∈ q.toLeft, ∑ k, ∑ l, w k l * (x j k * y j l) = 0) : w i i = 0 := by
  obtain ⟨h, hh⟩ := C.entries R hi hiq
  have h1 : ∑ j ∈ q.toLeft, h j * ∑ k, ∑ l, w k l * (x j k * y j l) = 0 :=
    sum_eq_zero fun j hj => by rw [hw j hj, mul_zero]
  have h2 : ∑ j ∈ q.toLeft, h j * ∑ k, ∑ l, w k l * (x j k * y j l)
      = ∑ k, ∑ l, w k l * ∑ j ∈ q.toLeft, h j * (x j k * y j l) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
  rw [h2] at h1
  simp only [hh] at h1
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at h1
  · simpa using h1
  · intro l _ hl; simp [hl]
  · simp
  · intro k _ hk; exact sum_eq_zero fun l _ => by simp [hk]
  · simp

/-- Contraction with one coordinate bounds the rank of the part where it vanishes. -/
lemma rk_contract {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {u : α → ι → ℂ} {v : α → κ → ℂ} {s T : Finset α} (i : ι)
    (hT : ∀ a, a ∈ T ↔ a ∈ s ∧ u a i = 0) :
    rk ℂ (prods u v) T + rk ℂ v (s \ T) ≤ rk ℂ (prods u v) s := by
  have hTss : T ⊆ s := fun a ha => ((hT a).1 ha).1
  let Λ : Matrix ι κ ℂ →ₗ[ℂ] (κ → ℂ) :=
    { toFun := fun M => M i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΛ : ∀ a, Λ (prods u v a) = u a i • v a := fun a => rfl
  have h3 := rk_map_add Λ (prods u v) s
  have h4 : rk ℂ v (s \ T) ≤ rk ℂ (fun a => Λ (prods u v a)) s := by
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    have ha := mem_sdiff.1 (mem_coe.1 ha)
    have hla : u a i ≠ 0 := fun h => ha.2 ((hT a).2 ⟨ha.1, h⟩)
    have : v a = (u a i)⁻¹ • Λ (prods u v a) := by
      rw [hΛ, smul_smul, inv_mul_cancel₀ hla, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (apply_mem_sp (f := fun a => Λ (prods u v a)) ha.1)
  have h5 : rk ℂ (prods u v) T ≤
      finrank ℂ (LinearMap.ker (Λ.domRestrict (sp ℂ (prods u v) s))) := by
    let g : sp ℂ (prods u v) T →ₗ[ℂ] LinearMap.ker (Λ.domRestrict (sp ℂ (prods u v) s)) :=
      LinearMap.codRestrict _ (Submodule.inclusion (sp_mono _ hTss)) (by
        rintro ⟨M, hM⟩
        have : sp ℂ (prods u v) T ≤ LinearMap.ker Λ := Submodule.span_le.2 (by
          rintro _ ⟨a, ha, rfl⟩
          change Λ _ = 0
          rw [hΛ, ((hT a).1 (mem_coe.1 ha)).2, zero_smul])
        exact this hM)
    refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
    intro u v h
    have := congrArg (fun w => w.1.1) h
    exact Subtype.ext this
  omega

/-- A real product without off-diagonal entries vanishes. -/
lemma Reduced.diag_zero (R : Reduced H x y) (j : Fin H) (h : ∀ k l, k ≠ l → x j k * y j l = 0) :
    prods x y j = 0 := by
  by_contra hne
  have : ∃ k l, x j k * y j l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (by ext k l; simpa [prods, vecMulVec_apply] using hcon k l)
  obtain ⟨k, l, hkl⟩ := this
  have hxk := left_ne_zero_of_mul hkl
  have hyl := right_ne_zero_of_mul hkl
  by_cases e : k = l
  · subst e
    have k0 : k ≠ 0 := by rintro rfl; exact hxk (R.x_zero j)
    have ne_neg : ∀ i : ZMod 9, i ≠ 0 → -i ≠ i := by decide
    have := h (-k) k (ne_neg k k0)
    rw [R.x_neg] at this
    exact mul_ne_zero (by simpa using hxk) hyl this
  · exact hkl (h k l e)

/-- Frequencies of a component with the pairs `±h, ±2h`. -/
def four4 (h : ZMod 9) : Finset (ZMod 9) := {h, -h, 2 * h, -(2 * h)}

lemma four4_facts : ∀ h : ZMod 9, 3 * h ≠ 0 →
    h ≠ 0 ∧ 2 * h ≠ 0 ∧ 2 * h ≠ -(2 * h) ∧ (four4 h).card = 4 ∧ 0 ∉ four4 h ∧
    2 * (2 * h) ≠ 0 ∧ 2 * (2 * h) ∉ four4 h ∧ 2 * h ∈ four4 h ∧ -(2 * h) ∈ four4 h ∧
    h ∈ four4 h ∧ -h ∈ four4 h ∧ h ≠ -h ∧ h ≠ 2 * h ∧ h ≠ -(2 * h) ∧ -h ≠ 2 * h ∧
    -h ≠ -(2 * h) := by decide

lemma four4_sum : ∀ h : ZMod 9, 3 * h ≠ 0 → ∀ r, r ∈ four4 h → 2 * (2 * h) - r ∈ four4 h →
    r = 2 * h := by decide

lemma sum_four4 {h : ZMod 9} (hh : 3 * h ≠ 0) (f : ZMod 9 → ℂ) (hf : ∀ k ∉ four4 h, f k = 0) :
    ∑ k, f k = f h + f (-h) + f (2 * h) + f (-(2 * h)) := by
  obtain ⟨-, -, a1, -, -, -, -, -, -, -, -, a2, a3, a4, a5, a6⟩ := four4_facts h hh
  rw [← sum_subset (subset_univ (four4 h)) fun k _ hk => hf k hk, four4]
  rw [sum_insert (by simp [a2, a3, a4]), sum_insert (by simp [a5, a6]), sum_pair a1]
  ring

/-- On a tight component with two primitive pairs and no residual, the coordinate at the doubled
frequency never vanishes and is a combination of the two rows of the other pair. -/
lemma tight_two_row (E : Exact H x y c) (C : Comp x y q) {h : ZMod 9} (hh : 3 * h ≠ 0)
    (hq : q.toRight = four4 h) (hr : rk ℂ (fam x y) q = 7)
    (hL : ∀ l, InL x y c l → l.1 (2 * (2 * h)) = 0) :
    ∃ α β : ℂ, ∀ j ∈ q.toLeft, x j (2 * h) = α * y j h + β * y j (-h) := by
  have R := E.red
  obtain ⟨h0, i0, ine, hc4, z4, f0, f4, mi, mni, mh, mnh, n1, n2, n3, n4, n5⟩ := four4_facts h hh
  set i := 2 * h with hi
  have hcard : q.toRight.card = 4 := by rw [hq, hc4]
  have hb := C.bound
  have hx := card_le_rk x q
  have hy := card_le_rk y q
  have px : ∀ j ∈ q.toLeft, ∀ k ∉ four4 h, x j k = 0 := fun j hj k hk =>
    pure_of_rk x q (by omega) (mem_toLeft.1 hj) (by rwa [hq])
  have py : ∀ j ∈ q.toLeft, ∀ k ∉ four4 h, y j k = 0 := fun j hj k hk =>
    pure_of_rk y q (by omega) (mem_toLeft.1 hj) (by rwa [hq])
  have inq : ∀ k ∈ four4 h, Sum.inr k ∈ q := fun k hk => mem_toRight.1 (by rwa [hq])
  -- the square row
  let T := q.filter fun a => ext x a i = 0
  have hT : ∀ a, a ∈ T ↔ a ∈ q ∧ ext x a i = 0 := fun a => mem_filter
  have exr : ∀ k l, ext x (Sum.inr k) l = if l = k then 1 else 0 := by
    intro k l; simp [ext, Pi.single_apply]
  have eyr : ∀ k l, ext y (Sum.inr k) l = if l = k then 1 else 0 := by
    intro k l; simp [ext, Pi.single_apply]
  have hTs : T ≠ q := by
    intro e
    have := ((hT _).1 (e ▸ inq i mi)).2
    rw [exr] at this; simp at this
  have hTc : 3 ≤ rk ℂ (ext x) T := by
    refine le_trans ?_ (card_le_rk x T)
    have : (four4 h).erase i ⊆ T.toRight := by
      intro k hk
      obtain ⟨k1, k2⟩ := mem_erase.1 hk
      exact mem_toRight.2 ((hT _).2 ⟨inq k k2, by rw [exr]; simp [Ne.symm k1]⟩)
    have := card_le_card this
    rw [card_erase_of_mem mi, hc4] at this
    exact this
  have sq4 : ∀ j ∈ q.toLeft, sq x c j (2 * i) = x j i ^ 2 := by
    intro j hj
    rw [sq, ite_eq_right f0, px j hj _ f4, mul_zero, add_zero, Finset.sum_eq_single i]
    · have : 2 * i - i = i := by ring
      rw [this]; ring
    · intro r _ hri
      by_cases hr4 : r ∈ four4 h
      · by_cases hs4 : 2 * i - r ∈ four4 h
        · exact absurd (four4_sum h hh r hr4 hs4) hri
        · rw [px j hj _ hs4, mul_zero]
      · rw [px j hj _ hr4, zero_mul]
    · simp
  obtain ⟨z, hz⟩ := C.conn.row i C.left_ne hT hTs (by
      change rk ℂ (fam x y) q ≤ _; omega)
    (Sum.elim (fun j => x j i ^ 2) fun _ => 0) (by
      intro d hd
      rw [sum_split] at hd ⊢
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero, fam_inl,
        fam_inr] at hd ⊢
      have hdiag : ∑ j ∈ q.toLeft, d (Sum.inl j) • prods x y j
          = ∑ k, (if k ∈ q.toRight then -d (Sum.inr k) else 0) • Matrix.single k k (1 : ℂ) := by
        rw [eq_neg_of_add_eq_zero_left hd, ← sum_neg_distrib]
        simp only [ite_smul, zero_smul, sum_ite_mem, univ_inter, neg_smul]
      have := hL _ (E.inL_of_diag q.toLeft (fun j => d (Sum.inl j)) _
        (by rw [hq]; simp [z4]) hdiag)
      rw [part_fst] at this
      rw [← this]
      exact sum_congr rfl fun j hj => by rw [sq4 j hj])
    (by
      intro a ha
      have := ((hT a).1 ha).2
      rcases a with j | k
      · change x j i = 0 at this
        simp [this]
      · rfl)
  have zi : z i = 0 := by
    have := hz _ (inq i mi)
    rw [exr] at this
    simp only [Sum.elim_inr, ite_true, one_mul] at this
    rw [this]
    simp only [dotProduct, eyr, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ]
    simp
  have hzj : ∀ j ∈ q.toLeft, x j i ^ 2 = x j i * (y j ⬝ᵥ z) := fun j hj => hz _ (mem_toLeft.1 hj)
  have hS : ∀ j ∈ q.toLeft, x j i ≠ 0 → x j i = y j ⬝ᵥ z := fun j hj h0 =>
    mul_left_cancel₀ h0 (by rw [← hzj j hj]; ring)
  let z' : ZMod 9 → ℂ := fun l => (starRingEnd ℂ) (z (-l))
  have hconj : ∀ j, (starRingEnd ℂ) (y j ⬝ᵥ z) = y j ⬝ᵥ z' := by
    intro j
    simp only [dotProduct, map_sum, map_mul, z', ← R.y_neg]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod 9))]
    simp
  have hS' : ∀ j ∈ q.toLeft, x j i ≠ 0 → x j (-i) = y j ⬝ᵥ z' := fun j hj h0 => by
    rw [R.x_neg, hS j hj h0, hconj]
  have xz : ∀ j, x j i = 0 → x j (-i) = 0 := fun j h0 => by rw [R.x_neg, h0, map_zero]
  have zni : z (-i) = 0 := by
    have := C.transfer R (neg_ne_zero.2 i0) (inq _ mni)
      (fun k l => (if k = -i then z l else 0) - (if k = i then z' l else 0)) (by
        intro j hj
        have e : ∑ k, ∑ l, ((if k = -i then z l else 0) - (if k = i then z' l else 0))
            * (x j k * y j l) = x j (-i) * (y j ⬝ᵥ z) - x j i * (y j ⬝ᵥ z') := by
          simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, dotProduct, mul_sum]
          congr 1
          · rw [Finset.sum_eq_single (-i)]
            · simp only [ite_true]; exact sum_congr rfl fun l _ => by ring
            · intro k _ hk; simp [hk]
            · simp
          · rw [Finset.sum_eq_single i]
            · simp only [ite_true]; exact sum_congr rfl fun l _ => by ring
            · intro k _ hk; simp [hk]
            · simp
        rw [e]
        by_cases hx0 : x j i = 0
        · rw [hx0, xz j hx0]; ring
        · rw [← hS j hj hx0, ← hS' j hj hx0]; ring)
    simpa [Ne.symm ine] using this
  have hdot : ∀ j ∈ q.toLeft, y j ⬝ᵥ z = z h * y j h + z (-h) * y j (-h) := by
    intro j hj
    rw [dotProduct, sum_four4 hh _ fun k hk => by rw [py j hj k hk, zero_mul]]
    rw [← hi, zi, zni]; ring
  -- the right factors away from `T` have full rank
  have hYS : 4 ≤ rk ℂ (ext y) (q \ T) := by
    have mS : ∀ j ∈ q.toLeft, x j i ≠ 0 → Sum.inl j ∈ q \ T := fun j hj h0 =>
      mem_sdiff.2 ⟨mem_toLeft.1 hj, fun h => h0 ((hT _).1 h).2⟩
    have hall : ∀ k ∈ four4 h, (Pi.single k 1 : ZMod 9 → ℂ) ∈ sp ℂ (ext y) (q \ T) := by
      intro k hk
      by_contra hn
      obtain ⟨φ, p0, hφ⟩ := Submodule.exists_le_ker_of_notMem hn
      let w : ZMod 9 → ℂ := fun l => φ (Pi.single l 1)
      have hw : ∀ j ∈ q.toLeft, x j i ≠ 0 → y j ⬝ᵥ w = 0 := by
        intro j hj h0
        have h1 : φ (y j) = 0 := hφ (apply_mem_sp (f := ext y) (mS j hj h0))
        rw [← h1]
        conv_rhs => rw [← univ_sum_single (y j)]
        rw [map_sum, dotProduct]
        refine sum_congr rfl fun l _ => ?_
        have : (Pi.single l (y j l) : ZMod 9 → ℂ) = y j l • Pi.single l 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul, smul_eq_mul]
      have row : ∀ m, (m = i ∨ m = -i) → ∀ j ∈ q.toLeft,
          ∑ k, ∑ l, (if k = m then w l else 0) * (x j k * y j l) = 0 := by
        intro m hm j hj
        have e : ∑ k, ∑ l, (if k = m then w l else 0) * (x j k * y j l) = x j m * (y j ⬝ᵥ w) := by
          rw [Finset.sum_eq_single m]
          · simp only [ite_true, dotProduct, mul_sum]; exact sum_congr rfl fun l _ => by ring
          · intro k _ hk; simp [hk]
          · simp
        rw [e]
        by_cases hx0 : x j i = 0
        · rcases hm with rfl | rfl
          · rw [hx0, zero_mul]
          · rw [xz j hx0, zero_mul]
        · rw [hw j hj hx0, mul_zero]
      have wi : w i = 0 := by simpa using C.transfer R i0 (inq _ mi) _ (row i (Or.inl rfl))
      have wni : w (-i) = 0 := by
        simpa using C.transfer R (neg_ne_zero.2 i0) (inq _ mni) _ (row (-i) (Or.inr rfl))
      have hw2 : ∀ j ∈ q.toLeft, x j i ≠ 0 → w h * y j h + w (-h) * y j (-h) = 0 := by
        intro j hj h0
        rw [← hw j hj h0, dotProduct, sum_four4 hh _ fun k hk => by rw [py j hj k hk, zero_mul]]
        rw [← hi, wi, wni]; ring
      have wne : w h ≠ 0 ∨ w (-h) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply p0
        change w k = 0
        simp only [four4, mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl
        exacts [hcon.1, hcon.2, wi, wni]
      -- both coordinates at `±i` are then proportional
      let A := z (-h) * w h - z h * w (-h)
      let B := z' (-h) * w h - z' h * w (-h)
      have hz'i : z' i = 0 := by simp [z', zni]
      have hz'ni : z' (-i) = 0 := by simp [z', zi]
      have hdot' : ∀ j ∈ q.toLeft, y j ⬝ᵥ z' = z' h * y j h + z' (-h) * y j (-h) := by
        intro j hj
        rw [dotProduct, sum_four4 hh _ fun k hk => by rw [py j hj k hk, zero_mul]]
        rw [← hi, hz'i, hz'ni]; ring
      have prop : ∀ j ∈ q.toLeft, B * x j i = A * x j (-i) := by
        intro j hj
        by_cases hx0 : x j i = 0
        · rw [hx0, xz j hx0]; ring
        have e1 := (hS j hj hx0).trans (hdot j hj)
        have e2 := (hS' j hj hx0).trans (hdot' j hj)
        have e3 := hw2 j hj hx0
        rw [e1, e2]
        simp only [A, B]
        rcases wne with hne | hne
        · apply mul_left_cancel₀ hne
          linear_combination (w h * (z' (-h) * z h - z (-h) * z' h)) * e3
        · apply mul_left_cancel₀ hne
          linear_combination (w (-h) * (z' (-h) * z h - z (-h) * z' h)) * e3
      have pw : ∀ m, ∀ j ∈ q.toLeft, ∑ k, ∑ l,
          ((if k = i then (if l = m then B else 0) else 0)
            - (if k = -i then (if l = m then A else 0) else 0)) * (x j k * y j l) = 0 := by
        intro m j hj
        have e : ∑ k, ∑ l, ((if k = i then (if l = m then B else 0) else 0)
            - (if k = -i then (if l = m then A else 0) else 0)) * (x j k * y j l)
            = (B * x j i - A * x j (-i)) * y j m := by
          simp only [sub_mul, sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single i]
            · simp [mul_assoc]
            · intro k _ hk; simp [hk]
            · simp
          · rw [Finset.sum_eq_single (-i)]
            · simp [mul_assoc]
            · intro k _ hk; simp [hk]
            · simp
        rw [e, prop j hj, sub_self, zero_mul]
      have B0 : B = 0 := by simpa [ine] using C.transfer R i0 (inq _ mi) _ (pw i)
      have A0 : A = 0 := by
        simpa [Ne.symm ine] using C.transfer R (neg_ne_zero.2 i0) (inq _ mni) _ (pw (-i))
      -- so the coordinate at `i` vanishes everywhere
      have xall : ∀ j ∈ q.toLeft, x j i = 0 := by
        intro j hj
        by_contra hx0
        apply hx0
        have e1 := (hS j hj hx0).trans (hdot j hj)
        have e3 := hw2 j hj hx0
        rw [e1]
        rcases wne with hne | hne
        · apply mul_left_cancel₀ hne
          simp only [A] at A0
          linear_combination z h * e3 + y j (-h) * A0
        · apply mul_left_cancel₀ hne
          simp only [A] at A0
          linear_combination z (-h) * e3 - y j h * A0
      have := C.transfer R i0 (inq _ mi) (fun k l => if k = i ∧ l = i then 1 else 0) (by
        intro j hj
        refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
        by_cases hk : k = i
        · rw [hk, xall j hj]; ring
        · simp [hk])
      simp at this
    have h1 : sp ℂ (fun k => (Pi.single k 1 : ZMod 9 → ℂ)) (four4 h) ≤ sp ℂ (ext y) (q \ T) :=
      Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact hall k hk)
    refine le_trans ?_ (Submodule.finrank_mono h1)
    have := card_le_rk y ((four4 h).map ⟨Sum.inr, Sum.inr_injective⟩)
    have e1 : ((four4 h).map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin H ⊕ ZMod 9)).toRight
        = four4 h := by ext k; simp
    have e2 : rk ℂ (ext y) ((four4 h).map ⟨Sum.inr, Sum.inr_injective⟩)
        = finrank ℂ (sp ℂ (fun k => (Pi.single k 1 : ZMod 9 → ℂ)) (four4 h)) := by
      unfold rk sp
      rw [coe_map, Set.image_image]; rfl
    rwa [e1, hc4, e2] at this
  -- hence no product lies in `T`
  have hTr : rk ℂ (fam x y) T ≤ 3 := by
    have := rk_contract (u := ext x) (v := ext y) i hT
    change rk ℂ (fam x y) T + _ ≤ rk ℂ (fam x y) q at this
    omega
  have hnT : ∀ j ∈ q.toLeft, x j i ≠ 0 := by
    intro j hj hx0
    have hjT : Sum.inl j ∈ T := (hT _).2 ⟨mem_toLeft.1 hj, hx0⟩
    let U : Finset (Fin H ⊕ ZMod 9) := ((four4 h).erase i).map ⟨Sum.inr, Sum.inr_injective⟩
    have hUT : (U : Finset (Fin H ⊕ ZMod 9)) ⊆ T := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := mem_map.1 ha
      obtain ⟨k1, k2⟩ := mem_erase.1 hk
      exact (hT _).2 ⟨inq k k2, by
        change ext x (Sum.inr k) i = 0
        rw [exr]; simp [Ne.symm k1]⟩
    have hU3 : 3 ≤ rk ℂ (fam x y) U := by
      -- the diagonal map sends units to coordinate vectors
      let D : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] (ZMod 9 → ℂ) :=
        { toFun := fun M k => M k k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have h1 := rk_map_le D (fam x y) U
      have h2 : rk ℂ (fun a => D (fam x y a)) U = rk ℂ (ext x) U := by
        have himg : (fun a => D (fam x y a)) '' (U : Set (Fin H ⊕ ZMod 9)) = ext x '' U := ?_
        · unfold rk sp; rw [himg]
        refine Set.image_congr fun a ha => ?_
        obtain ⟨k, hk, rfl⟩ := mem_map.1 (mem_coe.1 ha)
        funext m
        change fam x y (Sum.inr k) m m = ext x (Sum.inr k) m
        rw [fam_inr, exr, Matrix.single_apply]
        by_cases hm : m = k
        · simp [hm]
        · simp [hm, Ne.symm hm]
      have h3 := card_le_rk x (U : Finset (Fin H ⊕ ZMod 9))
      have h4 : (U : Finset (Fin H ⊕ ZMod 9)).toRight = (four4 h).erase i := by
        ext k; simp [U]
      rw [h4, card_erase_of_mem mi, hc4] at h3
      omega
    have hEq : sp ℂ (fam x y) U = sp ℂ (fam x y) T :=
      Submodule.eq_of_le_of_finrank_le (sp_mono _ hUT) (by
        change rk ℂ (fam x y) T ≤ rk ℂ (fam x y) U; omega)
    have hm : prods x y j ∈ sp ℂ (fam x y) U := hEq ▸ apply_mem_sp hjT
    apply (mem_filter.1 (C.sub (mem_toLeft.1 hj))).2.1
    refine R.diag_zero j fun k l hkl => ?_
    let O : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => M k l
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have : sp ℂ (fam x y) U ≤ LinearMap.ker O := Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨m, hm, rfl⟩ := mem_map.1 (mem_coe.1 ha)
      change fam x y (Sum.inr m) k l = 0
      rw [fam_inr, Matrix.single_apply]
      split_ifs with e
      · exact absurd (e.1.symm.trans e.2) hkl
      · rfl)
    exact this hm
  exact ⟨z h, z (-h), fun j hj => (hS j hj (hnT j hj)).trans (hdot j hj)⟩

/-- Without residuals, no tight component contains exactly two primitive pairs. -/
theorem no_tight_two (E : Exact H x y c) (C : Comp x y q) {h : ZMod 9} (hh : 3 * h ≠ 0)
    (hq : q.toRight = four4 h) (hr : rk ℂ (fam x y) q = 7)
    (hL : ∀ l, InL x y c l → l.1 (2 * (2 * h)) = 0)
    (hL' : ∀ l, InL y x c l → l.1 (2 * (2 * h)) = 0) : False := by
  have R := E.red
  obtain ⟨h0, i0, ine, hc4, z4, f0, f4, mi, mni, mh, mnh, n1, n2, n3, n4, n5⟩ := four4_facts h hh
  obtain ⟨α, β, h1⟩ := tight_two_row E C hh hq hr hL
  obtain ⟨α', β', h2⟩ := tight_two_row E.swap C.swap hh hq (by rw [← hr]; exact rk_transpose _ _ _) hL'
  have := C.transfer R i0 (mem_toRight.1 (by rw [hq]; exact mi))
    (fun k l => (if k = 2 * h ∧ l = 2 * h then 1 else 0)
      - ((if k = h then α' else 0) + (if k = -h then β' else 0))
        * ((if l = h then α else 0) + (if l = -h then β else 0))) (by
      intro j hj
      have e : ∑ k, ∑ l, ((if k = 2 * h ∧ l = 2 * h then 1 else 0)
          - ((if k = h then α' else 0) + (if k = -h then β' else 0))
            * ((if l = h then α else 0) + (if l = -h then β else 0))) * (x j k * y j l)
          = x j (2 * h) * y j (2 * h)
            - (α' * x j h + β' * x j (-h)) * (α * y j h + β * y j (-h)) := by
        simp only [sub_mul, sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single (2 * h), Finset.sum_eq_single (2 * h)]
          · simp
          · intro l _ hl; simp [hl]
          · simp
          · intro k _ hk; exact sum_eq_zero fun l _ => by simp [hk]
          · simp
        · have e1 : ∀ k l, ((if k = h then α' else 0) + (if k = -h then β' else 0))
              * ((if l = h then α else 0) + (if l = -h then β else 0)) * (x j k * y j l)
              = (((if k = h then α' else 0) + (if k = -h then β' else 0)) * x j k)
                * (((if l = h then α else 0) + (if l = -h then β else 0)) * y j l) := by
            intro k l; ring
          simp only [e1, ← mul_sum, ← sum_mul]
          congr 1 <;> simp [add_mul, sum_add_distrib]
      rw [e, h1 j hj, h2 j hj]; ring)
  simp [Ne.symm n2, Ne.symm n4] at this

end

end MaisO62
