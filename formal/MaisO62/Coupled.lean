import MaisO62.Classify

/-!
# Relations in a coupled two-pair component

With a one-dimensional residual space, every relation among the products of a tight component on
`±h, ±2h` kills the square of the coordinate at `2h`.
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {H : ℕ} {x y : Fin H → ZMod 9 → ℂ} {c : Fin H → ℝ} {q : Finset (Fin H ⊕ ZMod 9)}

/-- Matrix entries as linear functionals. -/
def en (k l : ZMod 9) : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] ℂ :=
  { toFun := fun M => M k l
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] lemma en_prods (k l : ZMod 9) (j : Fin H) : en k l (prods x y j) = x j k * y j l := rfl

@[simp] lemma en_single (k l i : ZMod 9) :
    en k l (Matrix.single i i (1 : ℂ)) = if i = k ∧ i = l then 1 else 0 := by
  change Matrix.single i i (1 : ℂ) k l = _
  rw [Matrix.single_apply]

/-- A functional vanishing on the products of a component vanishes on its units. -/
lemma Comp.kills (R : Reduced H x y) (C : Comp x y q) (φ : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] ℂ)
    (h : ∀ j ∈ q.toLeft, φ (prods x y j) = 0) {i : ZMod 9} (hi : i ≠ 0) (hiq : Sum.inr i ∈ q) :
    φ (Matrix.single i i 1) = 0 := by
  obtain ⟨d, hd⟩ := expand R C.split hi hiq
  rw [← hd, map_sum]
  exact sum_eq_zero fun j hj => by rw [map_smul, h j hj, smul_zero]

lemma units_indep (U : Finset (ZMod 9)) :
    LinearIndependent ℂ fun k : U => (Matrix.single k.1 k.1 1 : Matrix (ZMod 9) (ZMod 9) ℂ) := by
  let D : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] (ZMod 9 → ℂ) :=
    { toFun := fun M k => M k k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearIndependent.of_comp D ?_
  have h2 := (Pi.basisFun ℂ (ZMod 9)).linearIndependent.comp
    (fun i : U => i.1) Subtype.val_injective
  convert h2 using 1
  funext k; ext m
  change Matrix.single k.1 k.1 (1 : ℂ) m m = (Pi.basisFun ℂ (ZMod 9)) k.1 m
  rw [Pi.basisFun_apply, Pi.single_apply, Matrix.single_apply]
  by_cases h : m = k.1
  · simp [h]
  · simp [h, Ne.symm h]

/-- A map killing the units in `U` has rank smaller by the number of units. -/
lemma rk_off {W : Type*} [AddCommGroup W] [Module ℂ W] {T : Finset (Fin H ⊕ ZMod 9)}
    (g : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] W) (U : Finset (ZMod 9)) (hU : ∀ k ∈ U, Sum.inr k ∈ T)
    (hg : ∀ k ∈ U, g (Matrix.single k k 1) = 0) :
    rk ℂ (fun a => g (fam x y a)) T + U.card ≤ rk ℂ (fam x y) T := by
  have e := U.equivFin.symm
  refine rk_map_add_le g (fam x y) T (fun a => Matrix.single (e a).1 (e a).1 1) ?_ ?_ ?_
  · intro a
    rw [← fam_inr (x := x) (y := y)]
    exact apply_mem_sp (hU _ (e a).2)
  · exact fun a => hg _ (e a).2
  · exact (units_indep U).comp e e.injective

/-- Fewer dimensions than functionals force a linear relation between them. -/
lemma exists_dep {α : Type*} [DecidableEq α] {n : ℕ} (G : α → Fin n → ℂ) (s : Finset α)
    (h : rk ℂ G s < n) : ∃ w : Fin n → ℂ, w ≠ 0 ∧ ∀ a ∈ s, ∑ k, w k * G a k = 0 := by
  have hlt : sp ℂ G s < ⊤ := by
    refine lt_top_iff_ne_top.2 fun e => ?_
    unfold rk at h
    rw [e, finrank_top, finrank_fin_fun] at h
    exact lt_irrefl _ h
  obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have key : ∀ v : Fin n → ℂ, φ v = ∑ k, φ (Pi.single k 1) * v k := by
    intro v
    conv_lhs => rw [← univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun l _ => ?_
    have : (Pi.single l (v l) : Fin n → ℂ) = v l • Pi.single l 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun k => φ (Pi.single k 1), fun e => h0 ?_, fun a ha => ?_⟩
  · ext v
    simp [congrFun e]
  · rw [← key]; exact hφ (apply_mem_sp ha)

/-- Rank one: two functionals killing the units are proportional. -/
lemma rank_one {T : Finset (Fin H ⊕ ZMod 9)} (U : Finset (ZMod 9))
    (hU : ∀ k ∈ U, Sum.inr k ∈ T) (hr : rk ℂ (fam x y) T ≤ U.card + 1)
    (φ ψ : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] ℂ) (h1 : ∀ k ∈ U, φ (Matrix.single k k 1) = 0)
    (h2 : ∀ k ∈ U, ψ (Matrix.single k k 1) = 0) {j j' : Fin H} (hj : Sum.inl j ∈ T)
    (hj' : Sum.inl j' ∈ T) :
    φ (prods x y j) * ψ (prods x y j') = ψ (prods x y j) * φ (prods x y j') := by
  have h := rk_off (x := x) (y := y) (φ.prod ψ) U hU (fun k hk => by
    simp [h1 k hk, h2 k hk])
  have h3 : finrank ℂ (sp ℂ (fun a => (φ.prod ψ) (fam x y a)) T) ≤ 1 := by
    change rk ℂ (fun a => (φ.prod ψ) (fam x y a)) T ≤ 1; omega
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h3
  obtain ⟨s, hs⟩ := hv ⟨_, apply_mem_sp (f := fun a => (φ.prod ψ) (fam x y a)) hj⟩
  obtain ⟨t, ht⟩ := hv ⟨_, apply_mem_sp (f := fun a => (φ.prod ψ) (fam x y a)) hj'⟩
  have hs := congrArg Subtype.val hs
  have ht := congrArg Subtype.val ht
  have s1 : s * v.1.1 = φ (prods x y j) := congrArg Prod.fst hs
  have s2 : s * v.1.2 = ψ (prods x y j) := congrArg Prod.snd hs
  have t1 : t * v.1.1 = φ (prods x y j') := congrArg Prod.fst ht
  have t2 : t * v.1.2 = ψ (prods x y j') := congrArg Prod.snd ht
  rw [← s1, ← s2, ← t1, ← t2]; ring

lemma four4_more : ∀ h : ZMod 9, 3 * h ≠ 0 →
    3 * h ∉ four4 h ∧ 3 * h - -h ∉ four4 h ∧ 3 * h - -(2 * h) ∉ four4 h ∧
    h - h ∉ four4 h ∧ h - -(2 * h) ∉ four4 h ∧ 4 * h ∉ four4 h ∧ (0 : ZMod 9) ≠ 3 * h := by decide

/-- The hypotheses on a coupled component used below. -/
structure Coupled (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) (q : Finset (Fin H ⊕ ZMod 9))
    (h : ZMod 9) (m : OneIn) : Prop where
  ex : Exact H x y c
  comp : Comp x y q
  hh : 3 * h ≠ 0
  units : q.toRight = four4 h
  rank : rk ℂ (fam x y) q = 7
  line : ∀ l, InL x y c l → ∃ s : ℂ, l = s • m
  m3 : m.1 (3 * h) = 0
  m1 : m.1 h ≠ 0
  m4 : m.1 (2 * (2 * h)) ≠ 0

variable {h : ZMod 9} {m : OneIn}

/-- **Rank thirteen, key step.** Relations in the coupled component kill the square row. -/
theorem Coupled.kill (K : Coupled x y c q h m) (d : Fin H → ℂ)
    (hd : ∑ j ∈ q.toLeft, d j • prods x y j = 0) : ∑ j ∈ q.toLeft, d j * x j (2 * h) ^ 2 = 0 := by
  classical
  obtain ⟨E, C, hh, hq, hr, hline, hm3, hm1, hm4⟩ := K
  have R := E.red
  obtain ⟨h0, i0, ine, hc4, z4, f0, f4, mi, mni, mh, mnh, n1, n2, n3, n4, n5⟩ := four4_facts h hh
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := four4_more h hh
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
  have exr : ∀ k l, ext x (Sum.inr k) l = if l = k then 1 else 0 := by
    intro k l; simp [ext, Pi.single_apply]
  have eyr : ∀ k l, ext y (Sum.inr k) l = if l = k then 1 else 0 := by
    intro k l; simp [ext, Pi.single_apply]
  have xn : ∀ j k, x j k = 0 → x j (-k) = 0 := fun j k e => by rw [R.x_neg, e, map_zero]
  have yn : ∀ j k, y j k = 0 → y j (-k) = 0 := fun j k e => by rw [R.y_neg, e, map_zero]
  have nz : ∀ j ∈ q.toLeft, prods x y j ≠ 0 := fun j hj =>
    (mem_filter.1 (C.sub (mem_toLeft.1 hj))).2.1
  -- square rows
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
  have sq3 : ∀ j ∈ q.toLeft, sq x c j (3 * h) = 2 * (x j h * x j i) := by
    intro j hj
    rw [sq, ite_eq_right (Ne.symm g7), px j hj _ g1, mul_zero, add_zero,
      sum_four4 hh _ fun k hk => by rw [px j hj k hk, zero_mul], ← hi,
      px j hj _ g2, px j hj _ g3]
    have e1 : 3 * h - h = i := by rw [hi]; ring
    have e2 : 3 * h - i = h := by rw [hi]; ring
    rw [e1, e2]; ring
  have sq1 : ∀ j ∈ q.toLeft, x j h = 0 → sq x c j h = 0 := by
    intro j hj hx0
    rw [sq, ite_eq_right h0, hx0, mul_zero, add_zero,
      sum_four4 hh _ fun k hk => by rw [px j hj k hk, zero_mul], ← hi,
      px j hj _ g5, hx0, xn j h hx0]
    have e2 : h - i = -h := by rw [hi]; ring
    rw [e2, xn j h hx0]; ring
  -- diagonal combinations give multiples of `m`
  have hres : ∀ e : Fin H ⊕ ZMod 9 → ℂ, ∑ a ∈ q, e a • fam x y a = 0 →
      ∃ s : ℂ, part x y c q.toLeft (fun j => e (Sum.inl j)) = s • m := by
    intro e he
    rw [sum_split] at he
    simp only [fam_inl, fam_inr] at he
    have hdiag : ∑ j ∈ q.toLeft, e (Sum.inl j) • prods x y j
        = ∑ k, (if k ∈ q.toRight then -e (Sum.inr k) else 0) • Matrix.single k k (1 : ℂ) := by
      rw [eq_neg_of_add_eq_zero_left he, ← sum_neg_distrib]
      simp only [ite_smul, zero_smul, sum_ite_mem, univ_inter, neg_smul]
    exact hline _ (E.inL_of_diag q.toLeft (fun j => e (Sum.inl j)) _
      (by rw [hq]; simp [z4]) hdiag)
  let T := q.filter fun a => ext x a h = 0
  have hT : ∀ a, a ∈ T ↔ a ∈ q ∧ ext x a h = 0 := fun a => mem_filter
  have mT : ∀ j, Sum.inl j ∈ T ↔ j ∈ q.toLeft ∧ x j h = 0 := fun j => by
    rw [hT, mem_toLeft]; rfl
  have uT : ∀ k ∈ (four4 h).erase h, Sum.inr k ∈ T := by
    intro k hk
    obtain ⟨k1, k2⟩ := mem_erase.1 hk
    exact (hT _).2 ⟨inq k k2, by rw [exr]; simp [Ne.symm k1]⟩
  have hTs : T ≠ q := by
    intro e
    have := ((hT _).1 (e ▸ inq h mh)).2
    rw [exr] at this; simp at this
  have hTc : 3 ≤ rk ℂ (ext x) T := by
    refine le_trans ?_ (card_le_rk x T)
    have : (four4 h).erase h ⊆ T.toRight := fun k hk => mem_toRight.2 (uT k hk)
    have := card_le_card this
    rw [card_erase_of_mem mh, hc4] at this
    exact this
  have htight : rk ℂ (prods (ext x) (ext y)) q ≤ rk ℂ (ext x) T + rk ℂ (ext y) q := by
    change rk ℂ (fam x y) q ≤ _; omega
  -- the row `x_h x_i`
  obtain ⟨z, hz⟩ := C.conn.row h C.left_ne hT hTs htight
    (Sum.elim (fun j => x j h * x j i) fun _ => 0) (by
      intro e he
      obtain ⟨s, hs⟩ := hres e he
      have := congrFun (congrArg Prod.fst hs) (3 * h)
      rw [part_fst] at this
      change _ = s * m.1 (3 * h) at this
      rw [hm3, mul_zero] at this
      rw [sum_split]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
      apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
      rw [mul_zero, ← this, mul_sum]
      exact sum_congr rfl fun j hj => by rw [sq3 j hj]; ring)
    (by
      intro a ha
      have := ((hT a).1 ha).2
      rcases a with j | k
      · change x j h = 0 at this
        simp [this]
      · rfl)
  have zh : z h = 0 := by
    have := hz _ (inq h mh)
    rw [exr] at this
    simp only [Sum.elim_inr, ite_true, one_mul] at this
    rw [this]
    simp only [dotProduct, eyr, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ]
    simp
  have hdot : ∀ j ∈ q.toLeft, y j ⬝ᵥ z = z (-h) * y j (-h) + z i * y j i + z (-i) * y j (-i) := by
    intro j hj
    rw [dotProduct, sum_four4 hh _ fun k hk => by rw [py j hj k hk, zero_mul], zh]; ring
  have hS : ∀ j ∈ q.toLeft, x j h ≠ 0 →
      x j i = z (-h) * y j (-h) + z i * y j i + z (-i) * y j (-i) := by
    intro j hj hx0
    rw [← hdot j hj]
    exact mul_left_cancel₀ hx0 (hz _ (mem_toLeft.1 hj))
  -- some unit has nonzero product at `(i, i)`
  have exi : ∃ j ∈ q.toLeft, x j i * y j i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := C.kills R (en i i) (fun j hj => by simpa using hcon j hj) i0 (inq i mi)
    simp at this
  by_cases hyS : ∀ j ∈ q.toLeft, x j h ≠ 0 → y j i = 0
  · -- right factors on `S` are pure
    exfalso
    have hSp : ∀ j ∈ q.toLeft, x j h ≠ 0 → x j i = z (-h) * y j (-h) := by
      intro j hj hx0
      rw [hS j hj hx0, hyS j hj hx0, yn j i (hyS j hj hx0)]; ring
    by_cases hα : z (-h) = 0
    · -- the pair `±h` splits off
      let A := q.filter fun a => ext x a h ≠ 0 ∨ ext x a (-h) ≠ 0
      have hA : A ⊆ q := filter_subset _ _
      have hhA : Sum.inr h ∈ A := mem_filter.2 ⟨inq h mh, Or.inl (by rw [exr]; simp)⟩
      have hiA : Sum.inr i ∉ A := by
        intro hc
        have := (mem_filter.1 hc).2
        rw [exr, exr] at this
        simp [n2, n4] at this
      obtain ⟨e, he1, he2⟩ := C.conn.2 A hA ⟨_, hhA⟩ (fun e => hiA (e ▸ inq i mi))
      apply he2
      ext k l
      have hAz : ∀ a ∈ A, ∀ k, k ≠ h → k ≠ -h → ext x a k = 0 := by
        intro a ha k k1 k2
        obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
        rcases a with j | t
        · have hj := mem_toLeft.2 ha1
          have hxh : x j h ≠ 0 := by
            intro e; rcases ha2 with a | a
            · exact a e
            · exact a (xn j h e)
          have xi0 : x j i = 0 := by rw [hSp j hj hxh, hα, zero_mul]
          change x j k = 0
          by_cases hk : k ∈ four4 h
          · simp only [four4, mem_insert, mem_singleton] at hk
            rcases hk with e | e | e | e
            · exact absurd e k1
            · exact absurd e k2
            · rw [e]; exact xi0
            · rw [e]; exact xn j i xi0
          · exact px j hj k hk
        · rw [exr, exr] at ha2
          rw [exr]
          have : t = h ∨ t = -h := by
            rcases ha2 with a | a
            · exact Or.inl (by_contra fun e => a (by simp [Ne.symm e]))
            · exact Or.inr (by_contra fun e => a (by simp [Ne.symm e]))
          rcases this with e | e
          · rw [e]; simp [k1]
          · rw [e]; simp [k2]
      have hAc : ∀ a ∈ q, a ∉ A → ext x a h = 0 ∧ ext x a (-h) = 0 := by
        intro a ha hna
        have : ¬ (ext x a h ≠ 0 ∨ ext x a (-h) ≠ 0) := fun e => hna (mem_filter.2 ⟨ha, e⟩)
        push Not at this
        exact this
      rw [Matrix.sum_apply, Matrix.zero_apply]
      by_cases hk : k = h ∨ k = -h
      · have h1 := congrFun (congrFun he1 k) l
        rw [Matrix.sum_apply, Matrix.zero_apply, ← sum_sdiff hA] at h1
        rw [sum_eq_zero (s := q \ A)] at h1
        · rwa [zero_add] at h1
        · intro a ha
          obtain ⟨a1, a2⟩ := mem_sdiff.1 ha
          obtain ⟨b1, b2⟩ := hAc a a1 a2
          have : ext x a k = 0 := by rcases hk with e | e <;> rw [e] <;> assumption
          simp [prods, vecMulVec_apply, this]
      · rw [not_or] at hk
        exact sum_eq_zero fun a ha => by
          simp [prods, vecMulVec_apply, hAz a ha k hk.1 hk.2]
    · -- four independent off-diagonal rows
      obtain ⟨w, hw⟩ := C.conn.row h C.left_ne hT hTs htight
        (Sum.elim (fun j => x j (-h) * y j h) fun _ => 0) (by
          intro e he
          have h1 := congrArg (en (-h) h) he
          rw [sum_split, map_add, map_sum, map_sum, map_zero] at h1
          rw [sum_split]
          simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
          rw [sum_eq_zero (s := q.toRight), add_zero] at h1
          · rw [← h1]
            exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; rfl
          · intro k _
            rw [map_smul]
            change _ • en (-h) h (fam x y (Sum.inr k)) = 0
            rw [fam_inr, en_single]
            have : ¬ (k = -h ∧ k = h) := fun e => n1 (e.2.symm.trans e.1)
            simp [this])
        (by
          intro a ha
          have := ((hT a).1 ha).2
          rcases a with j | k
          · change x j h = 0 at this
            simp [xn j h this]
          · rfl)
      have wh : w h = 0 := by
        have := hw _ (inq h mh)
        rw [exr] at this
        simp only [Sum.elim_inr, ite_true, one_mul] at this
        rw [this]
        simp only [dotProduct, eyr, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ]
        simp
      have hw' : ∀ j ∈ q.toLeft, x j (-h) * y j h = w (-h) * (x j h * y j (-h)) := by
        intro j hj
        by_cases hx0 : x j h = 0
        · rw [hx0, xn j h hx0]; ring
        have := hw _ (mem_toLeft.1 hj)
        change x j (-h) * y j h = x j h * (y j ⬝ᵥ w) at this
        rw [this, dotProduct, sum_four4 hh _ fun k hk => by rw [py j hj k hk, zero_mul], wh,
          ← hi, hyS j hj hx0, yn j i (hyS j hj hx0)]
        ring
      have yhS : ∀ j ∈ q.toLeft, x j h ≠ 0 → y j h ≠ 0 := by
        intro j hj hx0 hy0
        apply nz j hj
        have : y j = 0 := by
          funext k
          by_cases hk : k ∈ four4 h
          · simp only [four4, mem_insert, mem_singleton] at hk
            rcases hk with e | e | e | e
            · rw [e]; exact hy0
            · rw [e]; exact yn j h hy0
            · rw [e]; exact hyS j hj hx0
            · rw [e]; exact yn j i (hyS j hj hx0)
          · exact py j hj k hk
        ext k l; simp [prods, vecMulVec_apply, this]
      let g : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] Fin 4 → ℂ :=
        LinearMap.pi ![en i h, en i (-h), en (-i) h, en i (-i)]
      have gv : ∀ M, g M = ![en i h M, en i (-h) M, en (-i) h M, en i (-i) M] := by
        intro M; funext a; fin_cases a <;> rfl
      have hg := rk_off (x := x) (y := y) (T := q) g (four4 h) inq (by
        intro k _
        funext a
        have a1 : ¬ (k = i ∧ k = h) := fun e => n2 (e.2.symm.trans e.1)
        have a2 : ¬ (k = i ∧ k = -h) := fun e => n4 (e.2.symm.trans e.1)
        have a3 : ¬ (k = -i ∧ k = h) := fun e => n3 (e.2.symm.trans e.1)
        have a4 : ¬ (k = i ∧ k = -i) := fun e => ine (e.1.symm.trans e.2)
        rw [gv]
        fin_cases a <;> simp [en_single, a1, a2, a3, a4])
      obtain ⟨t, ht0, ht⟩ := exists_dep (fun a => g (fam x y a)) q (by rw [hc4, hr] at hg; omega)
      have ht' : ∀ j ∈ q.toLeft, t 0 * (x j i * y j h) + t 1 * (x j i * y j (-h))
          + t 2 * (x j (-i) * y j h) + t 3 * (x j i * y j (-i)) = 0 := by
        intro j hj
        have := ht _ (mem_toLeft.1 hj)
        rw [Fin.sum_univ_four] at this
        exact this
      set α := z (-h) with hαd
      set κ := w (-h) with hκ
      have hSn : ∀ j ∈ q.toLeft, x j h ≠ 0 → x j (-i) = conj α * y j h := by
        intro j hj hx0
        rw [R.x_neg, hSp j hj hx0, map_mul, R.y_neg, Complex.conj_conj]
      have κ0 : κ ≠ 0 := by
        intro e
        have := C.kills R (en h h) (fun j hj => by
          rw [en_prods]
          by_cases hx0 : x j h = 0
          · rw [hx0, zero_mul]
          have h1 := hw' j hj
          rw [e, zero_mul] at h1
          rcases mul_eq_zero.1 h1 with h2 | h2
          · rw [R.x_neg] at h2
            exact absurd ((map_eq_zero _).1 h2) hx0
          · rw [h2, mul_zero]) h0 (inq h mh)
        simp at this
      -- transport the relation to rows supported on `S`
      have hrow : ∀ j ∈ q.toLeft, (t 0 * α * κ) * (x j h * y j (-h))
          + (t 1 * α) * (x j (-h) * y j (-h)) + (t 2 * conj α * κ) * (x j h * y j h) = 0 := by
        intro j hj
        by_cases hx0 : x j h = 0
        · rw [hx0, xn j h hx0]; ring
        have h1 := ht' j hj
        rw [hyS j hj hx0 |> yn j i, hSn j hj hx0, hSp j hj hx0] at h1
        have h2 := hw' j hj
        have y0 := yhS j hj hx0
        apply mul_left_cancel₀ y0
        linear_combination (κ * x j h) * h1 + t 1 * α * y j (-h) * h2
      have a2 : t 2 = 0 := by
        have := C.kills R ((t 0 * α * κ) • en h (-h) + (t 1 * α) • en (-h) (-h)
          + (t 2 * conj α * κ) • en h h) (fun j hj => by simpa using hrow j hj) h0 (inq h mh)
        have e : ¬ (h = -h) := n1
        simpa [e, hα, κ0] using this
      have a1 : t 1 = 0 := by
        have := C.kills R ((t 0 * α * κ) • en h (-h) + (t 1 * α) • en (-h) (-h)
          + (t 2 * conj α * κ) • en h h) (fun j hj => by simpa using hrow j hj)
          (neg_ne_zero.2 h0) (inq _ mnh)
        have e : ¬ (-h = h) := Ne.symm n1
        simpa [e, hα] using this
      have a0 : t 0 = 0 := by
        obtain ⟨j, hj, hx0⟩ : ∃ j ∈ q.toLeft, x j h ≠ 0 := by
          by_contra hcon
          push Not at hcon
          have := C.kills R (en h h) (fun j hj => by simp [hcon j hj]) h0 (inq h mh)
          simp at this
        have h1 := hrow j hj
        rw [a1, a2] at h1
        have y0 : y j (-h) ≠ 0 := by rw [R.y_neg]; simpa using yhS j hj hx0
        have h2 : (t 0 * α * κ) * (x j h * y j (-h)) = 0 := by linear_combination h1
        have h3 := (mul_eq_zero.1 h2).resolve_right (mul_ne_zero hx0 y0)
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right κ0)).resolve_right hα
      have a3 : t 3 = 0 := by
        obtain ⟨j, hj, hne⟩ := exi
        have h1 := ht' j hj
        rw [a0, a1, a2] at h1
        have y0 : y j (-i) ≠ 0 := by
          rw [R.y_neg]; simpa using right_ne_zero_of_mul hne
        have h2 : t 3 * (x j i * y j (-i)) = 0 := by linear_combination h1
        exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero (left_ne_zero_of_mul hne) y0)
      apply ht0
      funext a; fin_cases a
      exacts [a0, a1, a2, a3]
  · -- one direction of the right factor at `±i` occurs on `S`
    push Not at hyS
    obtain ⟨js, hjs, hxs, hys⟩ := hyS
    by_cases hTe : ∀ j ∈ q.toLeft, x j h ≠ 0
    · -- the square row is a product row
      have h1 := congrArg (z (-h) • en i (-h) + z i • en i i + z (-i) • en i (-i)) hd
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine sum_congr rfl fun j hj => ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      simp only [LinearMap.add_apply, LinearMap.smul_apply, en_prods, smul_eq_mul]
      rw [pow_two]; nth_rw 2 [hS j hj (hTe j hj)]; ring
    · push Not at hTe
      obtain ⟨jt, hjt, hxt⟩ := hTe
      have mS : ∀ j ∈ q.toLeft, x j h ≠ 0 → Sum.inl j ∈ q \ T := fun j hj h0 =>
        mem_sdiff.2 ⟨mem_toLeft.1 hj, fun h => h0 ((mT j).1 h).2⟩
      have mSh : Sum.inr h ∈ q \ T := mem_sdiff.2 ⟨inq h mh, fun e => by
        have := ((hT _).1 e).2
        rw [exr] at this; simp at this⟩
      have hcon := rk_contract (u := ext x) (v := ext y) h hT
      change rk ℂ (fam x y) T + _ ≤ rk ℂ (fam x y) q at hcon
      -- `e_{-h}` lies in the right span on `S`
      have enh : (Pi.single (-h) 1 : ZMod 9 → ℂ) ∈ sp ℂ (ext y) (q \ T) := by
        obtain ⟨e, he⟩ := C.entries R (neg_ne_zero.2 h0) (inq _ mnh)
        have : (Pi.single (-h) 1 : ZMod 9 → ℂ) = ∑ j ∈ q.toLeft, (e j * x j (-h)) • y j := by
          funext l
          have := he (-h) l
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          simp only [true_and] at this
          rw [← this]
          exact sum_congr rfl fun j _ => by ring
        rw [this]
        refine Submodule.sum_mem _ fun j hj => ?_
        by_cases hx0 : x j h = 0
        · rw [xn j h hx0, mul_zero, zero_smul]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (apply_mem_sp (f := ext y) (mS j hj hx0))
      have eh : (Pi.single h 1 : ZMod 9 → ℂ) ∈ sp ℂ (ext y) (q \ T) :=
        apply_mem_sp (f := ext y) mSh
      have hYS3 : 3 ≤ rk ℂ (ext y) (q \ T) := by
        have hli : LinearIndependent ℂ ![(Pi.single h 1 : ZMod 9 → ℂ), Pi.single (-h) 1, y js] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_three] at hg
          have ev : ∀ k, g 0 * (Pi.single h 1 : ZMod 9 → ℂ) k
              + g 1 * (Pi.single (-h) 1 : ZMod 9 → ℂ) k + g 2 * y js k = 0 := fun k => congrFun hg k
          have e2 : g 2 = 0 := by
            have := ev i
            simp only [Pi.single_apply, Ne.symm n2, Ne.symm n4, ite_false, mul_zero, zero_add]
              at this
            exact (mul_eq_zero.1 this).resolve_right hys
          have e0 : g 0 = 0 := by
            have := ev h
            simpa [Pi.single_apply, n1, e2] using this
          have e1 : g 1 = 0 := by
            have := ev (-h)
            simpa [Pi.single_apply, Ne.symm n1, e2] using this
          intro a; fin_cases a
          exacts [e0, e1, e2]
        have h1 := finrank_span_eq_card hli
        rw [Fintype.card_fin] at h1
        refine h1.symm.le.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
        rintro _ ⟨a, rfl⟩
        fin_cases a
        exacts [eh, enh, apply_mem_sp (f := ext y) (mS js hjs hxs)]
      have hTr : rk ℂ (fam x y) T ≤ ((four4 h).erase h).card + 1 := by
        rw [card_erase_of_mem mh, hc4]; omega
      -- off-diagonal rows on `T` have rank one
      have r1 : ∀ φ ψ : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] ℂ,
          (∀ k ∈ (four4 h).erase h, φ (Matrix.single k k 1) = 0) →
          (∀ k ∈ (four4 h).erase h, ψ (Matrix.single k k 1) = 0) →
          ∀ j ∈ q.toLeft, x j h = 0 → ∀ j' ∈ q.toLeft, x j' h = 0 →
          φ (prods x y j) * ψ (prods x y j') = ψ (prods x y j) * φ (prods x y j') :=
        fun φ ψ a b j hj hx0 j' hj' hx0' => rank_one _ uT hTr φ ψ a b
          ((mT j).2 ⟨hj, hx0⟩) ((mT j').2 ⟨hj', hx0'⟩)
      have eoff : ∀ k l, k ≠ l → ∀ t ∈ (four4 h).erase h, en k l (Matrix.single t t 1) = 0 := by
        intro k l hkl t _
        rw [en_single]
        have : ¬ (t = k ∧ t = l) := fun e => hkl (e.1.symm.trans e.2)
        simp [this]
      -- the fixed direction on `S`
      have hYSs : ∃ θ : ℂ, ∀ j ∈ q.toLeft, x j h ≠ 0 → y j i = θ * y j (-i) := by
        have hlt : rk ℂ (ext y) (q \ T) < 4 := by
          have hT4 : 4 ≤ rk ℂ (fam x y) T := by
            -- three units and one product that is not diagonal
            by_contra hlt
            have h1 := rk_off (x := x) (y := y) (T := T) LinearMap.id ∅ (by simp) (by simp)
            apply nz jt hjt
            refine R.diag_zero jt fun k l hkl => ?_
            have h2 := rk_off (x := x) (y := y) (T := T) (en k l) ((four4 h).erase h) uT
              (eoff k l hkl)
            rw [card_erase_of_mem mh, hc4] at h2
            by_contra hne
            have := rk_pos (K := ℂ) (f := fun a => en k l (fam x y a))
              ((mT jt).2 ⟨hjt, hxt⟩) hne
            omega
          omega
        by_contra hno
        push Not at hno
        have y1 : y js (-i) ≠ 0 := by rw [R.y_neg]; simpa using hys
        obtain ⟨ju, hju, hxu, hu⟩ := hno (y js i / y js (-i))
        have hli : LinearIndependent ℂ
            ![(Pi.single h 1 : ZMod 9 → ℂ), Pi.single (-h) 1, y js, y ju] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_four] at hg
          have ev : ∀ k, g 0 * (Pi.single h 1 : ZMod 9 → ℂ) k
              + g 1 * (Pi.single (-h) 1 : ZMod 9 → ℂ) k + g 2 * y js k + g 3 * y ju k = 0 :=
            fun k => congrFun hg k
          have v1 := ev i
          have v2 := ev (-i)
          simp only [Pi.single_apply, Ne.symm n2, Ne.symm n4, Ne.symm n3, Ne.symm n5, ite_false,
            mul_zero, zero_add] at v1 v2
          have e3 : g 3 = 0 := by
            have hne : y ju i * y js (-i) - y js i * y ju (-i) ≠ 0 := by
              intro e; apply hu; field_simp; linear_combination e
            apply (mul_eq_zero.1 (?_ : g 3 * _ = 0)).resolve_right hne
            linear_combination y js (-i) * v1 - y js i * v2
          have e2 : g 2 = 0 := by
            rw [e3, zero_mul, add_zero] at v1
            exact (mul_eq_zero.1 v1).resolve_right hys
          have e0 : g 0 = 0 := by
            have := ev h
            simpa [Pi.single_apply, n1, e2, e3] using this
          have e1 : g 1 = 0 := by
            have := ev (-h)
            simpa [Pi.single_apply, Ne.symm n1, e2, e3] using this
          intro a; fin_cases a
          exacts [e0, e1, e2, e3]
        have h1 := finrank_span_eq_card hli
        rw [Fintype.card_fin] at h1
        have h2 : Submodule.span ℂ (Set.range
            ![(Pi.single h 1 : ZMod 9 → ℂ), Pi.single (-h) 1, y js, y ju])
            ≤ sp ℂ (ext y) (q \ T) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨a, rfl⟩
          fin_cases a
          exacts [eh, enh, apply_mem_sp (f := ext y) (mS js hjs hxs),
            apply_mem_sp (f := ext y) (mS ju hju hxu)]
        have := Submodule.finrank_mono h2
        rw [h1] at this
        unfold rk at hlt
        omega
      obtain ⟨θ, hθ⟩ := hYSs
      have hθ' : ∀ j ∈ q.toLeft, x j h ≠ 0 → y j (-i) = conj θ * y j i := by
        intro j hj hx0
        have := congrArg conj (hθ j hj hx0)
        rwa [map_mul, ← R.y_neg, ← R.y_neg, neg_neg] at this
      let φp := en i i - θ • en i (-i)
      let φm := en (-i) (-i) - conj θ • en (-i) i
      have fp : ∀ j, φp (prods x y j) = x j i * y j i - θ * (x j i * y j (-i)) := fun j => by
        simp [φp]
      have fm : ∀ j, φm (prods x y j) = x j (-i) * y j (-i) - conj θ * (x j (-i) * y j i) :=
        fun j => by simp [φm]
      have fpS : ∀ j ∈ q.toLeft, x j h ≠ 0 → φp (prods x y j) = 0 := fun j hj hx0 => by
        rw [fp, hθ j hj hx0]; ring
      have fmS : ∀ j ∈ q.toLeft, x j h ≠ 0 → φm (prods x y j) = 0 := fun j hj hx0 => by
        rw [fm, hθ' j hj hx0]; ring
      have pi1 : φp (Matrix.single i i 1) = 1 := by simp [φp, ine]
      have pni : φp (Matrix.single (-i) (-i) 1) = 0 := by simp [φp, Ne.symm ine]
      have mni1 : φm (Matrix.single (-i) (-i) 1) = 1 := by simp [φm, Ne.symm ine]
      have mi0 : φm (Matrix.single i i 1) = 0 := by simp [φm, ine]
      -- no combination of the two vanishes on `T`
      have noComb : ∀ a b : ℂ, (∀ j ∈ q.toLeft, x j h = 0 →
          a * φp (prods x y j) + b * φm (prods x y j) = 0) → a = 0 ∧ b = 0 := by
        intro a b hab
        have hv : ∀ j ∈ q.toLeft, (a • φp + b • φm) (prods x y j) = 0 := by
          intro j hj
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          by_cases hx0 : x j h = 0
          · exact hab j hj hx0
          · rw [fpS j hj hx0, fmS j hj hx0]; ring
        have h1 := C.kills R _ hv i0 (inq i mi)
        have h2 := C.kills R _ hv (neg_ne_zero.2 i0) (inq _ mni)
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, pi1, pni, mni1, mi0]
          at h1 h2
        exact ⟨by linear_combination h1, by linear_combination h2⟩
      have hxT : ∀ j ∈ q.toLeft, x j h = 0 → x j i ≠ 0 := by
        intro j hj hx0 hxi
        apply nz j hj
        have : x j = 0 := by
          funext k
          by_cases hk : k ∈ four4 h
          · simp only [four4, mem_insert, mem_singleton] at hk
            rcases hk with e | e | e | e
            · rw [e]; exact hx0
            · rw [e]; exact xn j h hx0
            · rw [e]; exact hxi
            · rw [e]; exact xn j i hxi
          · exact px j hj k hk
        ext k l; simp [prods, vecMulVec_apply, this]
      -- on `T` the right factor is pure at `±i`
      have hyT : ∀ j ∈ q.toLeft, x j h = 0 → y j h = 0 := by
        intro jo hjo hxo
        by_contra hyo
        have xo := hxT jo hjo hxo
        have Ro : x jo i * y jo h ≠ 0 := mul_ne_zero xo hyo
        let N := en i h
        have hN := eoff i h (Ne.symm n2)
        have pr : ∀ k l, k ≠ l → ∀ j ∈ q.toLeft, x j h = 0 →
            x j k * y j l * (x jo i * y jo h) = x j i * y j h * (x jo k * y jo l) :=
          fun k l hkl j hj hx0 => r1 (en k l) N (eoff k l hkl) hN j hj hx0 jo hjo hxo
        have yh : ∀ j ∈ q.toLeft, x j h = 0 → y j h ≠ 0 := by
          intro j hj hx0 hy0
          apply nz j hj
          refine R.diag_zero j fun k l hkl => ?_
          have := pr k l hkl j hj hx0
          rw [hy0, mul_zero, zero_mul] at this
          exact (mul_eq_zero.1 this).resolve_right Ro
        -- all four entries at `±i` are proportional to `x_i y_h`
        have ye : ∀ j ∈ q.toLeft, x j h = 0 → y j i * y jo (-h) = y j (-h) * y jo i ∧
            y j (-h) * y jo h = y j h * y jo (-h) ∧ y j (-i) * y jo h = y j h * y jo (-i) ∧
            x j (-i) * x jo i = x j i * x jo (-i) := by
          intro j hj hx0
          have xj := hxT j hj hx0
          have a1 := pr i (-h) (Ne.symm n4) j hj hx0
          have a2 := pr i (-i) ine j hj hx0
          have a3 := pr (-i) h (Ne.symm n3) j hj hx0
          have b1 : y j (-h) * y jo h = y j h * y jo (-h) := by
            apply mul_left_cancel₀ (mul_ne_zero xj xo); linear_combination a1
          have b2 : y j (-i) * y jo h = y j h * y jo (-i) := by
            apply mul_left_cancel₀ (mul_ne_zero xj xo); linear_combination a2
          have b3 : x j (-i) * x jo i = x j i * x jo (-i) := by
            apply mul_left_cancel₀ (mul_ne_zero (yh j hj hx0) hyo); linear_combination a3
          refine ⟨?_, b1, b2, b3⟩
          have := congrArg conj b2
          simp only [map_mul, R.y_neg, Complex.conj_conj] at this
          simp only [R.y_neg]
          exact this
        have key := noComb (φm (prods x y jo)) (-φp (prods x y jo)) (by
          intro j hj hx0
          obtain ⟨e1, e2, e3, e4⟩ := ye j hj hx0
          have yoh : y jo (-h) ≠ 0 := by rw [R.y_neg]; simpa using hyo
          have e1' : y j i * y jo h = y j h * y jo i := by
            apply mul_left_cancel₀ yoh
            linear_combination y jo h * e1 + y jo i * e2
          rw [fp, fm, fp, fm]
          have c1 : (x j i * y j i) * (x jo i * y jo h) = (x j i * y j h) * (x jo i * y jo i) := by
            linear_combination x j i * x jo i * e1'
          have c2 : (x j i * y j (-i)) * (x jo i * y jo h)
              = (x j i * y j h) * (x jo i * y jo (-i)) := by
            linear_combination x j i * x jo i * e3
          have c3 : (x j (-i) * y j (-i)) * (x jo i * y jo h)
              = (x j i * y j h) * (x jo (-i) * y jo (-i)) := by
            linear_combination y j (-i) * y jo h * e4 + x j i * x jo (-i) * e3
          have c4 : (x j (-i) * y j i) * (x jo i * y jo h)
              = (x j i * y j h) * (x jo (-i) * y jo i) := by
            linear_combination y j i * y jo h * e4 + x j i * x jo (-i) * e1'
          apply mul_left_cancel₀ Ro
          linear_combination (x jo (-i) * y jo (-i) - conj θ * (x jo (-i) * y jo i)) * (c1 - θ * c2)
            - (x jo i * y jo i - θ * (x jo i * y jo (-i))) * (c3 - conj θ * c4))
        have p0 : φp (prods x y jo) = 0 := neg_eq_zero.1 key.2
        have m0 : φm (prods x y jo) = 0 := key.1
        -- then `φp` vanishes on all of `T`
        have := noComb 1 0 (by
          intro j hj hx0
          obtain ⟨e1, e2, e3, e4⟩ := ye j hj hx0
          have yoh : y jo (-h) ≠ 0 := by rw [R.y_neg]; simpa using hyo
          have e1' : y j i * y jo h = y j h * y jo i := by
            apply mul_left_cancel₀ yoh
            linear_combination y jo h * e1 + y jo i * e2
          rw [fp] at p0 ⊢
          apply mul_left_cancel₀ Ro
          linear_combination x j i * x jo i * (e1' - θ * e3) + x j i * y j h * p0)
        exact one_ne_zero this.1
      -- the square row on `T`
      have hyi : ∀ j ∈ q.toLeft, x j h = 0 → y j (-i) ≠ 0 := by
        intro j hj hx0 hy0
        have hyi : y j i = 0 := by
          have := yn j (-i) hy0; rwa [neg_neg] at this
        apply nz j hj
        have : y j = 0 := by
          funext k
          by_cases hk : k ∈ four4 h
          · simp only [four4, mem_insert, mem_singleton] at hk
            rcases hk with e | e | e | e
            · rw [e]; exact hyT j hj hx0
            · rw [e]; exact yn j h (hyT j hj hx0)
            · rw [e]; exact hyi
            · rw [e]; exact hy0
          · exact py j hj k hk
        ext k l; simp [prods, vecMulVec_apply, this]
      obtain ⟨ν, hν⟩ := exists_functional (fam x y) q
        (Sum.elim (fun j => m.1 h * x j i ^ 2 - m.1 (2 * i) * sq x c j h) fun _ => 0) (by
          intro e he
          obtain ⟨s, hs⟩ := hres e he
          have e1 := congrFun (congrArg Prod.fst hs) (2 * i)
          have e2 := congrFun (congrArg Prod.fst hs) h
          rw [part_fst] at e1 e2
          change _ = s * m.1 _ at e1
          change _ = s * m.1 _ at e2
          rw [sum_split]
          simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
          have : ∑ j ∈ q.toLeft, e (Sum.inl j) * (m.1 h * x j i ^ 2 - m.1 (2 * i) * sq x c j h)
              = m.1 h * ∑ j ∈ q.toLeft, e (Sum.inl j) * sq x c j (2 * i)
                - m.1 (2 * i) * ∑ j ∈ q.toLeft, e (Sum.inl j) * sq x c j h := by
            rw [mul_sum, mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun j hj => by rw [sq4 j hj]; ring
          rw [this, e1, e2]; ring)
      have νu : ∀ k ∈ (four4 h).erase h, ν (Matrix.single k k 1) = 0 := by
        intro k hk
        have := hν _ (inq k (mem_erase.1 hk).2)
        rwa [fam_inr] at this
      have νT : ∀ j ∈ q.toLeft, x j h = 0 → ν (prods x y j) = m.1 h * x j i ^ 2 := by
        intro j hj hx0
        have := hν _ (mem_toLeft.1 hj)
        rw [fam_inl] at this
        rw [this]
        change _ - _ * sq x c j h = _
        rw [sq1 j hj hx0]; ring
      have xt := hxT jt hjt hxt
      have yt := hyi jt hjt hxt
      set κ := x jt i / y jt (-i) with hκ
      have κ0 : κ ≠ 0 := div_ne_zero xt yt
      have hκT : ∀ j ∈ q.toLeft, x j h = 0 → x j i = κ * y j (-i) := by
        intro j hj hx0
        have h1 := r1 ν (en i (-i)) νu (eoff i (-i) ine) j hj hx0 jt hjt hxt
        rw [νT j hj hx0, νT jt hjt hxt, en_prods, en_prods] at h1
        rw [hκ]; field_simp
        apply mul_left_cancel₀ (mul_ne_zero hm1 (mul_ne_zero (hxT j hj hx0) xt))
        linear_combination h1
      have hκT' : ∀ j ∈ q.toLeft, x j h = 0 → x j (-i) = conj κ * y j i := by
        intro j hj hx0
        rw [R.x_neg, hκT j hj hx0, map_mul, R.y_neg, Complex.conj_conj]
      have κ0' : conj κ ≠ 0 := by simpa using κ0
      -- proportionality of the two off-diagonal squares on `T`
      set ρ := y jt i ^ 2 / y jt (-i) ^ 2 with hρ
      have hρT : ∀ j ∈ q.toLeft, x j h = 0 → y j i ^ 2 = ρ * y j (-i) ^ 2 := by
        intro j hj hx0
        have h1 := r1 (en i (-i)) (en (-i) i) (eoff _ _ ine) (eoff _ _ (Ne.symm ine))
          j hj hx0 jt hjt hxt
        simp only [en_prods, hκT j hj hx0, hκT jt hjt hxt, hκT' j hj hx0, hκT' jt hjt hxt] at h1
        rw [hρ]; field_simp
        apply mul_left_cancel₀ (mul_ne_zero κ0 κ0')
        linear_combination -h1
      have hθρ : θ - conj θ * ρ ≠ 0 := by
        intro e
        have := noComb (conj κ) (-κ) (by
          intro j hj hx0
          rw [fp, fm, hκT j hj hx0, hκT' j hj hx0]
          linear_combination (-(κ * conj κ) * y j (-i) ^ 2) * e
            + (κ * conj κ * conj θ) * hρT j hj hx0)
        exact κ0' this.1
      -- partial sums over `T`
      let Tl := q.toLeft.filter fun j => x j h = 0
      have mTl : ∀ j ∈ Tl, j ∈ q.toLeft ∧ x j h = 0 := fun j hj => mem_filter.1 hj
      have cut : ∀ f : Fin H → ℂ, (∀ j ∈ q.toLeft, x j h ≠ 0 → f j = 0) →
          ∑ j ∈ q.toLeft, f j = ∑ j ∈ Tl, f j := by
        intro f hf
        rw [sum_filter]
        exact sum_congr rfl fun j hj => by
          by_cases hx0 : x j h = 0
          · simp [hx0]
          · simp [hx0, hf j hj hx0]
      have app : ∀ φ : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] ℂ,
          ∑ j ∈ q.toLeft, d j * φ (prods x y j) = 0 := by
        intro φ
        have := congrArg φ hd
        rw [map_sum, map_zero] at this
        rw [← this]
        exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      have s1 : ∑ j ∈ Tl, d j * φp (prods x y j) = 0 := by
        rw [← cut _ fun j hj hx0 => by rw [fpS j hj hx0, mul_zero]]; exact app φp
      have s2 : ∑ j ∈ Tl, d j * φm (prods x y j) = 0 := by
        rw [← cut _ fun j hj hx0 => by rw [fmS j hj hx0, mul_zero]]; exact app φm
      set A := ∑ j ∈ Tl, d j * (y j i * y j (-i)) with hA
      set G := ∑ j ∈ Tl, d j * y j (-i) ^ 2 with hG
      have t1 : A = θ * G := by
        apply mul_left_cancel₀ κ0
        rw [← sub_eq_zero, ← s1, hA, hG]
        simp only [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j hj => by
          rw [fp, hκT j (mTl j hj).1 (mTl j hj).2]; ring
      have t2 : A = conj θ * ρ * G := by
        apply mul_left_cancel₀ κ0'
        rw [← sub_eq_zero, ← s2, hA, hG]
        simp only [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j hj => by
          rw [fm, hκT' j (mTl j hj).1 (mTl j hj).2]
          linear_combination (d j * conj κ * conj θ) * hρT j (mTl j hj).1 (mTl j hj).2
      have G0 : G = 0 := by
        apply (mul_eq_zero.1 (?_ : (θ - conj θ * ρ) * G = 0)).resolve_left hθρ
        linear_combination t2 - t1
      have A0 : A = 0 := by rw [t1, G0, mul_zero]
      -- compare the square row with a product row
      have s3 := app (z (-h) • en i (-h) + z i • en i i + z (-i) • en i (-i))
      have s4 : ∑ j ∈ q.toLeft, d j * x j i ^ 2 - 0
          = ∑ j ∈ q.toLeft, d j * (x j i ^ 2
            - (z (-h) • en i (-h) + z i • en i i + z (-i) • en i (-i)) (prods x y j)) := by
        rw [← s3, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [sub_zero] at s4
      rw [s4, cut]
      · have : ∀ j ∈ Tl, d j * (x j i ^ 2
            - (z (-h) • en i (-h) + z i • en i i + z (-i) • en i (-i)) (prods x y j))
            = (κ ^ 2 - κ * z (-i)) * (d j * y j (-i) ^ 2)
              - (κ * z i) * (d j * (y j i * y j (-i))) := by
          intro j hj
          obtain ⟨j1, j2⟩ := mTl j hj
          simp only [LinearMap.add_apply, LinearMap.smul_apply, en_prods, smul_eq_mul]
          rw [yn j h (hyT j j1 j2), hκT j j1 j2]; ring
        rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum]
        change _ * G - _ * A = 0
        rw [G0, A0]; ring
      · intro j hj hx0
        simp only [LinearMap.add_apply, LinearMap.smul_apply, en_prods, smul_eq_mul]
        have := hS j hj hx0
        rw [show x j i ^ 2 = x j i * x j i by ring]
        nth_rw 2 [this]; ring

end

end MaisO62
