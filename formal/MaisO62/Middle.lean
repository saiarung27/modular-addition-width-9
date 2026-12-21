import MaisO62.Quad

/-!
# Minimum support four or five is impossible; six or more gives aligned pure pairs
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

/-- Coordinate vector of a unit. -/
abbrev ee (k : ZMod 9) : ZMod 9 → ℂ := Pi.single k 1

lemma dot_ee (z : ZMod 9 → ℂ) (k : ZMod 9) : z ⬝ᵥ ee k = z k := by simp

lemma Js_two : ∀ i ∈ six, ∀ k ∈ Js i, ∀ k' ∈ Js i, k ≠ k' →
    ∃ l1 l2, ∀ m ∈ Js i, m = k ∨ m = k' ∨ m = l1 ∨ m = l2 := by decide

lemma Js_one : ∀ i ∈ six, ∀ k ∈ Js i,
    ∃ l1 l2 l3, ∀ m ∈ Js i, m = k ∨ m = l1 ∨ m = l2 ∨ m = l3 := by decide

/-- With three dimensions some annihilated vector lives on any two chosen labels. -/
lemma Tri.on_two (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six)
    (h : 3 ≤ finrank ℂ (AnnM Z (supp X i))) {k k' : ZMod 9} (hk : k ∈ Js i) (hk' : k' ∈ Js i)
    (hne : k ≠ k') : ∃ v ∈ AnnM Z (supp X i), v ≠ 0 ∧ ∀ m, m ≠ k → m ≠ k' → v m = 0 := by
  obtain ⟨l1, l2, hl⟩ := Js_two i hi k hk k' hk' hne
  let g : (ZMod 9 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi ![LinearMap.proj l1, LinearMap.proj l2]
  obtain ⟨v, hv, v0, hg⟩ := exists_kill (AnnM Z (supp X i)) g (by omega)
  refine ⟨v, hv, v0, fun m h1 h2 => ?_⟩
  by_cases hm : m ∈ Js i
  · rcases hl m hm with rfl | rfl | rfl | rfl
    exacts [absurd rfl h1, absurd rfl h2, congrFun hg 0, congrFun hg 1]
  · rw [← congrFun (ann_Js T hi hv) m]; simp [res, hm]

/-- With four dimensions every exterior unit is annihilated. -/
lemma Tri.on_one (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six)
    (h : 4 ≤ finrank ℂ (AnnM Z (supp X i))) {k : ZMod 9} (hk : k ∈ Js i) :
    ee k ∈ AnnM Z (supp X i) := by
  obtain ⟨l1, l2, l3, hl⟩ := Js_one i hi k hk
  let g : (ZMod 9 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearMap.pi ![LinearMap.proj l1, LinearMap.proj l2, LinearMap.proj l3]
  obtain ⟨v, hv, v0, hg⟩ := exists_kill (AnnM Z (supp X i)) g (by omega)
  have h0 : ∀ m, m ≠ k → v m = 0 := by
    intro m h1
    by_cases hm : m ∈ Js i
    · rcases hl m hm with rfl | rfl | rfl | rfl
      exacts [absurd rfl h1, congrFun hg 0, congrFun hg 1, congrFun hg 2]
    · rw [← congrFun (ann_Js T hi hv) m]; simp [res, hm]
  have hvk : v k ≠ 0 := fun e => v0 (funext fun m => by
    by_cases hm : m = k
    · rw [hm, e]; rfl
    · exact h0 m hm)
  have : ee k = (v k)⁻¹ • v := by
    funext m
    by_cases hm : m = k
    · subst hm; simp [hvk]
    · simp [hm, h0 m hm]
  rw [this]; exact Submodule.smul_mem _ _ hv

lemma ee_of_on {S : Finset (Fin 11)} {v : ZMod 9 → ℂ} (hv : v ∈ AnnM Z S) {k : ZMod 9}
    (h0 : ∀ m, m ≠ k → v m = 0) (hvk : v k ≠ 0) : ee k ∈ AnnM Z S := by
  have : ee k = (v k)⁻¹ • v := by
    funext m
    by_cases hm : m = k
    · subst hm; simp [hvk]
    · simp [hm, h0 m hm]
  rw [this]; exact Submodule.smul_mem _ _ hv

/-- An annihilated unit has its whole support where the first factor vanishes. -/
lemma supp_sub_zero {i k : ZMod 9} (h : ee k ∈ AnnM Z (supp X i)) :
    supp Z k ⊆ univ.filter fun t => X t i = 0 := by
  intro t ht
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hx
  have := h.2 t (mem_supp.2 hx)
  rw [dot_ee] at this
  exact (mem_supp.1 ht) this

/-- Two annihilated units on different sides of a split have disjoint supports. -/
lemma split_card (T : Tri X Y Z) {i : ZMod 9} {A : Finset (ZMod 9)} {k k' : ZMod 9} (hkA : k ∈ A)
    (hkA' : k' ∉ A) (h1 : ee k ∈ AnnM Z (supp X i)) (h2 : ee k' ∈ AnnM Z (supp X i))
    (hs : ∀ t, X t i = 0 → (∀ v ∈ AnnM Z (supp X i), Z t ⬝ᵥ res A v = 0) ∨
        (∀ v ∈ AnnM Z (supp X i), Z t ⬝ᵥ res Aᶜ v = 0)) :
    (supp Z k).card + (supp Z k').card + (supp X i).card ≤ 11 := by
  have r1 : res A (ee k) = ee k := by
    funext m; by_cases hm : m = k
    · subst hm; simp [res, hkA]
    · simp [res, hm]
  have r2 : res Aᶜ (ee k') = ee k' := by
    funext m; by_cases hm : m = k'
    · subst hm; simp [res, hkA']
    · simp [res, hm]
  have hd : Disjoint (supp Z k) (supp Z k') := by
    rw [disjoint_left]
    intro t a b
    have hx : X t i = 0 := (mem_filter.1 (supp_sub_zero h1 a)).2
    rcases hs t hx with h | h
    · have := h _ h1; rw [r1, dot_ee] at this; exact (mem_supp.1 a) this
    · have := h _ h2; rw [r2, dot_ee] at this; exact (mem_supp.1 b) this
  have h3 := card_le_card (union_subset (supp_sub_zero h1) (supp_sub_zero h2))
  rw [card_union_of_disjoint hd] at h3
  have := supp_card X i
  omega

/-- Connectedness when all exterior units are annihilated. -/
lemma Tri.conn_whole (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) {n : ℕ}
    (hd : 4 ≤ finrank ℂ (AnnM Z (supp X i))) (hn : ∀ k ∈ six, n ≤ (supp Z k).card)
    (hc : 11 < 2 * n + (supp X i).card) : Conn ℂ (fam X Y) (joint X Z i) := by
  refine T.joint_conn hi fun A hA h1 h2 _ hs => ?_
  obtain ⟨k, hk⟩ := h1
  obtain ⟨k', hk', hkA'⟩ : ∃ k' ∈ Js i, k' ∉ A := by
    by_contra hcon
    push Not at hcon
    exact h2 (Subset.antisymm hA hcon)
  have hJ6 : ∀ k ∈ Js i, k ∈ six := fun k hk => (mem_erase.1 ((Js_facts i hi).2.1 hk)).2
  have := split_card T hk hkA' (T.on_one hi hd (hA hk)) (T.on_one hi hd hk') hs
  have a1 := hn k (hJ6 k (hA hk))
  have a2 := hn k' (hJ6 k' hk')
  omega

/-- With three dimensions no exterior coordinate vanishes on the annihilator. -/
lemma Tri.ann_full (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six)
    (h : 3 ≤ finrank ℂ (AnnM Z (supp X i))) {k : ZMod 9} (hk : k ∈ Js i) :
    ∃ v ∈ AnnM Z (supp X i), v k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hnk := Js_neg i hi k hk
  have h6 : k ∈ six := (mem_erase.1 ((Js_facts i hi).2.1 hk)).2
  have hcon' : ∀ v ∈ AnnM Z (supp X i), v (-k) = 0 := by
    intro v hv
    have := hcon _ (ann_star T.Zn hv)
    simpa using this
  obtain ⟨v, hv, v0, hm⟩ := T.on_two hi h hk hnk (six_ne_neg k h6)
  apply v0
  funext m
  by_cases h1 : m = k
  · rw [h1]; exact hcon v hv
  by_cases h2 : m = -k
  · rw [h2]; exact hcon' v hv
  exact hm m h1 h2

/-- A diagonal supported on the zero set of `X` cannot come from at most one product. -/
lemma Tri.no_single (T : Tri X Y Z) {v : ZMod 9 → ℂ} {k : ZMod 9} (hk : k ∈ six) (hv : v k ≠ 0)
    (t0 : Fin 11) (h : ∀ t, t ≠ t0 → Z t ⬝ᵥ v = 0) : False := by
  have hc : ∀ a b, (Z t0 ⬝ᵥ v) * (X t0 a * Y t0 b) = if a = b ∧ a ∈ six then v a else 0 := by
    intro a b
    rw [← T.comb v a b, Finset.sum_eq_single t0]
    · intro t _ ht; rw [h t ht, zero_mul]
    · simp
  have hz : Z t0 ⬝ᵥ v ≠ 0 := by
    intro e
    have := hc k k
    rw [e, zero_mul] at this
    simp [hk] at this
    exact hv this.symm
  apply T.nz t0
  refine fam_diag_zero T.Xn t0 (T.Xo t0 0 (by decide)) fun a b hab => ?_
  have := hc a b
  rw [ite_eq_right (fun e => hab e.1)] at this
  exact (mul_eq_zero.1 this).resolve_left hz

/-- Connectedness with three dimensions, when exterior supports nearly fill the zero set. -/
lemma Tri.conn_three (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six)
    (hd : 3 ≤ finrank ℂ (AnnM Z (supp X i)))
    (hn : ∀ k ∈ six, 11 ≤ (supp Z k).card + (supp X i).card + 1) :
    Conn ℂ (fam X Y) (joint X Z i) := by
  classical
  have hJ6 : ∀ k ∈ Js i, k ∈ six := fun k hk => (mem_erase.1 ((Js_facts i hi).2.1 hk)).2
  -- one side of the split contains an annihilated unit
  have side : ∀ A : Finset (ZMod 9), ∀ k ∈ Js i, k ∈ A → ∀ k' ∈ Js i, k' ∉ A →
      ee k ∈ AnnM Z (supp X i) →
      (∀ v ∈ AnnM Z (supp X i), res Aᶜ v ∈ AnnM Z (supp X i)) →
      (∀ t, X t i = 0 → (∀ v ∈ AnnM Z (supp X i), Z t ⬝ᵥ res A v = 0) ∨
        (∀ v ∈ AnnM Z (supp X i), Z t ⬝ᵥ res Aᶜ v = 0)) → False := by
    intro A k hk hkA k' hk' hkA' he hr hs
    obtain ⟨v, hv, hvk⟩ := T.ann_full hi hd hk'
    have r1 : res A (ee k) = ee k := by
      funext m; by_cases hm : m = k
      · subst hm; simp [res, hkA]
      · simp [res, hm]
    have hz : ∀ t, X t i ≠ 0 ∨ t ∈ supp Z k → Z t ⬝ᵥ res Aᶜ v = 0 := by
      rintro t (h | h)
      · exact (hr v hv).2 t (mem_supp.2 h)
      · have hx : X t i = 0 := (mem_filter.1 (supp_sub_zero he h)).2
        rcases hs t hx with h1 | h1
        · have := h1 _ he; rw [r1, dot_ee] at this
          exact absurd this (mem_supp.1 h)
        · exact h1 v hv
    have hv' : res Aᶜ v k' ≠ 0 := by simp [res, hkA', hvk]
    have hc := supp_card X i
    have hle : ((univ.filter fun t => X t i = 0) \ supp Z k).card ≤ 1 := by
      rw [card_sdiff_of_subset (supp_sub_zero he)]
      have := hn k (hJ6 k hk); omega
    rcases ((univ.filter fun t => X t i = 0) \ supp Z k).eq_empty_or_nonempty with h0 | ⟨t0, h0⟩
    · refine T.no_single (hJ6 k' hk') hv' 0 fun t _ => hz t ?_
      by_contra hcon
      push Not at hcon
      have : t ∈ (univ.filter fun t => X t i = 0) \ supp Z k :=
        mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hcon.1⟩, hcon.2⟩
      rw [h0] at this; simp at this
    · refine T.no_single (hJ6 k' hk') hv' t0 fun t ht => hz t ?_
      by_contra hcon
      push Not at hcon
      exact ht (card_le_one.1 hle t
        (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hcon.1⟩, hcon.2⟩) t0 h0)
  refine T.joint_conn hi fun A hA h1 h2 hr hs => ?_
  obtain ⟨k, hk⟩ := h1
  obtain ⟨k', hk', hkA'⟩ : ∃ k' ∈ Js i, k' ∉ A := by
    by_contra hcon
    push Not at hcon
    exact h2 (Subset.antisymm hA hcon)
  have hne : k ≠ k' := by rintro rfl; exact hkA' hk
  obtain ⟨v, hv, v0, hm⟩ := T.on_two hi hd (hA hk) hk' hne
  by_cases hvk : v k = 0
  · have hvk' : v k' ≠ 0 := fun e => v0 (funext fun m => by
      by_cases a : m = k
      · rw [a]; exact hvk
      by_cases b : m = k'
      · rw [b]; exact e
      exact hm m a b)
    have he := ee_of_on hv (fun m hmk => by
      by_cases a : m = k
      · rw [a]; exact hvk
      exact hm m a hmk) hvk'
    refine side Aᶜ k' hk' (by simpa) k (hA hk) (by simpa) he (fun v hv => ?_) fun t ht => ?_
    · rw [compl_compl]; exact (hr v hv).1
    · rw [compl_compl]; exact (hs t ht).symm
  · have he : ee k ∈ AnnM Z (supp X i) := by
      refine ee_of_on (hr v hv).1 (fun m hmk => ?_) (by simpa [res, hk])
      by_cases b : m = k'
      · subst b; simp [res, hkA']
      · simp [res, hm m hmk b]
    exact side A k (hA hk) hk k' hk' hkA' he (fun v hv => (hr v hv).2) hs

lemma six_half : ∀ i ∈ six, 5 * i ∈ six ∧ 2 * (5 * i) = i := by decide

lemma five_freq : ∀ i ∈ six, 4 * (5 * i) = 2 * i ∧ 2 * i ∈ six ∧ 5 * i ∈ Js i ∧ -(5 * i) ∈ Js i ∧
    2 * i ∈ Js i ∧ 2 * i ≠ -(2 * i) ∧ -(2 * i) ∈ Js i ∧
    (∀ k ∈ Js i, k = 5 * i ∨ k = -(5 * i) ∨ k = 2 * i ∨ k = -(2 * i)) ∧
    (∀ k ∈ six, k = i ∨ k = -i ∨ k = 2 * i ∨ k = -(2 * i) ∨ k = 2 * (2 * i) ∨ k = -(2 * (2 * i))) :=
  by decide

/-- Minimum support four is impossible. -/
theorem Core.no_four (C : Core X Y Z c) (hY : ∀ k ∈ six, 4 ≤ (supp Y k).card) {i : ZMod 9}
    (hi : i ∈ six) (h4 : (supp X i).card = 4) : False := by
  have T := C.tri
  have hcount := T.count hi
  have r1 := T.two_le hi
  have r2 := T.swap23.two_le hi
  have dZ := finrank_ann T.Zo (supp X i)
  have dY := finrank_ann T.Yo (supp X i)
  by_cases hz : rk ℂ Z (supp X i) = 2
  · have hd : 4 ≤ finrank ℂ (AnnM Z (supp X i)) := by omega
    have hc := T.conn_whole hi (n := 5) hd (fun k hk => C.out_five hk) (by omega)
    obtain ⟨hk, h2⟩ := six_half i hi
    have hr := (T.joint_rank hi).1
    have key := C.quad hk
    rw [h2] at key
    refine key hc (by omega) (by omega) fun a b => ?_
    have kJ : 5 * i ∈ Js i ∧ -(5 * i) ∈ Js i ∧ 5 * i ≠ -(5 * i) :=
      ⟨(five_freq i hi).2.2.1, (five_freq i hi).2.2.2.1, six_ne_neg _ hk⟩
    refine ⟨a • ee (5 * i) + b • ee (-(5 * i)), Submodule.add_mem _
      (Submodule.smul_mem _ _ (T.on_one hi hd kJ.1))
      (Submodule.smul_mem _ _ (T.on_one hi hd kJ.2.1)), ?_, ?_⟩
    · simp [Pi.single_apply, kJ.2.2]
    · simp [Pi.single_apply, Ne.symm kJ.2.2]
  · have T' := T.swap23
    have hd : 4 ≤ finrank ℂ (AnnM Y (supp X i)) := by omega
    have hc := T'.conn_whole hi (n := 4) hd hY (by omega)
    obtain ⟨b1, b2, b3⟩ := T'.joint_bound hi hc
    obtain ⟨r3, r4⟩ := T'.joint_rank hi
    have hall : ∀ t, X t i = 0 → t ∈ act X Y i := by
      intro t ht
      by_contra hn
      have := r4 ⟨t, ht, hn⟩
      omega
    have hsub : supp Z i ⊆ supp X i := by
      intro t ht
      rw [mem_supp]
      intro h0
      apply mem_supp.1 ht
      obtain ⟨hJc, hJs, -⟩ := Js_facts i hi
      refine pure_of_rk Z (joint X Y i) (by rw [joint_right, hJc]; omega) (j := t)
        (by simpa using hall t h0) ?_
      rw [joint_right]
      exact fun h => (mem_erase.1 (hJs h)).1 rfl
    have := card_le_card hsub
    have := C.out_five hi
    omega

/-- Structure at a support of size five. -/
lemma Tri.five (T : Tri X Y Z) (hY : ∀ k ∈ six, 5 ≤ (supp Y k).card)
    (hZ : ∀ k ∈ six, 5 ≤ (supp Z k).card) {i : ZMod 9} (hi : i ∈ six)
    (h5 : (supp X i).card = 5) :
    finrank ℂ (AnnM Z (supp X i)) = 3 ∧ rk ℂ Z (supp X i) = 3 ∧
      Conn ℂ (fam X Y) (joint X Z i) ∧ rk ℂ (fam X Y) (joint X Z i) ≤ 7 ∧
      ∀ t, X t i = 0 → t ∈ act X Z i ∧ Y t i = 0 := by
  have hcount := T.count hi
  have dZ := finrank_ann T.Zo (supp X i)
  have dY := finrank_ann T.Yo (supp X i)
  -- neither deficit is four
  have no4 : ∀ {X Y Z : Fam}, Tri X Y Z → (∀ k ∈ six, 5 ≤ (supp Z k).card) →
      (supp X i).card = 5 → rk ℂ Z (supp X i) ≠ 2 := by
    intro X Y Z T hZ h5 hz
    have hcount := T.count hi
    have dZ := finrank_ann T.Zo (supp X i)
    have hc := T.conn_whole hi (n := 5) (by omega) hZ (by omega)
    obtain ⟨b1, b2, b3⟩ := T.joint_bound hi hc
    have := (T.joint_rank hi).1
    omega
  have n1 := no4 T hZ h5
  have n2 := no4 T.swap23 hY h5
  have r1 := T.two_le hi
  have r2 := T.swap23.two_le hi
  have hZ3 : rk ℂ Z (supp X i) = 3 := by omega
  have hc := T.conn_three hi (by omega) fun k hk => by have := hZ k hk; omega
  obtain ⟨b1, b2, b3⟩ := T.joint_bound hi hc
  obtain ⟨r3, r4⟩ := T.joint_rank hi
  refine ⟨by omega, hZ3, hc, by omega, fun t h0 => ?_⟩
  have ht : t ∈ act X Z i := by
    by_contra hn
    have := r4 ⟨t, h0, hn⟩
    omega
  refine ⟨ht, ?_⟩
  obtain ⟨hJc, hJs, -⟩ := Js_facts i hi
  refine pure_of_rk Y (joint X Z i) (by rw [joint_right, hJc]; omega) (j := t) (by simpa) ?_
  rw [joint_right]
  exact fun h => (mem_erase.1 (hJs h)).1 rfl

/-- At a support of size five the third factor vanishes at the doubled label. -/
lemma Core.five_next (C : Core X Y Z c) (hY : ∀ k ∈ six, 5 ≤ (supp Y k).card) {i : ZMod 9}
    (hi : i ∈ six) (h5 : (supp X i).card = 5) : ee (2 * i) ∈ AnnM Z (supp X i) := by
  have T := C.tri
  obtain ⟨d3, -, hc, hr, -⟩ := T.five hY (fun k hk => C.out_five hk) hi h5
  obtain ⟨hk, h2⟩ := six_half i hi
  obtain ⟨-, -, k1, k2, j1, j2, j3, hJ4, -⟩ := five_freq i hi
  set A := AnnM Z (supp X i) with hA
  let g : (ZMod 9 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi ![LinearMap.proj (5 * i), LinearMap.proj (-(5 * i))]
  by_cases hs : LinearMap.range (g.domRestrict A) = ⊤
  · exfalso
    have key := C.quad hk
    rw [h2] at key
    refine key hc hr d3.symm.le fun a b => ?_
    obtain ⟨v, hv⟩ : ![a, b] ∈ LinearMap.range (g.domRestrict A) := by rw [hs]; trivial
    exact ⟨v.1, v.2, congrFun hv 0, congrFun hv 1⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict A)
    have h3 : finrank ℂ (LinearMap.range (g.domRestrict A)) < 2 := by
      have := Submodule.finrank_lt hs
      rwa [finrank_fin_fun] at this
    let B : Submodule ℂ (ZMod 9 → ℂ) := A ⊓ LinearMap.ker g
    have hB : finrank ℂ (LinearMap.ker (g.domRestrict A)) ≤ finrank ℂ B := by
      let e : LinearMap.ker (g.domRestrict A) →ₗ[ℂ] B :=
        { toFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine LinearMap.finrank_le_finrank_of_injective (f := e) fun u v h => ?_
      have := congrArg (fun w => w.1) h
      exact Subtype.ext (Subtype.ext this)
    let g' : (ZMod 9 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.pi ![LinearMap.proj (-(2 * i))]
    obtain ⟨v, ⟨hv, hv'⟩, v0, hg⟩ := exists_kill B g' (by omega)
    have g0 : v (5 * i) = 0 := congrFun hv' 0
    have g1 : v (-(5 * i)) = 0 := congrFun hv' 1
    have g2 : v (-(2 * i)) = 0 := congrFun hg 0
    have h0 : ∀ m, m ≠ 2 * i → v m = 0 := by
      intro m hm
      by_cases hmJ : m ∈ Js i
      · rcases hJ4 m hmJ with rfl | rfl | rfl | rfl
        exacts [g0, g1, absurd rfl hm, g2]
      · rw [← congrFun (ann_Js T hi hv) m]; simp [res, hmJ]
    refine ee_of_on hv h0 fun e => v0 (funext fun m => ?_)
    by_cases hm : m = 2 * i
    · rw [hm, e]; rfl
    · exact h0 m hm

/-- Exterior coordinate vectors are in the span on the zero set. -/
lemma Tri.zero_span (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six)
    (h : 3 ≤ finrank ℂ (AnnM Z (supp X i))) :
    4 ≤ rk ℂ X (univ.filter fun t => X t i = 0) ∧ 4 ≤ rk ℂ Y (univ.filter fun t => X t i = 0) := by
  have hJ6 : ∀ k ∈ Js i, k ∈ six := fun k hk => (mem_erase.1 ((Js_facts i hi).2.1 hk)).2
  set O := univ.filter fun t => X t i = 0
  have rows : ∀ P : Fam, (∀ l ∈ Js i, ee l ∈ sp ℂ P O) → 4 ≤ rk ℂ P O := by
    intro P hP
    have h1 := card_le_rk (H := 11) P ((Js i).map ⟨Sum.inr, Sum.inr_injective⟩)
    have e1 : ((Js i).map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 11 ⊕ ZMod 9)).toRight
        = Js i := by ext l; simp
    have e2 : rk ℂ (ext P) ((Js i).map ⟨Sum.inr, Sum.inr_injective⟩)
        = finrank ℂ (sp ℂ (fun l => ee l) (Js i)) := by
      unfold rk sp
      rw [coe_map, Set.image_image]; rfl
    rw [e1, (Js_facts i hi).1, e2] at h1
    exact h1.trans (Submodule.finrank_mono (Submodule.span_le.2 (by
      rintro _ ⟨l, hl, rfl⟩; exact hP l hl)))
  constructor
  · refine rows X fun l hl => ?_
    obtain ⟨v, hv, hvl⟩ := T.ann_full hi h hl
    have : ee l = ∑ t ∈ O, ((v l)⁻¹ * (Z t ⬝ᵥ v) * Y t l) • X t := by
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_subset (subset_univ O) fun t _ ht => by
        have : X t i ≠ 0 := fun e => ht (mem_filter.2 ⟨mem_univ _, e⟩)
        rw [hv.2 t (mem_supp.2 this)]; ring]
      have := T.comb v m l
      rw [sum_congr rfl fun t _ => (by ring : (v l)⁻¹ * (Z t ⬝ᵥ v) * Y t l * X t m
        = (v l)⁻¹ * ((Z t ⬝ᵥ v) * (X t m * Y t l))), ← mul_sum, this]
      by_cases e : m = l
      · subst e; simp [hJ6 m hl, hvl]
      · simp [e]
    rw [this]; exact sum_mem_sp _ _ _
  · refine rows Y fun l hl => ?_
    obtain ⟨v, hv, hvl⟩ := T.ann_full hi h hl
    have : ee l = ∑ t ∈ O, ((v l)⁻¹ * (Z t ⬝ᵥ v) * X t l) • Y t := by
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_subset (subset_univ O) fun t _ ht => by
        have : X t i ≠ 0 := fun e => ht (mem_filter.2 ⟨mem_univ _, e⟩)
        rw [hv.2 t (mem_supp.2 this)]; ring]
      have := T.comb v l m
      rw [sum_congr rfl fun t _ => (by ring : (v l)⁻¹ * (Z t ⬝ᵥ v) * X t l * Y t m
        = (v l)⁻¹ * ((Z t ⬝ᵥ v) * (X t l * Y t m))), ← mul_sum, this]
      by_cases e : l = m
      · subst e; simp [hJ6 l hl, hvl]
      · simp [e, Ne.symm e]
    rw [this]; exact sum_mem_sp _ _ _

/-- Minimum support five is impossible for an input. -/
lemma Core.no_five_in (C : Core X Y Z c) (hX : ∀ k ∈ six, 5 ≤ (supp X k).card)
    (hY : ∀ k ∈ six, 5 ≤ (supp Y k).card) {i : ZMod 9} (hi : i ∈ six)
    (h5 : (supp X i).card = 5) : False := by
  have T := C.tri
  have hZ : ∀ k ∈ six, 5 ≤ (supp Z k).card := fun k hk => C.out_five hk
  have TZ : Tri Z X Y := T.swap23.swap12
  obtain ⟨-, j6, -, -, -, -, -, -, hlab⟩ := five_freq i hi
  have hj := C.five_next hY hi h5
  have hsub := supp_sub_zero hj
  have hcX := supp_card X i
  obtain ⟨d3, -, -, -, hal⟩ := T.five hY hZ hi h5
  obtain ⟨-, -, -, -, hal'⟩ := T.swap23.five hZ hY hi h5
  have hle := card_le_card hsub
  have hge := hZ _ j6
  rcases (by omega : (supp Z (2 * i)).card = 6 ∨ (supp Z (2 * i)).card = 5) with h6 | h6
  · have hEq : supp Z (2 * i) = univ.filter fun t => X t i = 0 :=
      eq_of_subset_of_card_le hsub (by omega)
    have := TZ.count j6
    obtain ⟨a, b⟩ := T.zero_span hi (by omega)
    rw [← hEq] at a b
    omega
  · -- the same statement at the doubled label
    obtain ⟨-, -, -, -, a1⟩ := TZ.five hX hY j6 h6
    have hXs : supp X (2 * i) ⊆ supp Z (2 * i) := by
      intro t ht
      rw [mem_supp]; intro h0
      exact (mem_supp.1 ht) (a1 t h0).2
    have hXe : supp X (2 * i) = supp Z (2 * i) :=
      eq_of_subset_of_card_le hXs (by have := hX _ j6; omega)
    have hXc : (supp X (2 * i)).card = 5 := by rw [hXe]; exact h6
    obtain ⟨-, r3, -⟩ := T.five hY hZ j6 hXc
    have hj2 := C.five_next hY j6 hXc
    have hz1 : ∀ t ∈ supp X (2 * i), ∀ k, k ≠ 2 * i → k ≠ -(2 * i) → Z t k = 0 := by
      intro t ht k k1 k2
      by_cases h6 : k ∈ six
      · have b1 : Z t i = 0 := by
          have : X t i = 0 := (mem_filter.1 (hsub (hXe ▸ ht))).2
          exact (hal' t this).2
        have b2 : Z t (2 * (2 * i)) = 0 := by
          have := hj2.2 t ht; rwa [dot_ee] at this
        rcases hlab k h6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact b1
        · rw [T.Zn, b1, map_zero]
        · exact absurd rfl k1
        · exact absurd rfl k2
        · exact b2
        · rw [T.Zn, b2, map_zero]
      · exact T.Zo t k h6
    have : rk ℂ Z (supp X (2 * i)) ≤ 2 := by
      have h1 : sp ℂ Z (supp X (2 * i)) ≤ Submodule.span ℂ
          (({ee (2 * i), ee (-(2 * i))} : Finset (ZMod 9 → ℂ)) : Set (ZMod 9 → ℂ)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨t, ht, rfl⟩
        have : Z t = Z t (2 * i) • ee (2 * i) + Z t (-(2 * i)) • ee (-(2 * i)) := by
          have hne := six_ne_neg _ j6
          funext k
          by_cases k1 : k = 2 * i
          · subst k1; simp [Pi.single_apply, hne]
          by_cases k2 : k = -(2 * i)
          · subst k2; simp [Pi.single_apply, Ne.symm hne]
          rw [hz1 t ht k k1 k2]; simp [k1, k2]
        rw [this]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have h2 := Submodule.finrank_mono h1
      exact h2.trans ((finrank_span_finset_le_card _).trans card_le_two)
    omega

/-- If all supports are at least five they are at least six. -/
theorem Core.six_le (C : Core X Y Z c) (hX : ∀ k ∈ six, 5 ≤ (supp X k).card)
    (hY : ∀ k ∈ six, 5 ≤ (supp Y k).card) {i : ZMod 9} (hi : i ∈ six) :
    6 ≤ (supp X i).card ∧ 6 ≤ (supp Y i).card ∧ 6 ≤ (supp Z i).card := by
  have hZ : ∀ k ∈ six, 5 ≤ (supp Z k).card := fun k hk => C.out_five hk
  have h1 : (supp X i).card ≠ 5 := fun h => C.no_five_in hX hY hi h
  have h2 : (supp Y i).card ≠ 5 := fun h => C.swap.no_five_in hY hX hi h
  have h3 : (supp Z i).card ≠ 5 := by
    intro h
    have TZ : Tri Z X Y := C.tri.swap23.swap12
    obtain ⟨-, -, -, -, a1⟩ := TZ.five hX hY hi h
    have hXs : supp X i ⊆ supp Z i := by
      intro t ht
      rw [mem_supp]; intro h0
      exact (mem_supp.1 ht) (a1 t h0).2
    have := card_le_card hXs
    have := hX i hi
    omega
  have := hX i hi
  have := hY i hi
  have := hZ i hi
  omega

end

end MaisO62
