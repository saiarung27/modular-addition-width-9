import MaisO62.Block

/-!
# Product rank twelve is impossible at width fifteen
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

variable {H : ℕ} {x y : Fin H → ZMod 9 → ℂ} {c : Fin H → ℝ}

/-- When the residual space has dimension at most two, two independent residuals span it. -/
lemma span_two (hr : rk ℂ (full x y c) univ ≤ rk ℂ (prods x y) univ + 2) {l1 l2 : OneIn}
    (h1 : InL x y c l1) (h2 : InL x y c l2) (hli : LinearIndependent ℂ ![l1, l2]) {l : OneIn}
    (hl : InL x y c l) : ∃ a b : ℂ, l = a • l1 + b • l2 := by
  by_contra hcon
  push Not at hcon
  have h3 : LinearIndependent ℂ ![l, l1, l2] := by
    refine linearIndependent_finCons.2 ⟨hli, fun hmem => ?_⟩
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty] at hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (by simpa using hmem)
    first | exact hcon a b hab.symm | exact hcon b a (by rw [← hab, add_comm])
  have := rk_full_ge (x := x) (y := y) (c := c) ![l, l1, l2]
    (by intro a; fin_cases a
        · exact hl
        · exact h1
        · exact h2)
    (by
      let g : OneIn →ₗ[ℂ] Matrix (ZMod 9) (ZMod 9) ℂ × OneIn := LinearMap.inr ℂ _ _
      exact h3.map' g (LinearMap.ker_eq_bot.2 (LinearMap.inr_injective)))
  omega

lemma near_facts : ∀ i : ZMod 9, 3 * i ≠ 0 →
    3 * (2 * i) ≠ 0 ∧ 3 * (4 * i) ≠ 0 ∧
    ¬ Near (2 * i) i ∧ ¬ Near (2 * i) (-i) ∧ ¬ Near i (2 * (2 * i)) ∧ ¬ Near i (2 * -(2 * i)) ∧
    2 * (4 * i) = -i := by decide

/-- Structure of the residual plane when all three primitive pairs are blocks. -/
lemma line_of_plane (E : Exact H x y c)
    (hr : rk ℂ (full x y c) univ ≤ rk ℂ (prods x y) univ + 2)
    (hB : ∀ i : ZMod 9, 3 * i ≠ 0 → ∃ B, Block x y i B) {i : ZMod 9} (hi : 3 * i ≠ 0) :
    ∃ m, At x y c i m ∧ (∀ l, At x y c i l → ∃ s : ℂ, l = s • m) ∧ m.1 (2 * i) ≠ 0 ∧ m.1 i ≠ 0 ∧
      m.2 (2 * -i) ≠ 0 := by
  obtain ⟨j3, k3, n1, n2, n3, n4, e4⟩ := near_facts i hi
  obtain ⟨Bi, bi⟩ := hB i hi
  obtain ⟨Bj, bj⟩ := hB _ j3
  obtain ⟨Bk, bk⟩ := hB _ k3
  obtain ⟨m, am, m1⟩ := bi.exX E hi
  obtain ⟨n, an, n1'⟩ := bj.exX E j3
  obtain ⟨o, ao, o1⟩ := bk.exX E k3
  rw [e4] at o1
  have hli : LinearIndependent ℂ ![m, n] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ev : ∀ k, s * m.1 k + t * n.1 k = 0 := fun k => congrFun (congrArg Prod.fst hst) k
    have ht : t = 0 := by
      have := ev (2 * (2 * i))
      rw [(am.2 _ n3).1, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right n1'
    have := ev (2 * i)
    rw [ht, zero_mul, add_zero] at this
    exact ⟨(mul_eq_zero.1 this).resolve_right m1, ht⟩
  have hline : ∀ l, At x y c i l → ∃ s : ℂ, l = s • m := by
    intro l hl
    obtain ⟨a, b, hab⟩ := span_two hr am.1 an.1 hli hl.1
    have := congrFun (congrArg Prod.fst hab) (2 * (2 * i))
    rw [(hl.2 _ n3).1] at this
    change 0 = a * m.1 _ + b * n.1 _ at this
    rw [(am.2 _ n3).1, mul_zero, zero_add] at this
    have hb := (mul_eq_zero.1 this.symm).resolve_right n1'
    exact ⟨a, by rw [hab, hb, zero_smul, add_zero]⟩
  have mni : m.1 (-i) ≠ 0 := by
    intro h0
    obtain ⟨a, b, hab⟩ := span_two hr am.1 an.1 hli ao.1
    have := congrFun (congrArg Prod.fst hab) (-i)
    change o.1 (-i) = a * m.1 _ + b * n.1 _ at this
    rw [(an.2 _ n2).1, h0, mul_zero, mul_zero, add_zero] at this
    exact o1 this
  have nearneg : ∀ i k : ZMod 9, ¬ Near i k → ¬ Near i (-k) := by decide
  refine ⟨m, am, hline, m1, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hline (refl m) ⟨am.1.refl E.red, fun k hk => by
      have := am.2 _ (nearneg i k hk)
      simp [refl, this.1, this.2]⟩
    have := congrFun (congrArg Prod.fst hs) i
    change (starRingEnd ℂ) (m.1 (-i)) = s * m.1 i at this
    intro h0
    rw [h0, mul_zero] at this
    exact mni ((map_eq_zero _).1 this)
  · obtain ⟨n', an', n2'⟩ := bi.exY E hi
    obtain ⟨s, hs⟩ := hline n' an'
    intro h0
    apply n2'
    rw [hs]
    change s * m.2 _ = 0
    rw [h0, mul_zero]

/-- A unit without two-input part has no one-input part, for a residual plane as above. -/
lemma zero_unit (E : Exact H x y c)
    (hr : rk ℂ (full x y c) univ ≤ rk ℂ (prods x y) univ + 2)
    (hB : ∀ i : ZMod 9, 3 * i ≠ 0 → ∃ B, Block x y i B) {l : OneIn} (hl : InL x y c l)
    (h : l.1 = 0 ∨ l.2 = 0 ∨ ∀ k, 3 * k ≠ 0 → l.1 k = 0) : l = 0 := by
  obtain ⟨m, am, -, m1, -, m3⟩ := line_of_plane E hr hB (i := 1) (by decide)
  obtain ⟨n, an, -, n1, -, n3⟩ := line_of_plane E hr hB (i := 2) (by decide)
  have f1 : ¬ Near 1 (2 * 2) := by decide
  have f2 : ¬ Near 1 (2 * -2) := by decide
  have hli : LinearIndependent ℂ ![m, n] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ev : ∀ k, s * m.1 k + t * n.1 k = 0 := fun k => congrFun (congrArg Prod.fst hst) k
    have ht : t = 0 := by
      have := ev (2 * 2)
      rw [(am.2 _ f1).1, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right n1
    have := ev (2 * 1)
    rw [ht, zero_mul, add_zero] at this
    exact ⟨(mul_eq_zero.1 this).resolve_right m1, ht⟩
  obtain ⟨a, b, hab⟩ := span_two hr am.1 an.1 hli hl
  have e1 : ∀ k, l.1 k = a * m.1 k + b * n.1 k := fun k => congrFun (congrArg Prod.fst hab) k
  have e2 : ∀ k, l.2 k = a * m.2 k + b * n.2 k := fun k => congrFun (congrArg Prod.snd hab) k
  have fin1 : l.1 (2 * 2) = 0 → l.1 (2 * 1) = 0 → l = 0 := by
    intro h1 h2
    rw [e1, (am.2 _ f1).1, mul_zero, zero_add] at h1
    have hb := (mul_eq_zero.1 h1).resolve_right n1
    rw [e1, hb, zero_mul, add_zero] at h2
    have ha := (mul_eq_zero.1 h2).resolve_right m1
    rw [hab, ha, hb]; simp
  rcases h with h | h | h
  · exact fin1 (by rw [h]; rfl) (by rw [h]; rfl)
  · have h1 : l.2 (2 * -2) = 0 := by rw [h]; rfl
    have h2 : l.2 (2 * -1) = 0 := by rw [h]; rfl
    rw [e2, (am.2 _ f2).2, mul_zero, zero_add] at h1
    have hb := (mul_eq_zero.1 h1).resolve_right n3
    rw [e2, hb, zero_mul, add_zero] at h2
    have ha := (mul_eq_zero.1 h2).resolve_right m3
    rw [hab, ha, hb]; simp
  · exact fin1 (h _ (by decide)) (h _ (by decide))

lemma prods_eq_zero {j : Fin H} (h : prods x y j = 0) : x j = 0 ∨ y j = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hcon.1
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hcon.2
  exact mul_ne_zero hk hl (by simpa [prods, vecMulVec_apply] using congrFun (congrFun h k) l)

lemma sq_zero' {j : Fin H} (h : x j = 0) : sq x c j = 0 := by
  funext k; simp [sq, h]

/-- One-input part of a relation, split over unused units and components. -/
lemma part_univ (P : Finset (Finset (Fin H ⊕ ZMod 9)))
    (p2 : (P : Set (Finset (Fin H ⊕ ZMod 9))).PairwiseDisjoint id)
    (p3 : P.biUnion id = used x y) (h : Fin H → ℂ)
    (h1 : ∀ j, Sum.inl j ∉ used x y → (sq x c j, sq y c j) = (0 : OneIn))
    (h2 : ∀ q ∈ P, part x y c q.toLeft h = 0) : part x y c univ h = 0 := by
  let f : Fin H → OneIn := fun j => h j • (sq x c j, sq y c j)
  have hp : ∀ B, part x y c B h = ∑ j ∈ B, f j := by
    intro B
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum]; rfl
  have hU : (used x y).toLeft = P.biUnion fun q => q.toLeft := by
    ext j
    rw [mem_toLeft, ← p3]; simp
  rw [hp, ← sum_subset (subset_univ (used x y).toLeft), hU, sum_biUnion]
  · exact sum_eq_zero fun q hq => by rw [← hp]; exact h2 q hq
  · intro p hp q hq hpq
    change Disjoint p.toLeft q.toLeft
    rw [disjoint_left]
    intro i a b
    exact disjoint_left.1 (p2 hp hq hpq) (mem_toLeft.1 a) (mem_toLeft.1 b)
  · intro j _ hj
    have := h1 j (fun e => hj (mem_toLeft.2 e))
    simp only [f, this, smul_zero]

/-- If all relations have zero one-input part, the full rank equals the product rank. -/
lemma rk_full_eq (h : ∀ h : Fin H → ℂ, ∑ j, h j • prods x y j = 0 → part x y c univ h = 0) :
    rk ℂ (full x y c) univ ≤ rk ℂ (prods x y) univ := by
  have e := rk_map_add (LinearMap.fst ℂ (Matrix (ZMod 9) (ZMod 9) ℂ) OneIn) (full x y c) univ
  have hk : LinearMap.ker ((LinearMap.fst ℂ (Matrix (ZMod 9) (ZMod 9) ℂ) OneIn).domRestrict
      (sp ℂ (full x y c) univ)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ h0
    obtain ⟨d, rfl⟩ := mem_sp.1 hv
    have h1 : ∑ j, d j • prods x y j = 0 := by
      have : (∑ j, d j • full x y c j).1 = 0 := h0
      rwa [sum_full] at this
    apply Subtype.ext
    change ∑ j, d j • full x y c j = 0
    rw [sum_full, h1, h d h1]; rfl
  rw [hk, finrank_bot, add_zero] at e
  exact e.symm.le

lemma three_facts : ∀ i r k : ZMod 9, 3 * i = 0 → 3 * k ≠ 0 →
    (r = i ∨ r = -i) → ¬ (k - r = i ∨ k - r = -i) := by decide

theorem no_twelve (E : Exact H x y c) (h12 : rk ℂ (prods x y) univ = 12)
    (h14 : rk ℂ (full x y c) univ ≤ 14) : False := by
  have R := E.red
  have hr : rk ℂ (full x y c) univ ≤ rk ℂ (prods x y) univ + 2 := by omega
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_decomp (K := ℂ) (fam x y) (used x y)
  have hsub : ∀ q ∈ P, q ⊆ used x y := fun q hq => p3 ▸ subset_biUnion_of_mem id hq
  have hU : P.biUnion (fun q => q.toRight) = univ.erase (0 : ZMod 9) := by
    ext i
    simp only [mem_biUnion, mem_toRight, mem_erase, mem_univ, and_true]
    rw [← inr_mem_used (x := x) (y := y), ← p3, mem_biUnion]; rfl
  have hcount : ∑ q ∈ P, q.toRight.card = 8 := by
    rw [← card_biUnion, hU]
    · decide
    · intro p hp q hq hpq
      change Disjoint p.toRight q.toRight
      rw [disjoint_left]
      intro i h1 h2
      exact disjoint_left.1 (p2 hp hq hpq) (mem_toRight.1 h1) (mem_toRight.1 h2)
  have hcl : ∀ q ∈ P, ∀ i ∈ q.toRight, i ≠ 0 ∧ -i ∈ q.toRight := fun q hq i hi =>
    ⟨inr_mem_used.1 (hsub q hq (mem_toRight.1 hi)), mem_toRight.2
      (unit_neg_mem R (fun d hd => p5 d hd q hq)
        (inr_mem_used.1 (hsub q hq (mem_toRight.1 hi))) (mem_toRight.1 hi))⟩
  have ne_neg : ∀ i : ZMod 9, i ≠ 0 → i ≠ -i := by decide
  have hpiece : ∀ q ∈ P, 3 * q.toRight.card ≤ 2 * rk ℂ (fam x y) q ∧
      (3 * q.toRight.card = 2 * rk ℂ (fam x y) q →
        rk ℂ (fam x y) q = 3 ∧ ∃ i, i ≠ 0 ∧ q.toRight = {i, -i}) := by
    intro q hq
    have hb := (p1 q hq).bound q fun a ha h0 => by
      apply (mem_filter.1 (hsub q hq ha)).2.1
      ext k l
      simp [prods, vecMulVec_apply, h0]
    change _ ≤ rk ℂ (fam x y) q + 1 at hb
    have hx := card_le_rk x q
    have hy := card_le_rk y q
    obtain ⟨a, ha⟩ := (p1 q hq).1
    have hpos := rk_pos (K := ℂ) ha (mem_filter.1 (hsub q hq ha)).2.1
    rcases q.toRight.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · rw [h0, card_empty]; omega
    · obtain ⟨i0, hni⟩ := hcl q hq i hi
      have hss : ({i, -i} : Finset (ZMod 9)) ⊆ q.toRight := by
        intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · exact hi
        · rw [mem_singleton.1 hk]; exact hni
      have hc := card_le_card hss
      rw [card_pair (ne_neg i i0)] at hc
      refine ⟨by omega, fun he => ⟨by omega, i, i0, ?_⟩⟩
      exact (eq_of_subset_of_card_le hss (by rw [card_pair (ne_neg i i0)]; omega)).symm
  have htight : ∀ q ∈ P, rk ℂ (fam x y) q = 3 ∧ ∃ i, i ≠ 0 ∧ q.toRight = {i, -i} := by
    have hs : ∑ q ∈ P, 3 * q.toRight.card = ∑ q ∈ P, 2 * rk ℂ (fam x y) q := by
      have h1 := sum_le_sum fun q hq => (hpiece q hq).1
      have h2 := rk_used_le R
      rw [← mul_sum, ← mul_sum, hcount, p4] at *
      omega
    intro q hq
    exact (hpiece q hq).2 ((sum_eq_sum_iff_of_le fun q hq => (hpiece q hq).1).1 hs q hq)
  have hblock : ∀ q ∈ P, ∀ i, i ≠ 0 → q.toRight = {i, -i} → Block x y i q.toLeft :=
    fun q hq i i0 hqi => Block.of_tight E i0 (ne_neg i i0) hqi (hsub q hq) (p1 q hq)
      (htight q hq).1 fun d hd => p5 d hd q hq
  have pair_swap : ∀ i k : ZMod 9, k ∈ ({i, -i} : Finset (ZMod 9)) →
      ({i, -i} : Finset (ZMod 9)) = {k, -k} := by decide
  have hB : ∀ i : ZMod 9, 3 * i ≠ 0 → ∃ B, Block x y i B := by
    intro i hi
    have i0 : i ≠ 0 := by rintro rfl; exact hi (by decide)
    have : i ∈ P.biUnion fun q => q.toRight := by rw [hU]; simp [i0]
    obtain ⟨q, hq, hiq⟩ := mem_biUnion.1 this
    obtain ⟨k, k0, hk⟩ := (htight q hq).2
    exact ⟨_, hblock q hq i i0 (by rw [hk] at hiq ⊢; exact pair_swap k i hiq)⟩
  have := rk_full_eq (x := x) (y := y) (c := c) (fun h h0 => by
    refine part_univ P p2 p3 h ?_ ?_
    · intro j hj
      have hz : prods x y j = 0 := by
        by_contra hne
        exact hj (mem_filter.2 ⟨mem_univ _, hne, by simp⟩)
      have hm : InL x y c (sq x c j, sq y c j) := by
        have := apply_mem_sp (K := ℂ) (f := full x y c) (mem_univ j)
        unfold full at this
        rwa [hz] at this
      refine zero_unit E hr hB hm ?_
      rcases prods_eq_zero hz with hx | hy
      · exact Or.inl (sq_zero' hx)
      · exact Or.inr (Or.inl (sq_zero' hy))
    · intro q hq
      have hrel : ∑ j ∈ q.toLeft, h j • prods x y j = 0 := by
        have h1 : ∑ a ∈ used x y, (Sum.elim h 0 : Fin H ⊕ ZMod 9 → ℂ) a • fam x y a = 0 := by
          rw [sum_subset (subset_univ _), Fintype.sum_sum_type]
          · simpa [fam_inl] using h0
          · intro a _ ha
            rcases a with j | k
            · have : fam x y (Sum.inl j) = 0 := by
                by_contra hne
                exact ha (mem_filter.2 ⟨mem_univ _, hne, by simp⟩)
              rw [this, smul_zero]
            · simp
        have h2 := p5 _ h1 q hq
        rw [sum_split] at h2
        simpa [fam_inl] using h2
      obtain ⟨-, i, i0, hqi⟩ := htight q hq
      have b := hblock q hq i i0 hqi
      by_cases hi : 3 * i = 0
      · refine zero_unit E hr hB (inL_of_rel _ h hrel) (Or.inr (Or.inr fun k hk => ?_))
        rw [part_fst]
        refine sum_eq_zero fun j hj => ?_
        have k1 : k ≠ i := by rintro rfl; exact hk hi
        have k2 : k ≠ -i := by rintro rfl; exact hk (by rw [mul_neg, hi, neg_zero])
        have : sq x c j k = 0 := by
          unfold sq
          split_ifs with k0
          · rfl
          rw [b.px j hj k k1 k2, mul_zero, add_zero]
          refine sum_eq_zero fun r _ => ?_
          by_cases hr : r = i ∨ r = -i
          · have := three_facts i r k hi hk hr
            rw [not_or] at this
            rw [b.px j hj _ this.1 this.2, mul_zero]
          · rw [not_or] at hr
            rw [b.px j hj _ hr.1 hr.2, zero_mul]
        rw [this, mul_zero]
      · obtain ⟨m, -, hm, m1, m2, m3⟩ := line_of_plane E hr hB hi
        exact b.kill E hi hm m1 m2 m3 h hrel)
  have := E.fourteen_le
  omega

end

end MaisO62
