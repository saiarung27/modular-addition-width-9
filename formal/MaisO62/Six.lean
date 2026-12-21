import MaisO62.Middle

/-!
# Supports of size at least six: every omission is a common pure pair
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

/-- `v` is a pure vector on the pair `±l`. -/
def PureAt (l : ZMod 9) (v : ZMod 9 → ℂ) : Prop := ∀ k, k ≠ l → k ≠ -l → v k = 0

/-- Simultaneous diagonalization: factors of a full-rank diagonal combination. -/
lemma eig {P Q : Fam} (O : Finset (Fin 11)) (a a' : Fin 11 → ℂ) (v v' : ZMod 9 → ℂ)
    (h : ∀ k l, ∑ t ∈ O, a t * (P t k * Q t l) = if k = l ∧ k ∈ six then v k else 0)
    (h' : ∀ k l, ∑ t ∈ O, a' t * (P t k * Q t l) = if k = l ∧ k ∈ six then v' k else 0)
    (hc : O.card ≤ (six.filter fun k => v k ≠ 0).card) :
    ∀ t ∈ O, a t ≠ 0 ∧ ∀ k ∈ six, (v k = 0 → P t k = 0) ∧
      v' k * (a t * P t k) = v k * (a' t * P t k) := by
  classical
  set U := six.filter fun k => v k ≠ 0 with hU
  have mU : ∀ k ∈ U, k ∈ six ∧ v k ≠ 0 := fun k hk => mem_filter.1 hk
  -- a subset of `O` whose coefficients carry the diagonal spans the coordinate vectors
  have span : ∀ O' ⊆ O, (∀ t ∈ O, t ∉ O' → a t = 0) → U.card ≤ rk ℂ Q O' := by
    intro O' hO' h0
    have h1 := card_le_rk (H := 11) Q (U.map ⟨Sum.inr, Sum.inr_injective⟩)
    have e1 : (U.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 11 ⊕ ZMod 9)).toRight = U := by
      ext l; simp
    have e2 : rk ℂ (ext Q) (U.map ⟨Sum.inr, Sum.inr_injective⟩)
        = finrank ℂ (sp ℂ (fun l => ee l) U) := by
      unfold rk sp
      rw [coe_map, Set.image_image]; rfl
    rw [e1, e2] at h1
    refine h1.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨k6, vk⟩ := mU k hk
    have : ee k = ∑ t ∈ O', ((v k)⁻¹ * a t * P t k) • Q t := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_subset hO' fun t ht hn => by rw [h0 t ht hn]; ring]
      rw [sum_congr rfl fun t _ => (by ring : (v k)⁻¹ * a t * P t k * Q t l
        = (v k)⁻¹ * (a t * (P t k * Q t l))), ← mul_sum, h]
      by_cases e : k = l
      · subst e; simp [k6, vk]
      · simp [e, Ne.symm e]
    change ee k ∈ sp ℂ Q O'
    rw [this]; exact sum_mem_sp _ _ _
  have rk_le : ∀ O' : Finset (Fin 11), rk ℂ Q O' ≤ O'.card := by
    intro O'
    have := finrank_span_finset_le_card (R := ℂ) (O'.image Q)
    rw [coe_image] at this
    exact this.trans card_image_le
  have hQ : O.card ≤ rk ℂ Q O := hc.trans (span O Subset.rfl fun t h1 h2 => absurd h1 h2)
  intro t ht
  have ha : a t ≠ 0 := by
    intro e
    have h1 := span (O.erase t) (erase_subset _ _) fun s hs hn => by
      have : s = t := by by_contra h; exact hn (mem_erase.2 ⟨h, hs⟩)
      rw [this, e]
    have h2 := rk_le (O.erase t)
    rw [card_erase_of_mem ht] at h2
    have := card_pos.2 ⟨t, ht⟩
    omega
  -- the dual vector at `t`
  obtain ⟨ν, hν⟩ := exists_functional (K := ℂ) Q O (Pi.single t 1 : Fin 11 → ℂ) (by
    intro d hd
    have := li_of_card Q O hQ d hd
    exact sum_eq_zero fun s hs => by rw [this s hs, zero_mul])
  let w : ZMod 9 → ℂ := fun l => ν (ee l)
  have hw : ∀ s ∈ O, ∑ l, Q s l * w l = (Pi.single t 1 : Fin 11 → ℂ) s := by
    intro s hs
    rw [← hν s hs]
    conv_rhs => rw [← univ_sum_single (Q s)]
    rw [map_sum]
    refine sum_congr rfl fun l _ => ?_
    have : (Pi.single l (Q s l) : ZMod 9 → ℂ) = Q s l • Pi.single l 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have key : ∀ (b : Fin 11 → ℂ) (u : ZMod 9 → ℂ),
      (∀ k l, ∑ t ∈ O, b t * (P t k * Q t l) = if k = l ∧ k ∈ six then u k else 0) →
      ∀ k ∈ six, b t * P t k = u k * w k := by
    intro b u hb k hk
    have h1 : ∑ l, (∑ s ∈ O, b s * (P s k * Q s l)) * w l = u k * w k := by
      simp only [hb]
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    rw [← h1]
    simp only [sum_mul]
    rw [sum_comm]
    have : ∀ s ∈ O, ∑ l, b s * (P s k * Q s l) * w l = b s * P s k * (Pi.single t 1 : Fin 11 → ℂ) s := by
      intro s hs
      rw [← hw s hs, mul_sum]; exact sum_congr rfl fun l _ => by ring
    rw [sum_congr rfl this, Finset.sum_eq_single t]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd ht h
  refine ⟨ha, fun k hk => ⟨fun e => ?_, ?_⟩⟩
  · have := key a v h k hk
    rw [e, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left ha
  · rw [key a v h k hk, key a' v' h' k hk]; ring

lemma Js_split : ∀ i ∈ six, ∀ k ∈ Js i, ∀ m ∈ Js i, (m ≠ k ∧ m ≠ -k) →
    ∀ l ∈ Js i, l = k ∨ l = -k ∨ l = m ∨ l = -m := by decide

lemma pure_same : ∀ l ∈ six, ∀ k, (k = l ∨ k = -l) → ∀ m, (m ≠ l ∧ m ≠ -l) → m ≠ k ∧ m ≠ -k := by
  decide

/-- Pure factors for a zero set of size two or four. -/
lemma Tri.pure_pair (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six)
    (hZ : ∀ k ∈ six, 6 ≤ (supp Z k).card) (hX : 6 ≤ (supp X i).card)
    (hd : (finrank ℂ (AnnM Z (supp X i)) = 1 ∧ (supp X i).card = 9) ∨
      (finrank ℂ (AnnM Z (supp X i)) = 2 ∧ (supp X i).card = 7)) :
    ∀ t, X t i = 0 → ∃ l ∈ six, PureAt l (X t) ∧ PureAt l (Y t) := by
  classical
  have hJ6 : ∀ k ∈ Js i, k ∈ six := fun k hk => (mem_erase.1 ((Js_facts i hi).2.1 hk)).2
  set O := univ.filter fun t => X t i = 0 with hO
  have hcO : O.card + (supp X i).card = 11 := supp_card X i
  have comb : ∀ v ∈ AnnM Z (supp X i), ∀ k l, ∑ t ∈ O, (Z t ⬝ᵥ v) * (X t k * Y t l)
      = if k = l ∧ k ∈ six then v k else 0 := by
    intro v hv k l
    rw [← T.comb v k l]
    refine sum_subset (subset_univ O) fun t _ ht => ?_
    have : X t i ≠ 0 := fun e => ht (mem_filter.2 ⟨mem_univ _, e⟩)
    rw [hv.2 t (mem_supp.2 this), zero_mul]
  have comb' : ∀ v ∈ AnnM Z (supp X i), ∀ k l, ∑ t ∈ O, (Z t ⬝ᵥ v) * (Y t k * X t l)
      = if k = l ∧ k ∈ six then v k else 0 := by
    intro v hv k l
    rw [sum_congr rfl fun t _ => by rw [mul_comm (Y t k)], comb v hv l k]
    by_cases e : k = l
    · subst e; rfl
    · simp [e, Ne.symm e]
  -- the support of an annihilated vector lies in the exterior labels
  have vJ : ∀ v ∈ AnnM Z (supp X i), ∀ k, v k ≠ 0 → k ∈ Js i := by
    intro v hv k hk
    by_contra h
    apply hk
    rw [← congrFun (ann_Js T hi hv) k]; simp [res, h]
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- one line of diagonals, two products
    obtain ⟨v, hv, v0, -⟩ := exists_kill (AnnM Z (supp X i)) (n := 0) 0 (by omega)
    have hsym : ∀ k, v k ≠ 0 → v (-k) ≠ 0 := by
      intro k hk e
      have hs := ann_star T.Zn hv
      have h3 : ∃ s : ℂ, (fun k => conj (v (-k))) = s • v := by
        obtain ⟨w, hw⟩ := finrank_le_one_iff.1 h1.le
        obtain ⟨a, ha⟩ := hw ⟨v, hv⟩
        obtain ⟨b, hb⟩ := hw ⟨_, hs⟩
        have ha : a • w.1 = v := congrArg Subtype.val ha
        have hb : b • w.1 = fun k => conj (v (-k)) := congrArg Subtype.val hb
        have a0 : a ≠ 0 := by rintro rfl; apply v0; rw [← ha]; simp
        refine ⟨b / a, ?_⟩
        rw [← hb, ← ha, smul_smul, div_mul_cancel₀ _ a0]
      obtain ⟨s, hs⟩ := h3
      have e1 := congrFun hs k
      have e2 := congrFun hs (-k)
      simp only [neg_neg, Pi.smul_apply, smul_eq_mul, e, mul_zero, map_zero] at e1 e2
      exact hk ((map_eq_zero _).1 e2)
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra hcon; push Not at hcon; exact v0 (funext hcon)
    have k6 := hJ6 k (vJ v hv k hk)
    have hpair : ({k, -k} : Finset (ZMod 9)) ⊆ six.filter fun k => v k ≠ 0 := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact mem_filter.2 ⟨k6, hk⟩
      · exact mem_filter.2 ⟨six_neg k k6, hsym k hk⟩
    have hc := card_le_card hpair
    rw [card_pair (six_ne_neg k k6)] at hc
    have e1 := eig O _ _ v v (comb v hv) (comb v hv) (by omega)
    have e2 := eig O _ _ v v (comb' v hv) (comb' v hv) (by omega)
    -- the diagonal has rank at most two
    have hle : (six.filter fun k => v k ≠ 0).card ≤ 2 := by
      by_contra hcon
      push Not at hcon
      -- another nonzero label
      obtain ⟨m, hm, hmk⟩ : ∃ m ∈ six.filter fun k => v k ≠ 0, m ∉ ({k, -k} : Finset (ZMod 9)) := by
        by_contra h
        push Not at h
        have := card_le_card (h : six.filter (fun k => v k ≠ 0) ⊆ _)
        rw [card_pair (six_ne_neg k k6)] at this; omega
      -- three independent coordinate vectors in a space of two products
      let U := six.filter fun k => v k ≠ 0
      have h3 : U.card ≤ rk ℂ Y O := by
        have h1 := card_le_rk (H := 11) Y (U.map ⟨Sum.inr, Sum.inr_injective⟩)
        have e1 : (U.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 11 ⊕ ZMod 9)).toRight = U := by
          ext l; simp
        have e2 : rk ℂ (ext Y) (U.map ⟨Sum.inr, Sum.inr_injective⟩)
            = finrank ℂ (sp ℂ (fun l => ee l) U) := by
          unfold rk sp
          rw [coe_map, Set.image_image]; rfl
        rw [e1, e2] at h1
        refine h1.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
        rintro _ ⟨k, hk, rfl⟩
        obtain ⟨k6, vk⟩ := mem_filter.1 (mem_coe.1 hk)
        have : ee k = ∑ t ∈ O, ((v k)⁻¹ * (Z t ⬝ᵥ v) * X t k) • Y t := by
          funext l
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [sum_congr rfl fun t _ => (by ring : (v k)⁻¹ * (Z t ⬝ᵥ v) * X t k * Y t l
            = (v k)⁻¹ * ((Z t ⬝ᵥ v) * (X t k * Y t l))), ← mul_sum, comb v hv]
          by_cases e : k = l
          · subst e; simp [k6, vk]
          · simp [e, Ne.symm e]
        change ee k ∈ sp ℂ Y O
        rw [this]; exact sum_mem_sp _ _ _
      have h4 : rk ℂ Y O ≤ O.card := by
        have := finrank_span_finset_le_card (R := ℂ) (O.image Y)
        rw [coe_image] at this
        exact this.trans card_image_le
      have : 2 < U.card := hcon
      omega
    have hEq : ({k, -k} : Finset (ZMod 9)) = six.filter fun k => v k ≠ 0 :=
      eq_of_subset_of_card_le hpair (by rw [card_pair (six_ne_neg k k6)]; exact hle)
    have vz : ∀ m ∈ six, m ≠ k → m ≠ -k → v m = 0 := by
      intro m hm a b
      by_contra h
      have : m ∈ ({k, -k} : Finset (ZMod 9)) := by rw [hEq]; exact mem_filter.2 ⟨hm, h⟩
      simp [a, b] at this
    intro t ht
    have htO : t ∈ O := mem_filter.2 ⟨mem_univ _, ht⟩
    refine ⟨k, k6, fun m a b => ?_, fun m a b => ?_⟩
    · by_cases hm : m ∈ six
      · exact (((e1 t htO).2 m hm).1 (vz m hm a b))
      · exact T.Xo t m hm
    · by_cases hm : m ∈ six
      · exact (((e2 t htO).2 m hm).1 (vz m hm a b))
      · exact T.Yo t m hm
  · -- a plane of diagonals, four products
    have hO4 : O.card = 4 := by omega
    -- no exterior label is dead
    have live : ∀ k ∈ Js i, ∃ v ∈ AnnM Z (supp X i), v k ≠ 0 := by
      intro k hk
      by_contra hcon
      push Not at hcon
      have hcon' : ∀ v ∈ AnnM Z (supp X i), v (-k) = 0 := by
        intro v hv
        have := hcon _ (ann_star T.Zn hv)
        simpa using this
      have hnk := Js_neg i hi k hk
      obtain ⟨m, hm, m1, m2⟩ : ∃ m ∈ Js i, m ≠ k ∧ m ≠ -k := by
        clear * - hi hk; revert i k; decide
      let g : (ZMod 9 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.pi ![LinearMap.proj (-m)]
      obtain ⟨v, hv, v0, hg⟩ := exists_kill (AnnM Z (supp X i)) g (by omega)
      have hg0 : v (-m) = 0 := congrFun hg 0
      have hv0 : ∀ l, l ≠ m → v l = 0 := by
        intro l hl
        by_cases hlJ : l ∈ Js i
        · rcases Js_split i hi k hk m hm ⟨m1, m2⟩ l hlJ with rfl | rfl | rfl | rfl
          exacts [hcon v hv, hcon' v hv, absurd rfl hl, hg0]
        · by_contra h; exact hlJ (vJ v hv l h)
      have he := ee_of_on hv hv0 fun e => v0 (funext fun l => by
        by_cases hl : l = m
        · rw [hl, e]; rfl
        · exact hv0 l hl)
      have h3 : (supp Z m).card ≤ O.card := card_le_card (supp_sub_zero he)
      have h4 := hZ m (hJ6 m hm)
      omega
    -- a vector with full exterior support
    obtain ⟨v, hv, hvJ⟩ : ∃ v ∈ AnnM Z (supp X i), ∀ k ∈ Js i, v k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      let W : Js i → Subspace ℂ (AnnM Z (supp X i)) := fun k =>
        LinearMap.ker ((LinearMap.proj k.1 : (ZMod 9 → ℂ) →ₗ[ℂ] ℂ).domRestrict (AnnM Z (supp X i)))
      have hcov : ⋃ k, (W k : Set (AnnM Z (supp X i))) = Set.univ := by
        rw [Set.eq_univ_iff_forall]
        intro v
        obtain ⟨k, hk, h0⟩ := hcon v.1 v.2
        exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, h0⟩
      obtain ⟨k, hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
      obtain ⟨v, hv, h0⟩ := live k.1 k.2
      have : (⟨v, hv⟩ : AnnM Z (supp X i)) ∈ W k := by rw [hk]; trivial
      exact h0 this
    have hU4 : O.card ≤ (six.filter fun k => v k ≠ 0).card := by
      rw [hO4, ← (Js_facts i hi).1]
      exact card_le_card fun k hk => mem_filter.2 ⟨hJ6 k hk, hvJ k hk⟩
    -- purity from the eigenvector equations, for either factor
    have pur : ∀ P : Fam, (∀ t k, P t (-k) = conj (P t k)) → (∀ t, ∀ k ∉ six, P t k = 0) →
        (∀ t, P t ≠ 0) → (∀ v' ∈ AnnM Z (supp X i), ∀ t ∈ O, (Z t ⬝ᵥ v) ≠ 0 ∧ ∀ k ∈ six,
          (v k = 0 → P t k = 0) ∧ v' k * ((Z t ⬝ᵥ v) * P t k) = v k * ((Z t ⬝ᵥ v') * P t k)) →
        ∀ t ∈ O, ∃ l ∈ Js i, P t l ≠ 0 ∧ PureAt l (P t) := by
      intro P Pn Po Pnz hE t ht
      obtain ⟨l, hl⟩ : ∃ l, P t l ≠ 0 := by
        by_contra hcon; push Not at hcon; exact Pnz t (funext hcon)
      have l6 : l ∈ six := by by_contra h; exact hl (Po t l h)
      have off : ∀ m, m ∉ Js i → P t m = 0 := by
        intro m hm
        by_cases h6 : m ∈ six
        · refine ((hE v hv t ht).2 m h6).1 ?_
          by_contra h; exact hm (vJ v hv m h)
        · exact Po t m h6
      have lJ : l ∈ Js i := by by_contra h; exact hl (off l h)
      refine ⟨l, lJ, hl, fun m m1 m2 => ?_⟩
      by_contra hm
      have mJ : m ∈ Js i := by by_contra h; exact hm (off m h)
      -- all exterior coordinates are nonzero, so all diagonals are proportional
      have hall : ∀ k ∈ Js i, P t k ≠ 0 := by
        intro k hk
        rcases Js_split i hi l lJ m mJ ⟨m1, m2⟩ k hk with rfl | rfl | rfl | rfl
        · exact hl
        · rw [Pn]; simpa using hl
        · exact hm
        · rw [Pn]; simpa using hm
      have hprop : ∀ v' ∈ AnnM Z (supp X i), v' = ((Z t ⬝ᵥ v') / (Z t ⬝ᵥ v)) • v := by
        intro v' hv'
        funext k
        by_cases hk : k ∈ Js i
        · obtain ⟨h1, h2⟩ := hE v' hv' t ht
          have h3 := (h2 k (hJ6 k hk)).2
          rw [Pi.smul_apply, smul_eq_mul]
          have hp := hall k hk
          field_simp
          apply mul_right_cancel₀ hp
          linear_combination h3
        · have a1 : v' k = 0 := by by_contra h; exact hk (vJ v' hv' k h)
          have a2 : v k = 0 := by by_contra h; exact hk (vJ v hv k h)
          simp [a1, a2]
      have : finrank ℂ (AnnM Z (supp X i)) ≤ 1 :=
        finrank_le_one_iff.2 ⟨⟨v, hv⟩, fun w => ⟨_, Subtype.ext (hprop w.1 w.2).symm⟩⟩
      omega
    have pX := pur X T.Xn T.Xo T.Xnz fun v' hv' =>
      eig O _ _ v v' (comb v hv) (comb v' hv') hU4
    have pY := pur Y T.Yn T.Yo T.swap12.Xnz fun v' hv' =>
      eig O _ _ v v' (comb' v hv) (comb' v' hv') hU4
    intro t ht
    have htO : t ∈ O := mem_filter.2 ⟨mem_univ _, ht⟩
    obtain ⟨l, lJ, hl, hlp⟩ := pX t htO
    obtain ⟨m, mJ, hm, hmp⟩ := pY t htO
    by_cases hlm : m = l ∨ m = -l
    · refine ⟨l, hJ6 l lJ, hlp, fun k a b => ?_⟩
      have := pure_same l (hJ6 l lJ) m hlm k ⟨a, b⟩
      exact hmp k this.1 this.2
    · -- different pairs would give a vanishing combination of products
      exfalso
      push Not at hlm
      have hne : ∀ a b, (a = l ∨ a = -l) → (b = m ∨ b = -m) → a ≠ b := by
        have l6 := hJ6 l lJ
        have m6 := hJ6 m mJ
        clear * - l6 m6 hlm; revert l m; decide
      let cl : Fin 11 → Prop := fun s => PureAt l (X s) ∧ PureAt m (Y s)
      let d : Fin 11 → ℂ := fun s => if s ∈ O ∧ cl s then Z s ⬝ᵥ v else 0
      have hd : ∑ s, d s • prods X Y s = 0 := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
          Matrix.zero_apply]
        by_cases hab : (a = l ∨ a = -l) ∧ (b = m ∨ b = -m)
        · have h3 := comb v hv a b
          rw [ite_eq_right (fun e => hne a b hab.1 hab.2 e.1)] at h3
          rw [← h3, ← sum_subset (subset_univ O) fun s _ hs => by simp [d, hs]]
          refine sum_congr rfl fun s hs => ?_
          by_cases hcl : cl s
          · simp [d, hs, hcl]
          · -- outside the class the entry vanishes
            have : X s a * Y s b = 0 := by
              by_contra hne0
              apply hcl
              obtain ⟨l', lJ', hl', hlp'⟩ := pX s hs
              obtain ⟨m', mJ', hm', hmp'⟩ := pY s hs
              have xa := left_ne_zero_of_mul hne0
              have yb := right_ne_zero_of_mul hne0
              have c1 : a = l' ∨ a = -l' := by
                by_contra h; rw [not_or] at h; exact xa (hlp' a h.1 h.2)
              have c2 : b = m' ∨ b = -m' := by
                by_contra h; rw [not_or] at h; exact yb (hmp' b h.1 h.2)
              have t1 : ∀ p r a : ZMod 9, (a = p ∨ a = -p) → (a = r ∨ a = -r) →
                  ∀ k, (k ≠ p ∧ k ≠ -p) → (k ≠ r ∧ k ≠ -r) := by decide
              exact ⟨fun k k1 k2 => (fun h => hlp' k h.1 h.2) (t1 l l' a hab.1 c1 k ⟨k1, k2⟩),
                fun k k1 k2 => (fun h => hmp' k h.1 h.2) (t1 m m' b hab.2 c2 k ⟨k1, k2⟩)⟩
            rw [this]; ring
        · refine sum_eq_zero fun s _ => ?_
          by_cases hcl : s ∈ O ∧ cl s
          · have : X s a * Y s b = 0 := by
              rcases not_and_or.1 hab with h | h
              · rw [not_or] at h; rw [hcl.2.1 a h.1 h.2, zero_mul]
              · rw [not_or] at h; rw [hcl.2.2 b h.1 h.2, mul_zero]
            rw [this, mul_zero]
          · simp [d, hcl]
      have h4 := congrFun (T.li d hd) t
      have h5 : d t = Z t ⬝ᵥ v := by
        have : t ∈ O ∧ cl t := ⟨htO, hlp, hmp⟩
        simp only [d, this, and_self, ite_true]
      rw [h5] at h4
      exact (eig O _ _ v v (comb v hv) (comb v hv) hU4 t htO).1 h4

/-- Sizes of a zero set when all supports are at least six. -/
lemma Tri.zero_sizes (T : Tri X Y Z) (hY : ∀ k ∈ six, 6 ≤ (supp Y k).card)
    (hZ : ∀ k ∈ six, 6 ≤ (supp Z k).card) {i : ZMod 9} (hi : i ∈ six)
    (hX : 6 ≤ (supp X i).card) {t0 : Fin 11} (h0 : X t0 i = 0) :
    (finrank ℂ (AnnM Z (supp X i)) = 1 ∧ finrank ℂ (AnnM Y (supp X i)) = 1 ∧
        (supp X i).card = 9) ∨
      (finrank ℂ (AnnM Z (supp X i)) = 2 ∧ finrank ℂ (AnnM Y (supp X i)) = 2 ∧
        (supp X i).card = 7) := by
  classical
  -- three dimensions are too many
  have le2 : ∀ {X Y Z : Fam}, Tri X Y Z → (∀ k ∈ six, 6 ≤ (supp Z k).card) →
      6 ≤ (supp X i).card → finrank ℂ (AnnM Z (supp X i)) ≤ 2 := by
    intro X Y Z T hZ hX
    by_contra hcon
    have hcount := T.count hi
    have dZ := finrank_ann T.Zo (supp X i)
    have hc := T.conn_three hi (by omega) fun k hk => by have := hZ k hk; omega
    obtain ⟨b1, b2, b3⟩ := T.joint_bound hi hc
    have := (T.joint_rank hi).1
    omega
  -- two dimensions need four products
  have ge4 : ∀ {X Y Z : Fam}, Tri X Y Z → (∀ k ∈ six, 6 ≤ (supp Z k).card) →
      6 ≤ (supp X i).card → 2 ≤ finrank ℂ (AnnM Z (supp X i)) → (supp X i).card ≤ 7 := by
    intro X Y Z T hZ hX h2
    have hJ6 : ∀ k ∈ Js i, k ∈ six := fun k hk => (mem_erase.1 ((Js_facts i hi).2.1 hk)).2
    set O := univ.filter fun t => X t i = 0 with hO
    have hcO : O.card + (supp X i).card = 11 := supp_card X i
    -- each exterior coordinate vector lies in the span on the zero set
    have hspan : ∀ k ∈ Js i, ee k ∈ sp ℂ Y O := by
      intro k hk
      obtain ⟨v, hv, hvk⟩ : ∃ v ∈ AnnM Z (supp X i), v k ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hcon' : ∀ v ∈ AnnM Z (supp X i), v (-k) = 0 := by
          intro v hv
          have := hcon _ (ann_star T.Zn hv)
          simpa using this
        obtain ⟨m, hm, m1, m2⟩ : ∃ m ∈ Js i, m ≠ k ∧ m ≠ -k := by
          clear * - hi hk; revert i k; decide
        let g : (ZMod 9 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.pi ![LinearMap.proj (-m)]
        obtain ⟨v, hv, v0, hg⟩ := exists_kill (AnnM Z (supp X i)) g (by omega)
        have hg0 : v (-m) = 0 := congrFun hg 0
        have hv0 : ∀ l, l ≠ m → v l = 0 := by
          intro l hl
          by_cases hlJ : l ∈ Js i
          · rcases Js_split i hi k hk m hm ⟨m1, m2⟩ l hlJ with rfl | rfl | rfl | rfl
            exacts [hcon v hv, hcon' v hv, absurd rfl hl, hg0]
          · rw [← congrFun (ann_Js T hi hv) l]; simp [res, hlJ]
        have he := ee_of_on hv hv0 fun e => v0 (funext fun l => by
          by_cases hl : l = m
          · rw [hl, e]; rfl
          · exact hv0 l hl)
        have h3 : (supp Z m).card ≤ O.card := card_le_card (supp_sub_zero he)
        have h4 := hZ m (hJ6 m hm)
        omega
      have : ee k = ∑ t ∈ O, ((v k)⁻¹ * (Z t ⬝ᵥ v) * X t k) • Y t := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sum_subset (subset_univ O) fun t _ ht => by
          have : X t i ≠ 0 := fun e => ht (mem_filter.2 ⟨mem_univ _, e⟩)
          rw [hv.2 t (mem_supp.2 this)]; ring]
        rw [sum_congr rfl fun t _ => (by ring : (v k)⁻¹ * (Z t ⬝ᵥ v) * X t k * Y t l
          = (v k)⁻¹ * ((Z t ⬝ᵥ v) * (X t k * Y t l))), ← mul_sum, T.comb]
        by_cases e : k = l
        · subst e; simp [hJ6 k hk, hvk]
        · simp [e, Ne.symm e]
      rw [this]; exact sum_mem_sp _ _ _
    have h1 := card_le_rk (H := 11) Y ((Js i).map ⟨Sum.inr, Sum.inr_injective⟩)
    have e1 : ((Js i).map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 11 ⊕ ZMod 9)).toRight
        = Js i := by ext l; simp
    have e2 : rk ℂ (ext Y) ((Js i).map ⟨Sum.inr, Sum.inr_injective⟩)
        = finrank ℂ (sp ℂ (fun l => ee l) (Js i)) := by
      unfold rk sp
      rw [coe_map, Set.image_image]; rfl
    rw [e1, (Js_facts i hi).1, e2] at h1
    have h2 := h1.trans (Submodule.finrank_mono (Submodule.span_le.2 (by
      rintro _ ⟨l, hl, rfl⟩; exact hspan l hl) : sp ℂ (fun l => ee l) (Js i) ≤ sp ℂ Y O))
    have h4 : rk ℂ Y O ≤ O.card := by
      have := finrank_span_finset_le_card (R := ℂ) (O.image Y)
      rw [coe_image] at this
      exact this.trans card_image_le
    unfold rk at h4
    omega
  -- a single product cannot produce a diagonal
  have ne1 : ∀ {X Y Z : Fam}, Tri X Y Z → 1 ≤ finrank ℂ (AnnM Z (supp X i)) →
      (supp X i).card ≠ 10 := by
    intro X Y Z T h1 hc
    obtain ⟨v, hv, v0, -⟩ := exists_kill (AnnM Z (supp X i)) (n := 0) 0 (by omega)
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra hcon; push Not at hcon; exact v0 (funext hcon)
    have k6 : k ∈ six := by by_contra h; exact hk (hv.1 k h)
    have hcO := supp_card X i
    obtain ⟨t0, ht0⟩ := card_eq_one.1 (by omega : (univ.filter fun t => X t i = 0).card = 1)
    refine T.no_single k6 hk t0 fun t ht => ?_
    apply hv.2 t
    rw [mem_supp]; intro h0
    have : t ∈ univ.filter fun t => X t i = 0 := mem_filter.2 ⟨mem_univ _, h0⟩
    rw [ht0] at this
    exact ht (mem_singleton.1 this)
  have T' := T.swap23
  have hcount := T.count hi
  have dZ := finrank_ann T.Zo (supp X i)
  have dY := finrank_ann T.Yo (supp X i)
  have hcO := supp_card X i
  have hpos : 0 < (univ.filter fun t => X t i = 0).card :=
    card_pos.2 ⟨t0, mem_filter.2 ⟨mem_univ _, h0⟩⟩
  have a1 := le2 T hZ hX
  have a2 := le2 T' hY hX
  have b1 := ge4 T hZ hX
  have b2 := ge4 T' hY hX
  have c1 := ne1 T
  have c2 := ne1 T'
  omega

/-- **Every omission is a common pure pair.** -/
theorem Tri.omission (T : Tri X Y Z) (hX : ∀ k ∈ six, 6 ≤ (supp X k).card)
    (hY : ∀ k ∈ six, 6 ≤ (supp Y k).card) (hZ : ∀ k ∈ six, 6 ≤ (supp Z k).card) {i : ZMod 9}
    (hi : i ∈ six) {t : Fin 11} (h0 : X t i = 0) :
    ∃ l ∈ six, PureAt l (X t) ∧ PureAt l (Y t) ∧ PureAt l (Z t) := by
  have hs := T.zero_sizes hY hZ hi (hX i hi) h0
  obtain ⟨l, hl, p1, p2⟩ := T.pure_pair hi hZ (hX i hi) (by omega) t h0
  obtain ⟨m, hm, q1, q2⟩ := T.swap23.pure_pair hi hY (hX i hi) (by omega) t h0
  -- both descriptions of `X t` agree
  obtain ⟨k, hk⟩ : ∃ k, X t k ≠ 0 := by
    by_contra hcon; push Not at hcon; exact T.Xnz t (funext hcon)
  have c1 : k = l ∨ k = -l := by
    by_contra h; rw [not_or] at h; exact hk (p1 k h.1 h.2)
  have c2 : k = m ∨ k = -m := by
    by_contra h; rw [not_or] at h; exact hk (q1 k h.1 h.2)
  have t1 : ∀ p r a : ZMod 9, (a = p ∨ a = -p) → (a = r ∨ a = -r) →
      ∀ k, (k ≠ p ∧ k ≠ -p) → (k ≠ r ∧ k ≠ -r) := by decide
  exact ⟨l, hl, p1, p2, fun j a b => (fun h => q2 j h.1 h.2) (t1 l m k c1 c2 j ⟨a, b⟩)⟩

end

end MaisO62
