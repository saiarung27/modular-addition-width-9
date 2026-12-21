import MaisO62.Core

/-!
# Lemma B: the exact support count
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam}

/-- Positions where a coordinate is nonzero. -/
def supp (X : Fam) (i : ZMod 9) : Finset (Fin 11) := univ.filter fun t => X t i ≠ 0

@[simp] lemma mem_supp {i : ZMod 9} {t : Fin 11} : t ∈ supp X i ↔ X t i ≠ 0 := by simp [supp]

/-- A row annihilated by the third factor respects all relations. -/
lemma Tri.respect (T : Tri X Y Z) (r : Fin 11 → ℂ) (h : ∀ m ∈ six, ∑ t, Z t m * r t = 0)
    (d : Fin 11 ⊕ ZMod 9 → ℂ) (hd : ∑ a ∈ Qs, d a • fam X Y a = 0) :
    ∑ a ∈ Qs, d a * (Sum.elim r fun _ => 0 : Fin 11 ⊕ ZMod 9 → ℂ) a = 0 := by
  rw [sum_split, Qs_left, Qs_right]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
  have : ∑ t, d (Sum.inl t) * r t = -∑ l ∈ six, d (Sum.inr l) * ∑ t, Z t l * r t := by
    simp only [mul_sum]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [T.rel d hd t, neg_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun m _ => by ring
  rw [this, neg_eq_zero]
  exact sum_eq_zero fun l hl => by rw [h l hl, mul_zero]

/-- The part of the configuration where the first factor vanishes at `i`. -/
def cut (X : Fam) (i : ZMod 9) : Finset (Fin 11 ⊕ ZMod 9) := Qs.filter fun a => ext X a i = 0

lemma ext_inr (X : Fam) (k l : ZMod 9) : ext X (Sum.inr k) l = if l = k then 1 else 0 := by
  simp [ext, Pi.single_apply]

lemma mem_cut {i : ZMod 9} {a : Fin 11 ⊕ ZMod 9} : a ∈ cut X i ↔ a ∈ Qs ∧ ext X a i = 0 :=
  mem_filter

lemma inr_mem_cut {i k : ZMod 9} : Sum.inr k ∈ cut X i ↔ k ∈ six.erase i := by
  rw [mem_cut, inr_mem_Qs, mem_erase, ext_inr]
  by_cases h : i = k
  · simp [h]
  · simp [h, Ne.symm h]

lemma inl_mem_cut {i : ZMod 9} {t : Fin 11} : Sum.inl t ∈ cut X i ↔ X t i = 0 := by
  rw [mem_cut]; simp [ext]

lemma cut_ne {i : ZMod 9} (hi : i ∈ six) : cut X i ≠ Qs := by
  intro e
  have : Sum.inr i ∈ cut X i := by rw [e]; simpa
  rw [inr_mem_cut] at this
  simp at this

lemma rk_cut {i : ZMod 9} (hi : i ∈ six) : 5 ≤ rk ℂ (ext X) (cut X i) := by
  refine le_trans ?_ (card_le_rk X (cut X i))
  have : six.erase i ⊆ (cut X i).toRight := fun k hk => mem_toRight.2 (inr_mem_cut.2 hk)
  have := card_le_card this
  rwa [card_erase_of_mem hi, six_card] at this

lemma Tri.tight (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) :
    rk ℂ (prods (ext X) (ext Y)) Qs ≤ rk ℂ (ext X) (cut X i) + rk ℂ (ext Y) Qs := by
  have h1 := T.rk_eq
  have h2 := rk_cut (X := X) hi
  have h3 := rk_Qs_ge Y
  change rk ℂ (fam X Y) Qs ≤ _
  omega

/-- Support lemma for the core. -/
theorem Tri.row (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) (r : Fin 11 → ℂ)
    (h : ∀ m ∈ six, ∑ t, Z t m * r t = 0) (h0 : ∀ t, X t i = 0 → r t = 0) :
    ∃ z : ZMod 9 → ℂ, z i = 0 ∧ ∀ t, r t = X t i * (Y t ⬝ᵥ z) := by
  obtain ⟨z, hz⟩ := T.conn.row i T.ext_nz (T := cut X i) (fun _ => mem_cut) (cut_ne hi)
    (T.tight hi) (Sum.elim r fun _ => 0) (T.respect r h) (by
      intro a ha
      rcases a with t | k
      · exact h0 t (inl_mem_cut.1 ha)
      · rfl)
  refine ⟨z, ?_, fun t => hz (Sum.inl t) (by simp)⟩
  have := hz (Sum.inr i) (by simpa)
  rw [ext_inr] at this
  simp only [Sum.elim_inr, ite_true, one_mul] at this
  rw [this]
  simp [dotProduct, ext, Pi.single_apply]

lemma rk_ker_eq {V W α : Type*} [DecidableEq α] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (g : V →ₗ[ℂ] W) (f : α → V) (s : Finset α) (U : Submodule ℂ V)
    (h1 : ∀ v ∈ U, v ∈ sp ℂ f s ∧ g v = 0) (h2 : ∀ v ∈ sp ℂ f s, g v = 0 → v ∈ U) :
    rk ℂ (fun a => g (f a)) s + finrank ℂ U = rk ℂ f s := by
  rw [← rk_map_add g f s]
  congr 1
  let e : U ≃ₗ[ℂ] LinearMap.ker (g.domRestrict (sp ℂ f s)) :=
    { toFun := fun v => ⟨⟨v.1, (h1 v.1 v.2).1⟩, (h1 v.1 v.2).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨v.1.1, h2 _ v.1.2 v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq

set_option maxHeartbeats 1000000 in
/-- **Lemma B.** -/
theorem Tri.count (T : Tri X Y Z) {i : ZMod 9} (hi : i ∈ six) :
    (supp X i).card + 1 = rk ℂ Y (supp X i) + rk ℂ Z (supp X i) := by
  classical
  set S := supp X i with hS
  let Tl : Finset (Fin 11) := univ.filter fun t => X t i = 0
  have hTl : Tl.card + S.card = 11 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 11))) (fun t => X t i = 0)
    rw [card_univ, Fintype.card_fin] at this
    exact this
  have mTl : ∀ t, t ∈ Tl ↔ X t i = 0 := fun t => by simp [Tl]
  -- rank of the cut from the support and contraction inequalities
  have hYS : rk ℂ (ext Y) (Qs \ cut X i) = rk ℂ Y S := by
    unfold rk
    have e : sp ℂ (ext Y) (Qs \ cut X i) = sp ℂ Y S := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨a, ha, rfl⟩
        obtain ⟨a1, a2⟩ := mem_sdiff.1 (mem_coe.1 ha)
        rcases a with t | k
        · exact apply_mem_sp (f := Y) (mem_supp.2 fun h => a2 (inl_mem_cut.2 h))
        · have hk : k = i := by
            by_contra hk
            exact a2 (inr_mem_cut.2 (mem_erase.2 ⟨hk, (inr_mem_Qs k).1 a1⟩))
          subst hk
          have : ext Y (Sum.inr k) = ∑ t ∈ S, (X t k * Z t k) • Y t := by
            funext l
            rw [ext_inr]
            have h1 := T.tens k l k
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [sum_subset (subset_univ S) fun t _ ht => by
              rw [mem_supp, not_not] at ht; rw [ht]; ring]
            rw [sum_congr rfl fun t _ => (by ring : X t k * Z t k * Y t l = X t k * Y t l * Z t k),
              h1]
            by_cases h : k = l
            · subst h; simp [hi]
            · simp [h, Ne.symm h]
          rw [this]
          exact sum_mem_sp _ _ _
      · rintro _ ⟨t, ht, rfl⟩
        refine apply_mem_sp (f := ext Y) (a := Sum.inl t) (mem_sdiff.2 ⟨by simp, fun h => ?_⟩)
        exact mem_supp.1 (mem_coe.1 ht) (inl_mem_cut.1 h)
    rw [e]
  have hsup := T.conn.support T.ext_nz (T := cut X i)
    (lt_of_le_of_ne (filter_subset _ _) (cut_ne hi))
  have hcon := rk_contract (u := ext X) (v := ext Y) (s := Qs) (T := cut X i) i fun _ => mem_cut
  have h11 := T.rk_eq
  have h5 := rk_cut (X := X) hi
  have h6 := rk_Qs_ge Y
  rw [hYS] at hsup hcon
  change _ ≤ rk ℂ (fam X Y) (cut X i) + _ at hsup
  change rk ℂ (fam X Y) (cut X i) + _ ≤ rk ℂ (fam X Y) Qs at hcon
  -- rank of the cut from coordinates
  have hdual : ∀ t, ∃ ν : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] ℂ,
      ∀ a, ν (prods X Y a) = (Pi.single t 1 : Fin 11 → ℂ) a := by
    intro t
    obtain ⟨ν, hν⟩ := exists_functional (K := ℂ) (prods X Y) univ (Pi.single t 1 : Fin 11 → ℂ) fun d hd => by
      rw [T.li d hd]; simp
    exact ⟨ν, fun a => hν a (mem_univ a)⟩
  choose ν hν using hdual
  have νE : ∀ t, ∀ l ∈ six, ν t (Matrix.single l l 1) = Z t l := by
    intro t l hl
    rw [← T.unit hl, map_sum, Finset.sum_eq_single t]
    · rw [map_smul, hν]; simp
    · intro b _ hb; rw [map_smul, hν]; simp [hb]
    · simp
  let g : Matrix (ZMod 9) (ZMod 9) ℂ →ₗ[ℂ] (Fin 11 → ℂ) :=
    LinearMap.pi fun t => if t ∈ S then ν t else 0
  let ρ : ZMod 9 → Fin 11 → ℂ := fun l t => if t ∈ S then Z t l else 0
  have gE : ∀ l ∈ six, g (Matrix.single l l 1) = ρ l := by
    intro l hl; funext t
    simp only [g, ρ, LinearMap.pi_apply]
    split_ifs
    · exact νE t l hl
    · rfl
  have gT : ∀ t ∈ Tl, g (prods X Y t) = 0 := by
    intro t ht; funext u
    simp only [g, LinearMap.pi_apply]
    split_ifs with hu
    · rw [hν]
      have : t ≠ u := by rintro rfl; exact (mem_supp.1 hu) ((mTl t).1 ht)
      simp [this]
    · rfl
  have h7 : rk ℂ (fun a => g (fam X Y a)) (cut X i) = rk ℂ ρ (six.erase i) := by
    unfold rk
    have e : sp ℂ (fun a => g (fam X Y a)) (cut X i) = sp ℂ ρ (six.erase i) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨a, ha, rfl⟩
        rcases a with t | k
        · have : g (fam X Y (Sum.inl t)) = 0 := gT t ((mTl t).2 (inl_mem_cut.1 ha))
          simp only [this]; exact Submodule.zero_mem _
        · have hk := inr_mem_cut.1 ha
          have : g (fam X Y (Sum.inr k)) = ρ k := by rw [fam_inr, gE k (mem_erase.1 hk).2]
          simp only [this]; exact apply_mem_sp hk
      · rintro _ ⟨k, hk, rfl⟩
        rw [← gE k (mem_erase.1 hk).2, ← fam_inr (x := X) (y := Y)]
        exact apply_mem_sp (f := fun a => g (fam X Y a)) (inr_mem_cut.2 hk)
    rw [e]
  have h8 : rk ℂ (prods X Y) Tl = Tl.card := by
    have h2 : LinearIndependent ℂ (prods X Y) :=
      Fintype.linearIndependent_iff.2 fun d hd => congrFun (T.li d hd)
    have h3 := finrank_span_eq_card (h2.comp (fun j : Tl => j.1) Subtype.val_injective)
    rw [Fintype.card_coe] at h3
    rw [← h3]
    have : Set.range (prods X Y ∘ fun j : Tl => j.1) = prods X Y '' Tl := by ext v; simp
    unfold rk sp
    rw [this]
  have h9 := rk_ker_eq g (fam X Y) (cut X i) (sp ℂ (prods X Y) Tl) (by
    intro v hv
    constructor
    · refine (Submodule.span_le.2 ?_ : sp ℂ (prods X Y) Tl ≤ _) hv
      rintro _ ⟨t, ht, rfl⟩
      exact apply_mem_sp (f := fam X Y) (inl_mem_cut.2 ((mTl t).1 ht))
    · have : sp ℂ (prods X Y) Tl ≤ LinearMap.ker g := Submodule.span_le.2 (by
        rintro _ ⟨t, ht, rfl⟩; exact gT t ht)
      exact this hv) (by
    intro v hv hg
    have : v ∈ sp ℂ (prods X Y) univ := by
      refine (Submodule.span_le.2 ?_ : sp ℂ (fam X Y) (cut X i) ≤ _) hv
      rintro _ ⟨a, ha, rfl⟩
      rcases a with t | k
      · exact apply_mem_sp (f := prods X Y) (mem_univ t)
      · rw [fam_inr, ← T.unit (mem_erase.1 (inr_mem_cut.1 ha)).2]; exact sum_mem_sp _ _ _
    obtain ⟨d, rfl⟩ := mem_sp.1 this
    have hd : ∀ t ∈ S, d t = 0 := by
      intro t ht
      have h1 := congrFun hg t
      simp only [g, LinearMap.pi_apply, ht, ite_true, map_sum, map_smul, hν, smul_eq_mul,
        Pi.zero_apply] at h1
      rw [Finset.sum_eq_single t] at h1
      · simpa using h1
      · intro b _ hb; simp [hb]
      · simp
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases ht : t ∈ S
    · rw [hd t ht, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (apply_mem_sp ((mTl t).2 ?_))
      by_contra h; exact ht (mem_supp.2 h))
  change _ + rk ℂ (prods X Y) Tl = _ at h9
  rw [h7, h8] at h9
  -- row rank and column rank of the third factor on the support
  let N : Matrix (Fin 11) (ZMod 9) ℂ := Matrix.of fun t l => ρ l t
  have hrow : rk ℂ Z S = N.rank := by
    rw [← Matrix.finrank_span_range_row N]
    have e : sp ℂ Z S = Submodule.span ℂ (Set.range N.row) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨t, ht, rfl⟩
        refine Submodule.subset_span ⟨t, ?_⟩
        funext l
        change (if t ∈ S then Z t l else 0) = Z t l
        rw [ite_eq_left (mem_coe.1 ht)]
      · rintro _ ⟨t, rfl⟩
        by_cases ht : t ∈ S
        · have : N.row t = Z t := by
            funext l
            change (if t ∈ S then Z t l else 0) = Z t l
            rw [ite_eq_left ht]
          rw [this]; exact apply_mem_sp ht
        · have : N.row t = 0 := by
            funext l
            change (if t ∈ S then Z t l else 0) = 0
            rw [ite_eq_right ht]
          rw [this]; exact Submodule.zero_mem _
    unfold rk; rw [e]
  have hcol : rk ℂ ρ six = N.rank := by
    rw [← Matrix.finrank_span_range_col N]
    have e : sp ℂ ρ six = Submodule.span ℂ (Set.range N.col) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨l, _, rfl⟩
        exact Submodule.subset_span ⟨l, rfl⟩
      · rintro _ ⟨l, rfl⟩
        by_cases hl : l ∈ six
        · exact apply_mem_sp (f := ρ) hl
        · have : N.col l = 0 := by
            funext t
            change (if t ∈ S then Z t l else 0) = 0
            rw [T.Zo t l hl]; simp
          rw [this]; exact Submodule.zero_mem _
    unfold rk; rw [e]
  -- removing the row at `i` lowers the rank by exactly one
  let φ : (Fin 11 → ℂ) →ₗ[ℂ] ℂ := ∑ t, (X t i * Y t i) • LinearMap.proj t
  have hφ : ∀ v, φ v = ∑ t, X t i * Y t i * v t := by intro v; simp [φ, LinearMap.sum_apply]
  have φρ : ∀ l, φ (ρ l) = if l = i then 1 else 0 := by
    intro l
    rw [hφ, sum_congr rfl fun t _ => (?_ : _ = X t i * Y t i * Z t l), T.tens]
    · by_cases h : i = l
      · subst h; simp [hi]
      · simp [h, Ne.symm h]
    · by_cases ht : t ∈ S
      · simp only [ρ, ht, ite_true]
      · have : X t i = 0 := by by_contra h; exact ht (mem_supp.2 h)
        rw [this]; ring
  have hup : rk ℂ ρ six ≤ rk ℂ ρ (six.erase i) + 1 := by
    have h1 := rk_union_le (K := ℂ) ρ {i} (six.erase i)
    have h2 : rk ℂ ρ {i} ≤ 1 := by
      have := finrank_span_finset_le_card (R := ℂ) ({ρ i} : Finset (Fin 11 → ℂ))
      rw [card_singleton, coe_singleton] at this
      unfold rk sp
      rw [coe_singleton, Set.image_singleton]
      exact this
    rw [← insert_eq, insert_erase hi] at h1
    omega
  have hlow : rk ℂ ρ (six.erase i) + 1 ≤ rk ℂ ρ six := by
    have hlt : sp ℂ ρ (six.erase i) < sp ℂ ρ six := by
      refine lt_of_le_of_ne (sp_mono ρ (erase_subset _ _)) fun e => ?_
      have h1 : ρ i ∈ sp ℂ ρ (six.erase i) := by rw [e]; exact apply_mem_sp hi
      have h2 : sp ℂ ρ (six.erase i) ≤ LinearMap.ker φ := Submodule.span_le.2 (by
        rintro _ ⟨l, hl, rfl⟩
        change φ (ρ l) = 0
        rw [φρ, ite_eq_right (mem_erase.1 (mem_coe.1 hl)).1])
      have h3 : φ (ρ i) = 0 := h2 h1
      rw [φρ] at h3; simp at h3
    exact Submodule.finrank_lt_finrank_of_lt hlt
  omega

end

end MaisO62
