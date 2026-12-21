import MaisO62.Three

/-!
# Pure pairs come in doublets, and the common parametrization of the dense products
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam} {c : Fin 11 → ℝ}

/-- The core after Parts II and III. -/
structure Aligned (X Y Z : Fam) : Prop where
  tri : Tri X Y Z
  bX : ∀ k ∈ six, 6 ≤ (supp X k).card
  bY : ∀ k ∈ six, 6 ≤ (supp Y k).card
  bZ : ∀ k ∈ six, 6 ≤ (supp Z k).card
  om : ∀ i ∈ six, ∀ t, X t i = 0 ∨ Y t i = 0 ∨ Z t i = 0 →
    ∃ l ∈ six, PureAt l (X t) ∧ PureAt l (Y t) ∧ PureAt l (Z t)

lemma Core.aligned (C : Core X Y Z c) : Aligned X Y Z :=
  ⟨C.tri, C.all_six.1, C.all_six.2.1, C.all_six.2.2, fun _ hi _ h => C.omission hi h⟩

lemma Aligned.swap12 (A : Aligned X Y Z) : Aligned Y X Z :=
  ⟨A.tri.swap12, A.bY, A.bX, A.bZ, fun i hi t h => by
    obtain ⟨l, hl, a, b, d⟩ := A.om i hi t (by tauto)
    exact ⟨l, hl, b, a, d⟩⟩

lemma Aligned.swap23 (A : Aligned X Y Z) : Aligned X Z Y :=
  ⟨A.tri.swap23, A.bX, A.bZ, A.bY, fun i hi t h => by
    obtain ⟨l, hl, a, b, d⟩ := A.om i hi t (by tauto)
    exact ⟨l, hl, a, d, b⟩⟩

/-- Positions pure at `±p`. -/
def pur (X : Fam) (p : ZMod 9) : Finset (Fin 11) := by
  classical exact univ.filter fun t => PureAt p (X t)

lemma mem_pur {p : ZMod 9} {t : Fin 11} : t ∈ pur X p ↔ PureAt p (X t) := by simp [pur]

lemma pure_ne (T : Tri X Y Z) {p : ZMod 9} {t : Fin 11} (h : PureAt p (X t)) : X t p ≠ 0 := by
  intro h0
  apply T.Xnz t
  funext k
  by_cases k1 : k = p
  · rw [k1, h0]; rfl
  by_cases k2 : k = -p
  · rw [k2, T.Xn, h0, map_zero]; rfl
  exact h k k1 k2

lemma pair_trans : ∀ p r a : ZMod 9, (a = p ∨ a = -p) → (a = r ∨ a = -r) →
    ∀ k, (k ≠ p ∧ k ≠ -p) → (k ≠ r ∧ k ≠ -r) := by decide

/-- Purity is shared by all three factors. -/
lemma Aligned.pur_all (A : Aligned X Y Z) {p : ZMod 9} {t : Fin 11}
    (h : PureAt p (X t)) : PureAt p (Y t) ∧ PureAt p (Z t) := by
  obtain ⟨i, hi, i1, i2⟩ : ∃ i ∈ six, i ≠ p ∧ i ≠ -p := by clear h; revert p; decide
  obtain ⟨l, -, a, b, d⟩ := A.om i hi t (Or.inl (h i i1 i2))
  have hl := pure_ne A.tri a
  have hp : l = p ∨ l = -p := by
    by_contra e; rw [not_or] at e; exact hl (h l e.1 e.2)
  have tr := pair_trans p l l hp (Or.inl rfl)
  exact ⟨fun k k1 k2 => (fun e => b k e.1 e.2) (tr k ⟨k1, k2⟩),
    fun k k1 k2 => (fun e => d k e.1 e.2) (tr k ⟨k1, k2⟩)⟩

/-- Three representatives of the pairs. -/
lemma pairs3 : ∀ p ∈ six, 2 * p ∈ six ∧ 4 * p ∈ six ∧
    (∀ k ∈ six, k = p ∨ k = -p ∨ k = 2 * p ∨ k = -(2 * p) ∨ k = 4 * p ∨ k = -(4 * p)) ∧
    p ≠ -p ∧ 2 * p ≠ -(2 * p) ∧ 4 * p ≠ -(4 * p) ∧
    2 * p ≠ p ∧ 2 * p ≠ -p ∧ 4 * p ≠ p ∧ 4 * p ≠ -p ∧ 4 * p ≠ 2 * p ∧ 4 * p ≠ -(2 * p) ∧
    -(2 * p) ≠ p ∧ -(2 * p) ≠ -p ∧ -(4 * p) ≠ p ∧ -(4 * p) ≠ -p ∧ -(4 * p) ≠ 2 * p ∧
    -(4 * p) ≠ -(2 * p) := by decide

lemma pure_neg {p : ZMod 9} {v : ZMod 9 → ℂ} : PureAt (-p) v ↔ PureAt p v := by
  constructor <;> intro h k a b
  · exact h k b (by rwa [neg_neg])
  · exact h k (by rwa [neg_neg] at b) a

lemma pur_disj (T : Tri X Y Z) {p r : ZMod 9} (h1 : r ≠ p) (h2 : r ≠ -p) :
    Disjoint (pur X p) (pur X r) := by
  rw [disjoint_left]
  intro t a b
  exact pure_ne T (mem_pur.1 b) (mem_pur.1 a r h1 h2)

/-- The zero set of a coordinate is the union of the other two pure sets. -/
lemma Aligned.zero_eq (A : Aligned X Y Z) {p : ZMod 9} (hp : p ∈ six) :
    (univ.filter fun t => X t p = 0) = pur X (2 * p) ∪ pur X (4 * p) := by
  obtain ⟨-, -, h6, -, -, -, a1, a2, a3, a4, -, -, b1, b2, b3, b4, -⟩ := pairs3 p hp
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_pur]
  constructor
  · intro h
    obtain ⟨l, hl, a, -, -⟩ := A.om p hp t (Or.inl h)
    rcases h6 l hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h (pure_ne A.tri a)
    · have := pure_ne A.tri a
      rw [A.tri.Xn, h, map_zero] at this; exact absurd rfl this
    · exact Or.inl a
    · exact Or.inl (pure_neg.1 a)
    · exact Or.inr a
    · exact Or.inr (pure_neg.1 a)
  · rintro (h | h)
    · exact h p (Ne.symm a1) (fun e => b1 e.symm)
    · exact h p (Ne.symm a3) (fun e => b3 e.symm)

/-- The block of a produced diagonal at a pair comes only from the pure products there. -/
lemma Aligned.block (A : Aligned X Y Z) {p r : ZMod 9} (hp : p ∈ six) (h1 : r = 2 * p ∨ r = 4 * p)
    {v : ZMod 9 → ℂ} (hv : v ∈ AnnM Z (supp X p)) {k l : ZMod 9} (hk : k = r ∨ k = -r) :
    ∑ t ∈ pur X r, (Z t ⬝ᵥ v) * (X t k * Y t l) = if k = l ∧ k ∈ six then v k else 0 := by
  have T := A.tri
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a5, a6, -, -, -, -, b5, b6⟩ := pairs3 p hp
  rw [← T.comb v k l]
  refine sum_subset (subset_univ _) fun t _ ht => ?_
  by_cases hx : X t p = 0
  · have : t ∈ pur X (2 * p) ∪ pur X (4 * p) := by
      rw [← A.zero_eq hp]; exact mem_filter.2 ⟨mem_univ _, hx⟩
    have hk0 : X t k = 0 := by
      rcases mem_union.1 this with h | h
      · rcases h1 with rfl | rfl
        · exact absurd h ht
        · refine mem_pur.1 h k ?_ ?_ <;> rcases hk with rfl | rfl
          exacts [a5, b5, a6, b6]
      · rcases h1 with rfl | rfl
        · refine mem_pur.1 h k ?_ ?_ <;> rcases hk with rfl | rfl
          · exact Ne.symm a5
          · exact fun e => a6 e.symm
          · exact fun e => b5 e.symm
          · intro e; exact a5 (neg_injective e).symm
        · exact absurd h ht
    rw [hk0]; ring
  · rw [hv.2 t (mem_supp.2 hx), zero_mul]

/-- A pure pair cannot occur exactly once. -/
lemma Aligned.ne_one (A : Aligned X Y Z) {p r : ZMod 9} (hp : p ∈ six)
    (h1 : r = 2 * p ∨ r = 4 * p) {v : ZMod 9 → ℂ} (hv : v ∈ AnnM Z (supp X p))
    (hc : (pur X r).card ≤ 1) : v r = 0 ∧ v (-r) = 0 := by
  have T := A.tri
  have hr6 : r ∈ six := by
    obtain ⟨a, b, -⟩ := pairs3 p hp
    rcases h1 with rfl | rfl <;> assumption
  have key : ∀ k, (k = r ∨ k = -r) → v k = 0 := by
    intro k hk
    have hk6 : k ∈ six := by rcases hk with rfl | rfl; exacts [hr6, six_neg _ hr6]
    by_contra hvk
    have hb := A.block hp h1 hv (k := k) (l := k) hk
    simp only [hk6, and_self, ite_true] at hb
    rcases (pur X r).eq_empty_or_nonempty with h0 | ⟨t0, ht0⟩
    · rw [h0, sum_empty] at hb; exact hvk hb.symm
    · have hs : pur X r = {t0} := by
        refine Subset.antisymm (fun t ht => ?_) (by simpa)
        rw [mem_singleton]; exact card_le_one.1 hc t ht t0 ht0
      have hz : Z t0 ⬝ᵥ v ≠ 0 := by
        intro e; rw [hs, sum_singleton, e, zero_mul] at hb; exact hvk hb.symm
      apply T.nz t0
      refine fam_diag_zero T.Xn t0 (T.Xo t0 0 (by decide)) fun a b hab => ?_
      by_cases ha : a = r ∨ a = -r
      · have h2 := A.block hp h1 hv (k := a) (l := b) ha
        rw [hs, sum_singleton, ite_eq_right (fun e => hab e.1)] at h2
        exact (mul_eq_zero.1 h2).resolve_left hz
      · rw [not_or] at ha
        rw [mem_pur.1 ht0 a ha.1 ha.2, zero_mul]
  exact ⟨key r (Or.inl rfl), key _ (Or.inr rfl)⟩

lemma mul_facts : ∀ p ∈ six, 2 * (4 * p) = -p ∧ 4 * (4 * p) = -(2 * p) ∧ 2 * (2 * p) = 4 * p ∧
    4 * (2 * p) = -p := by decide

/-- Sizes of the pure sets: each is empty or a doublet. -/
theorem Aligned.doublets (A : Aligned X Y Z) {p : ZMod 9} (hp : p ∈ six) :
    (pur X p).card = 0 ∨ (pur X p).card = 2 := by
  have T := A.tri
  -- sizes of zero sets
  have hz : ∀ q ∈ six, (pur X (2 * q)).card + (pur X (4 * q)).card = 0 ∨
      (pur X (2 * q)).card + (pur X (4 * q)).card = 2 ∧ finrank ℂ (AnnM Z (supp X q)) = 1 ∨
      (pur X (2 * q)).card + (pur X (4 * q)).card = 4 ∧ finrank ℂ (AnnM Z (supp X q)) = 2 := by
    intro q hq
    obtain ⟨-, -, -, -, -, -, -, -, -, -, a5, a6, -⟩ := pairs3 q hq
    have h1 := supp_card X q
    rw [A.zero_eq hq, card_union_of_disjoint (pur_disj T a5 a6)] at h1
    by_cases h0 : ∃ t, X t q = 0
    · obtain ⟨t, ht⟩ := h0
      have := T.zero_sizes A.bY A.bZ hq (A.bX q hq) ht
      omega
    · push Not at h0
      left
      have : supp X q = univ := by ext t; simp [h0 t]
      rw [this, card_univ, Fintype.card_fin] at h1
      omega
  have h8 : pur X (2 * (4 * p)) = pur X p := by
    have := (mul_facts p hp).1
    ext t; rw [mem_pur, mem_pur, this, pure_neg]
  have h16 : pur X (4 * (4 * p)) = pur X (2 * p) := by
    have := (mul_facts p hp).2.1
    ext t; rw [mem_pur, mem_pur, this, pure_neg]
  have h4 : pur X (2 * (2 * p)) = pur X (4 * p) := by
    have := (mul_facts p hp).2.2.1
    rw [this]
  have h8' : pur X (4 * (2 * p)) = pur X p := by
    have := (mul_facts p hp).2.2.2
    ext t; rw [mem_pur, mem_pur, this, pure_neg]
  obtain ⟨i2, i4, h6, e1, e2, e3, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6⟩ := pairs3 p hp
  have z1 := hz p hp
  have z2 := hz _ i2
  have z4 := hz _ i4
  rw [h4, h8'] at z2
  rw [h8, h16] at z4
  -- a vector annihilated on a support lives on a pair with at least two pure products
  have use : ∀ q ∈ six, 1 ≤ finrank ℂ (AnnM Z (supp X q)) →
      2 ≤ (pur X (2 * q)).card ∨ 2 ≤ (pur X (4 * q)).card := by
    intro q hq h1
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv, v0, -⟩ := exists_kill (AnnM Z (supp X q)) (n := 0) 0 (by omega)
    obtain ⟨c1, c2⟩ := A.ne_one hq (Or.inl rfl) hv (by omega)
    obtain ⟨c3, c4⟩ := A.ne_one hq (Or.inr rfl) hv (by omega)
    apply v0
    funext k
    by_cases hk : k ∈ six
    · rcases (pairs3 q hq).2.2.1 k hk with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [T.ann_self hq hv, T.ann_neg hq hv, c1, c2, c3, c4]
    · exact hv.1 k hk
  -- two dimensions cannot be carried by a single pair
  have both : ∀ q ∈ six, finrank ℂ (AnnM Z (supp X q)) = 2 →
      2 ≤ (pur X (2 * q)).card ∧ 2 ≤ (pur X (4 * q)).card := by
    intro q hq h2
    have hle : (univ.filter fun t => X t q = 0).card ≤ 4 := by
      rw [A.zero_eq hq]
      have := card_union_le (pur X (2 * q)) (pur X (4 * q))
      have := hz q hq
      omega
    obtain ⟨j2, j4, -⟩ := pairs3 q hq
    have one : ∀ r s : ZMod 9, (r = 2 * q ∧ s = 4 * q ∨ r = 4 * q ∧ s = 2 * q) →
        2 ≤ (pur X r).card := by
      intro r s hrs
      by_contra hcon
      have hr1 : r = 2 * q ∨ r = 4 * q := by tauto
      have hs6 : s ∈ six := by rcases hrs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
      let g : (ZMod 9 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.pi ![LinearMap.proj (-s)]
      obtain ⟨v, hv, v0, hg⟩ := exists_kill (AnnM Z (supp X q)) g (by omega)
      have hg0 : v (-s) = 0 := congrFun hg 0
      obtain ⟨c1, c2⟩ := A.ne_one hq hr1 hv (by omega)
      have hv0 : ∀ l, l ≠ s → v l = 0 := by
        intro l hl
        by_cases hl6 : l ∈ six
        · rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases (pairs3 q hq).2.2.1 l hl6 with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [T.ann_self hq hv, T.ann_neg hq hv, c1, c2, absurd rfl hl, hg0,
            T.ann_self hq hv, T.ann_neg hq hv, absurd rfl hl, hg0, c1, c2]
        · exact hv.1 l hl6
      have he := ee_of_on hv hv0 fun e => v0 (funext fun l => by
        by_cases hl : l = s
        · rw [hl, e]; rfl
        · exact hv0 l hl)
      have := card_le_card (supp_sub_zero he)
      have := A.bZ s hs6
      omega
    exact ⟨one _ _ (Or.inl ⟨rfl, rfl⟩), one _ _ (Or.inr ⟨rfl, rfl⟩)⟩
  have u1 := use p hp
  have u2 := use _ i2
  have u4 := use _ i4
  have v1 := both p hp
  have v2 := both _ i2
  have v4 := both _ i4
  rw [h4, h8'] at u2 v2
  rw [h8, h16] at u4 v4
  omega

/-- Away from pure positions every coordinate is nonzero. -/
lemma Aligned.dense (A : Aligned X Y Z) {t : Fin 11} (h : ∀ p ∈ six, t ∉ pur X p) :
    ∀ k ∈ six, X t k ≠ 0 ∧ Y t k ≠ 0 ∧ Z t k ≠ 0 := by
  intro k hk
  by_contra hcon
  have : X t k = 0 ∨ Y t k = 0 ∨ Z t k = 0 := by tauto
  obtain ⟨l, hl, a, -, -⟩ := A.om k hk t this
  exact h l hl (mem_pur.2 a)

/-- Dense positions. -/
def dns (X : Fam) : Finset (Fin 11) := by
  classical exact univ.filter fun t => ∀ p ∈ six, t ∉ pur X p

lemma mem_dns {t : Fin 11} : t ∈ dns X ↔ ∀ p ∈ six, t ∉ pur X p := by simp [dns]

/-! ### The abstract parametrization -/

/-- **Parametrization.** Finitely many positions `D`, labels `L`, nonvanishing rows, a space `N`
of rows of dimension less than the number of labels containing all off-diagonal products, and
diagonal products independent modulo the off-diagonal ones. Then the second factor is a scalar
row times a diagonal change of the first, and any three reciprocal rows are linearly dependent
in the stated form. -/
structure Param (D : Finset (Fin 11)) (L : Finset (ZMod 9)) (X Y : Fam) : Prop where
  nzX : ∀ t ∈ D, ∀ k ∈ L, X t k ≠ 0
  nzY : ∀ t ∈ D, ∀ k ∈ L, Y t k ≠ 0
  ind : ∀ w : ZMod 9 → ZMod 9 → ℂ,
    (∀ t ∈ D, ∑ k ∈ L, ∑ l ∈ L, w k l * (X t k * Y t l) = 0) → ∀ l ∈ L, w l l = 0
  dim : ∃ N : Submodule ℂ (Fin 11 → ℂ), finrank ℂ N + 1 ≤ L.card ∧
    ∀ k ∈ L, ∀ l ∈ L, k ≠ l → (fun t => if t ∈ D then X t k * Y t l else 0) ∈ N

variable {D : Finset (Fin 11)} {L : Finset (ZMod 9)}

/-- Off-diagonal rows with a fixed right label span all others. -/
lemma Param.span (P : Param D L X Y) {b : ZMod 9} (hb : b ∈ L) {k l : ZMod 9} (hk : k ∈ L)
    (hl : l ∈ L) (hkl : k ≠ l) : ∃ m : ZMod 9 → ℂ, ∀ t ∈ D,
      X t k * Y t l = ∑ j ∈ L.erase b, m j * (X t j * Y t b) := by
  obtain ⟨N, hN, hmem⟩ := P.dim
  let F : ZMod 9 → Fin 11 → ℂ := fun j t => if t ∈ D then X t j * Y t b else 0
  have hF : ∀ j ∈ L.erase b, F j ∈ N := fun j hj =>
    hmem j (mem_erase.1 hj).2 b hb (mem_erase.1 hj).1
  -- these rows are independent
  have hli : LinearIndependent ℂ fun j : L.erase b => F j := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j0
    obtain ⟨j1, j2⟩ := mem_erase.1 j0.2
    let g' : ZMod 9 → ℂ := fun j => if h : j ∈ L.erase b then g ⟨j, h⟩ else 0
    have hg' : ∀ t ∈ D, ∑ j ∈ L.erase b, g' j * (X t j * Y t b) = 0 := by
      intro t ht
      have h1 := congrFun hg t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, F, ht, ite_true] at h1
      rw [← h1, ← Finset.sum_coe_sort (L.erase b)]
      exact sum_congr rfl fun j _ => by rw [show g' j = g j from dif_pos j.2]
    have h2 := P.ind (fun k l => if l = j0.1 then g' k else 0) (by
      intro t ht
      have h3 : ∑ j ∈ L.erase b, g' j * X t j = 0 := by
        apply mul_right_cancel₀ (P.nzY t ht b hb)
        rw [zero_mul, ← hg' t ht, sum_mul]
        exact sum_congr rfl fun j _ => by ring
      have h4 : ∑ j ∈ L, g' j * X t j = 0 := by
        rw [← h3]; symm
        refine sum_subset (erase_subset _ _) fun j _ hj => by
          rw [show g' j = 0 from dif_neg hj, zero_mul]
      calc _ = ∑ k ∈ L, g' k * X t k * Y t j0.1 := by
            refine sum_congr rfl fun k _ => ?_
            simp only [ite_mul, zero_mul, sum_ite_eq', j2, ite_true]; ring
        _ = _ := by rw [← sum_mul, h4, zero_mul]) j0.1 j2
    rw [← show g' j0 = g j0 from dif_pos j0.2]
    simpa using h2
  have hsp : Submodule.span ℂ (Set.range fun j : L.erase b => F j) = N := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩; exact hF j j.2
    · rw [finrank_span_eq_card hli, Fintype.card_coe, card_erase_of_mem hb]; omega
  have hm := hmem k hk l hl hkl
  rw [← hsp] at hm
  have h5 : Set.range (fun j : L.erase b => F j) = F '' (L.erase b : Finset (ZMod 9)) := by
    ext v; constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  rw [h5] at hm
  obtain ⟨m, hm⟩ := mem_sp.1 hm
  refine ⟨m, fun t ht => ?_⟩
  have := congrFun hm t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F, ht, ite_true] at this
  exact this.symm

lemma sum_two_ind {w w' : ZMod 9 → ℂ} {k l : ZMod 9} (hk : k ∈ L) (hl : l ∈ L) (f g : ZMod 9 → ℂ) :
    ∑ a ∈ L, ∑ b ∈ L, ((if b = l then w a else 0) - (if b = k then w' a else 0)) * (f a * g b)
      = (∑ a ∈ L, w a * f a) * g l - (∑ a ∈ L, w' a * f a) * g k := by
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', hk, hl, ite_true, sum_mul]
  congr 1 <;> exact sum_congr rfl fun a _ => by ring

/-- The second factor is a row multiple of a diagonal change of the first. -/
theorem Param.diag (P : Param D L X Y) {b : ZMod 9} (hb : b ∈ L) :
    ∃ μ : ZMod 9 → ℂ, (∀ l ∈ L, μ l ≠ 0) ∧ ∀ t ∈ D, ∀ l ∈ L, X t b * Y t l = μ l * (X t l * Y t b) := by
  have hex : ∀ l, ∃ m : ZMod 9 → ℂ, l ∈ L.erase b → ∀ t ∈ D,
      X t b * Y t l = ∑ j ∈ L.erase b, m j * (X t j * Y t b) := by
    intro l
    by_cases hl : l ∈ L.erase b
    · obtain ⟨m, hm⟩ := P.span hb hb (mem_erase.1 hl).2 (Ne.symm (mem_erase.1 hl).1)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose m hm using hex
  have ext0 : ∀ l t, ∑ j ∈ L.erase b, m l j * X t j
      = ∑ j ∈ L, (if j = b then 0 else m l j) * X t j := by
    intro l t
    rw [← sum_subset (erase_subset b L) fun j hj hn => by
      have : j = b := by by_contra h; exact hn (mem_erase.2 ⟨h, hj⟩)
      simp [this]]
    exact sum_congr rfl fun j hj => by simp [(mem_erase.1 hj).1]
  -- the change of basis is diagonal
  have hoff : ∀ l ∈ L.erase b, ∀ s ∈ L.erase b, s ≠ l → m l s = 0 := by
    intro l hl s hs hsl
    have hl' := (mem_erase.1 hl).2
    have hs' := (mem_erase.1 hs).2
    have := P.ind (fun a d => (if d = s then (if a = b then 0 else m l a) else 0)
        - (if d = l then (if a = b then 0 else m s a) else 0)) (by
      intro t ht
      rw [sum_two_ind (k := l) (l := s) hl' hs', ← ext0, ← ext0]
      have e1 := hm l hl t ht
      have e2 := hm s hs t ht
      have yb := P.nzY t ht b hb
      have f1 : (∑ j ∈ L.erase b, m l j * X t j) * Y t b = X t b * Y t l := by
        rw [e1, sum_mul]; exact sum_congr rfl fun j _ => by ring
      have f2 : (∑ j ∈ L.erase b, m s j * X t j) * Y t b = X t b * Y t s := by
        rw [e2, sum_mul]; exact sum_congr rfl fun j _ => by ring
      apply mul_right_cancel₀ yb
      linear_combination Y t s * f1 - Y t l * f2) s hs'
    simpa [hsl, (mem_erase.1 hs).1] using this
  have hdiag : ∀ l ∈ L.erase b, ∀ t ∈ D, X t b * Y t l = m l l * (X t l * Y t b) := by
    intro l hl t ht
    rw [hm l hl t ht, Finset.sum_eq_single l]
    · intro s hs hsl; rw [hoff l hl s hs hsl, zero_mul]
    · intro h; exact absurd hl h
  -- `D` is nonempty because the diagonal rows are independent
  obtain ⟨t0, ht0⟩ : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := P.ind (fun _ _ => 1) (by simp [h]) b hb
    exact one_ne_zero this
  refine ⟨fun l => if l = b then 1 else m l l, fun l hl => ?_, fun t ht l hl => ?_⟩
  · by_cases h : l = b
    · simp [h]
    · simp only [h, ite_false]
      intro e
      have := hdiag l (mem_erase.2 ⟨h, hl⟩) t0 ht0
      rw [e, zero_mul] at this
      exact mul_ne_zero (P.nzX t0 ht0 b hb) (P.nzY t0 ht0 l hl) this
  · by_cases h : l = b
    · simp [h]
    · simp only [h, ite_false]; exact hdiag l (mem_erase.2 ⟨h, hl⟩) t ht

/-- Independence of the squares of the first factor modulo its mixed products. -/
lemma Param.indX (P : Param D L X Y) (w : ZMod 9 → ZMod 9 → ℂ)
    (h : ∀ t ∈ D, ∑ k ∈ L, ∑ l ∈ L, w k l * (X t k * X t l) = 0) : ∀ l ∈ L, w l l = 0 := by
  intro b hb
  obtain ⟨μ, hμ, hd⟩ := P.diag hb
  have := P.ind (fun k l => w k l * (μ l)⁻¹) (by
    intro t ht
    apply mul_left_cancel₀ (P.nzX t ht b hb)
    rw [mul_zero]
    calc _ = Y t b * ∑ k ∈ L, ∑ l ∈ L, w k l * (X t k * X t l) := by
          simp only [mul_sum]
          refine sum_congr rfl fun k _ => sum_congr rfl fun l hl => ?_
          have h1 := hd t ht l hl
          have h2 := hμ l hl
          field_simp
          linear_combination w k l * X t k * h1
      _ = 0 := by rw [h t ht, mul_zero]) b hb
  exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero (hμ b hb))

/-- Mixed products of the first factor are combinations of two rows through a base label. -/
theorem Param.triple (P : Param D L X Y) {b k l : ZMod 9} (hb : b ∈ L) (hk : k ∈ L) (hl : l ∈ L)
    (hbk : b ≠ k) (hbl : b ≠ l) (hkl : k ≠ l) :
    ∃ p q : ℂ, p ≠ 0 ∧ q ≠ 0 ∧ ∀ t ∈ D, X t k * X t l = p * (X t k * X t b) + q * (X t l * X t b) := by
  obtain ⟨μ, hμ, hd⟩ := P.diag hb
  -- expansion of a mixed product
  have hexp : ∀ k ∈ L, ∀ l ∈ L, k ≠ l → ∃ m : ZMod 9 → ℂ, m b = 0 ∧ ∀ t ∈ D,
      X t k * X t l = (∑ j ∈ L, m j * X t j) * X t b := by
    intro k hk l hl hkl
    obtain ⟨m, hm⟩ := P.span hb hk hl hkl
    refine ⟨fun j => if j = b then 0 else (μ l)⁻¹ * m j, by simp, fun t ht => ?_⟩
    have h1 := hm t ht
    have h2 := hd t ht l hl
    have xb := P.nzX t ht b hb
    have yb := P.nzY t ht b hb
    have ml := hμ l hl
    have h3 : ∑ j ∈ L, (if j = b then 0 else (μ l)⁻¹ * m j) * X t j
        = (μ l)⁻¹ * ∑ j ∈ L.erase b, m j * X t j := by
      rw [mul_sum, ← sum_subset (erase_subset b L) fun j hj hn => by
        have : j = b := by by_contra h; exact hn (mem_erase.2 ⟨h, hj⟩)
        simp [this]]
      exact sum_congr rfl fun j hj => by simp [(mem_erase.1 hj).1]; ring
    have h4 : X t k * Y t l = (∑ j ∈ L.erase b, m j * X t j) * Y t b := by
      rw [h1, sum_mul]; exact sum_congr rfl fun j _ => by ring
    rw [h3]
    have h5 : μ l * (X t k * X t l) = (∑ j ∈ L.erase b, m j * X t j) * X t b := by
      apply mul_left_cancel₀ yb
      linear_combination X t b * h4 - X t k * h2
    rw [mul_assoc, ← h5, inv_mul_cancel_left₀ ml]
  obtain ⟨m, mb, hm⟩ := hexp k hk l hl hkl
  have hoff : ∀ j ∈ L, j ≠ b → j ≠ k → j ≠ l → m j = 0 := by
    intro j hj jb jk jl
    obtain ⟨m', mb', hm'⟩ := hexp l hl j hj (Ne.symm jl)
    have := P.indX (fun a d => (if d = j then m a else 0) - (if d = k then m' a else 0)) (by
      intro t ht
      rw [sum_two_ind (k := k) (l := j) hk hj]
      apply mul_right_cancel₀ (P.nzX t ht b hb)
      linear_combination X t k * hm' t ht - X t j * hm t ht) j hj
    simpa [jk] using this
  have hsum : ∀ t ∈ D, X t k * X t l = m k * (X t k * X t b) + m l * (X t l * X t b) := by
    intro t ht
    rw [hm t ht, ← sum_subset (show ({k, l} : Finset (ZMod 9)) ⊆ L by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption) fun j hj hn => by
      simp only [mem_insert, mem_singleton, not_or] at hn
      by_cases jb : j = b
      · rw [jb, mb, zero_mul]
      · rw [hoff j hj jb hn.1 hn.2, zero_mul], sum_pair hkl]
    ring
  -- neither coefficient vanishes
  have nprop : ∀ a ∈ L, ∀ d ∈ L, a ≠ d → ∀ s : ℂ, ¬ ∀ t ∈ D, X t a = s * X t d := by
    intro a ha d hd' had s h
    have := P.indX (fun p r => if r = a then (if p = a then 1 else if p = d then -s else 0) else 0)
      (by
        intro t ht
        have h1 := h t ht
        have : ∀ p ∈ L, ∑ r ∈ L, (if r = a then (if p = a then (1 : ℂ) else if p = d then -s else 0)
            else 0) * (X t p * X t r)
            = (if p = a then X t a * X t a else 0) + (if p = d then -s * (X t d * X t a) else 0) := by
          intro p _
          simp only [ite_mul, zero_mul, sum_ite_eq', ha, ite_true]
          by_cases p1 : p = a
          · subst p1; simp [had]
          · by_cases p2 : p = d
            · subst p2; simp [p1]
            · simp [p1, p2]
        rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', sum_ite_eq']
        simp only [ha, hd', ite_true]
        linear_combination X t a * h1) a ha
    simp at this
  refine ⟨m k, m l, fun e => ?_, fun e => ?_, hsum⟩
  · refine nprop k hk b hb (Ne.symm hbk) (m l) fun t ht => ?_
    have := hsum t ht
    rw [e] at this
    apply mul_right_cancel₀ (P.nzX t ht l hl)
    linear_combination this
  · refine nprop l hl b hb (Ne.symm hbl) (m k) fun t ht => ?_
    have := hsum t ht
    rw [e] at this
    apply mul_left_cancel₀ (P.nzX t ht k hk)
    linear_combination this

end

end MaisO62
