import MaisO62.Dense

/-!
# The parametrization applies to every core

For a pair with a doublet, the two opposite coordinates are proportional away from the doublet.
Taking one label for such a pair and two for each other pair gives a family satisfying `Param`,
whatever the number of doublets.
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam}

lemma Aligned.pur_Y (A : Aligned X Y Z) (p : ZMod 9) : pur Y p = pur X p := by
  ext t; rw [mem_pur, mem_pur]
  exact ⟨fun h => (A.swap12.pur_all h).1, fun h => (A.pur_all h).1⟩

lemma Aligned.pur_Z (A : Aligned X Y Z) (p : ZMod 9) : pur Z p = pur X p := by
  ext t; rw [mem_pur, mem_pur]
  exact ⟨fun h => (A.swap23.swap12.pur_all h).1, fun h => (A.pur_all h).2⟩

lemma pur_neg (X : Fam) (p : ZMod 9) : pur X (-p) = pur X p := by
  ext t; rw [mem_pur, mem_pur, pure_neg]

/-- Some diagonal combination produced off `q` is nonzero on a doublet pair. -/
lemma Aligned.exists_v (A : Aligned X Y Z) {q r s : ZMod 9} (hq : q ∈ six)
    (hrs : r = 2 * q ∧ s = 4 * q ∨ r = 4 * q ∧ s = 2 * q) (h2 : (pur X r).card = 2) :
    ∃ v ∈ AnnM Z (supp X q), ¬ (v r = 0 ∧ v (-r) = 0) := by
  have T := A.tri
  obtain ⟨j2, j4, h6, -, -, -, -, -, -, -, a5, a6, -⟩ := pairs3 q hq
  have hs6 : s ∈ six := by rcases hrs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have hs1 : s = 2 * q ∨ s = 4 * q := by tauto
  have hcard : (univ.filter fun t => X t q = 0).card = (pur X r).card + (pur X s).card := by
    rw [A.zero_eq hq, card_union_of_disjoint (pur_disj T a5 a6)]
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  have h1 := supp_card X q
  rw [hcard] at h1
  obtain ⟨t, ht⟩ : ∃ t, X t q = 0 := by
    have : 0 < (univ.filter fun t => X t q = 0).card := by omega
    obtain ⟨t, ht⟩ := card_pos.1 this
    exact ⟨t, (mem_filter.1 ht).2⟩
  have hz := T.zero_sizes A.bY A.bZ hq (A.bX q hq) ht
  by_contra hcon
  push Not at hcon
  have hall : ∀ v ∈ AnnM Z (supp X q), ∀ l, l ≠ s → l ≠ -s → v l = 0 := by
    intro v hv l l1 l2
    by_cases hl6 : l ∈ six
    · have h3 : v r = 0 ∧ v (-r) = 0 := by
        by_contra h; rw [not_and_or] at h
        rcases h with h | h
        · exact h (by by_contra h'; exact absurd (hcon v hv) (by tauto))
        · exact h (by by_contra h'; exact absurd (hcon v hv) (by tauto))
      rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h6 l hl6 with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [T.ann_self hq hv, T.ann_neg hq hv, h3.1, h3.2, absurd rfl l1, absurd rfl l2,
        T.ann_self hq hv, T.ann_neg hq hv, absurd rfl l1, absurd rfl l2, h3.1, h3.2]
    · exact hv.1 l hl6
  rcases A.doublets hs6 with h0 | h0
  · obtain ⟨v, hv, v0, -⟩ := exists_kill (AnnM Z (supp X q)) (n := 0) 0 (by omega)
    obtain ⟨c1, c2⟩ := A.ne_one hq hs1 hv (by omega)
    apply v0; funext l
    by_cases l1 : l = s
    · rw [l1, c1]; rfl
    by_cases l2 : l = -s
    · rw [l2, c2]; rfl
    exact hall v hv l l1 l2
  · let g : (ZMod 9 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.pi ![LinearMap.proj (-s)]
    obtain ⟨v, hv, v0, hg⟩ := exists_kill (AnnM Z (supp X q)) g (by omega)
    have hg0 : v (-s) = 0 := congrFun hg 0
    have hv0 : ∀ l, l ≠ s → v l = 0 := fun l hl => by
      by_cases l2 : l = -s
      · rw [l2, hg0]
      · exact hall v hv l hl l2
    have he := ee_of_on hv hv0 fun e => v0 (funext fun l => by
      by_cases hl : l = s
      · rw [hl, e]; rfl
      · exact hv0 l hl)
    have := card_le_card (supp_sub_zero he)
    have := A.bZ s hs6
    omega

lemma sum_pair_support {r : ZMod 9} (hr : r ≠ -r) (z v : ZMod 9 → ℂ)
    (hv : ∀ l, l ≠ r → l ≠ -r → v l = 0) : z ⬝ᵥ v = z r * v r + z (-r) * v (-r) := by
  rw [dotProduct, ← sum_subset (subset_univ {r, -r}) fun l _ hl => by
    simp only [mem_insert, mem_singleton, not_or] at hl
    rw [hv l hl.1 hl.2, mul_zero], sum_pair hr]

/-- Away from a doublet its two opposite coordinates are proportional. -/
theorem Aligned.propZ (A : Aligned X Y Z) {p : ZMod 9} (hp : p ∈ six) (h2 : (pur X p).card = 2) :
    ∃ ξ : ℂ, ∀ t ∉ pur X p, Z t (-p) = ξ * Z t p := by
  have T := A.tri
  have hq : 4 * p ∈ six := (pairs3 p hp).2.1
  have hr : -p = 2 * (4 * p) := (mul_facts p hp).1.symm
  obtain ⟨v, hv, hne⟩ := A.exists_v (r := -p) hq (Or.inl ⟨hr, rfl⟩) (by rwa [pur_neg])
  rw [neg_neg] at hne
  let v' : ZMod 9 → ℂ := fun k => if k = p ∨ k = -p then v k else 0
  have hv' : ∀ l, l ≠ p → l ≠ -p → v' l = 0 := fun l l1 l2 => by simp [v', l1, l2]
  have key : ∀ t ∉ pur X p, Z t ⬝ᵥ v' = 0 := by
    have h := T.li (fun t => (if t ∈ pur X p then Z t ⬝ᵥ v else 0) - Z t ⬝ᵥ v') (by
      ext k l
      simp only [Matrix.sum_apply, Matrix.smul_apply, prods, vecMulVec_apply, smul_eq_mul,
        sub_mul, sum_sub_distrib, Matrix.zero_apply]
      rw [T.comb v' k l]
      simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter]
      by_cases hk : k = p ∨ k = -p
      · have hb := A.block hq (Or.inl hr) hv (k := k) (l := l) (by rw [neg_neg]; tauto)
        rw [pur_neg] at hb
        rw [hb]
        have : v' k = v k := by simp only [v', hk, ite_true]
        rw [this, sub_self]
      · rw [not_or] at hk
        rw [hv' k hk.1 hk.2, sum_eq_zero fun t ht => by
          rw [mem_pur.1 ht k hk.1 hk.2]; ring]
        simp)
    intro t ht
    have h1 := congrFun h t
    simp only [ht, ite_false, zero_sub, Pi.zero_apply, neg_eq_zero] at h1
    exact h1
  have hpp := six_ne_neg p hp
  have eqn : ∀ t ∉ pur X p, Z t p * v p + Z t (-p) * v (-p) = 0 := by
    intro t ht
    have h1 := key t ht
    rw [sum_pair_support hpp _ _ hv'] at h1
    simpa [v'] using h1
  obtain ⟨t0, ht0, hz0⟩ : ∃ t ∉ pur X p, Z t p ≠ 0 := by
    have h3 := A.bZ p hp
    obtain ⟨t, h4, h5⟩ := exists_mem_notMem_of_card_lt_card (s := pur X p) (t := supp Z p) (by omega)
    exact ⟨t, h5, mem_supp.1 h4⟩
  have hvm : v (-p) ≠ 0 := by
    intro e
    have := eqn t0 ht0
    rw [e, mul_zero, add_zero] at this
    exact hne ⟨e, (mul_eq_zero.1 this).resolve_left hz0⟩
  refine ⟨-(v p) / v (-p), fun t ht => ?_⟩
  field_simp
  linear_combination eqn t ht

theorem Aligned.propX (A : Aligned X Y Z) {p : ZMod 9} (hp : p ∈ six) (h2 : (pur X p).card = 2) :
    ∃ ξ : ℂ, ∀ t ∉ pur X p, X t (-p) = ξ * X t p := by
  have B := A.swap23.swap12.swap23
  obtain ⟨ξ, h⟩ := B.propZ hp (by rw [A.pur_Z]; exact h2)
  exact ⟨ξ, fun t ht => h t (by rwa [A.pur_Z])⟩

theorem Aligned.propY (A : Aligned X Y Z) {p : ZMod 9} (hp : p ∈ six) (h2 : (pur X p).card = 2) :
    ∃ ξ : ℂ, ∀ t ∉ pur X p, Y t (-p) = ξ * Y t p := by
  obtain ⟨ξ, h⟩ := A.swap12.propX hp (by rw [A.pur_Y]; exact h2)
  exact ⟨ξ, fun t ht => h t (by rwa [A.pur_Y])⟩

/-- Rows killed by the third factor. -/
def NN (Z : Fam) : Submodule ℂ (Fin 11 → ℂ) where
  carrier := {r | ∀ m ∈ six, ∑ t, Z t m * r t = 0}
  zero_mem' := fun m _ => by simp
  add_mem' := fun {a b} ha hb m hm => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib, ha m hm, hb m hm, add_zero]
  smul_mem' := fun x a ha m hm => by
    have : ∀ t, Z t m * (x • a) t = x * (Z t m * a t) := fun t => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, ← mul_sum, ha m hm, mul_zero]

lemma mem_NN {r : Fin 11 → ℂ} : r ∈ NN Z ↔ ∀ m ∈ six, ∑ t, Z t m * r t = 0 := Iff.rfl

lemma Tri.off_mem (T : Tri X Y Z) {k l : ZMod 9} (h : k ≠ l) : (fun t => X t k * Y t l) ∈ NN Z := by
  intro m _
  have := T.tens k l m
  rw [ite_eq_right (fun e => h e.1)] at this
  rw [← this]; exact sum_congr rfl fun t _ => by ring

/-- The rows killed by the third factor form a space of dimension five. -/
lemma Tri.finrank_NN (T : Tri X Y Z) : finrank ℂ (NN Z) = 5 := by
  classical
  let f : (Fin 11 → ℂ) →ₗ[ℂ] (six → ℂ) :=
    { toFun := fun r m => ∑ t, Z t m * r t
      map_add' := fun a b => by funext m; simp [mul_add, sum_add_distrib]
      map_smul' := fun x a => by
        funext m
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun t _ => by ring }
  have hk : LinearMap.ker f = NN Z := by
    ext r
    rw [LinearMap.mem_ker, mem_NN]
    exact ⟨fun h m hm => congrFun h ⟨m, hm⟩, fun h => funext fun m => h m m.2⟩
  have hs : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    refine ⟨∑ k : six, w k • fun t => X t k * Y t k, ?_⟩
    rw [map_sum]
    funext m
    rw [Finset.sum_apply]
    have h1 : ∀ k : six, f (w k • fun t => X t k * Y t k) m = if k = m then w k else 0 := by
      intro k
      have h2 := T.tens k k m
      rw [map_smul]
      change w k * ∑ t, Z t m * (X t k * Y t k) = _
      have h3 : ∑ t, Z t m * (X t k * Y t k) = ∑ t, X t k * Y t k * Z t m :=
        sum_congr rfl fun t _ => by ring
      rw [h3, h2]
      by_cases e : k = m
      · subst e; simp [k.2]
      · have : ¬ (k : ZMod 9) = m := fun h => e (Subtype.ext h)
        simp [e, this]
    rw [sum_congr rfl fun k _ => h1 k]
    simp
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hk, hs, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
    Fintype.card_coe, six_card, Fintype.card_fin] at h
  omega

/-- Two products can never carry the whole diagonal tensor of a pair. -/
lemma Aligned.pair_diag (A : Aligned X Y Z) {p : ZMod 9} (hp : p ∈ six) (h2 : (pur X p).card = 2)
    (h : ∀ k l m, (k = p ∨ k = -p) → (l = p ∨ l = -p) → (m = p ∨ m = -p) →
      ∑ t ∈ pur X p, X t k * Y t l * Z t m = if k = l ∧ l = m then 1 else 0) : False := by
  have T := A.tri
  obtain ⟨s, u, hsu, he⟩ := card_eq_two.1 h2
  have hpp := six_ne_neg p hp
  have hs : PureAt p (X s) := mem_pur.1 (by rw [he]; simp)
  have hu : PureAt p (X u) := mem_pur.1 (by rw [he]; simp)
  have zs : Z s p ≠ 0 := pure_ne A.swap23.swap12.tri (A.pur_all hs).2
  have xu : X u p ≠ 0 := pure_ne T hu
  have yu : Y u p ≠ 0 := pure_ne A.swap12.tri (A.pur_all hu).1
  have yu' : Y u (-p) ≠ 0 := by rw [T.Yn]; simpa
  simp only [he, sum_pair hsu] at h
  have e1 := h p (-p) p (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  have e2 := h p (-p) (-p) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
  have d1 := h p p p (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have d2 := h p p (-p) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  simp only [hpp, false_and, and_false, ite_false, and_self, ite_true] at e1 e2 d1 d2
  have k1 : Z s (-p) * Z u p - Z s p * Z u (-p) = 0 := by
    apply (mul_eq_zero.1 (?_ : (X u p * Y u (-p)) *
      (Z s (-p) * Z u p - Z s p * Z u (-p)) = 0)).resolve_left (mul_ne_zero xu yu')
    linear_combination Z s (-p) * e1 - Z s p * e2
  have k2 : Z s (-p) = 0 := by linear_combination X u p * Y u p * k1 - Z s (-p) * d1 + Z s p * d2
  rw [T.Zn] at k2
  exact zs (by simpa using k2)

/-- A choice of labels: one sign for a doublet pair, both signs for each other pair. -/
structure Labels (X : Fam) (L : Finset (ZMod 9)) : Prop where
  sub : L ⊆ six
  neg : ∀ p ∈ L, -p ∈ L ↔ (pur X p).card = 0
  cov : ∀ p ∈ six, p ∈ L ∨ -p ∈ L

/-- The pure positions of the labels with doublets. -/
lemma Aligned.dns_iff (A : Aligned X Y Z) {L : Finset (ZMod 9)} (hL : Labels X L) {t : Fin 11} :
    t ∈ dns X ↔ ∀ p ∈ L, t ∉ pur X p := by
  rw [mem_dns]
  refine ⟨fun h p hp => h p (hL.sub hp), fun h p hp => ?_⟩
  rcases hL.cov p hp with h1 | h1
  · exact h p h1
  · have := h _ h1; rwa [pur_neg] at this

/-- Grouped off-diagonal rows vanish outside the dense positions. -/
lemma Aligned.off_zero (A : Aligned X Y Z) {L : Finset (ZMod 9)} (hL : Labels X L) {k l : ZMod 9}
    (hk : k ∈ L) (hl : l ∈ L) (hkl : k ≠ l) {t : Fin 11} (ht : t ∉ dns X) : X t k * Y t l = 0 := by
  rw [A.dns_iff hL] at ht
  push Not at ht
  obtain ⟨p, hp, hpt⟩ := ht
  have hpX := mem_pur.1 hpt
  by_cases k1 : k = p ∨ k = -p
  · have hl' : l ≠ p ∧ l ≠ -p := by
      have hnp : -p ∉ L := fun h => by
        have := (hL.neg p hp).1 h
        rw [card_eq_zero] at this; rw [this] at hpt; simp at hpt
      rcases k1 with rfl | rfl
      · exact ⟨Ne.symm hkl, fun e => hnp (e ▸ hl)⟩
      · exact absurd hk hnp
    rw [(A.pur_all hpX).1 l hl'.1 hl'.2, mul_zero]
  · rw [not_or] at k1
    rw [hpX k k1.1 k1.2, zero_mul]

/-- Grouped off-diagonal sums against the third factor vanish on the dense positions. -/
lemma Aligned.dense_off (A : Aligned X Y Z) {L : Finset (ZMod 9)} (hL : Labels X L) {k l : ZMod 9}
    (hk : k ∈ L) (hl : l ∈ L) (hkl : k ≠ l) (m : ZMod 9) :
    ∑ t ∈ dns X, Z t m * (X t k * Y t l) = 0 := by
  have h := A.tri.tens k l m
  rw [ite_eq_right (fun e => hkl e.1)] at h
  rw [← h]
  refine sum_subset_zero_on_sdiff (subset_univ _) (fun t ht => ?_) fun t _ => by ring
  have := A.off_zero hL hk hl hkl (mem_sdiff.1 ht).2
  rw [this, zero_mul]

/-- The grouped diagonal row of a label pairs only with that label's pair, and not trivially. -/
lemma Aligned.dense_diag (A : Aligned X Y Z) {L : Finset (ZMod 9)} (hL : Labels X L) {p : ZMod 9}
    (hp : p ∈ L) : (∀ m, m ≠ p → m ≠ -p → ∑ t ∈ dns X, Z t m * (X t p * Y t p) = 0) ∧
      ∃ m, (m = p ∨ m = -p) ∧ ∑ t ∈ dns X, Z t m * (X t p * Y t p) ≠ 0 := by
  classical
  have T := A.tri
  have hp6 := hL.sub hp
  have hpp := six_ne_neg p hp6
  -- split off the pure positions of `p`
  have dj : Disjoint (dns X) (pur X p) := by
    rw [disjoint_left]; exact fun t h1 h2 => mem_dns.1 h1 p hp6 h2
  have split : ∀ k l m, (k = p ∨ k = -p) → ∑ t ∈ dns X, X t k * Y t l * Z t m
      + ∑ t ∈ pur X p, X t k * Y t l * Z t m = if k = l ∧ l = m ∧ k ∈ six then 1 else 0 := by
    intro k l m hk
    rw [← T.tens k l m, ← sum_union dj]
    refine sum_subset (subset_univ _) fun t _ ht => ?_
    rw [mem_union, not_or] at ht
    have h1 := ht.1
    rw [mem_dns] at h1
    push Not at h1
    obtain ⟨q, hq, hqt⟩ := h1
    have hpq : ¬ (k = q ∨ k = -q) := by
      intro h
      have : pur X q = pur X p := by
        rcases hk with rfl | rfl <;> rcases h with h | h
        · rw [h]
        · rw [h, pur_neg]
        · rw [← h, pur_neg]
        · rw [neg_injective h]
      rw [this] at hqt; exact ht.2 hqt
    rw [not_or] at hpq
    rw [mem_pur.1 hqt k hpq.1 hpq.2]; ring
  have form : ∀ m, ∑ t ∈ dns X, Z t m * (X t p * Y t p) = ∑ t ∈ dns X, X t p * Y t p * Z t m :=
    fun m => sum_congr rfl fun t _ => by ring
  have hempty : ∀ k l m, (pur X p).card = 0 → ∑ t ∈ pur X p, X t k * Y t l * Z t m = 0 := by
    intro k l m h; rw [card_eq_zero.1 h, sum_empty]
  refine ⟨fun m m1 m2 => ?_, ?_⟩
  · have h := split p p m (Or.inl rfl)
    rw [ite_eq_right (fun e => m1 e.2.1.symm), sum_eq_zero (s := pur X p) fun t ht => by
      rw [(A.pur_all (mem_pur.1 ht)).2 m m1 m2, mul_zero], add_zero] at h
    rw [form, h]
  · by_contra hcon
    push Not at hcon
    rcases A.doublets hp6 with h0 | h2
    · have h := split p p p (Or.inl rfl)
      rw [hempty p p p h0, add_zero, ← form, hcon p (Or.inl rfl)] at h
      simp [hp6] at h
    · obtain ⟨ξ, hξ⟩ := A.propX hp6 h2
      obtain ⟨η, hη⟩ := A.propY hp6 h2
      have nd : ∀ t ∈ dns X, t ∉ pur X p := fun t ht => mem_dns.1 ht p hp6
      have hzero : ∀ k l m, (k = p ∨ k = -p) → (l = p ∨ l = -p) → (m = p ∨ m = -p) →
          ∑ t ∈ dns X, X t k * Y t l * Z t m = 0 := by
        intro k l m hk hl hm
        have h1 := hcon m hm
        obtain ⟨a, ha⟩ : ∃ a, ∀ t ∈ dns X, X t k = a * X t p := by
          rcases hk with rfl | rfl
          · exact ⟨1, fun t _ => by ring⟩
          · exact ⟨ξ, fun t ht => hξ t (nd t ht)⟩
        obtain ⟨b, hb⟩ : ∃ b, ∀ t ∈ dns X, Y t l = b * Y t p := by
          rcases hl with rfl | rfl
          · exact ⟨1, fun t _ => by ring⟩
          · exact ⟨η, fun t ht => hη t (nd t ht)⟩
        have : ∑ t ∈ dns X, X t k * Y t l * Z t m = a * b * ∑ t ∈ dns X, Z t m * (X t p * Y t p) := by
          rw [mul_sum]; exact sum_congr rfl fun t ht => by rw [ha t ht, hb t ht]; ring
        rw [this, h1, mul_zero]
      refine A.pair_diag hp6 h2 fun k l m hk hl hm => ?_
      have h := split k l m hk
      rw [hzero k l m hk hl hm, zero_add] at h
      rw [h]
      have : k ∈ six := by rcases hk with rfl | rfl; exacts [hp6, six_neg _ hp6]
      simp [this]

/-- Dimension of the rows of `NN` supported on the dense positions. -/
lemma Aligned.exists_N0 (A : Aligned X Y Z) {L : Finset (ZMod 9)} (hL : Labels X L) :
    ∃ N : Submodule ℂ (Fin 11 → ℂ), (∀ r, r ∈ N ↔ r ∈ NN Z ∧ ∀ t ∉ dns X, r t = 0) ∧
      finrank ℂ N + (L.filter fun p => (pur X p).card = 2).card ≤ 5 := by
  classical
  have T := A.tri
  set P := L.filter fun p => (pur X p).card = 2 with hP
  let N : Submodule ℂ (Fin 11 → ℂ) :=
    { carrier := {r | r ∈ NN Z ∧ ∀ t ∉ dns X, r t = 0}
      zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
      add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, fun t ht => by
        simp [ha.2 t ht, hb.2 t ht]⟩
      smul_mem' := fun x a ha => ⟨Submodule.smul_mem _ x ha.1, fun t ht => by simp [ha.2 t ht]⟩ }
  refine ⟨N, fun r => Iff.rfl, ?_⟩
  have hex : ∀ p : ZMod 9, ∃ t, p ∈ P → t ∈ pur X p := by
    intro p
    by_cases h : p ∈ P
    · have : 0 < (pur X p).card := by rw [(mem_filter.1 h).2]; norm_num
      obtain ⟨t, ht⟩ := card_pos.1 this
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose τ hτ using hex
  -- evaluation at one pure position per doublet is onto and kills `N`
  let g : NN Z →ₗ[ℂ] (P → ℂ) :=
    { toFun := fun r p => r.1 (τ p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrow : ∀ p ∈ P, ∀ q ∈ P, X (τ q) p * Y (τ q) (-p) ≠ 0 ↔ p = q := by
    intro p hp q hq
    have hq1 := mem_pur.1 (hτ q hq)
    have hq6 := hL.sub (mem_filter.1 hq).1
    constructor
    · intro h
      by_contra hne
      by_cases h1 : p = -q
      · have h2 := (hL.neg q (mem_filter.1 hq).1).1 (h1 ▸ (mem_filter.1 hp).1)
        rw [(mem_filter.1 hq).2] at h2; norm_num at h2
      · exact h (by rw [hq1 p hne h1, zero_mul])
    · rintro rfl
      refine mul_ne_zero (pure_ne T hq1) ?_
      rw [T.Yn]
      simpa using pure_ne A.swap12.tri (A.pur_all hq1).1
  have hsurj : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    refine ⟨∑ p : P, (w p / (X (τ p) p * Y (τ p) (-p))) •
      (⟨_, T.off_mem (six_ne_neg p (hL.sub (mem_filter.1 p.2).1))⟩ : NN Z), ?_⟩
    funext q
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q]
    · change w q / (X (τ q) q * Y (τ q) (-q)) * (X (τ q) q * Y (τ q) (-q)) = w q
      exact div_mul_cancel₀ _ ((hrow q q.2 q q.2).2 rfl)
    · intro p _ hpq
      change w p / _ * (X (τ q) p * Y (τ q) (-p)) = 0
      have : X (τ q) p * Y (τ q) (-(p : ZMod 9)) = 0 := by
        by_contra h; exact hpq (Subtype.ext ((hrow p p.2 q q.2).1 h))
      rw [this, mul_zero]
    · intro h; exact absurd (mem_univ q) h
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hsurj, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_coe, T.finrank_NN] at h1
  have h2 : finrank ℂ N ≤ finrank ℂ (LinearMap.ker g) := by
    let e : N →ₗ[ℂ] LinearMap.ker g :=
      { toFun := fun r => ⟨⟨r.1, r.2.1⟩, by
          rw [LinearMap.mem_ker]
          funext p
          refine r.2.2 _ fun h => ?_
          exact mem_dns.1 h p (hL.sub (mem_filter.1 p.2).1) (hτ p p.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := e) fun a b h => ?_
    exact Subtype.ext (congrArg (fun z => z.1.1) h)
  omega

/-- **The parametrization applies.** -/
theorem Aligned.param (A : Aligned X Y Z) {L : Finset (ZMod 9)} (hL : Labels X L)
    (hc : L.card + (L.filter fun p => (pur X p).card = 2).card = 6) : Param (dns X) L X Y where
  nzX := fun t ht k hk => (A.dense (mem_dns.1 ht) k (hL.sub hk)).1
  nzY := fun t ht k hk => (A.dense (mem_dns.1 ht) k (hL.sub hk)).2.1
  ind := by
    intro w hw p hp
    obtain ⟨-, m, hm, hne⟩ := A.dense_diag hL hp
    have h1 : ∑ t ∈ dns X, Z t m * ∑ k ∈ L, ∑ l ∈ L, w k l * (X t k * Y t l) = 0 :=
      sum_eq_zero fun t ht => by rw [hw t ht, mul_zero]
    have h2 : ∑ t ∈ dns X, Z t m * ∑ k ∈ L, ∑ l ∈ L, w k l * (X t k * Y t l)
        = ∑ k ∈ L, ∑ l ∈ L, w k l * ∑ t ∈ dns X, Z t m * (X t k * Y t l) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
    have h3 : ∀ k ∈ L, ∀ l ∈ L, ¬ (k = p ∧ l = p) →
        w k l * ∑ t ∈ dns X, Z t m * (X t k * Y t l) = 0 := by
      intro k hk l hl hne'
      by_cases hkl : k = l
      · subst hkl
        have hkp : k ≠ p := fun e => hne' ⟨e, e⟩
        by_cases hkn : k = -p
        · -- both signs occur, so there is no doublet and the tensor identity decides
          have h0 := (hL.neg p hp).1 (hkn ▸ hk)
          rcases hm with rfl | rfl
          · -- `m = p`: the row at `-p` pairs to zero, by the tensor identity
            have : ∑ t ∈ dns X, Z t m * (X t k * Y t k) = 0 := by
              have h5 := A.tri.tens k k m
              rw [ite_eq_right (fun e => hkp e.2.1)] at h5
              rw [← h5]
              refine sum_subset_zero_on_sdiff (subset_univ _) (fun t ht => ?_) fun t _ => by ring
              have h6 := (mem_sdiff.1 ht).2
              rw [A.dns_iff hL] at h6
              push Not at h6
              obtain ⟨q, hq, hqt⟩ := h6
              have : k ≠ q ∧ k ≠ -q := by
                have hcq : (pur X q).card ≠ 0 := fun e => by
                  rw [card_eq_zero.1 e] at hqt; simp at hqt
                have hck : (pur X k).card = 0 := by rw [hkn, pur_neg]; exact h0
                refine ⟨fun e => hcq (e ▸ hck), fun e => hcq ?_⟩
                rw [← pur_neg, ← e]; exact hck
              rw [mem_pur.1 hqt k this.1 this.2]; ring
            rw [this, mul_zero]
          · -- `m = -p` with both signs present: impossible, since the row at `p` pairs to zero
            exfalso
            apply hne
            have h5 := A.tri.tens p p (-p)
            rw [ite_eq_right (fun e => six_ne_neg p (hL.sub hp) e.2.1)] at h5
            rw [← h5]
            refine sum_subset_zero_on_sdiff (subset_univ _) (fun t ht => ?_) fun t _ => by ring
            have h6 := (mem_sdiff.1 ht).2
            rw [A.dns_iff hL] at h6
            push Not at h6
            obtain ⟨q, hq, hqt⟩ := h6
            have : p ≠ q ∧ p ≠ -q := by
              have hcq : (pur X q).card ≠ 0 := fun e => by
                rw [card_eq_zero.1 e] at hqt; simp at hqt
              refine ⟨fun e => hcq (e ▸ h0), fun e => hcq ?_⟩
              rw [← pur_neg, ← e]; exact h0
            rw [mem_pur.1 hqt p this.1 this.2]; ring
        · rw [(A.dense_diag hL hk).1 m ?_ ?_, mul_zero]
          · rcases hm with rfl | rfl
            · exact Ne.symm hkp
            · exact Ne.symm hkn
          · rcases hm with rfl | rfl
            · intro e; exact hkn (by rw [e, neg_neg])
            · intro e; exact hkp (neg_injective e).symm
      · rw [A.dense_off hL hk hl hkl m, mul_zero]
    rw [h2, Finset.sum_eq_single p, Finset.sum_eq_single p] at h1
    · exact (mul_eq_zero.1 h1).resolve_right hne
    · exact fun l hl hlp => h3 p hp l hl fun e => hlp e.2
    · exact fun h => absurd hp h
    · exact fun k hk hkp => sum_eq_zero fun l hl => h3 k hk l hl fun e => hkp e.1
    · exact fun h => absurd hp h
  dim := by
    obtain ⟨N, hN, hdim⟩ := A.exists_N0 hL
    refine ⟨N, by omega, fun k hk l hl hkl => ?_⟩
    have : (fun t => if t ∈ dns X then X t k * Y t l else 0) = fun t => X t k * Y t l := by
      funext t
      by_cases ht : t ∈ dns X
      · simp [ht]
      · simp only [ht, ite_false]; exact (A.off_zero hL hk hl hkl ht).symm
    rw [this, hN]
    exact ⟨A.tri.off_mem hkl, fun t ht => A.off_zero hL hk hl hkl ht⟩

end

end MaisO62
