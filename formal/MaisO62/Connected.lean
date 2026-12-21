import Mathlib

/-!
# Connected families of rank-one matrices

A self-contained proof of the two-factor case of Lovitz and Petrov, Theorem 6
(arXiv:2103.15633), over an infinite field. If the relations among nonzero matrices
`x a ⊗ y a` do not split, the span has dimension at least the sum of the two factor
dimensions minus one. The proof gives the stronger inequality `Conn.support`.
-/

namespace MaisO62

open Finset Module Matrix

set_option linter.unusedSectionVars false

section Families

variable {K V W α : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [DecidableEq α]

/-- Span of the members of a family with index in `s`. -/
def sp (K : Type*) {V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → V) (s : Finset α) : Submodule K V := Submodule.span K (f '' s)

/-- Dimension of the span. -/
noncomputable def rk (K : Type*) {V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → V) (s : Finset α) : ℕ := finrank K (sp K f s)

instance (f : α → V) (s : Finset α) : FiniteDimensional K (sp K f s) :=
  FiniteDimensional.span_of_finite K (s.finite_toSet.image f)

lemma mem_sp {f : α → V} {s : Finset α} {v : V} :
    v ∈ sp K f s ↔ ∃ c : α → K, ∑ a ∈ s, c a • f a = v := by
  rw [sp, Submodule.mem_span_image_finset_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun a => if h : a ∈ s then c ⟨a, h⟩ else 0, ?_⟩
    rw [← Finset.sum_coe_sort s]
    exact sum_congr rfl fun a _ => by simp
  · rintro ⟨c, rfl⟩
    exact ⟨fun a => c a, Finset.sum_coe_sort s (fun a => c a • f a)⟩

lemma apply_mem_sp {f : α → V} {s : Finset α} {a : α} (ha : a ∈ s) : f a ∈ sp K f s :=
  Submodule.subset_span ⟨a, ha, rfl⟩

lemma sum_mem_sp (f : α → V) (s : Finset α) (c : α → K) : ∑ a ∈ s, c a • f a ∈ sp K f s :=
  mem_sp.2 ⟨c, rfl⟩

lemma sp_mono (f : α → V) {s t : Finset α} (h : s ⊆ t) : sp K f s ≤ sp K f t :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

lemma rk_mono (f : α → V) {s t : Finset α} (h : s ⊆ t) : rk K f s ≤ rk K f t :=
  Submodule.finrank_mono (sp_mono f h)

lemma sp_union (f : α → V) (s t : Finset α) : sp K f (s ∪ t) = sp K f s ⊔ sp K f t := by
  simp [sp, Set.image_union, Submodule.span_union]

lemma sp_map (g : V →ₗ[K] W) (f : α → V) (s : Finset α) :
    (sp K f s).map g = sp K (fun a => g (f a)) s := by
  simp only [sp, Submodule.map_span, Set.image_image]

lemma rk_union_le (f : α → V) (s t : Finset α) : rk K f (s ∪ t) ≤ rk K f s + rk K f t := by
  unfold rk; rw [sp_union]; exact Submodule.finrank_add_le_finrank_add_finrank _ _

lemma rk_empty (f : α → V) : rk K f ∅ = 0 := by
  unfold rk sp; rw [coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot]

lemma rk_pos {f : α → V} {s : Finset α} {a : α} (ha : a ∈ s) (h : f a ≠ 0) : 1 ≤ rk K f s := by
  have : Nontrivial (sp K f s) := ⟨⟨⟨f a, apply_mem_sp ha⟩, 0, by simpa [Subtype.ext_iff]⟩⟩
  exact Module.finrank_pos

lemma rk_biUnion_le (f : α → V) (P : Finset (Finset α)) :
    rk K f (P.biUnion id) ≤ ∑ q ∈ P, rk K f q := by
  induction P using Finset.induction_on with
  | empty => simp [rk_empty]
  | insert q P hq ih =>
    rw [biUnion_insert, sum_insert hq]
    exact (rk_union_le _ _ _).trans (Nat.add_le_add_left ih _)

/-- Rank and nullity restricted to a span. -/
lemma rk_map_add (g : V →ₗ[K] W) (f : α → V) (s : Finset α) :
    rk K (fun a => g (f a)) s + finrank K (LinearMap.ker (g.domRestrict (sp K f s)))
      = rk K f s := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict (sp K f s))
  have e : LinearMap.range (g.domRestrict (sp K f s)) = sp K (fun a => g (f a)) s := by
    rw [LinearMap.range_domRestrict, sp_map]
  rw [e] at h; exact h

lemma rk_map_le (g : V →ₗ[K] W) (f : α → V) (s : Finset α) :
    rk K (fun a => g (f a)) s ≤ rk K f s := by
  have := rk_map_add g f s; omega

/-- A nonzero vector of the span killed by `g` lowers the rank. -/
lemma rk_map_lt (g : V →ₗ[K] W) (f : α → V) (s : Finset α) {v : V} (hv : v ∈ sp K f s)
    (h0 : v ≠ 0) (hg : g v = 0) : rk K (fun a => g (f a)) s + 1 ≤ rk K f s := by
  have h := rk_map_add g f s
  have : Nontrivial (LinearMap.ker (g.domRestrict (sp K f s))) :=
    ⟨⟨⟨⟨v, hv⟩, by simpa using hg⟩, 0, by simpa [Subtype.ext_iff] using h0⟩⟩
  have := Module.finrank_pos (R := K) (M := LinearMap.ker (g.domRestrict (sp K f s)))
  omega

/-- Quotienting by a finite-dimensional space `B` loses at most `dim B`. -/
lemma rk_le_quot (B : Submodule K V) [FiniteDimensional K B] (f : α → V) (s : Finset α) :
    rk K f s ≤ rk K (fun a => B.mkQ (f a)) s + finrank K B := by
  have h := rk_map_add B.mkQ f s
  have : finrank K (LinearMap.ker (B.mkQ.domRestrict (sp K f s))) ≤ finrank K B := by
    let g : LinearMap.ker (B.mkQ.domRestrict (sp K f s)) →ₗ[K] B :=
      { toFun := fun v => ⟨v.1.1, (Submodule.Quotient.mk_eq_zero B).1 (LinearMap.mem_ker.1 v.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
    intro u v h
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun w : B => (w : V)) h
  omega

/-- The relations on the family restricted to `s` do not split. -/
def Conn (K : Type*) {V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : α → V) (s : Finset α) : Prop :=
  s.Nonempty ∧ ∀ A ⊆ s, A.Nonempty → A ≠ s →
    ∃ c : α → K, ∑ a ∈ s, c a • F a = 0 ∧ ∑ a ∈ A, c a • F a ≠ 0

/-- If every relation splits along `A`, ranks add. -/
lemma rk_split (F : α → V) {s A : Finset α} (hA : A ⊆ s)
    (h : ∀ c : α → K, ∑ a ∈ s, c a • F a = 0 → ∑ a ∈ A, c a • F a = 0) :
    rk K F A + rk K F (s \ A) = rk K F s := by
  have hd : sp K F A ⊓ sp K F (s \ A) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨h1, h2⟩
    obtain ⟨c, rfl⟩ := mem_sp.1 h1
    obtain ⟨d, hd⟩ := mem_sp.1 h2
    have e1 : ∑ a ∈ A, (if a ∈ A then c a else -d a) • F a = ∑ a ∈ A, c a • F a :=
      sum_congr rfl fun a ha => by simp [ha]
    have e2 : ∑ a ∈ s \ A, (if a ∈ A then c a else -d a) • F a = -∑ a ∈ s \ A, d a • F a := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun a ha => by simp [(mem_sdiff.1 ha).2]
    have := h (fun a => if a ∈ A then c a else -d a) (by
      rw [← sum_sdiff hA, e1, e2, hd]; simp)
    rw [e1] at this
    simp [this]
  have := Submodule.finrank_sup_add_finrank_inf_eq (sp K F A) (sp K F (s \ A))
  rw [hd, finrank_bot, ← sp_union, union_sdiff_of_subset hA] at this
  exact this.symm

/-- Every finite family is a disjoint union of connected families with additive rank. -/
lemma exists_decomp (F : α → V) (s : Finset α) :
    ∃ P : Finset (Finset α), (∀ q ∈ P, Conn K F q) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧
      P.biUnion id = s ∧ ∑ q ∈ P, rk K F q = rk K F s ∧
      ∀ c : α → K, ∑ a ∈ s, c a • F a = 0 → ∀ q ∈ P, ∑ a ∈ q, c a • F a = 0 := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp, by simp [rk_empty], by simp⟩
  by_cases hc : Conn K F s
  · exact ⟨{s}, by simpa, by simp, by simp, by simp, by simp⟩
  · simp only [Conn, not_and, not_forall, not_exists, not_not] at hc
    obtain ⟨A, hA, hAne, hAs, h⟩ := hc hne
    have h1 : A ⊂ s := lt_of_le_of_ne hA hAs
    have h2 : s \ A ⊂ s := sdiff_ssubset hA hAne
    obtain ⟨P, p1, p2, p3, p4, p5⟩ := ih A h1
    obtain ⟨Q, q1, q2, q3, q4, q5⟩ := ih _ h2
    have cross : ∀ p ∈ P, ∀ q ∈ Q, Disjoint p q := by
      intro p hp q hq
      have hp' : p ⊆ A := p3 ▸ subset_biUnion_of_mem id hp
      have hq' : q ⊆ s \ A := q3 ▸ subset_biUnion_of_mem id hq
      exact disjoint_of_subset_left hp' (disjoint_of_subset_right hq' disjoint_sdiff)
    have hPQ : Disjoint P Q := by
      rw [disjoint_left]
      intro p hp hq
      have := cross p hp p hq
      rw [disjoint_self] at this
      exact (p1 p hp).1.ne_empty this
    refine ⟨P ∪ Q, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases mem_union.1 hq with hq | hq
      exacts [p1 q hq, q1 q hq]
    · intro p hp q hq hpq
      rcases mem_union.1 (mem_coe.1 hp) with hp | hp <;>
        rcases mem_union.1 (mem_coe.1 hq) with hq | hq
      · exact p2 hp hq hpq
      · exact cross p hp q hq
      · exact (cross q hq p hp).symm
      · exact q2 hp hq hpq
    · rw [union_biUnion, p3, q3, union_sdiff_of_subset hA]
    · rw [sum_union hPQ, p4, q4]
      exact rk_split F hA fun c hc => by simpa using h c hc
    · intro c hc q hq
      have hA0 := h c hc
      rcases mem_union.1 hq with hq | hq
      · exact p5 c hA0 q hq
      · refine q5 c ?_ q hq
        have := sum_sdiff (f := fun a => c a • F a) hA
        rw [hc, hA0, add_zero] at this
        exact this

/-- One relation that is nonzero on every member of a list of proper nonempty subsets. -/
lemma Conn.generic [Infinite K] {F : α → V} {s : Finset α} (h : Conn K F s)
    (P : Finset (Finset α)) (hP : ∀ q ∈ P, q ⊆ s ∧ q.Nonempty ∧ q ≠ s) :
    ∃ c : α → K, ∑ a ∈ s, c a • F a = 0 ∧ ∀ q ∈ P, ∑ a ∈ q, c a • F a ≠ 0 := by
  let L (q : Finset α) : (α → K) →ₗ[K] V := ∑ a ∈ q, (LinearMap.proj a).smulRight (F a)
  have hL : ∀ q c, L q c = ∑ a ∈ q, c a • F a := by intro q c; simp [L]
  let R := LinearMap.ker (L s)
  classical
  let Z : P → Subspace K R := fun q => LinearMap.ker ((L q.1).domRestrict R)
  by_contra hcon
  push Not at hcon
  have hcov : ⋃ q, (Z q : Set R) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro c
    obtain ⟨q, hq, h0⟩ := hcon c.1 (by rw [← hL]; exact c.2)
    refine Set.mem_iUnion.2 ⟨⟨q, hq⟩, ?_⟩
    change (L q).domRestrict R c = 0
    rw [LinearMap.domRestrict_apply, hL, h0]
  obtain ⟨q, hq⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  obtain ⟨h1, h2, h3⟩ := hP q.1 q.2
  obtain ⟨c, hc, hc'⟩ := h.2 _ h1 h2 h3
  have : (⟨c, by change L s c = 0; rw [hL, hc]⟩ : R) ∈ Z q := by rw [hq]; trivial
  apply hc'
  rw [← hL]
  exact this

end Families

section Products

variable {K α ι κ : Type*} [Field K] [DecidableEq α] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- The family of rank-one matrices. -/
def prods (x : α → ι → K) (y : α → κ → K) : α → Matrix ι κ K :=
  fun a => vecMulVec (x a) (y a)

set_option maxHeartbeats 2000000 in
/-- The support inequality, assuming the connected bound for the pieces of `T`. -/
lemma Conn.support_aux [Infinite K] {x : α → ι → K} {y : α → κ → K} {s T : Finset α}
    (hs : Conn K (prods x y) s) (hT : T ⊂ s)
    (ih : ∀ q ⊆ T, Conn K (prods x y) q → rk K x q + rk K y q ≤ rk K (prods x y) q + 1) :
    rk K x T + rk K y s ≤ rk K (prods x y) T + rk K y (s \ T) := by
  obtain ⟨P, p1, p2, p3, p4, -⟩ := exists_decomp (K := K) (prods x y) T
  have hsub : ∀ q ∈ P, q ⊆ T := fun q hq => p3 ▸ subset_biUnion_of_mem id hq
  obtain ⟨c, hc, hcP⟩ := hs.generic P fun q hq =>
    ⟨(hsub q hq).trans hT.1, (p1 q hq).1, fun e => hT.2 (e ▸ hsub q hq)⟩
  -- column vectors
  have hz : ∀ q : P, ∃ z : κ → K, ∑ a ∈ q.1, (c a * (y a ⬝ᵥ z)) • x a ≠ 0 := by
    intro q
    by_contra hcon
    push Not at hcon
    apply hcP q.1 q.2
    ext i j
    have := congrFun (hcon (Pi.single j 1)) i
    simpa [Finset.sum_apply, Matrix.sum_apply, prods, vecMulVec_apply, mul_comm,
      mul_left_comm, mul_assoc] using this
  choose z hz using hz
  let cv : P → ι → K := fun q => ∑ a ∈ q.1, (c a * (y a ⬝ᵥ z q)) • x a
  have hcv : ∀ q, cv q ∈ sp K x q.1 := fun q => sum_mem_sp x q.1 _
  let C : Submodule K (ι → K) := Submodule.span K (Set.range cv)
  have : FiniteDimensional K C := inferInstance
  -- first count
  have count1 : rk K x T + P.card ≤ finrank K C + ∑ q ∈ P, rk K x q := by
    have h1 := rk_le_quot C x T
    have h2 : rk K (fun a => C.mkQ (x a)) T ≤ ∑ q ∈ P, rk K (fun a => C.mkQ (x a)) q := by
      conv_lhs => rw [← p3]
      exact rk_biUnion_le _ _
    have h3 : ∑ q ∈ P, (rk K (fun a => C.mkQ (x a)) q + 1) ≤ ∑ q ∈ P, rk K x q := by
      refine sum_le_sum fun q hq => ?_
      refine rk_map_lt C.mkQ x q (hcv ⟨q, hq⟩) (hz ⟨q, hq⟩) ?_
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨_, rfl⟩
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h3
    omega
  -- second count
  let B := sp K y (s \ T)
  let Ps : (∀ q : P, sp K y q.1) →ₗ[K] ((κ → K) ⧸ B) :=
    ∑ q : P, (B.mkQ ∘ₗ (sp K y q.1).subtype) ∘ₗ LinearMap.proj q
  have hPs : ∀ v, Ps v = B.mkQ (∑ q : P, (v q : κ → K)) := by
    intro v; simp [Ps, LinearMap.sum_apply, map_sum]
  let Th : (ι → K) →ₗ[K] (∀ q : P, sp K y q.1) :=
    LinearMap.pi fun q =>
      { toFun := fun f => ⟨∑ a ∈ q.1, (c a * (f ⬝ᵥ x a)) • y a, sum_mem_sp y q.1 _⟩
        map_add' := fun f g => by
          apply Subtype.ext
          simp [add_dotProduct, mul_add, add_smul, sum_add_distrib]
        map_smul' := fun r f => by
          apply Subtype.ext
          simp [smul_dotProduct, smul_sum, smul_smul, mul_left_comm] }
  have hTh : ∀ f q, ((Th f q : sp K y q.1) : κ → K) = ∑ a ∈ q.1, (c a * (f ⬝ᵥ x a)) • y a :=
    fun _ _ => rfl
  have hle : LinearMap.range Th ≤ LinearMap.ker Ps := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker, hPs, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have e1 : ∑ q : P, ((Th f q : sp K y q.1) : κ → K) = ∑ a ∈ T, (c a * (f ⬝ᵥ x a)) • y a := by
      simp only [hTh]
      rw [Finset.sum_coe_sort P (fun q => ∑ a ∈ q, (c a * (f ⬝ᵥ x a)) • y a)]
      conv_rhs => rw [← p3]
      exact (sum_biUnion p2).symm
    have e2 : ∑ a ∈ s, (c a * (f ⬝ᵥ x a)) • y a = 0 := by
      have := congrArg (fun M => f ᵥ* M) hc
      simp only [prods, Matrix.vecMul_zero] at this
      rw [← this]
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct,
        Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
    rw [e1]
    have e3 := sum_sdiff (f := fun a => (c a * (f ⬝ᵥ x a)) • y a) hT.1
    rw [e2] at e3
    rw [eq_neg_of_add_eq_zero_right e3]
    exact B.neg_mem (sum_mem_sp y _ _)
  have hker := Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker Ps
  rw [finrank_pi_fintype] at hrn
  have hsumb : ∑ q : P, finrank K (sp K y q.1) = ∑ q ∈ P, rk K y q :=
    Finset.sum_coe_sort P (fun q => rk K y q)
  rw [hsumb] at hrn
  have hrange : rk K (fun a => B.mkQ (y a)) s ≤ finrank K (LinearMap.range Ps) := by
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    by_cases haT : a ∈ T
    · obtain ⟨q, hq, haq⟩ := mem_biUnion.1 (p3.symm ▸ haT)
      classical
      refine ⟨Pi.single ⟨q, hq⟩ ⟨y a, apply_mem_sp haq⟩, ?_⟩
      rw [hPs]
      congr 1
      rw [Finset.sum_eq_single (⟨q, hq⟩ : P)]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    · have : B.mkQ (y a) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact apply_mem_sp (mem_sdiff.2 ⟨ha, haT⟩)
      simp only [this]
      exact Submodule.zero_mem _
  have hq := rk_le_quot B y s
  -- rank of `Th`
  have hrkTh : finrank K C ≤ finrank K (LinearMap.range Th) := by
    let Z : (∀ q : P, sp K y q.1) →ₗ[K] (P → K) :=
      LinearMap.pi fun q =>
        { toFun := fun v => (v q : κ → K) ⬝ᵥ z q
          map_add' := fun u v => by simp [add_dotProduct]
          map_smul' := fun r v => by simp [smul_dotProduct] }
    have hZ : Z ∘ₗ Th = (Matrix.of cv).mulVecLin := by
      apply LinearMap.ext; intro f; funext q
      change (∑ a ∈ q.1, (c a * (f ⬝ᵥ x a)) • y a) ⬝ᵥ z q = cv q ⬝ᵥ f
      simp only [cv, sum_dotProduct, smul_dotProduct, smul_eq_mul]
      exact sum_congr rfl fun a _ => by rw [dotProduct_comm f]; ring
    have h1 : finrank K C = (Matrix.of cv).rank := by
      exact Matrix.finrank_span_range_row (Matrix.of cv)
    rw [h1, ← Matrix.finrank_range_mulVecLin, ← hZ, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have hblocks : ∑ q ∈ P, (rk K x q + rk K y q) ≤ ∑ q ∈ P, (rk K (prods x y) q + 1) :=
    sum_le_sum fun q hq => ih q (hsub q hq) (p1 q hq)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, p4] at hblocks
  change _ ≤ _ + finrank K B
  omega

/-- Subfamilies realise every smaller rank. -/
lemma exists_rk_eq {V : Type*} [AddCommGroup V] [Module K V] (f : α → V) (s : Finset α) :
    ∀ k ≤ rk K f s, ∃ t ⊆ s, rk K f t = k := by
  induction s using Finset.induction_on with
  | empty => intro k hk; exact ⟨∅, by simp, by rw [rk_empty] at *; omega⟩
  | insert a s _ ih =>
    intro k hk
    by_cases h : k ≤ rk K f s
    · obtain ⟨t, ht, h⟩ := ih k h
      exact ⟨t, ht.trans (subset_insert _ _), h⟩
    · refine ⟨_, Subset.rfl, ?_⟩
      have h1 := rk_union_le (K := K) f {a} s
      have h2 : rk K f {a} ≤ 1 := by
        have := finrank_span_finset_le_card (R := K) ({f a} : Finset V)
        rw [card_singleton, coe_singleton] at this
        unfold rk sp
        rw [coe_singleton, Set.image_singleton]
        exact this
      rw [← insert_eq] at h1
      omega

/-- **Connected bound.** Two-factor case of Lovitz and Petrov, Theorem 6. -/
theorem Conn.bound [Infinite K] {x : α → ι → K} {y : α → κ → K} (s : Finset α)
    (hs : Conn K (prods x y) s) (hx : ∀ a ∈ s, x a ≠ 0) :
    rk K x s + rk K y s ≤ rk K (prods x y) s + 1 := by
  induction s using Finset.strongInduction with
  | H s ih =>
  obtain ⟨a, ha⟩ := hs.1
  have hpos := rk_pos (K := K) ha (hx a ha)
  obtain ⟨t, hts, ht⟩ := exists_rk_eq (K := K) x s (rk K x s - 1) (by omega)
  have : ∃ a ∈ s, x a ∉ sp K x t := by
    by_contra hcon
    push Not at hcon
    have : sp K x s ≤ sp K x t := Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact hcon a ha)
    have := Submodule.finrank_mono this
    unfold rk at *
    omega
  obtain ⟨a₀, ha₀, h₀⟩ := this
  obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_notMem h₀
  classical
  let T := s.filter fun a => l (x a) = 0
  have hT : T ⊂ s := by
    refine (filter_ssubset).2 ⟨a₀, ha₀, hl0⟩
  have htT : t ⊆ T := fun a h => mem_filter.2 ⟨hts h, hl (apply_mem_sp h)⟩
  have h1 := hs.support_aux hT fun q hq hqc =>
    ih q (lt_of_le_of_lt hq hT) hqc fun a h => hx a (hT.1 (hq h))
  have h2 := rk_mono (K := K) x htT
  -- contraction by `l`
  let Λ : Matrix ι κ K →ₗ[K] (κ → K) :=
    { toFun := fun M j => l fun i => M i j
      map_add' := fun M N => by ext j; exact map_add l _ _
      map_smul' := fun r M => by ext j; exact map_smul l r _ }
  have hΛ : ∀ a, Λ (prods x y a) = l (x a) • y a := by
    intro a; ext j
    change l (fun i => x a i * y a j) = _
    have : (fun i => x a i * y a j) = y a j • x a := by ext i; simp [mul_comm]
    rw [this, map_smul]; simp [mul_comm]
  have h3 := rk_map_add Λ (prods x y) s
  have h4 : rk K y (s \ T) ≤ rk K (fun a => Λ (prods x y a)) s := by
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    have ha := mem_sdiff.1 (mem_coe.1 ha)
    have hla : l (x a) ≠ 0 := fun h => ha.2 (mem_filter.2 ⟨ha.1, h⟩)
    have : y a = (l (x a))⁻¹ • Λ (prods x y a) := by
      rw [hΛ, smul_smul, inv_mul_cancel₀ hla, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (apply_mem_sp (f := fun a => Λ (prods x y a)) ha.1)
  have h5 : rk K (prods x y) T ≤
      finrank K (LinearMap.ker (Λ.domRestrict (sp K (prods x y) s))) := by
    let g : sp K (prods x y) T →ₗ[K] LinearMap.ker (Λ.domRestrict (sp K (prods x y) s)) :=
      LinearMap.codRestrict _ (Submodule.inclusion (sp_mono _ hT.1)) (by
        rintro ⟨M, hM⟩
        have : sp K (prods x y) T ≤ LinearMap.ker Λ := Submodule.span_le.2 (by
          rintro _ ⟨a, ha, rfl⟩
          change Λ _ = 0
          rw [hΛ, (mem_filter.1 (mem_coe.1 ha)).2, zero_smul])
        exact this hM)
    refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
    intro u v h
    have := congrArg (fun w => w.1.1) h
    exact Subtype.ext this
  omega

/-- **Support inequality.** For a connected family and any proper subset `T`, the products
on `T` have rank at least `rk x T + rk y s - rk y (s \ T)`. -/
theorem Conn.support [Infinite K] {x : α → ι → K} {y : α → κ → K} {s T : Finset α}
    (hs : Conn K (prods x y) s) (hx : ∀ a ∈ s, x a ≠ 0) (hT : T ⊂ s) :
    rk K x T + rk K y s ≤ rk K (prods x y) T + rk K y (s \ T) :=
  hs.support_aux hT fun q hq hc => hc.bound q fun a h => hx a (hT.1 (hq h))

end Products

end MaisO62
