import MaisO62.Connected

/-!
# The equality case of the support inequality

If a connected family is tight for the coordinate `i`, every row that respects all relations
and vanishes where `x a i = 0` is `x a i` times a fixed linear combination of the right factors.
-/

namespace MaisO62

open Finset Module Matrix

variable {K α : Type*} [Field K] [DecidableEq α]

/-- A row respecting all relations of a family is induced by a linear functional. -/
lemma exists_functional {V : Type*} [AddCommGroup V] [Module K V] (G : α → V) (s : Finset α)
    (r : α → K) (h : ∀ d : α → K, ∑ a ∈ s, d a • G a = 0 → ∑ a ∈ s, d a * r a = 0) :
    ∃ ν : V →ₗ[K] K, ∀ a ∈ s, ν (G a) = r a := by
  have hn : ((0, 1) : V × K) ∉ sp K (fun a => (G a, r a)) s := by
    intro hm
    obtain ⟨d, hd⟩ := mem_sp.1 hm
    have h1 := congrArg Prod.fst hd
    have h2 := congrArg Prod.snd hd
    rw [Prod.fst_sum] at h1
    rw [Prod.snd_sum] at h2
    have := h d h1
    exact one_ne_zero (h2.symm.trans this)
  obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_notMem hn
  refine ⟨(-(φ (0, 1))⁻¹) • (φ ∘ₗ LinearMap.inl K V K), fun a ha => ?_⟩
  have h1 : φ (G a, r a) = 0 := hφ (apply_mem_sp (f := fun a => (G a, r a)) ha)
  have h2 : ((G a, r a) : V × K) = (G a, 0) + r a • (0, 1) := by simp
  rw [h2, map_add, map_smul, smul_eq_mul] at h1
  change -(φ (0, 1))⁻¹ * φ (G a, 0) = r a
  rw [eq_neg_of_add_eq_zero_left h1]
  field_simp

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Support lemma, equality case.** -/
theorem Conn.row [Infinite K] {x : α → ι → K} {y : α → κ → K} {s T : Finset α} (i : ι)
    (hs : Conn K (prods x y) s) (hx : ∀ a ∈ s, x a ≠ 0)
    (hT : ∀ a, a ∈ T ↔ a ∈ s ∧ x a i = 0) (hTs : T ≠ s)
    (ht : rk K (prods x y) s ≤ rk K x T + rk K y s) (r : α → K)
    (hrel : ∀ d : α → K, ∑ a ∈ s, d a • prods x y a = 0 → ∑ a ∈ s, d a * r a = 0)
    (hr0 : ∀ a ∈ T, r a = 0) : ∃ z : κ → K, ∀ a ∈ s, r a = x a i * (y a ⬝ᵥ z) := by
  have hTss : T ⊆ s := fun a ha => ((hT a).1 ha).1
  have hsup := hs.support hx (lt_of_le_of_ne hTss hTs)
  let Λ : Matrix ι κ K →ₗ[K] (κ → K) :=
    { toFun := fun M => M i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΛ : ∀ a, Λ (prods x y a) = x a i • y a := fun a => rfl
  have h3 := rk_map_add Λ (prods x y) s
  have h4 : rk K y (s \ T) ≤ rk K (fun a => Λ (prods x y a)) s := by
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    have ha := mem_sdiff.1 (mem_coe.1 ha)
    have hla : x a i ≠ 0 := fun h => ha.2 ((hT a).2 ⟨ha.1, h⟩)
    have : y a = (x a i)⁻¹ • Λ (prods x y a) := by
      rw [hΛ, smul_smul, inv_mul_cancel₀ hla, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (apply_mem_sp (f := fun a => Λ (prods x y a)) ha.1)
  -- the products on `T` fill the kernel of the contraction
  let U := sp K (prods x y) s ⊓ LinearMap.ker Λ
  have hTU : sp K (prods x y) T ≤ U := by
    refine le_inf (sp_mono _ hTss) (Submodule.span_le.2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    change Λ _ = 0
    rw [hΛ, ((hT a).1 (mem_coe.1 ha)).2, zero_smul]
  have hU : finrank K U ≤ finrank K (LinearMap.ker (Λ.domRestrict (sp K (prods x y) s))) := by
    let g : U →ₗ[K] LinearMap.ker (Λ.domRestrict (sp K (prods x y) s)) :=
      { toFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun u v h => ?_
    have := congrArg (fun w => w.1.1) h
    exact Subtype.ext this
  haveI : FiniteDimensional K U := inferInstance
  have hEq : sp K (prods x y) T = U := Submodule.eq_of_le_of_finrank_le hTU (by
    change _ ≤ rk K (prods x y) T
    omega)
  obtain ⟨ν, hν⟩ := exists_functional (fun a => x a i • y a) s r (by
    intro d hd
    have hm : ∑ a ∈ s, d a • prods x y a ∈ U := by
      refine ⟨sum_mem_sp _ _ _, ?_⟩
      change Λ _ = 0
      rw [map_sum, ← hd]
      exact sum_congr rfl fun a _ => by rw [map_smul, hΛ]
    rw [← hEq] at hm
    obtain ⟨e, he⟩ := mem_sp.1 hm
    have e1 : ∀ {W : Type _} [AddCommGroup W] [Module K W] (f : α → W),
        ∑ a ∈ s, (if a ∈ T then e a else 0) • f a = ∑ a ∈ T, e a • f a := by
      intro W _ _ f
      simp only [ite_smul, zero_smul]
      rw [sum_ite_mem, inter_eq_right.2 hTss]
    have h0 := hrel (fun a => d a - if a ∈ T then e a else 0) (by
      simp only [sub_smul, sum_sub_distrib]
      rw [e1, he, sub_self])
    simp only [sub_mul, sum_sub_distrib] at h0
    rw [sub_eq_zero.1 h0]
    exact sum_eq_zero fun a _ => by
      by_cases h : a ∈ T
      · rw [hr0 a h, mul_zero]
      · simp [h])
  refine ⟨fun l => ν (Pi.single l 1), fun a ha => ?_⟩
  rw [← hν a ha, map_smul, smul_eq_mul]
  congr 1
  conv_lhs => rw [← univ_sum_single (y a)]
  rw [map_sum, dotProduct]
  refine sum_congr rfl fun l _ => ?_
  have : (Pi.single l (y a l) : κ → K) = y a l • Pi.single l 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]

end MaisO62
