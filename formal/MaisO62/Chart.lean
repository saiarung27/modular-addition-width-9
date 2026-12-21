import MaisO62.Apply

/-!
# The explicit chart: real nodes, common poles, real scales
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

local notation "conj" => starRingEnd ℂ

variable {X Y Z : Fam} {D : Finset (Fin 11)} {L : Finset (ZMod 9)}

/-- No two labels give proportional rows. -/
lemma Param.nprop (P : Param D L X Y) {a d : ZMod 9} (ha : a ∈ L) (hd : d ∈ L) (had : a ≠ d)
    (p q : ℂ) (h : ∀ t ∈ D, p * X t a + q * X t d = 0) : p = 0 := by
  have := P.indX (fun k l => if l = a then (if k = a then p else if k = d then q else 0) else 0) (by
    intro t ht
    have h1 : ∀ k ∈ L, ∑ l ∈ L, (if l = a then (if k = a then p else if k = d then q else 0)
        else 0) * (X t k * X t l)
        = (if k = a then p * (X t a * X t a) else 0) + (if k = d then q * (X t d * X t a) else 0) := by
      intro k _
      simp only [ite_mul, zero_mul, sum_ite_eq', ha, ite_true]
      by_cases p1 : k = a
      · subst p1; simp [had]
      · by_cases p2 : k = d
        · subst p2; simp [p1]
        · simp [p1, p2]
    rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [ha, hd, ite_true]
    linear_combination X t a * h t ht) a ha
  simpa using this

/-- Expansion of a row of a small space containing the off-diagonal rows. -/
lemma Param.expand (P : Param D L X Y) {N : Submodule ℂ (Fin 11 → ℂ)}
    (hN : finrank ℂ N + 1 ≤ L.card)
    (hmem : ∀ k ∈ L, ∀ l ∈ L, k ≠ l → (fun t => if t ∈ D then X t k * Y t l else 0) ∈ N)
    {b : ZMod 9} (hb : b ∈ L) {r : Fin 11 → ℂ} (hr : r ∈ N) :
    ∃ m : ZMod 9 → ℂ, ∀ t ∈ D, r t = ∑ j ∈ L.erase b, m j * (X t j * Y t b) := by
  let F : ZMod 9 → Fin 11 → ℂ := fun j t => if t ∈ D then X t j * Y t b else 0
  have hF : ∀ j ∈ L.erase b, F j ∈ N := fun j hj =>
    hmem j (mem_erase.1 hj).2 b hb (mem_erase.1 hj).1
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
  rw [← hsp] at hr
  have h5 : Set.range (fun j : L.erase b => F j) = F '' (L.erase b : Finset (ZMod 9)) := by
    ext v; constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  rw [h5] at hr
  obtain ⟨m, hm⟩ := mem_sp.1 hr
  refine ⟨m, fun t ht => ?_⟩
  have := congrFun hm t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F, ht, ite_true] at this
  exact this.symm

/-- Two functions on `D` are independent over `ℂ`. -/
def Ind2 (D : Finset (Fin 11)) (u v : Fin 11 → ℂ) : Prop :=
  ∀ p q : ℂ, (∀ t ∈ D, p * u t + q * v t = 0) → p = 0 ∧ q = 0

/-- If two functions are independent, two of the four real and imaginary parts are independent
and both functions are combinations of them, provided the span is closed under conjugation. -/
lemma real_basis {u v : Fin 11 → ℂ} (h : Ind2 D u v)
    (hu : ∃ p q : ℂ, ∀ t ∈ D, conj (u t) = p * u t + q * v t)
    (hv : ∃ p q : ℂ, ∀ t ∈ D, conj (v t) = p * u t + q * v t) :
    ∃ P Q : Fin 11 → ℝ, Ind2 D (fun t => (P t : ℂ)) (fun t => (Q t : ℂ)) ∧
      (∃ p q : ℂ, ∀ t ∈ D, u t = p * P t + q * Q t) ∧
      (∃ p q : ℂ, ∀ t ∈ D, v t = p * P t + q * Q t) := by
  -- a real function in the span with coordinates `(p, q)`
  have real_of : ∀ p q : ℂ, (∃ F : Fin 11 → ℝ, ∀ t ∈ D, (F t : ℂ) = p * u t + q * v t) →
      ∀ p' q' : ℂ, (∃ F : Fin 11 → ℝ, ∀ t ∈ D, (F t : ℂ) = p' * u t + q' * v t) →
      p * q' - q * p' ≠ 0 → ∃ P Q : Fin 11 → ℝ, Ind2 D (fun t => (P t : ℂ)) (fun t => (Q t : ℂ)) ∧
      (∃ p q : ℂ, ∀ t ∈ D, u t = p * P t + q * Q t) ∧
      (∃ p q : ℂ, ∀ t ∈ D, v t = p * P t + q * Q t) := by
    rintro p q ⟨F, hF⟩ p' q' ⟨G, hG⟩ hd
    refine ⟨F, G, fun x y hxy => ?_, ⟨q' / (p * q' - q * p'), -q / (p * q' - q * p'), fun t ht => ?_⟩,
      ⟨-p' / (p * q' - q * p'), p / (p * q' - q * p'), fun t ht => ?_⟩⟩
    · obtain ⟨h1, h2⟩ := h (x * p + y * p') (x * q + y * q') fun t ht => by
        have := hxy t ht
        simp only [hF t ht, hG t ht] at this
        linear_combination this
      constructor
      · apply (mul_eq_zero.1 (?_ : (p * q' - q * p') * x = 0)).resolve_left hd
        linear_combination q' * h1 - p' * h2
      · apply (mul_eq_zero.1 (?_ : (p * q' - q * p') * y = 0)).resolve_left hd
        linear_combination p * h2 - q * h1
    · rw [hF t ht, hG t ht, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring
    · rw [hF t ht, hG t ht, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring
  obtain ⟨p1, q1, h1⟩ := hu
  obtain ⟨p2, q2, h2⟩ := hv
  -- the four real functions
  have r1 : ∃ F : Fin 11 → ℝ, ∀ t ∈ D, (F t : ℂ) = (1 + p1) * u t + q1 * v t :=
    ⟨fun t => 2 * (u t).re, fun t ht => by
      have := Complex.add_conj (u t); rw [h1 t ht] at this; push_cast; push_cast at this
      linear_combination -this⟩
  have r2 : ∃ F : Fin 11 → ℝ, ∀ t ∈ D, (F t : ℂ) =
      (Complex.I * (1 - p1)) * u t + (-(Complex.I * q1)) * v t :=
    ⟨fun t => -2 * (u t).im, fun t ht => by
      have := Complex.sub_conj (u t); rw [h1 t ht] at this; push_cast; push_cast at this
      linear_combination (-Complex.I) * this - 2 * (u t).im * Complex.I_sq⟩
  have r3 : ∃ F : Fin 11 → ℝ, ∀ t ∈ D, (F t : ℂ) = p2 * u t + (1 + q2) * v t :=
    ⟨fun t => 2 * (v t).re, fun t ht => by
      have := Complex.add_conj (v t); rw [h2 t ht] at this; push_cast; push_cast at this
      linear_combination -this⟩
  have r4 : ∃ F : Fin 11 → ℝ, ∀ t ∈ D, (F t : ℂ) =
      (-(Complex.I * p2)) * u t + (Complex.I * (1 - q2)) * v t :=
    ⟨fun t => -2 * (v t).im, fun t ht => by
      have := Complex.sub_conj (v t); rw [h2 t ht] at this; push_cast; push_cast at this
      linear_combination (-Complex.I) * this - 2 * (v t).im * Complex.I_sq⟩
  by_contra hno
  have k12 := not_not.1 fun e => hno (real_of _ _ r1 _ _ r2 e)
  have k13 := not_not.1 fun e => hno (real_of _ _ r1 _ _ r3 e)
  have k14 := not_not.1 fun e => hno (real_of _ _ r1 _ _ r4 e)
  have k23 := not_not.1 fun e => hno (real_of _ _ r2 _ _ r3 e)
  have k24 := not_not.1 fun e => hno (real_of _ _ r2 _ _ r4 e)
  have I2 := Complex.I_sq
  have I0 := Complex.I_ne_zero
  have e4 : (1 + p1) * (1 - q2) + q1 * p2 = 0 := by
    apply mul_left_cancel₀ I0; linear_combination k14
  have e3 : (1 - p1) * (1 + q2) + q1 * p2 = 0 := by
    apply mul_left_cancel₀ I0; linear_combination k23
  have e5 : (1 - p1) * (1 - q2) - q1 * p2 = 0 := by linear_combination -k24 + ((1 - p1) * (1 - q2) - q1 * p2) * I2
  have : (4 : ℂ) = 0 := by linear_combination k13 + e4 + e3 + e5
  norm_num at this

/-- Avoiding finitely many real parameters. -/
lemma exists_param (D : Finset (Fin 11)) (L : Finset (ZMod 9)) (P Q : Fin 11 → ℝ) (c d : ZMod 9 → ℂ)
    (h1 : ∀ t ∈ D, ¬ (P t = 0 ∧ Q t = 0)) (h2 : ∀ l ∈ L, ¬ (c l = 0 ∧ d l = 0)) :
    ∃ y : ℝ, (∀ t ∈ D, Q t + y * P t ≠ 0) ∧ ∀ l ∈ L, c l - d l * y ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
    (D.image (fun t => -Q t / P t) ∪ L.image fun l => (c l / d l).re)
  rw [mem_union, not_or, mem_image, mem_image] at hy
  refine ⟨y, fun t ht e => ?_, fun l hl e => ?_⟩
  · by_cases hP : P t = 0
    · rw [hP, mul_zero, add_zero] at e; exact h1 t ht ⟨hP, e⟩
    · exact hy.1 ⟨t, ht, by field_simp; linarith⟩
  · by_cases hd : d l = 0
    · rw [hd, zero_mul, sub_zero] at e; exact h2 l hl ⟨e, hd⟩
    · refine hy.2 ⟨l, hl, ?_⟩
      have : c l / d l = (y : ℂ) := by field_simp; linear_combination e
      rw [this, Complex.ofReal_re]

/-- How conjugation permutes the labels. -/
structure ConjData (D : Finset (Fin 11)) (L : Finset (ZMod 9)) (X : Fam) (σ : ZMod 9 → ZMod 9)
    (κ : ZMod 9 → ℂ) : Prop where
  mem : ∀ l ∈ L, σ l ∈ L
  nz : ∀ l ∈ L, κ l ≠ 0
  eq : ∀ l ∈ L, ∀ t ∈ D, conj (X t l) = κ l * X t (σ l)

/-- The explicit chart. -/
structure Chart (D : Finset (Fin 11)) (L : Finset (ZMod 9)) (X Y : Fam) (σ : ZMod 9 → ZMod 9)
    (κ κ' : ZMod 9 → ℂ) (s α β : Fin 11 → ℝ) (z a b : ZMod 9 → ℂ) : Prop where
  α0 : ∀ t ∈ D, α t ≠ 0
  β0 : ∀ t ∈ D, β t ≠ 0
  a0 : ∀ l ∈ L, a l ≠ 0
  b0 : ∀ l ∈ L, b l ≠ 0
  sz : ∀ t ∈ D, ∀ l ∈ L, (s t : ℂ) - z l ≠ 0
  zi : ∀ k ∈ L, ∀ l ∈ L, z k = z l → k = l
  zc : ∀ l ∈ L, z (σ l) = conj (z l)
  ac : ∀ l ∈ L, conj (a l) = κ l * a (σ l)
  bc : ∀ l ∈ L, conj (b l) = κ' l * b (σ l)
  hx : ∀ t ∈ D, ∀ l ∈ L, X t l = α t * a l / (s t - z l)
  hy : ∀ t ∈ D, ∀ l ∈ L, Y t l = β t * b l / (s t - z l)

theorem Param.chart (P : Param D L X Y) (h3 : 3 ≤ L.card) {σ : ZMod 9 → ZMod 9} {κ κ' : ZMod 9 → ℂ}
    (cX : ConjData D L X σ κ) (cY : ConjData D L Y σ κ') :
    ∃ s α β z a b, Chart D L X Y σ κ κ' s α β z a b := by
  classical
  obtain ⟨b, hb⟩ : L.Nonempty := card_pos.1 (by omega)
  obtain ⟨k, hk'⟩ : (L.erase b).Nonempty := card_pos.1 (by rw [card_erase_of_mem hb]; omega)
  obtain ⟨hkb, hk⟩ := mem_erase.1 hk'
  let u : ZMod 9 → Fin 11 → ℂ := fun l t => (X t l)⁻¹
  -- all reciprocals lie in the plane of two of them
  have plane : ∀ l ∈ L, ∃ p q : ℂ, ∀ t ∈ D, u l t = p * u b t + q * u k t := by
    intro l hl
    by_cases l1 : l = b
    · exact ⟨1, 0, fun t _ => by rw [l1]; ring⟩
    by_cases l2 : l = k
    · exact ⟨0, 1, fun t _ => by rw [l2]; ring⟩
    obtain ⟨p, q, hp, hq, h⟩ := P.triple hb hk hl (Ne.symm hkb) (Ne.symm l1) (Ne.symm l2)
    refine ⟨p⁻¹, -q / p, fun t ht => ?_⟩
    have n1 := P.nzX t ht b hb
    have n2 := P.nzX t ht k hk
    have n3 := P.nzX t ht l hl
    simp only [u]
    field_simp
    linear_combination -h t ht
  have ind : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Ind2 D (u i) (u j) := by
    intro i hi j hj hij p q h
    have h' : ∀ t ∈ D, q * X t i + p * X t j = 0 := by
      intro t ht
      have n1 := P.nzX t ht i hi
      have n2 := P.nzX t ht j hj
      have := h t ht
      simp only [u] at this
      field_simp at this
      linear_combination this
    exact ⟨P.nprop hj hi (Ne.symm hij) p q fun t ht => by linear_combination h' t ht,
      P.nprop hi hj hij q p h'⟩
  have cu : ∀ l ∈ L, ∀ t ∈ D, conj (u l t) = (κ l)⁻¹ * u (σ l) t := by
    intro l hl t ht
    simp only [u, map_inv₀, cX.eq l hl t ht, mul_inv]
  have cplane : ∀ l ∈ L, ∃ p q : ℂ, ∀ t ∈ D, conj (u l t) = p * u b t + q * u k t := by
    intro l hl
    obtain ⟨p, q, h⟩ := plane _ (cX.mem l hl)
    exact ⟨(κ l)⁻¹ * p, (κ l)⁻¹ * q, fun t ht => by rw [cu l hl t ht, h t ht]; ring⟩
  obtain ⟨F, G, hFG, ⟨p1, q1, h1⟩, ⟨p2, q2, h2⟩⟩ := real_basis (ind b hb k hk (Ne.symm hkb))
    (cplane b hb) (cplane k hk)
  have hex : ∀ l, ∃ c d : ℂ, l ∈ L → ∀ t ∈ D, u l t = c * F t + d * G t := by
    intro l
    by_cases hl : l ∈ L
    · obtain ⟨p, q, h⟩ := plane l hl
      exact ⟨p * p1 + q * p2, p * q1 + q * q2, fun _ t ht => by rw [h t ht, h1 t ht, h2 t ht]; ring⟩
    · exact ⟨0, 0, fun h => absurd h hl⟩
  choose c d hcd using hex
  have un : ∀ l ∈ L, ∀ t ∈ D, u l t ≠ 0 := fun l hl t ht => inv_ne_zero (P.nzX t ht l hl)
  obtain ⟨t0, ht0⟩ : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact one_ne_zero (P.ind (fun _ _ => 1) (by simp [h]) b hb)
  obtain ⟨y, y1, y2⟩ := exists_param D L F G c d
    (fun t ht e => un b hb t ht (by rw [hcd b hb t ht, e.1, e.2]; simp))
    (fun l hl e => un l hl t0 ht0 (by rw [hcd l hl t0 ht0, e.1, e.2]; simp))
  let W : Fin 11 → ℝ := fun t => G t + y * F t
  have hW : ∀ t ∈ D, (W t : ℂ) ≠ 0 := fun t ht => by exact_mod_cast y1 t ht
  let e : ZMod 9 → ℂ := fun l => c l - d l * y
  have he : ∀ l ∈ L, e l ≠ 0 := y2
  let s : Fin 11 → ℝ := fun t => F t / W t
  let z : ZMod 9 → ℂ := fun l => -(d l) / e l
  have us : ∀ l ∈ L, ∀ t ∈ D, u l t = W t * e l * (s t - z l) := by
    intro l hl t ht
    have w := hW t ht
    have e0 := he l hl
    rw [hcd l hl t ht]
    simp only [s, z]
    push_cast
    field_simp
    simp only [W, e]
    push_cast
    ring
  have sz : ∀ t ∈ D, ∀ l ∈ L, (s t : ℂ) - z l ≠ 0 := fun t ht l hl h =>
    un l hl t ht (by rw [us l hl t ht, h, mul_zero])
  have hx : ∀ t ∈ D, ∀ l ∈ L, X t l = ((W t)⁻¹ : ℝ) * (e l)⁻¹ / (s t - z l) := by
    intro t ht l hl
    have h := us l hl t ht
    have : X t l = (u l t)⁻¹ := (inv_inv _).symm
    rw [this, h, mul_inv, mul_inv, div_eq_mul_inv]; push_cast; ring
  -- conjugation of the coefficients
  have cc : ∀ l ∈ L, conj (c l) = (κ l)⁻¹ * c (σ l) ∧ conj (d l) = (κ l)⁻¹ * d (σ l) := by
    intro l hl
    have := hFG (conj (c l) - (κ l)⁻¹ * c (σ l)) (conj (d l) - (κ l)⁻¹ * d (σ l)) (by
      intro t ht
      have h := cu l hl t ht
      rw [hcd l hl t ht, hcd _ (cX.mem l hl) t ht] at h
      simp only [map_add, map_mul, Complex.conj_ofReal] at h
      linear_combination h)
    exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  have ce : ∀ l ∈ L, conj (e l) = (κ l)⁻¹ * e (σ l) := by
    intro l hl
    simp only [e, map_sub, map_mul, Complex.conj_ofReal, (cc l hl).1, (cc l hl).2]; ring
  have zc : ∀ l ∈ L, z (σ l) = conj (z l) := by
    intro l hl
    simp only [z, map_div₀, map_neg, ce l hl, (cc l hl).2]
    have k0 := cX.nz l hl
    have e0 := he _ (cX.mem l hl)
    field_simp
  have zi : ∀ k ∈ L, ∀ l ∈ L, z k = z l → k = l := by
    intro i hi j hj h
    by_contra hij
    have := (ind i hi j hj hij (e j) (-(e i)) fun t ht => by
      rw [us i hi t ht, us j hj t ht, h]; ring).1
    exact he j hj this
  -- the second factor
  obtain ⟨μ, hμ, hd⟩ := P.diag hb
  let B : Fin 11 → ℂ := fun t => Y t b / X t b * ((W t)⁻¹ : ℝ)
  have B0 : ∀ t ∈ D, B t ≠ 0 := fun t ht => mul_ne_zero
    (div_ne_zero (P.nzY t ht b hb) (P.nzX t ht b hb)) (by
      push_cast; exact inv_ne_zero (hW t ht))
  have hY : ∀ t ∈ D, ∀ l ∈ L, Y t l = B t * (μ l * (e l)⁻¹) / (s t - z l) := by
    intro t ht l hl
    have xb := P.nzX t ht b hb
    apply mul_left_cancel₀ xb
    rw [hd t ht l hl, hx t ht l hl]
    simp only [B]
    field_simp
  have Bc : ∀ t ∈ D, conj (B t) * B t0 = conj (B t0) * B t := by
    intro t ht
    have key : ∀ t ∈ D, conj (B t) * conj (μ b * (e b)⁻¹)
        = κ' b * (B t * (μ (σ b) * (e (σ b))⁻¹)) := by
      intro t ht
      have h := cY.eq b hb t ht
      rw [hY t ht b hb, hY t ht _ (cY.mem b hb), map_div₀, map_sub, Complex.conj_ofReal,
        ← zc b hb, mul_div_assoc', div_left_inj₀ (sz t ht _ (cX.mem b hb)), map_mul] at h
      exact h
    have k1 := key t ht
    have k0 := key t0 ht0
    have nn : conj (μ b * (e b)⁻¹) ≠ 0 := by
      rw [Ne, map_eq_zero]; exact mul_ne_zero (hμ b hb) (inv_ne_zero (he b hb))
    apply mul_right_cancel₀ nn
    linear_combination B t0 * k1 - B t * k0
  let β : Fin 11 → ℝ := fun t => (B t / B t0).re
  have hβ : ∀ t ∈ D, (β t : ℂ) * B t0 = B t := by
    intro t ht
    have h0 := B0 t0 ht0
    have h0' : conj (B t0) ≠ 0 := by rwa [Ne, map_eq_zero]
    have : conj (B t / B t0) = B t / B t0 := by
      rw [map_div₀, div_eq_div_iff h0' h0]; linear_combination Bc t ht
    have : (β t : ℂ) = B t / B t0 := Complex.conj_eq_iff_re.1 this
    rw [this, div_mul_cancel₀ _ h0]
  have b0 : ∀ l ∈ L, B t0 * (μ l * (e l)⁻¹) ≠ 0 := fun l hl =>
    mul_ne_zero (B0 t0 ht0) (mul_ne_zero (hμ l hl) (inv_ne_zero (he l hl)))
  have β0 : ∀ t ∈ D, β t ≠ 0 := fun t ht h => B0 t ht (by rw [← hβ t ht, h]; simp)
  have hy : ∀ t ∈ D, ∀ l ∈ L, Y t l = β t * (B t0 * (μ l * (e l)⁻¹)) / (s t - z l) := by
    intro t ht l hl
    rw [hY t ht l hl, ← hβ t ht]; ring
  refine ⟨s, fun t => (W t)⁻¹, β, z, fun l => (e l)⁻¹, fun l => B t0 * (μ l * (e l)⁻¹),
    fun t ht => inv_ne_zero (y1 t ht), β0, fun l hl => inv_ne_zero (he l hl), b0, sz, zi, zc,
    fun l hl => ?_, fun l hl => ?_, hx, hy⟩
  · rw [map_inv₀, ce l hl, mul_inv, inv_inv]
  · have h := cY.eq l hl t0 ht0
    rw [hy t0 ht0 l hl, hy t0 ht0 _ (cY.mem l hl), map_div₀, map_sub, Complex.conj_ofReal,
      ← zc l hl, mul_div_assoc', div_left_inj₀ (sz t0 ht0 _ (cX.mem l hl)), map_mul,
      Complex.conj_ofReal] at h
    have hb1 : (β t0 : ℂ) ≠ 0 := by exact_mod_cast β0 t0 ht0
    apply mul_left_cancel₀ hb1
    linear_combination h

end

end MaisO62
