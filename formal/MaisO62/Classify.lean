import MaisO62.TwoPairs

/-!
# What remains at width fifteen

The product rank is thirteen, or there is one tight component with all three primitive pairs,
of rank eleven, and no residual one-input part at all.
-/

namespace MaisO62

open Finset Module Matrix

noncomputable section

variable {H : ℕ} {x y : Fin H → ZMod 9 → ℂ} {c : Fin H → ℝ}

/-- The six primitive frequencies. -/
def six : Finset (ZMod 9) := univ.filter fun i => 3 * i ≠ 0

/-- The remaining eleven-product configuration. -/
structure Main (x y : Fin H → ZMod 9 → ℂ) (c : Fin H → ℝ) (q : Finset (Fin H ⊕ ZMod 9)) : Prop where
  comp : Comp x y q
  units : q.toRight = six
  rank : rk ℂ (fam x y) q = 11
  noL : ∀ l, InL x y c l → l = 0

lemma pair_facts5 : ∀ U : Finset (ZMod 9), Sym U →
    (U.filter fun i => 3 * i ≠ 0).card = 4 → (U.filter fun i => 3 * i = 0).card = 0 →
    ∃ h, 3 * h ≠ 0 ∧ U = four4 h := by decide +kernel

lemma pair_facts6 : ∀ U : Finset (ZMod 9), Sym U →
    (U.filter fun i => 3 * i ≠ 0).card = 6 → (U.filter fun i => 3 * i = 0).card = 0 →
    U = six := by decide +kernel

lemma noL_of_rank (h : rk ℂ (full x y c) univ ≤ rk ℂ (prods x y) univ) {l : OneIn}
    (hl : InL x y c l) : l = 0 := by
  by_contra h0
  have := rk_full_ge (x := x) (y := y) (c := c) (n := 1) (fun _ => l) (fun _ => hl) (by
    rw [linearIndependent_unique_iff]
    intro h1
    exact h0 (congrArg Prod.snd h1))
  omega

lemma InL.swap {l : OneIn} (hl : InL x y c l) : InL y x c (l.2, l.1) := by
  obtain ⟨d, hd⟩ := mem_sp.1 hl
  rw [sum_full] at hd
  have h1 : ∑ j, d j • prods x y j = 0 := congrArg Prod.fst hd
  have h2 : part x y c univ d = l := congrArg Prod.snd hd
  have := inL_of_rel (c := c) univ d ((sum_transpose_eq_zero _ _ _ _).2 h1 :
    ∑ j, d j • prods y x j = 0)
  rw [← h2]; exact this

theorem Exact.main_of_fourteen (E : Exact H x y c) (h14 : rk ℂ (prods x y) univ = 14)
    (hf : rk ℂ (full x y c) univ ≤ 14) : ∃ q, Main x y c q := by
  classical
  have R := E.red
  have hL : ∀ l, InL x y c l → l = 0 := fun l => noL_of_rank (by omega)
  have hL' : ∀ l, InL y x c l → l = 0 := fun l hl => by
    have := hL _ hl.swap
    exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_decomp (K := ℂ) (fam x y) (used x y)
  have hC : ∀ q ∈ P, Comp x y q := fun q hq =>
    ⟨p3 ▸ subset_biUnion_of_mem id hq, p1 q hq, fun d hd => p5 d hd q hq⟩
  have hU : P.biUnion (fun q => q.toRight) = univ.erase (0 : ZMod 9) := by
    ext i
    simp only [mem_biUnion, mem_toRight, mem_erase, mem_univ, and_true]
    rw [← inr_mem_used (x := x) (y := y), ← p3, mem_biUnion]; rfl
  have hdis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p.toRight q.toRight := by
    intro p hp q hq hpq
    rw [disjoint_left]
    intro i h1 h2
    exact disjoint_left.1 (p2 hp hq hpq) (mem_toRight.1 h1) (mem_toRight.1 h2)
  let u : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => (q.toRight.filter fun i => 3 * i ≠ 0).card
  let w : Finset (Fin H ⊕ ZMod 9) → ℕ := fun q => (q.toRight.filter fun i => 3 * i = 0).card
  have hu : ∑ q ∈ P, u q = 6 := by
    rw [← card_biUnion fun p hp q hq hpq =>
      disjoint_filter_filter (hdis p hp q hq hpq), ← filter_biUnion, hU]
    decide
  have hw : ∑ q ∈ P, w q = 2 := by
    rw [← card_biUnion fun p hp q hq hpq =>
      disjoint_filter_filter (hdis p hp q hq hpq), ← filter_biUnion, hU]
    decide
  have hsym : ∀ q ∈ P, Sym q.toRight := fun q hq =>
    ⟨fun i hi => mem_toRight.2 (unit_neg_mem R (fun d hd => p5 d hd q hq)
        (inr_mem_used.1 ((hC q hq).sub (mem_toRight.1 hi))) (mem_toRight.1 hi)),
      fun h => (inr_mem_used (x := x) (y := y)).1 ((hC q hq).sub (mem_toRight.1 h)) rfl⟩
  by_contra hcon
  push Not at hcon
  -- every component then costs at least twice its primitive part plus the order-three part
  have hpiece : ∀ q ∈ P, 4 * u q + 3 * w q ≤ 2 * rk ℂ (fam x y) q := by
    intro q hq
    have hs := hsym q hq
    have f1 : q.toRight.card = u q + w q := pair_facts1 _ hs
    have f2 : u q ∈ _ := pair_facts2 _ hs
    have f3 : w q ∈ _ := pair_facts3 _ hs
    have hb := (hC q hq).bound
    have hx := card_le_rk x q
    have hy := card_le_rk y q
    simp only [mem_insert, mem_singleton] at f2 f3
    have g1 : ¬ (u q = 2 ∧ w q = 0 ∧ rk ℂ (fam x y) q = 3) := by
      rintro ⟨a, b, d⟩
      obtain ⟨i, hi, hqi⟩ := pair_facts4 _ hs (by omega) a
      obtain ⟨i0, ine, -, -, -, -, -⟩ := freq_facts i hi
      have bl := Block.of_tight E i0 ine hqi (hC q hq).sub (p1 q hq) d (hC q hq).split
      obtain ⟨l, hl, h1⟩ := bl.exX E hi
      apply h1; rw [hL l hl.1]; rfl
    have g2 : ¬ (u q = 4 ∧ w q = 0 ∧ rk ℂ (fam x y) q = 7) := by
      rintro ⟨a, b, d⟩
      obtain ⟨h, hh, hqh⟩ := pair_facts5 _ hs a b
      exact no_tight_two E (hC q hq) hh hqh d (fun l hl => by rw [hL l hl]; rfl)
        (fun l hl => by rw [hL' l hl]; rfl)
    have g3 : ¬ (u q = 6 ∧ w q = 0 ∧ rk ℂ (fam x y) q = 11) := by
      rintro ⟨a, b, d⟩
      exact hcon q ⟨hC q hq, pair_facts6 _ hs a b, d, hL⟩
    omega
  have hsum := sum_le_sum hpiece
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [hu, hw, p4] at hsum
  have := rk_used_le R
  omega

/-- The open part of the lower bound at width fifteen. -/
theorem IsNet.remaining (h : IsNet 15) : ∃ (x y : Fin 15 → ZMod 9 → ℂ) (c : Fin 15 → ℝ),
    Exact 15 x y c ∧ ((rk ℂ (prods x y) univ = 13 ∧ rk ℂ (full x y c) univ = 14) ∨
      ∃ q, Main x y c q) := by
  obtain ⟨x, y, c, E⟩ := h.exact
  have h1 := E.rank
  have h2 := E.fourteen_le
  have h3 := E.red.twelve_le
  have h4 := rk_prods_le_full x y c
  refine ⟨x, y, c, E, ?_⟩
  rcases (by omega : rk ℂ (prods x y) univ = 12 ∨ rk ℂ (prods x y) univ = 13 ∨
    rk ℂ (prods x y) univ = 14) with h | h | h
  · exact (no_twelve E h (by omega)).elim
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr (E.main_of_fourteen h (by omega))

end

end MaisO62
