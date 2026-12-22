# Audit of the proposed proof that H_min(9) = 16

Date: 2026-12-21. Object: the width-16 review file, Revision 2 (working revision 12bfbcc).
Internal check. This is not a human peer review and not a formal verification.

## Verdict

**Valid, as far as this audit can establish.** The reviewer followed every inference of Parts I to V and found no false step and no missing case. Six points needed clearer wording (listed below). None changes the result.

| # | Item | Verdict |
|---|---|---|
| 1 | Rank budget, rank 12, rank-13 correction line | Valid |
| 2 | Support lemma (square, rectangular, partial-diagonal), third factor | Valid |
| 3 | Exhaustiveness: minimum support 3, 4, 5, at least 6; four dense cores | Valid |
| 4 | Three-position argument, including missing coordinates | Valid |
| 5 | Zero, one, two, three pure doublets | Valid |
| 6 | Width-16 construction; H_min(9) = 16 | Construction verified exactly; lower bound valid given 1 to 5 |

## What was checked, and how

### 1. Part I

- Budget. The span of the 15 activations contains the constant. Modulo constants it has dimension at most 14, and this equals r + dim L.
- Case table, recomputed by hand from component cost at least 4d - 1:
  - r = 12: four tight components.
  - r = 13 with four components: excess 1 leaves two tight primitive singletons, so dim L >= 2. Excluded.
  - r = 13 with three components: only {two primitive, one primitive, order-three} survives.
  - r = 14 needs L = 0, so no tight primitive singleton. Four components have excess 2 for three singletons: excluded. {2 primitive, 1 primitive with excess 1, order-three} contains a tight two-pair component, excluded by Section 5. {primitive + order-three, 1, 1} needs excess 2 and has 1. {2 primitive, primitive + order-three} is excluded by Section 5. Only {3 primitive, order-three} survives.
- If the fifteenth neuron also has a nonzero product, the reduction still applies: choose a basis; L = 0 makes the one-input part vanish for the unique expansion of each E_i in that basis.
- Rank-13 case: both q = 0 and q = 1 rechecked, including the restriction argument that makes a product relation restricted to T a product relation.

### 2. Support lemma and third factor

- Counting in the lemma: dim N|_T >= e + sum b_q - s and sum b_q - (m - b) >= s - e. The sum gives m - b. Correct with several components and with unequal factor dimensions.
- The proof uses e_i in Y_S, connectedness, and that all right directions occur. It does not use independence of the products.
- Lemmas A and B were also tested on 400 random exact rank-11 decompositions (200 dense, 200 with three pure doublets), with 14,400 support cases over every factor order and label. No genuine violation. One flag was a rounding cutoff: relative singular value 8.6e-9 against a cutoff of 1e-8. These tests do not cover small supports.

### 3. Exhaustiveness

- Minimum 4, 5, and at least 6 rechecked for every assignment of X, Y, H to P, Q, R.
- For minimum at least 6 the only nonzero deficit pairs are (1,1) and (2,2). Mixed pairs fail because a deficit of 2 forces the other to be at least 2.

### 4. Three positions (Part III)

- At frequency 4j only (2j, 2j) contributes, and at 3j only (j, 2j). Brute force over j = 1, 2, 4 confirms both.
- W empty: A = 0, then B = 0, then C = E = 0, leaving x_k proportional to a real row. Contradiction.
- W nonempty: b = 4 is forced, |W| = 1 is impossible, then W is pure [j] on both sides, E = 0, and the configuration disconnects.
- No step assumes nonzero coordinates. Multiplication by a row extends identities by zero where that row vanishes.

### 5. Dense cores

- **g = 0.** The degree bounds (4 + 11 - 11 = 4), the pole evaluations, uniqueness of (A, B), the four exceptional nodes, and the derivation of the cubic were all rederived. The cubic certificate -18(lambda^3 + 8) was confirmed symbolically.
- **g = 1.** Degree 10 over nine nodes gives a quotient of degree at most 1 with two zeros. It is therefore zero, contradicting the surviving value at the poles for +-4.
- **g = 2.** Normalization, the root at infinity, both determinants and the singular phases rechecked. A separate scan of the 7 by 7 matrix over a 1440 by 1440 grid of phases (K, V) found its sixth singular value small in two places:
  1. near K = +-1, handled in Section 5 of that part;
  2. near K at 312.35 degrees with V = K^2, that is M = 1. **Here f and g really do share a quadratic factor, t(t -+ sqrt 3).** The draft excludes it only because P(0) is nonzero. So the initial exchange of X and Y that ensures P(0) != 0 is essential, not cosmetic.
- **g = 3.** Lines, corrections, and all root positions (at a pole, at a sample, elsewhere, at infinity) rechecked.

### 6. Width 16

A separate implementation in Z[t]/(t^12 - t^6 + 1) gives all 729 equations exactly, with 0 failures.

### External theorem

Lovitz and Petrov, Theorem 6 (arXiv:2103.15633v2): any field, a multiset of nonzero product tensors, and if connected then dim span >= d1 + d2 - 1. This matches the use here, including repeated products. The wording was taken from a literature search, not from my own reading of the PDF.

## Wording fixed

All six are applied in the commit that adds this file. Item 6 concerns the assembled text, now kept as [complete-proof.txt](complete-proof.txt), revision 3.

1. **IV.C, derivative step.** `check_two_doublets.py` tests F'(1) + J'(1)/2 = 3(V-1)/2 only with conj(p) = 1/p. That is legitimate, since a double root at t = 1 forces |p| = 1, but the text does not say so. I confirmed the identity with p and conj(p) independent, so no such condition is needed.
2. **IV.C, Section 3.** Say explicitly that P(0) != 0 is what removes the common factor t(t -+ sqrt 3) at M = 1.
3. **II, Section 4.** "These two left rows are independent" needs a reason. D_H is a hyperplane not contained in any coordinate hyperplane (its normal is a nonzero real-form vector, so not a multiple of one axis). Some achievable diagonal therefore has all four entries nonzero, and X_T has rank 4.
4. **II, Section 1.** State that the eleven products are a chosen basis, and that a possible twelfth product in the block is discarded (see item 1 above).
5. **I, Section 7.** In the q = 0 case, say why x_i conj(y_i) is not the zero row: otherwise x_i y_i would vanish too.
6. **Part V.** "Take f,g exactly as in Part II" should read Part IV.C.

## Simplification

In IV.D, the statement that each pair spans one real line on the core already follows from the (2,2) case of Part II, Section 5. Only independence of the three lines needs proof there.

## Searches that prove nothing

A structured search for the six-pure plus five-mixed layout failed its own control: 245 starts at modulus 7, where a width-12 network is reported to exist, found none (best residual 0.71). Its failure at modulus 9 (227 starts) is therefore not evidence. I did not find a width-15 network. The conclusion rests on the proof only.

## Public status (search on 2026-12-21)

- Issue #94 of Math-for-AI-Safety/MAIS, dated the same day, gives 15 <= H_min(9) <= 16, stated as Lean-checked, and says only H = 15 is open. No public proof of 16 and no width-15 network was found.
- I did not rebuild that Lean development.

## Before calling it solved

1. A human expert reads it, or Lean verifies it. An internal check is weak evidence by itself.
2. Suggested Lean order: Lovitz-Petrov Theorem 6 for two factors; support lemma, proved once in rectangular form; Part I; Lemmas A and B; Part III; Part II Sections 2 to 5; then the cores g = 1, 3, 0, 2.
3. Repeat the literature check on the day of any release.

## Addendum, 21 December 2026: Lean verification

The statement is now proved in Lean (`formal/`, theorem `MaisO62.min_width`). This replaces the recommendation above to verify it in a proof assistant. Notes for a reader of the earlier sections:

- The Lean proof does not use the theorem of Lovitz and Petrov. It proves the two-factor bound directly (`Conn.bound`).
- The Lean proof follows the paper proof through Part III. In Part IV it uses shorter arguments for zero, two and three doublets, so it does not check the longer paper calculations for those cases line by line.
- A human expert has still not read the proof, and the literature check must be repeated on the day of any release.
