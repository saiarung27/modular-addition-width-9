# Lean formalization of the width question at modulus nine

Lean 4.37.1 with Mathlib v4.37.1. Build with `lake exe cache get` and then `lake build`.

**Status: incomplete.** Lean has checked `15 ≤ H_min(9) ≤ 16` and all of Parts I, II and III of the exclusion of width 15. Part IV, the dense cores, is still a paper proof. The files contain no `sorry`, no added axiom and no `native_decide`.

The theorem `remaining` in `MaisO62.lean` states exactly what is left. A width-15 network would give eleven independent products with a symmetric third factor and square constraints, in which every product is either nonzero in all entries of all three factors or pure on one common frequency pair.

| File | Content | Paper source |
|---|---|---|
| `Statement.lean` | `IsNet H`, padding, and `isLeast_sixteen`, which reduces the final claim to `IsNet 16` and `¬ IsNet 15` | Question and scope |
| `Upper.lean` | `net_sixteen : IsNet 16` | Part V |
| `Connected.lean` | `Conn.bound`, the connected-product bound, and `Conn.support`, a support inequality | Replaces the citation of Lovitz and Petrov, Theorem 6. First half of Part I, Section 4 |
| `Fourier.lean` | `IsNet.reduced`, conjugate factor families, diagonal units, one dimension lost to the constant | Part I, Section 1 |
| `RankTwelve.lean` | product rank at least 12 | Part I, Section 1 |
| `OneInput.lean` | `IsNet.exact`, one-input coefficients and the budget: the full family has rank at most H - 1 | Part I, Section 1 |
| `Fifteen.lean` | residuals of tight single-pair components, full rank at least 14, hence `IsNet.fifteen_le` | Part I, Section 2, with a component count |
| `Support.lean` | `Conn.row`, the equality case of the support lemma, for any connected family that is tight in one coordinate | Part I, Section 4 |
| `TwoValue.lean` | `two_value`, a shorter form of the two-value argument | Part I, Section 3 |
| `Block.lean` | the residual space and tight single-pair blocks | Part I, Sections 2 and 3 |
| `RankTwelveOut.lean` | `no_twelve`, rank 12 is impossible at width 15 | Part I, Section 3 |
| `TwoPairs.lean` | exchange of the inputs, and `no_tight_two` | Part I, Section 5 |
| `Classify.lean` | `Exact.main_of_fourteen` and `IsNet.remaining` | Part I, Section 6 |
| `Coupled.lean`, `RankThirteenOut.lean` | `no_thirteen`, rank 13 is impossible at width 15 | Part I, Section 7, with a shorter argument when the right factors are pure |
| `Core.lean` | eleven independent products, the third factor, and Lemma A (`Tri.swap23`) | Part II, Section 1 |
| `Count.lean` | Lemma B (`Tri.count`) and the support lemma for the core | Part II, Section 1 |
| `Ann.lean` | diagonals produced away from a support, and the joint component | Part II, Section 1 |
| `Small.lean` | `Core.out_five`, readout supports have at least five positions | Part II, Section 2 |
| `Quad.lean`, `Middle.lean` | minimum support four and five are impossible | Part II, Sections 3 and 4 |
| `Six.lean` | with supports of at least six, omissions are common pure pairs | Part II, Section 5 |
| `Three.lean` | `Core.no_three` and `Core.omission` | Part III |
| `Dense.lean` | `Aligned.doublets`, pure products come in doublets, and `Param.diag`, `Param.triple`, an abstract common parametrization | Part II, Section 5 and Part IV.A, Section 8.1 |
| `Apply.lean` | `Aligned.param`: the parametrization holds for every core, whatever the number of doublets | Part IV, the reductions at the start of A to D |
| `Chart.lean`, `Rows.lean` | Real nodes, common poles and real scales; zero bias on doublets; the corrections and their phase (`Core.CC.nonreal`) | Part IV, setup |
| `Five.lean`, `CoreFive.lean` | `Core.not_three`: no core has three doublets | Part IV.D, by a shorter argument |
| `CoreNine.lean` | `Core.not_one`: no core has exactly one doublet | Part IV.B |
| `Eleven.lean`, `CoreEleven.lean` | `Core.not_zero`: every core has a doublet | Part IV.A, by a shorter argument |
| `Last.lean` | `last_case`: a width-15 network would give a core with exactly two doublets | |

## Proof used for the connected bound

Let a connected family of nonzero products `x_a ⊗ y_a` have index set E. Choose a linear functional l whose zero set T among the x_a spans a space of dimension at least dim X - 1, and put S = E \ T. Split T into connected pieces and choose one relation on E whose partial sum on each piece is nonzero. The partial sums add up to a tensor with right factor in span(y_S). A rank count gives

    rank(T) + dim span(y_S) >= dim span(x_T) + dim span(y_E).

This is `Conn.support`, which holds for every proper subset T. Contracting with l gives rank(E) >= rank(T) + dim span(y_S). The two together give rank(E) >= dim X + dim Y - 1. Induction on E supplies the bound for the pieces.

## Remaining

One case is not yet formalized, so `¬ IsNet 15` is **not** yet proved in Lean:

1. The core with exactly two doublets and seven dense products (Part IV.C). `Core.CC` and `Core.rows` already supply its chart, its rows and its corrections.
2. `¬ IsNet 15` then follows from `last_case`, and `isLeast_sixteen` gives the final theorem.

Shorter arguments than in the paper proof:

- Three doublets: after projecting out the bias, all identities have degree at most four at five nodes, and the three quadratics have no common zero.
- No doublets: the combination of the three cleared rows has degree twelve and thirteen forced zeros, which replaces the quotient analysis of Section 8.5.
