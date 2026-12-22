# Lean formalization of the width question at modulus nine

Lean 4.37.1 with Mathlib v4.37.1. Build with `lake exe cache get` and then `lake build`.

**Status: complete.** The main theorem is `MaisO62.min_width : IsLeast {H | IsNet H} 16` in `Final.lean`. `min_width_explicit` states it with every definition written out: real tables `u`, `v`, `w` with 16 units compute the exact one-hot table of addition modulo 9, and no smaller number of units does. There is no separate output bias. A constant counts as a unit.

The files contain no `sorry`, no added axiom and no `native_decide`. The theorem depends on `propext`, `Classical.choice` and `Quot.sound` only. Checks run on 21 December 2026:

- `lake build` from an empty build directory.
- `leanchecker` on all project modules, which replays their declarations through Lean's kernel.
- `nanoda_bin` 0.4.31, an independent type checker written in Rust, on an export of `min_width`, `min_width_explicit` and everything they depend on, including the Mathlib parts. It accepted 65,802 declarations with only the three axioms above permitted.

These checks show that the formal statement is a theorem. Whether the formal statement matches the intended question is for a reader to judge from `Statement.lean`, which is short.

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
| `CoreSeven.lean` | `Core.not_two`: no core has exactly two doublets, and `not_isNet_fifteen` | Part IV.C, by a shorter argument |
| `Final.lean` | `min_width` and `min_width_explicit` | Final theorem |

## Proof used for the connected bound

Let a connected family of nonzero products `x_a ⊗ y_a` have index set E. Choose a linear functional l whose zero set T among the x_a spans a space of dimension at least dim X - 1, and put S = E \ T. Split T into connected pieces and choose one relation on E whose partial sum on each piece is nonzero. The partial sums add up to a tensor with right factor in span(y_S). A rank count gives

    rank(T) + dim span(y_S) >= dim span(x_T) + dim span(y_E).

This is `Conn.support`, which holds for every proper subset T. Contracting with l gives rank(E) >= rank(T) + dim span(y_S). The two together give rank(E) >= dim X + dim Y - 1. Induction on E supplies the bound for the pieces.

## Where the formal proof is shorter than the paper proof

- Three doublets: after projecting out the bias, all identities have degree at most four at five nodes, and the three quadratics have no common zero.
- No doublets: the combination of the three cleared rows has degree twelve and thirteen forced zeros, which replaces the quotient analysis of Section 8.5.
- Two doublets: a degree-six polynomial with seven zeros replaces the whole elimination of Part IV.C. See [the written argument](../continuation/two-doublets-short.md).
