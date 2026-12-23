# Lean formalization of the width question at modulus nine

Lean 4.37.1 with Mathlib v4.37.1. From this directory, run `lake exe cache get` and then `lake build`.

**Status: complete.** The main theorem is `MaisO62.min_width : IsLeast {H | IsNet H} 16` in `Final.lean`. `min_width_explicit` states it with every definition written out: real tables `u`, `v`, `w` with 16 units compute the exact one-hot table of addition modulo 9, and no smaller number of units does. There is no separate output bias. A constant counts as a unit.

The files contain no `sorry`, no added axiom and no `native_decide`. The theorem depends on `propext`, `Classical.choice` and `Quot.sound` only. Checks run on 21 December 2026:

- `lake build` from an empty build directory.
- `leanchecker` on all 36 project modules, which replays their declarations through Lean's kernel. They were run in small groups: replaying everything at once ran out of memory on a 15 GB machine. The root file was replayed on its own as a copy under another name. On 22 December 2026 Lorenzo Vella [reported](https://github.com/Math-for-AI-Safety/MAIS/issues/102) that his group had replayed all 36 modules in one run on a 64 GB machine.
- `nanoda_bin` 0.4.31, an independent type checker written in Rust, on an export of `min_width`, `min_width_explicit` and everything they depend on, including the Mathlib parts. It accepted 65,802 declarations with only the three axioms above permitted.

These checks show that the formal statement is a theorem. Whether the formal statement matches the intended question is for a reader to judge from `Statement.lean`, which is short.

| File | Content | In the paper |
|---|---|---|
| `Statement.lean` | `IsNet H`, padding, and `isLeast_sixteen`, which reduces the final claim to `IsNet 16` and `¬ IsNet 15` | Section 1 |
| `Upper.lean` | `net_sixteen : IsNet 16` | Section 2 |
| `Connected.lean` | `Conn.bound`, the connected-product bound, and `Conn.support`, a support inequality | Lemma 2 |
| `Fourier.lean` | `IsNet.reduced`, conjugate factor families, diagonal units, one dimension lost to the constant | Section 3.1 |
| `RankTwelve.lean` | product rank at least 12 | Proposition 6 |
| `OneInput.lean` | `IsNet.exact`, one-input coefficients and the budget: the full family has rank at most H - 1 | Section 3.1 |
| `Fifteen.lean` | residuals of tight single-pair components, full rank at least 14, hence `IsNet.fifteen_le` | Lemma 4, Proposition 6 |
| `Support.lean` | `Conn.row`, the equality case of the support lemma, for any connected family that is tight in one coordinate | Lemma 3 |
| `TwoValue.lean` | `two_value`, a shorter form of the two-value argument | Proposition 6, block of rank three |
| `Block.lean` | the residual space and tight single-pair blocks | Section 3.3 |
| `RankTwelveOut.lean` | `no_twelve`, rank 12 is impossible at width 15 | Proposition 6, case (a) |
| `TwoPairs.lean` | exchange of the inputs, and `no_tight_two` | Lemma 5 |
| `Classify.lean` | `Exact.main_of_fourteen` and `IsNet.remaining` | Proposition 6, case (c) |
| `Coupled.lean`, `RankThirteenOut.lean` | `no_thirteen`, rank 13 is impossible at width 15 | Proposition 6, case (b) |
| `Core.lean` | eleven independent products, the third factor, and their symmetry (`Tri.swap23`) | Section 4, Lemma 7 |
| `Count.lean` | the count of supports (`Tri.count`) and the support lemma for the core | Lemma 8 |
| `Ann.lean` | diagonals produced away from a support, and the joint component | Section 4.1 |
| `Small.lean` | `Core.out_five`, readout supports have at least five positions | Lemma 9 |
| `Quad.lean`, `Middle.lean` | minimum support four and five are impossible | Proposition 11 |
| `Six.lean` | with supports of at least six, omissions are common pure pairs | Proposition 12 |
| `Three.lean` | `Core.no_three`: no input row has a support of size three (`Core.out_five` in `Small.lean` covers the readout) | Proposition 10 |
| | `Core.all_six`: every support has at least six positions | Proposition 11 |
| | `Core.omission`: a zero in any factor forces a common pure pair | Proposition 12 |
| `Dense.lean` | `Aligned.doublets`, pure products come in doublets, and `Param.diag`, `Param.triple`, an abstract common parametrization | Propositions 12 and 14 |
| `Apply.lean` | `Aligned.propX`, `Aligned.propY`, `Aligned.propZ`: away from a doublet, its two opposite coordinates are proportional | Proposition 12, last statement |
| | `Aligned.param`: the parametrization holds for every core, whatever the number of doublets | Lemma 13, Proposition 14 |
| `Chart.lean`, `Rows.lean` | Real nodes, common poles and real scales; zero bias on doublets; the corrections and their phase (`Core.CC.nonreal`) | Proposition 14, Lemma 15 |
| `Five.lean`, `CoreFive.lean` | `Core.not_three`: no core has three doublets | Section 6.3 |
| `CoreNine.lean` | `Core.not_one`: no core has exactly one doublet | Section 6.2 |
| `Eleven.lean`, `CoreEleven.lean` | `Core.not_zero`: every core has a doublet | Section 6.4 |
| `Last.lean` | `last_case`: a width-15 network would give a core with exactly two doublets | Section 6 |
| `CoreSeven.lean` | `Core.not_two`: no core has exactly two doublets, and `not_isNet_fifteen` | Section 6.1 |
| `Final.lean` | `min_width` and `min_width_explicit` | Theorem 1 |

The paper follows the same route. In a few places the two arrange the argument differently.
