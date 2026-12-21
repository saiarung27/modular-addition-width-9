# Lean formalization of the width question at modulus nine

Lean 4.37.1 with Mathlib v4.37.1. Build with `lake exe cache get` and then `lake build`.

**Status: incomplete.** Lean has checked `15 ≤ H_min(9) ≤ 16`. The exclusion of width 15 is still a paper proof. The files contain no `sorry`, no added axiom and no `native_decide`.

| File | Content | Paper source |
|---|---|---|
| `Statement.lean` | `IsNet H`, padding, and `isLeast_sixteen`, which reduces the final claim to `IsNet 16` and `¬ IsNet 15` | Question and scope |
| `Upper.lean` | `net_sixteen : IsNet 16` | Part V |
| `Connected.lean` | `Conn.bound`, the connected-product bound, and `Conn.support`, a support inequality | Replaces the citation of Lovitz and Petrov, Theorem 6. First half of Part I, Section 4 |
| `Fourier.lean` | `IsNet.reduced`, conjugate factor families, diagonal units, one dimension lost to the constant | Part I, Section 1 |
| `RankTwelve.lean` | product rank at least 12 | Part I, Section 1 |
| `OneInput.lean` | `IsNet.exact`, one-input coefficients and the budget: the full family has rank at most H - 1 | Part I, Section 1 |
| `Fifteen.lean` | residuals of tight single-pair components, full rank at least 14, hence `IsNet.fifteen_le` | Part I, Section 2, with a component count |

## Proof used for the connected bound

Let a connected family of nonzero products `x_a ⊗ y_a` have index set E. Choose a linear functional l whose zero set T among the x_a spans a space of dimension at least dim X - 1, and put S = E \ T. Split T into connected pieces and choose one relation on E whose partial sum on each piece is nonzero. The partial sums add up to a tensor with right factor in span(y_S). A rank count gives

    rank(T) + dim span(y_S) >= dim span(x_T) + dim span(y_E).

This is `Conn.support`, which holds for every proper subset T. Contracting with l gives rank(E) >= rank(T) + dim span(y_S). The two together give rank(E) >= dim X + dim Y - 1. Induction on E supplies the bound for the pieces.

## Remaining, in order

1. Ranks 12 and 13 at width 15 (Part I, Sections 3 to 7). The equality case of the support lemma follows from `Conn.support`.
2. The symmetric tensor, Lemmas A and B, and the support cases (Part II).
3. The three-position case (Part III).
4. The dense cores with one, three, zero and two doublets (Part IV).
5. `¬ IsNet 15`, which with `isLeast_sixteen` gives the final theorem.
