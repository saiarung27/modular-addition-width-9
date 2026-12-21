# Working continuation after ff58476

This branch contains proposed paper arguments. The minimum for addition modulo nine remains unresolved here. No publication or formal verification is claimed.

1. Read [the three-factor reduction](three-factors.md). It gives an exact support count, proposes excluding minimum supports four and five, and reduces the larger supports to four configurations. The minimum is taken across two inputs and the readout. Its Section 6 describes the remaining targets.
2. Read [the two-doublet argument](two-doublets.md) for a proposed exclusion of Target B. Check the rank hypotheses, the zeros of the two polynomials including at the samples, the real change of coordinate, and the singular phases.
3. **Target A remains open.** One input frequency pair occurs on three of the eleven primitive positions. The other input and the readout are pure on these three. On the other eight positions the new tensor equation has dimensions 4 by 5 by 5. The existing [8+3](../handoff/eight-plus-three.md) and [exceptional-column](../followup/exceptional-rank.md) proofs use additional assumptions. They cannot simply be applied to every instance of Target A.

Run the following from the repository root. The first check uses only standard Python. The second uses SymPy 1.14.0. They check the integer case counts and polynomial identities, respectively. Neither checks the full proof.

```sh
python3 continuation/check_support_counts.py
python3 continuation/check_two_doublets.py
```

The [original reduction](../reduction.md), the [earlier research handoff](../handoff/README.md) and [the follow-up](../followup/README.md) document prior claims. The status statements in those historical notes refer to their own dates and scopes.
