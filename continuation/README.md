# Candidate proof for the minimum width at modulus nine

The answer is **16**. The statement is proved in Lean: see [the formalization](../formal/README.md), whose main theorem is `MaisO62.min_width`. This directory holds the earlier private paper proof. An internal [audit](audit.md), which is not a human peer review, found no invalid step in it. No human expert has reviewed the paper proof or the match between the formal statement and the question. The full argument in one file is [complete-proof.txt](complete-proof.txt). A later note in this directory supersedes the open-case status in the earlier handoff. The public [problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md) and [bracket](https://github.com/Math-for-AI-Safety/MAIS/issues/94) remain the starting references. No priority claim or submission is made.

## Proof map

1. The original [upper bound and model](../README.md) and [integer verifier](../exact.py) give width 16.
2. Sections 1–7 of the [base reduction](../reduction.md) address all ranks below 14 and leave an eleven-product primitive block. The dimension bound is [Lovitz and Petrov, Theorem 6](https://doi.org/10.1017/fms.2023.20).
3. Sections 1–5 of [three factors](three-factors.md) derive the exact support count, exclude minimum supports four and five and classify minima of at least six. The minimum is over both inputs and the readout in the primitive block. The rectangular support argument needed there is also written out in the next note.
4. For minimum three, use [the three-position proof](three-position.md). This uses only the original square rows and the dimension count. It no longer relies on the earlier one-sided 8+3 hypotheses.
5. For larger minima, zero doublets are handled by Section 8 of the base reduction. One doublet is covered [here](one-doublet.md). For two doublets use the grouped parametrization under Target B in Section 6 of the three-factor note and the [seven-node calculation](two-doublets.md), or the much shorter [argument](two-doublets-short.md) used in the Lean proof. Three doublets are handled by Section 9 of the base reduction.

The main audit points are the extension of the support lemma to a configuration with only a subspace of obtainable diagonals, the zero-coordinate branch in the three-position proof, pole multiplicities and coordinate changes in the seven-node proof, and completeness of the rank and support cases. The earlier computational and numerical work is historical context. No numerical lower bound is used.

## Reproduction

From the repository root, run the commands below. The last two scripts use SymPy 1.14.0. The other Python checks use the standard library. The Node.js check has no external dependencies.

```sh
node handoff/verify-witness.cjs
python3 exact.py
python3 cases.py
python3 cubic.py
python3 followup/check_deletions.py
python3 followup/check_exceptional.py
python3 continuation/check_support_counts.py
python3 continuation/check_two_doublets.py
python3 continuation/check_closure.py
```

These scripts test constructions, controls, integer case counts, specific Fourier coefficients and the polynomial identities. The closure check also computes two coefficient matrix determinants directly, allowing the formal leading coefficients to vanish. None of these scripts certifies the complete lower-bound argument.
