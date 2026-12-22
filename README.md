# Exact quadratic networks for addition modulo 9

This private working repository studies the case p = 9 of [MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md).
The question is whether real tables u, v, w exist with 15 hidden units and

$$
\sum_{j=1}^{15} w_j(c)(u_j(a)+v_j(b))^2
= \mathbf{1}_{a+b\equiv c\pmod 9}
$$

for all 729 triples. An argmax match does not suffice.

## Current status

**The answer is no: width 15 is impossible, so the minimum width is exactly 16.** This is proved in Lean 4. The theorem is `MaisO62.min_width_explicit` in [`formal/MaisO62/Final.lean`](formal/MaisO62/Final.lean), and [`formal/README.md`](formal/README.md) records how it was checked.

- [`paper/width16.pdf`](paper/width16.pdf) is a private draft with a complete written proof.
- [`continuation/`](continuation/README.md) holds the earlier paper proof, its audit and the check scripts.
- The sections below and the `handoff/`, `followup/` and `reduction.md` material are the working history. Statements there that a case is open are superseded.

The formula above is the one in the official problem, compared on 21 December 2026. The official question asks for every odd p. This repository settles p = 9 only.

No human expert has reviewed the written proof. Nothing here has been published. [Issue 94](https://github.com/Math-for-AI-Safety/MAIS/issues/94) reported the bounds 15 and 16 independently, and [issue 2](https://github.com/Math-for-AI-Safety/MAIS/issues/2) has the results for moduli 3, 5 and 7. Repeat the literature check on the day of any release.

## Exact control

Run `python3 exact.py` using only the Python standard library. The script independently reconstructs the known width-16 upper bound. It uses the three-unit modulo-3 identity from the cited Seinari code, a single constant unit and three four-unit Fourier groups. It checks each output coordinate, including all zeros.

For k in {1,2,4}, put A = 2πka/9, B = 2πkb/9 and C = 2πkc/9.
The squares of cos A + cos B and sin A − sin B sum to 2 + 2 cos(A+B). The squares of cos A + sin B and sin A + cos B sum to 2 + 2 sin(A+B). Weight the two pairs by cos C/9 and sin C/9 respectively. The constant unit subtracts the unwanted constant terms, leaving 2 cos(A+B−C)/9.
The other four units together supply one third of the indicator of equality modulo 3. Fourier inversion gives the exact indicator modulo 9.

The verifier operates on integer polynomials modulo Φ₃₆(t) = t¹² − t⁶ + 1. The choice t = exp(2πi/36) gives i = t⁹ and exp(2πi/9) = t⁴. The sixfold input and eighteenfold output scaling clears denominators. No floating-point tolerance is used. The deletion tests check corruption of these fixed weights only. They say nothing about retrained width-15 networks.

## Proposed reduction (working history)

Read [the argument](reduction.md) for a proposed restriction on any hypothetical width-15 solution. Section 7 proposes an exclusion of rank 13. The rank-14 case is still open in this draft. Run `python3 cases.py` to reproduce the small final enumeration. It checks the arithmetic consequences of the lemmas, not the lemmas themselves.

Section 8 proposes a contradiction for the rank-14 case with all primitive frequencies present on both sides of every one of the eleven products. Run `python3 cubic.py` for the final polynomial identity. The proof does not assume that the exceptional samples are binary.

Section 9 treats an alternative layout with two pure neurons per primitive frequency pair and five fully mixed neurons. Other zero patterns still require analysis.
