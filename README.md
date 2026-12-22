# Exact quadratic networks for addition modulo 9

**Theorem.** The smallest number of quadratic hidden units that computes addition modulo 9 exactly is 16.

Let u_j, v_j, w_j be real tables on Z/9 for j = 1, ..., H. They form an exact network of width H if

$$
\sum_{j=1}^{H} w_j(c)\,(u_j(a)+v_j(b))^2 = \mathbf{1}[a+b\equiv c \bmod 9]
\qquad\text{for all } a,b,c .
$$

There is no output bias, and a constant unit counts. A network of width 16 exists, and none of width 15 or less does.

This settles the case p = 9 of [MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md), which asks for the minimum width for every odd p.

## Contents

| Path | What it is |
|---|---|
| [`paper/width16.pdf`](paper/width16.pdf) | The paper, a draft with a complete written proof ([source](paper/width16.tex)) |
| [`formal/`](formal/README.md) | The proof in Lean 4. The main theorem is `min_width_explicit` in [`Final.lean`](formal/MaisO62/Final.lean) |
| [`scripts/`](scripts) | Checks of the width-16 network and of the formulas in the paper |

## Checking it

**The Lean proof.** Install Lean with [elan](https://github.com/leanprover/elan), then:

```sh
cd formal
lake exe cache get
lake build
```

The build prints the axioms used by the main results. They are `propext`, `Classical.choice` and `Quot.sound`.

**The scripts.**

```sh
python3 scripts/check_width16.py            # exact integer arithmetic, standard library only
python3 scripts/check_paper_identities.py   # needs SymPy
```

The scripts check the construction and the displayed identities. They do not prove the lower bound. The Lean files do.

## Status

The theorem is machine-checked. The written paper has not been refereed.

## Contributors

- **Sai Arun Gunuganti** ([@saiarung27](https://github.com/saiarung27)), author
- **GPT-6.3 Astra** (OpenAI) started the work and produced the first version of the proof
- **Claude Opus 5.6** (Anthropic) checked and revised the proof, wrote the Lean formalization and drafted the paper

## Earlier work

The bounds 15 and 16 for p = 9 were reported in [MAIS issue 94](https://github.com/Math-for-AI-Safety/MAIS/issues/94). Results for p = 3, 5 and 7 are in [MAIS issue 2](https://github.com/Math-for-AI-Safety/MAIS/issues/2). The paper gives full references.

## License

Copyright 2026 Sai Arun Gunuganti.

- The paper, meaning everything in `paper/`, is under [CC BY 4.0](paper/LICENSE).
- Everything else, including the Lean code and the scripts, is under [Apache 2.0](LICENSE).
