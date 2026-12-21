# Exploratory search of the eleven primitive units

The [base reduction](../../reduction.md) motivates a search for eleven squared additive lookups generating all six real primitive waves of addition modulo nine, up to constant offsets. An exact construction can be extended by three modulo-three units and a single constant as in [the exact control](../../exact.py).

The CSV records numerical probes only. Every one of the 392 trials had nonzero residual. No bound on the exact optimum follows. Some layouts have subsequently been addressed by conditional paper arguments. The solver also supports an optional mod-7 experiment, which is excluded from this CSV.

## Replay

Use Python with NumPy 2.3.5 and SciPy 1.17.0. For each layout the same 56 seed numbers are reused. They describe starts, not independent samples from a common distribution.

```sh
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
for mode in asym chain free leaf split three two
do
    python3 probe.py --count 56 --layout "$mode"
done
```

Each line of output is a JSON record. Minor variation with numerical libraries is expected. Every call checks the gradient by finite differences and tests a width-12 Fourier control for the primitive task. Training normalizes preactivations to unit mean square. The linear readout is eliminated by ridge regression at each iteration of L-BFGS-B. Runs with regularized loss above 0.15 skip further refinement. See the code for the schedule. The residual is evaluated with no ridge penalty included.

The layouts restrict which inputs can be used. A pure unit sees just one frequency pair, plus the allowed bias. The free layout leaves all eleven units unrestricted within the primitive block. Leaf, two, and three reserve two pure units for each of the first one, two, or three pairs, respectively. Split and asym start from leaf and remove the first pair from two more units, on both inputs or only the first input. Chain starts from two and removes the first or second pair from disjoint groups of remaining units. Zero coefficients are always allowed.

The column `error` is the Frobenius residual of the six normalized waves. The code also reconstructs all 729 one-hot entries, checking that their Frobenius residual `full_error` is exactly three times the primitive residual up to rounding, by orthogonality. The best full residual here was about 0.003970, free layout, seed 9. The earlier [mixed pilot](../mixed-frequency-pilot/) used a different parameterization and produced an ill-conditioned smaller residual. Neither supplies an exact certificate.
