# Follow-up to the December 21 handoff

**Status remains unresolved.** The live research question is existence of a real width-15 network computing the exact one-hot table for addition modulo nine. The [source discussion](https://github.com/Math-for-AI-Safety/MAIS/issues/94) gives the bracket 15–16. Known exact cases at moduli 3, 5 and 7 appear in [the earlier thread](https://github.com/Math-for-AI-Safety/MAIS/issues/2).

The [new argument](exceptional-rank.md) targets the last 8+3 chart in the [pinned handoff](../handoff/README.md). It proposes eliminating that chart by comparing a row space on six positions with its restriction to three positions. It uses neither a numerical tolerance nor an assumption that the remaining five nodes suffice for degree-five interpolation. The original branches have been left intact.

Unresolved work includes the remaining support masks with one side having only a single everywhere-present frequency pair, and masks where neither side has one. The rank reduction and the handoff are conditional paper arguments. A full audit would need to check that the proposed case splits are exhaustive.

## Local checks from the repository root

```sh
node handoff/verify-witness.cjs
python3 exact.py
python3 cases.py
python3 cubic.py
python3 followup/check_deletions.py
python3 followup/check_exceptional.py
```

The new deletion check constructs the 81-by-16 activation matrix from the original exact control. For each deleted column it appends the nine one-hot target columns to the remaining fifteen. It finds rank at least 16 after sending the 36th root of unity to 2 modulo 109. The nonzero minor remains nonzero over the original cyclotomic field, hence also over the real numbers for this real activation matrix. Thus a refitted linear readout on any such subset still cannot realize the target. This applies only to these particular hidden activations.

The [primitive search](../experiments/primitive-search/) is separate exploratory evidence. No executable here is a formal verification of the whole proof. No Lean replay or publication is claimed.
