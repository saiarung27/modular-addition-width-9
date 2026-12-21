# Mod-9 handoff, December 21, 2026

**The exact minimum remains 15 or 16.** The literature thread reports the bracket; this handoff independently checks an exact width-16 construction. It does not independently replay the Lean lower bound or prove width 15 impossible. The target is equality with every one-hot output for all 81 input pairs, with real additive lookup tables, one square per unit, and linear readout. No tolerance or argmax relaxation.

## Replay the construction

```sh
node handoff/verify-witness.cjs
```

No dependencies. Checks the mod-3 width-4 control, mod-9 width-17 Fourier control, and mod-9 width-16 construction exactly in the cyclotomic integer ring (all 729 equations in each mod-9 run). A changed output coefficient must fail. The width-16 activation rank is 16 under an exact finite-field specialization; this only rules out removing one unit from that **particular** construction with all other activations fixed. The earlier [mixed-family pilot](../experiments/mixed-frequency-pilot/) found no exact width-15 witness; its near-fit is not evidence against existence.

## Pick up the proof

Read the [base reduction](../reduction.md) first; these are paper arguments conditional on that reduction, not a new kernel certificate.

- [Dense-case audit](dense-audit.md) and [additional common-global-pair cases](global-pair-cases.md) explain previous exclusions and their scope.
- [Support filters](support-filters.md) and [two-sided deficits](two-sided-deficits.md) give necessary support constraints. [Aligned doublets](aligned-doublets.md) closes the aligned family; the newer arguments there supersede the earlier chart sketch in the deficits note.
- [One-sided chart](one-sided-chart.md) and [pseudovector](pseudovector.md) lead to the [8+3 case](eight-plus-three.md), now restricted to five ordinary nodes and subject to a polynomial common-factor identity. Start at the bottom of that file; work out the exact pencil for the remaining marked sign patterns, or take the independent broader sparse-support route. No closure yet for the entire no-common-global branch (in particular masks with neither side global and some one-side-global profiles).

Sources: [official MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md), [upstream results discussion](https://github.com/Math-for-AI-Safety/MAIS/issues/94), [pinned Lean upper-bound source](https://github.com/seinari-ai/mais-lean/blob/a06426c21b532baa8c0fbd8978fb888a3a1ac759/MAIS/O62/O62Upper.lean). No publication or priority claim.
