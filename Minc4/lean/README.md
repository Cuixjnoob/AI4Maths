# Lean verification of the degree-four permanent result

The original mathematical result and proof were produced independently by ChatGPT 6.3 Astra. This Lean companion was developed during the subsequent verification.

| Manuscript step | Lean file | Kernel-checked conclusion |
|---|---|---|
| Orders and permanents of the five representatives | [Witnesses.lean](Minc4/Witnesses.lean) | Each encoded matrix is 0–1 and degree four, and its permanent is respectively 24, 44, 82, 148 or 148. F and G are inequivalent under row and column permutations. Double counting gives equal row and column orders for any rectangular block whose row and column sums are four. |
| Permanent of a block decomposition | [BlockPermanent.lean](Minc4/BlockPermanent.lean) | The permanent is invariant under independent row and column relabelling and factors over square diagonal blocks. |
| Directed rounding in the prefix search | [PrefixWeights.lean](Minc4/PrefixWeights.lean) | Each accepted integer comparison implies the strict real threshold for the supplied counts of local matchings. The weighted sum fits signed 64-bit arithmetic at the stated count and weight limits. |
| Ratios for suboptimal components | [LargeComponents.lean](Minc4/LargeComponents.lean) | The manuscript's bounds at orders 6, 7, 8 and at every order at least 9 imply the strict fractional bound for each nonextremal component. |
| Maximization and sharp gap for arbitrary orders | [OptimalBlocks.lean](Minc4/OptimalBlocks.lean), [Components.lean](Minc4/Components.lean), [BlockPermanent.lean](Minc4/BlockPermanent.lean) | Under the stated local bounds and classifications, the maximum formula, its equality cases, and the sharp gap with its equality cases hold for any supplied matrix decomposition. |
| Attainment at the matrix level | [MatrixAttainment.lean](Minc4/MatrixAttainment.lean) | A degree-four 0–1 matrix attains the candidate at every order at least four. At each order \(4j+7\) with \(j\ge1\), a degree-four 0–1 matrix distinct in value from the candidate attains the ratio \(444/451\). |

The matrix upper bounds accept a decomposition and the hypothesis `AllValid`. For each block this hypothesis records either a classified extremal type or a strict local inequality `451 * p < 444 * optimum m` at order `m`. The manuscript supplies the graph decomposition, the application of Brégman's inequality, and the coverage argument for the prefix search. The [computational certificates](../code/README.md) check the connected-prefix enumeration and the small-order classifications.

## Reproduction

The project pins Lean 4.36.0 and the mathlib revision recorded in `lake-manifest.json`. Run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The witnesses are evaluated by the Lean kernel. The declarations audited by [Verify.lean](Verify.lean) depend only on Lean's standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`. Lake stores the build and dependency cache under the ignored `.lake/` directory.
