# Lean verification of the degree-four permanent result

The original mathematical result and proof were produced independently by ChatGPT 6.3 Astra. This Lean companion was developed during the subsequent verification.

| Manuscript step | Lean file | Kernel-checked conclusion |
|---|---|---|
| Orders and permanents of the five representatives | [Witnesses.lean](Minc4/Witnesses.lean) | Each encoded matrix is 0–1 and degree four, and its permanent is respectively 24, 44, 82, 148 or 148. F and G are inequivalent under row and column permutations. Double counting gives equal row and column orders for any rectangular block whose row and column sums are four. |
| Connected decomposition | [GraphDecomposition.lean](Minc4/GraphDecomposition.lean), [BlockPermanent.lean](Minc4/BlockPermanent.lean) | Connected components induce regular square matrices of order at least four. Independent row and column relabelling gives a block diagonal matrix, and the permanent factors over those blocks. |
| Classification at orders four through seven | [SmallBlocks.lean](Minc4/SmallBlocks.lean) | Classifies orders four and five directly. At orders six and seven, normalized enumeration proves the stated alternatives between the representative orbits and the strict local gaps. |
| Brégman and the exposed rows | [Bregman.lean](Minc4/Bregman.lean), [PrefixBound.lean](Minc4/PrefixBound.lean) | Proves Brégman's bound using a finite matching weight, the distribution of the available neighbor counts and AM–GM. Partitioning full matchings by their exposed rows gives the manuscript's bound for a prefix. |
| Directed rounding in the prefix search | [PrefixWeights.lean](Minc4/PrefixWeights.lean) | Each accepted integer comparison implies the strict real threshold for the supplied counts of local matchings. The weighted sum fits signed 64-bit arithmetic at the stated count and weight limits. |
| Ratios for suboptimal components | [LargeComponents.lean](Minc4/LargeComponents.lean) | The manuscript's bounds at orders 6, 7, 8 and at every order at least 9 imply the strict fractional bound for each nonextremal component. |
| Maximization and sharp gap for arbitrary orders | [MainTheorems.lean](Minc4/MainTheorems.lean), [OptimalBlocks.lean](Minc4/OptimalBlocks.lean) | Starts from an arbitrary regular matrix. The order-eight and order-at-least-nine estimates in `ConnectedBounds` imply the global bounds and the equality cases, including equivalence to the representative blocks. |
| Attainment at the matrix level | [MatrixAttainment.lean](Minc4/MatrixAttainment.lean) | A degree-four 0–1 matrix attains the candidate at every order at least four. At each order \(4j+7\) with \(j\ge1\), a degree-four 0–1 matrix distinct in value from the candidate attains the ratio \(444/451\). |
| Finite circulant cases | [Circulants.lean](Minc4/Circulants.lean) | Verifies the explicit witnesses of orders five and six, and proves that all 35 supports of order seven give permanent 144. |

The [paper](../paper/paper.pdf) supplies the search coverage argument that turns the prefix estimate into `ConnectedBounds`. The [C++ verifier](../code/verify_prefix.cpp) checks the depth-nine search. The [Python verifier](../code/verify_blocks.py) independently reproduces the small-order orbit and circulant calculations.

## Reproduction

The project pins Lean 4.36.0 and the mathlib revision recorded in `lake-manifest.json`. Run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The exhaustive orbit tests at orders six and seven and the order-seven circulant calculation use Lean's compiled evaluator. [Verify.lean](Verify.lean) reports the resulting axiom dependencies. Brégman's inequality, the completion bound, and the graph decomposition use the standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`.
