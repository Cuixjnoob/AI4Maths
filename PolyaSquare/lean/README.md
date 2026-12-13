# Lean 4 verification

[Ritz.lean](PolyaSquare/Ritz.lean) constructs the five rational matrices from the monomial moments in Section 4. The pivot computation verifies that the pivots are nonzero with positive counts \(7,12,16,18,29\). The Schur complement identity proves the change of coordinates at one elimination step. The same module proves the strict inequality involving \(\pi\) and \(\sqrt{\sigma_k}\) for all 38 levels in Section 6.3.

The pivot count uses Lean's compiled exact evaluator. [Verify.lean](Verify.lean) exposes that dependency in the axiom audit. The [paper](../paper/paper.pdf) supplies the variational argument, the analytic lattice estimates and the continuous parameter enclosures. The [C++ and Python checks](../code/README.md) reproduce the shell and box certificates.

## Reproduction

Run these commands here with the pinned Lean and mathlib versions.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```
