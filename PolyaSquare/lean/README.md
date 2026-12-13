# Lean 4 verification

[FrameMoments.lean](PolyaSquare/FrameMoments.lean) computes Lebesgue moments on the comparison frame. It identifies each Ritz entry with the scaled mass and gradient integrals in Section 4 and proves the strict Rayleigh bound on domains between the comparison frame and the outer square.

[RitzInertia.lean](PolyaSquare/RitzInertia.lean) proves that Schur elimination preserves the real quadratic form up to change of coordinates. Its positive inertia gives [RitzTrialSpace.lean](PolyaSquare/RitzTrialSpace.lean) smooth polynomial trial spaces of dimensions \(7,12,16,18,29\) at the five stated scaled energies. Their restrictions remain linearly independent modulo equality almost everywhere.

[NeumannVariational.lean](PolyaSquare/NeumannVariational.lean) proves uniqueness of the weak coordinate derivatives almost everywhere and uses integration by parts to compute them on the normalized open domain. It places each trial space in \(L^2\) with square-integrable weak derivatives and proves the corresponding lower bound on the strict Neumann variational count.

[Ritz.lean](PolyaSquare/Ritz.lean) checks the rational pivot counts using Lean's compiled exact evaluator. It also proves the strict inequalities for all 38 levels in Section 6.3. [Verify.lean](Verify.lean) lists the audited theorems and exposes the dependency on the compiled evaluator.

The [paper](../paper/paper.pdf) supplies the identification of the variational count with Laplacian eigenvalue counts under compact embedding, the analytic lattice estimates and the continuous parameter enclosures. The [C++ and Python checks](../code/README.md) reproduce the shell and box certificates.

## Reproduction

Run these commands here with the pinned Lean and mathlib versions.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```
