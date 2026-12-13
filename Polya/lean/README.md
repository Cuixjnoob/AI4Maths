# Lean 4 verification

[IntervalModes.lean](Polya/IntervalModes.lean) classifies the classical Dirichlet and Neumann eigenfunctions of the interval. [IntervalMixedModes.lean](Polya/IntervalMixedModes.lean) gives the classification for both mixed endpoint conditions. The modules prove the orthogonality of the explicit modes and their energy identities against tests with integrable derivatives and the appropriate endpoint conditions.

[IntervalHalfOrder.lean](Polya/IntervalHalfOrder.lean) proves the strict one-dimensional half-order Riesz mean inequalities at all positive energies and for all positive lengths. For a nonempty family of intervals of finite total length, it sums the strict inequalities in the extended nonnegative reals, which allow an infinite Neumann mean.

[Cylinders.lean](Polya/Cylinders.lean) proves the longitudinal rounding formulas for a finite transverse spectrum. The Dirichlet cutoff is inclusive and the Neumann cutoff is strict. The errors are bounded by the number of transverse entries, which proves the equivalences between the half-order inequality and the counting inequality at all interval lengths. [ModeIndex.lean](Polya/ModeIndex.lean) identifies those counts with the maximal dimensions of sign subspaces for the corresponding diagonal forms on finitely supported coefficients.

[Bernstein.lean](Polya/Bernstein.lean) proves the power-to-Bernstein change of basis for the polynomial in Section 5.3. Exact rational arithmetic bounds every coefficient from below by \(12/1000\), which gives the same positive lower bound on the entire interval \([0,2]\).

The [paper](../paper/paper.pdf) supplies the separation argument on the Laplacian form domains and the higher-dimensional half-order, phase and radial estimates. The [Python programs](../code/README.md) reproduce the other numerical bounds and the 3,072 radial intervals.

## Reproduction

Run these commands here with the pinned Lean and mathlib versions.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) lists the audited theorems.
