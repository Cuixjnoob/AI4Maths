# Lean 4 verification

[Cylinders.lean](Polya/Cylinders.lean) verifies the longitudinal mode formulas for a finite transverse spectrum. It includes equality at the Dirichlet cutoff and excludes equality at the Neumann cutoff. The rounding errors are bounded by the number of transverse entries, which proves both equivalences between the half-order inequality and the corresponding counting inequality at all interval lengths.

[Bernstein.lean](Polya/Bernstein.lean) proves the power-to-Bernstein change of basis for the polynomial in Section 5.3. Exact rational arithmetic bounds every coefficient from below by \(12/1000\), which gives the same positive lower bound on the entire interval \([0,2]\).

Separation of the Laplacian and the half-order, phase and radial estimates are supplied by the [paper](../paper/paper.pdf). The [Python programs](../code/README.md) reproduce the other numerical bounds and the 3,072 radial intervals.

## Reproduction

Run these commands here with the pinned Lean and mathlib versions.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) lists the audited theorems.
