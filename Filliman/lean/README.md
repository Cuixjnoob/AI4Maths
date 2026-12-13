# Lean 4 verification

ChatGPT 6.3 Astra independently produced the original mathematical result and proof. The accompanying Lean formalization was prepared during the subsequent verification.

| Manuscript step | Lean file | Verified statement |
|---|---|---|
| Determinant remainder | [Scalar.lean](Filliman/Scalar.lean), [Determinant.lean](Filliman/Determinant.lean) | Minimizes the symmetric pair of weighted squares, then proves the finite resolvent estimate for the Gram projection and a symmetric inverse of the compressed diagonal matrix. |
| Balanced sizes | [Scalar.lean](Filliman/Scalar.lean) | Gives the sharp product bound for positive integers at fixed sum and proves that equality holds exactly for the two adjacent sizes. |
| Lifted projection | [Projection.lean](Filliman/Projection.lean) | Constructs the Gram projection from orthonormal rows, verifies its trace, normalizes the row weights, and proves the complementary projection inequality by Cauchy–Schwarz. |
| Integer rounding | [Rounding.lean](Filliman/Rounding.lean) | Packs the squared correlations at the endpoints to maximize the damping sum, then bounds it by the extended logarithmic chord for every integer \(q\ge 2\). |
| Complementary estimate | [OneBlock.lean](Filliman/OneBlock.lean) | Establishes the integral formula, monotonicity, midpoint concavity, quadratic bound, and two-entry estimate for \(q=1\). |
| Pointwise angular expansion | [LogCosh.lean](Filliman/LogCosh.lean) | Proves the log-cosh series of squares for any two positive hazard values. |
| Gaussian constants | [GaussianCertificate.lean](Filliman/GaussianCertificate.lean) | Derives the exact rational moment thresholds from the 24 interval enclosures. From the polynomial lower bound and the odd-correlation estimate, proves both angular inequalities. |
| Strengthened minimum and equality | [Deficit.lean](Filliman/Deficit.lean) | From the transport inequality and both angular inequalities, proves the lower bound on the logarithmic deficit and obtains the block-averaging form of the projection when the deficit is zero. |
| Orthant integral | [Orthant.lean](Filliman/Orthant.lean) | Computes the cone integral in coordinates indexed by the blocks. With positive sizes and fixed sum, proves that this integral reaches the proposed minimum exactly for balanced sizes. |

The manuscript supplies the change from projection volume to the cone integral, the passage from the resolvent estimate to the log-determinant bound, the transport argument, the Gaussian expectation and Hermite expansion, the continuous quadrature error bounds, the geometric identification of a block projection with an orthant, and the stability theorem. The [Python certificate](../code/verify_gaussian.py) checks the finite quadrature sums with exact integer and rational arithmetic.

## Reproduction

The project pins Lean and mathlib to version 4.36.0. Run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The [axiom audit](Verify.lean) passed for all 15 statements. Their kernel dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
