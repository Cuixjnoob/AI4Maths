# Lean 4 verification

ChatGPT 6.3 Astra independently produced the original mathematical result and proof. The accompanying Lean formalization was prepared during the subsequent verification.

| Manuscript step | Lean file | Verified statement |
|---|---|---|
| Cone normalization | [Cone.lean](Filliman/Cone.lean) | Identifies the positive-height cone over a finite convex hull and evaluates its exponential integral as base volume times the height factor. |
| Determinant remainder | [Scalar.lean](Filliman/Scalar.lean), [Determinant.lean](Filliman/Determinant.lean), [LogDet.lean](Filliman/LogDet.lean) | Proves the resolvent estimate and the sharp log-cosh remainder for a matrix with orthonormal rows and positive diagonal multipliers. |
| Transport steps | [Transport.lean](Filliman/Transport.lean), [LogCoshShift.lean](Filliman/LogCoshShift.lean) | Proves change of variables followed by Jensen under the stated transport hypotheses, and the shift inequality for a sign-symmetric expectation. |
| Balanced sizes | [Scalar.lean](Filliman/Scalar.lean) | Gives the sharp product bound for positive integers at fixed sum and proves that equality holds exactly for the two adjacent sizes. |
| Lifted projection | [Projection.lean](Filliman/Projection.lean) | Constructs the Gram projection from orthonormal rows, verifies its trace, normalizes the row weights, and proves the complementary projection inequality by Cauchy–Schwarz. |
| Integer rounding | [Rounding.lean](Filliman/Rounding.lean) | Packs the squared correlations at the endpoints to maximize the damping sum, then bounds it by the extended logarithmic chord for every integer \(q\ge 2\). |
| Complementary estimate | [OneBlock.lean](Filliman/OneBlock.lean) | Establishes the integral formula, monotonicity, midpoint concavity, quadratic bound, and two-entry estimate for \(q=1\). |
| Pointwise angular expansion | [LogCosh.lean](Filliman/LogCosh.lean) | Proves the log-cosh series of squares for any two positive hazard values. |
| Gaussian constants | [GaussianMidpoint.lean](Filliman/GaussianMidpoint.lean), [GaussianCertificate.lean](Filliman/GaussianCertificate.lean) | Checks positivity and the 24 fixed-point sums at 49,152 nodes, derives the moment thresholds from continuous enclosures, and proves both angular inequalities from the Hermite bounds. |
| Strengthened minimum and equality | [Deficit.lean](Filliman/Deficit.lean) | From the transport inequality and both angular inequalities, proves the lower bound on the logarithmic deficit and obtains the block-averaging form of the projection when the deficit is zero. |
| Orthant integral | [Orthant.lean](Filliman/Orthant.lean) | Computes the cone integral in coordinates indexed by the blocks. With positive sizes and fixed sum, proves that this integral reaches the proposed minimum exactly for balanced sizes. |

The manuscript identifies the convex hull in cone coordinates, checks the hypotheses for the Gaussian transport map, and supplies the Hermite expansion, the analytic quadrature errors, the geometry of the block orthant and the stability theorem. The [Python certificate](../code/verify_gaussian.py) independently checks the finite quadrature sums.

## Reproduction

The project pins Lean and mathlib to version 4.36.0. Run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The [axiom audit](Verify.lean) exposes the compiler-backed equality used for midpoint totals. The remaining audited results use only `propext`, `Classical.choice`, and `Quot.sound`.
