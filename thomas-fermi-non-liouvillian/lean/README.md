# Lean 4 Verification

The mathematical result and its original derivation were generated solely by ChatGPT 6.2 Sol. The Lean code is AI-generated. No human contributed to the mathematics presented here.

| Manuscript step | Lean file | Verified statement |
|---|---|---|
| Scaling and coordinate changes | [Scaling.lean](ThomasFermi/Scaling.lean) | Given the algebraic identities for the derivatives and positive square root, proves the scaling identity, the two-variable system, and the derivative identities in the coordinates at infinity. |
| Differential fields and leading terms | [AlgebraicReduction.lean](ThomasFermi/AlgebraicReduction.lean) | Proves that the derivative of an algebraic element belongs to the simple extension it generates. The leading-coefficient equation forces a constant leading coefficient, and the leading-term comparison rules out negative Laurent order. |
| Coefficients at infinity | [Certificate.lean](ThomasFermi/Certificate.lean) | Proves divisibility of the branch residual by \(z^8\) and the common seventh-order coefficient \(192125/43046721\) for both signs. |
| Invariant-polynomial obstruction | [Obstruction.lean](ThomasFermi/Obstruction.lean) | Over a differential field of characteristic zero, given a constant square root of \(48/5\) and the normalized invariant equation, rules out a positive-degree monic solution. The proof uses [LeadingPolynomial.lean](ThomasFermi/LeadingPolynomial.lean) and [Infinity.lean](ThomasFermi/Infinity.lean). |
| Differential-field tower | [Tower.lean](ThomasFermi/Tower.lean) | Proves the one-step transcendence-degree inequality and that a finite chain from 2 to 0 must pass through 1. |

The manuscript supplies the reduction from an algebraic relation of the solution pair to a monic invariant polynomial in the original coordinates, then to the normalized equation at infinity. It also supplies the application to the real boundary-value germ. The Lean project verifies the statements in the table.

## Reproduction

The project uses Lean 4.36.0. The mathlib revision is pinned in `lake-manifest.json`. Run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The build and axiom audit passed on December 7, 2026. For all ten audited theorems, the transitive axiom dependencies are a subset of `propext`, `Classical.choice`, and `Quot.sound`. The project sources contain no proof placeholders or custom axioms.

Lake stores local dependencies and build artifacts in `.lake/`, which `.gitignore` excludes.
