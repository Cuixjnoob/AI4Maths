# Lean 4 Verification

The mathematical result and its original derivation were generated solely by ChatGPT 6.2 Sol. The Lean code is AI-generated. No human contributed to the mathematics presented here.

| Manuscript step | Lean file | Verified statement |
|---|---|---|
| Scaling and coordinate changes | [Scaling.lean](ThomasFermi/Scaling.lean) | Given the algebraic identities for the derivatives and positive square root, proves the scaling identity, the two-variable system, and the derivative identities in the coordinates at infinity. |
| Differential fields and leading terms | [AlgebraicReduction.lean](ThomasFermi/AlgebraicReduction.lean) | Proves that the derivative of an algebraic element belongs to the simple extension it generates. The leading-coefficient equation forces a constant leading coefficient, and the leading-term comparison rules out negative Laurent order. |
| Invariant in the original coordinates | [OriginalInvariant.lean](ThomasFermi/OriginalInvariant.lean) | Uses a minimal polynomial and Gauss's lemma to find a primitive relation, then proves that a solution with a transcendental first coordinate and algebraically dependent pair yields a positive-degree monic invariant with scalar cofactor. |
| Rescaling at infinity | [InfinityCoordinates.lean](ThomasFermi/InfinityCoordinates.lean) | Derives the cofactor after substituting \(T=z^{-2}\) and \(Y=z^{-5}h\), verifies the two vanishing coefficients of its polynomial representative, and invokes the normalized obstruction once the regular representatives are supplied. |
| Coordinate field at infinity | [InfinityFraction.lean](ThomasFermi/InfinityFraction.lean) | Extends the derivation from the polynomial ring to its fraction field and proves injectivity of evaluation at the two coordinate generators. |
| Regular representatives | [RegularRepresentatives.lean](ThomasFermi/RegularRepresentatives.lean) | Given the weighted degree bounds on the invariant and the degree bound on its cofactor, constructs the rescaled polynomial representatives and derives the contradiction in the coordinate fraction field. |
| Coefficients at infinity | [Certificate.lean](ThomasFermi/Certificate.lean) | Proves divisibility of the branch residual by \(z^8\) and the common seventh-order coefficient \(192125/43046721\) for both signs. |
| Invariant-polynomial obstruction | [Obstruction.lean](ThomasFermi/Obstruction.lean) | Over a differential field of characteristic zero, given a constant square root of \(48/5\) and the normalized invariant equation, rules out a positive-degree monic solution. The proof uses [LeadingPolynomial.lean](ThomasFermi/LeadingPolynomial.lean) and [Infinity.lean](ThomasFermi/Infinity.lean). |
| Differential-field tower | [Tower.lean](ThomasFermi/Tower.lean) | Proves the one-step transcendence-degree inequality and that a finite chain from 2 to 0 must pass through 1. |

The paper supplies the Laurent degree comparison used to derive those bounds for the monic invariant, and the application to the real boundary-value germ.

## Reproduction

The project uses Lean 4.36.0. The mathlib revision is pinned in `lake-manifest.json`. Run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The [axiom audit](Verify.lean) lists the formal statements. Their transitive axiom dependencies are a subset of `propext`, `Classical.choice`, and `Quot.sound`.

Lake stores local dependencies and build artifacts in `.lake/`, which `.gitignore` excludes.
