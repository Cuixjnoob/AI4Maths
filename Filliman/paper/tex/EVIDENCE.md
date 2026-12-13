# Proof and verification map

The supplied [original manuscript](<../../Filliman .pdf>) is the source of the result, proof and moment table. The revised TeX follows the [Thomas–Fermi article](../../../thomas-fermi-non-liouvillian/paper/tex/main.tex). The initial [revision record](../diffs/INDEX.md) tracks the English edition.

| Claim in the current paper | Mathematical evidence | Computational verification |
|---|---|---|
| Exact minimum value and all balanced minimizers | Sections 2–4, including the change from volume to the cone integral and its evaluation on block-averaging projections | [Determinant.lean](../../lean/Filliman/Determinant.lean) verifies the finite matrix estimate from a supplied symmetric inverse. [Deficit.lean](../../lean/Filliman/Deficit.lean) derives the logarithmic deficit and block-averaging equality from the transport and angular hypotheses. [Orthant.lean](../../lean/Filliman/Orthant.lean) evaluates the orthant integral on positive block sizes and proves sharp balancing. |
| Both angular bounds for all correlations | Section 3 and Appendix A, using a series of squares, the Gaussian Hermite expectation, and the moment enclosures | [LogCosh.lean](../../lean/Filliman/LogCosh.lean) proves the pointwise expansion. [GaussianCertificate.lean](../../lean/Filliman/GaussianCertificate.lean) proves the implications from the stated intervals and Hermite estimates. [verify_gaussian.py](../../code/verify_gaussian.py) checks 24 centers on 49,152 nodes and the rational error budget. |
| Linear stability and sharp exponent | Section 5 derives block recovery, volume growth around a balanced partition, and the rotating-subspace upper bound on the deficit | The geometric argument is provided in the manuscript. |
| Affine inequality and equality | Section 6 uses Cauchy–Binet after whitening the centered points | The proof is provided in the manuscript. |
