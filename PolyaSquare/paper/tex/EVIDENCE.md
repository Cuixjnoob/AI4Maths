# Proof and verification map

| Claim | Analytic argument | Exact check |
|---|---|---|
| Theorem 1 and Corollary 2 | Section 1 uses inclusive Dirichlet and strict Neumann counts. Section 2 scales the domain and derives the form comparisons, including all four mixed corner spectra. | The two parameter covers check the two stated families separately. |
| Lemma 4 and the large-square regime | Section 3.1 derives a lattice bound by a smoothed disk indicator and an explicit estimate for its Fourier transform. The axis terms distinguish open and closed disks. | [verify_square.cpp](../../code/verify_square.cpp) checks 85,766,122 squared-radius intervals. [verify_ritz.py](../../code/verify_ritz.py) checks the initial Bessel bounds and the enclosure of \(\pi\). |
| Thin-wall regime | Section 3.2 estimates the strips by a concave quarter-circle sum and the corner counts by midpoint rounding. | No computation is needed in this regime beyond the elementary inequalities given in the text. |
| Lemma 5 | Section 4.1 imposes eleven orthogonality constraints and uses the two interchange symmetries at square level 20 to bound the remaining Rayleigh quotients. | [verify_ritz.py](../../code/verify_ritz.py) checks the sine-integral inequalities by rational Taylor bounds. |
| Neumann trial spaces | Section 4.2 restricts low-degree polynomials to the frame and compares their mass and energy to fixed forms. The freely placed case uses four outer-square modes. | The same Python program checks all five inertia counts in equation (11) by exact rational elimination. |
| Continuous parameter coverage | Section 5 justifies enclosure, rounding direction and monotonicity for every box. | [verify_square.cpp](../../code/verify_square.cpp) certifies 914,452 aligned leaves and 169,081 free leaves. The run uses no sampled PDE eigenvalues. |
| Theorem 3, Dirichlet | Section 6.1 uses subtraction, quarter-ellipse cells for rectangles, and a sharper bound on the square deficit for square holes. | [verify_square.cpp](../../code/verify_square.cpp) checks the additional ratio estimates in Lemma 4. |
| Theorem 3, Neumann | Section 6.2 uses a finite-dimensional positive subspace, a trace integral and a frequency-dependent split of hole sizes. Section 6.4 proves compactness for the example with infinitely many holes. | Section 6.3 requires 38 inequalities. [verify_ritz.py](../../code/verify_ritz.py) compares each level using integer indices and exact fractions. |

The [literature notes](../notes/2026-12-13-literature.md) record the checked versions and the extent of the earlier results. No theorem in the manuscript relies on the validity of an unverified announcement about the general Pólya conjecture. The argument has no proof-assistant formalization.
