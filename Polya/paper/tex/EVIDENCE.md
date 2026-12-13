# Proof and verification map

| Statement | Evidence and scope |
|---|---|
| Lemma 4 | For compactly supported Hermitian potentials, the Wronskian gives the real-axis inequality for the inverse transmission determinant. A Gram matrix identifies the precise order of each zero. The expansion at imaginary infinity gives the first trace bound of Laptev and Weidl. Truncation with uniform control of the negative index covers an integrable first moment. |
| Lemma 5 | Extend the channels by free half-lines at their common endpoint. The opposite determinant bound follows from monotone energy and Hadamard's inequality. Here the lower bound on the order of a zero suffices. The Poisson integral retains the real-axis loss. |
| Proposition 6 and Theorem 1 | Restriction of box waves gives the Neumann comparison on arbitrary sections. For Dirichlet data, extension by zero, the positive part of the transverse multiplier and upper rounding of lengths give Lemma 5. Phase averaging gives the constant and strictness. Convex Dirichlet data also use Theorem 7. |
| Theorems 2 and 3 | Left and right sums convert the integrated index to an interval or angular count. In logarithmic radius the weight is \(e^{2s}\). The Dirichlet endpoint follows by taking the upper energy limit at a fixed phase. |
| Theorem 7 | Section 5.1 gives the angular multiplicities, including the doubled odd degrees when opposite rays are disjoint. Section 5.2 estimates the loss by a Fourier representation and a column energy inequality. Section 5.3 proves the large-radius comparison, using the shifted sphere estimate of Buoso et al. for \(m\ge3\). |
| Finite part of Theorem 7 | [verify_radial.py](../../code/verify_radial.py) checks the remaining 3,072 whole height intervals in Section 5.4. See the [run description and output](../../code/README.md). No PDE eigenvalues are estimated numerically. |
| Theorem 8 and Lemmas 9–10 | A controlled width gives a strict gain after partial phase averaging. For large diameter the Dirichlet estimate uses slabs with free ends. The uniform high-energy estimate of Frank and Larson, Theorem 3.3, and interpolation give critical exponents below \(1/2\). Their Theorem 4.4 gives the signed boundary terms. |
| Corollary 11 | The half-order hypotheses are verified in dimension \(d-1\). Frank and Larson, Proposition 3.1 and Theorems 1.1 and 1.3, then yield the extremal coefficient and the shape conclusion. The error assumed for near optimizers is smaller than the second term. |
| Theorem 12 | The half-order remainders pay for the lateral surface. In short cylinders Plancherel and localization in an inball give a lower bound on the number of modes away from rounding thresholds. The Dirichlet correction is truncated at zero. |

The [source notes](../notes/2026-12-13-literature.md) distinguish earlier results from the deductions here. The analytic argument has not been checked by a proof assistant.
