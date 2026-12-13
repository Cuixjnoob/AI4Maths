# The exact Neumann counting defect

The obstruction in Section 10 of the [paper](../paper.pdf) tests a comparison at a single section. The following identity retains the evolution between sections. It gives a sufficient sign condition on any bounded open set and an equivalent one on a Lipschitz domain. The sign is open.

Scale to energy one, write \(m=d-1\), and take a box \((a,b)\times Q\) containing the closure of \(U\), with \(Q\) a cube of side \(L\). Use the matrices \(C,V,K=C+\varepsilon I\) of Theorem 12 and the waves of momenta \(p_j=(2\pi j+\vartheta)/L\) with \(|p_j|<1\). This time choose

$$
 W=\operatorname{diag}\sqrt{1-|p_j|^2}.
$$

There is a phase \(\vartheta\) such that

$$
 \frac{1}{\pi|Q|}\sum_j\sqrt{(1-|p_j|^2)_+}=L_{0,d}.
$$

Indeed the left side is continuous on the phase torus, and its average is the right side by slicing the unit ball. Choose any such phase. Frequencies exactly at the cutoff are omitted.

Use the solution of Lemma 10 at spectral parameter zero. Write \(P=ZG^{-1}Z^*\), \(A=W^{1/2}K^{-1}W^{1/2}\), \(B=W^{-1/2}VW^{-1/2}\), and let \(\varphi_j\in(-2\pi,0]\) be the terminal eigenangles as in that lemma. If \(n_{L,\varepsilon}\) is the strict negative index of the finite-channel form, then

$$
 \pi\big(n_{L,\varepsilon}-L_{0,d}|U|\big)
 =\int_a^b\operatorname{tr}((A-B)P)\,ds
   -\tfrac12\sum_j\varphi_j .
$$

In fact the exact derivative of the phase in Lemma 10 and its crossing formula both hold without the order hypothesis. The diagonal entries of \(V\) give \(\int\operatorname{tr}B=\pi L_{0,d}|U|\) for the selected phase. Substitution proves the identity. The terminal term is nonnegative. By restriction, nonnegativity of the whole right side suffices for the sharp Neumann bound.

For bounded Lipschitz \(U\), for all sufficiently large \(L\) and then all sufficiently small positive \(\varepsilon\) depending on the box and phase, the index equals \(N_{\mathrm N}(U,1)\). To see this, extend a basis of the strict spectral subspace to \(H^1\) on a fixed larger box by the Lipschitz extension theorem. Approximate there by polynomials in the longitudinal and transverse variables, using smooth approximation followed by polynomial approximation in the first derivatives as well as the values. This preserves strict negativity after restriction by finite dimensionality.

For each transverse coordinate replace \(x_q\) in the polynomials by

$$
 \frac{e^{2\pi i x_q/L}-1}{2\pi i/L}
$$

and multiply each resulting function once by \(e^{i\vartheta\cdot x/L}\). On the fixed box these functions converge in \(C^1\) to the polynomials uniformly over phase representatives in \([0,2\pi]^m\). All transverse frequencies are retained for large \(L\) since the polynomial degrees are fixed. The longitudinal coefficients belong to \(H^1(a,b)\). The restricted form remains strictly negative, and at fixed \(L\) this persists under the small positive kinetic perturbation. Restriction gives the reverse index inequality, proving equality.

Thus on Lipschitz domains it suffices and is necessary that the accumulated negative contribution of the trace be covered by the positive contribution and the terminal angles. The two-wave obstruction concerns the matrix order alone. It gives no sign for this integrated expression.
