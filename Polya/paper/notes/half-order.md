# Why a half-order estimate gives cylinder counts

An interval of length \(\ell\) attached to a base eigenfunction at energy \(\lambda<E\) contributes \(\lfloor x\rfloor\) Dirichlet modes or \(\lceil x\rceil\) Neumann modes, with \(x=\ell\sqrt{E-\lambda}/\pi\). At integers these formulas require the inclusive Dirichlet cutoff and the strict Neumann cutoff. Summing without rounding gives \(\ell R_{1/2}/\pi\). Conversely, as \(\ell\) increases, the normalized count converges to \(R_{1/2}/\pi\) at fixed energy if the base has discrete spectrum. Thus the half-order constant on a base and the counting constant on all its cylinders are equivalent for the non-strict estimates.

For the Neumann comparison, keep one longitudinal coordinate and restrict finite sums of transverse plane waves to the actual sections. Restriction decreases both positive longitudinal terms. The transverse contribution is a matrix potential with no prescribed sign. Its trace contains the section volume and a box momentum sum. The full-line determinant is expansive on the real axis and yields the required lower bound. A free phase gives strictness after averaging.

For Dirichlet data, extend each section by zero and retain the positive part of the transverse multiplier. Round lengths upwards. Propagation from the separate ends towards the common end only opens coordinates at zero position. The potential decreases in this direction. The energy of each real-frequency solution can therefore only decrease. The resulting determinant is contractive. The real-axis loss compensates for the low-dimensional excess in the spherical first mean. A supporting plane at a boundary point of a convex set puts its radial directions in one hemisphere.

A general family of sections may require both insertion and removal. Removing a coordinate at a nonzero position can increase the potential energy because the missing cross terms have no sign. This obstructs that particular energy comparison. Independently, the relation

$$
R_{1/2}(U,E)=\frac12\int_0^E\frac{N(U,s)}{\sqrt{E-s}}\,ds
$$

does not preserve the sign of an inequality when inverted. For example, on \(0<E\le1\), a model spectrum consisting of one level at \(2/3\) has count larger than \(6E/5\) just above the jump. Its half-order mean is at most \(4E^{3/2}/5\), the mean of \(6E/5\), because \((E-2/3)_+/E^3\le1/3\). This is a test of the inference only. It is not a Laplacian counterexample.
