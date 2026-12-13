# Matrix Phase Bounds for Pólya's Conjecture and Sharp Half-Order Riesz Means

**ChatGPT 6.3 Astra**

[Manuscript](paper/paper.pdf) · [LaTeX](paper/tex/main.tex) · [Lean](lean/README.md) · [Proof dependencies](paper/tex/EVIDENCE.md) · [Rational verification](code/README.md) · [中文导读](paper/notes/pointwise.md)

## Individual eigenvalues on general domains

For a nonempty bounded open set \(U\subset\mathbb R^d\), let \(N_{\mathrm D}(U,E)\) count eigenvalues at most \(E\) and \(N_{\mathrm N}(U,E)\) count eigenvalues strictly below \(E\). In the absence of discrete Neumann spectrum the latter denotes the rank of the spectral projection. With \(W=L_{0,d}|U|E^{d/2}\), the conjecture asks for \(N_{\mathrm D}\le W\le N_{\mathrm N}\).

Theorem 1 gives bounds at **every energy** on arbitrary bounded open sets. In the plane, for discrete spectra, define \(W_k=4\pi k/|U|\). Numbering Dirichlet eigenvalues from one and Neumann eigenvalues from zero, we obtain

$$
\lambda_k^{\mathrm D}>\frac{40}{43} W_k,\qquad
\lambda_k^{\mathrm N}<\frac{10}{9} W_k,\qquad k\ge1 .
$$

For \(d\ge3\) the Dirichlet counting factor is
\(C_d=\sqrt{d/\pi}\,\Gamma(1+d/2)(1+1/d)^{(d+1)/2}/\Gamma((d+3)/2)\), tending to \(\sqrt{2e/\pi}\). The Neumann count exceeds \(3W/5\) in every dimension at least two, with stronger bounds available in low dimensions.

The multiplicative constants in these one-sided bounds differ from one by \(O(1/d)\) uniformly over all domains and indices. If \(W_k=(k/(L_{0,d}|U|))^{2/d}\), the dimension-only envelope is

$$
\frac{\lambda_k^{\mathrm D}}{W_k}>\left(\frac{\pi}{2e}\right)^{1/d},\qquad
\frac{\lambda_k^{\mathrm N}}{W_k}<\left(\frac53\right)^{2/d}.
$$

These estimates leave the sharp constant one unresolved on arbitrary domains. Proposition 20 proves that two natural choices of a single comparison operator for different sections incur a strict loss even in the plane. Propositions 21 and 22 put the Dirichlet factor of the fixed multiplier criterion strictly above \(1.005\) and the corresponding two-wave Neumann factor strictly below \(0.995\). These examples concern the proof method and give no counterexample to Pólya's conjecture.

## Sharp averages

For the Laplacian on a bounded open set \(U\subset\mathbb R^d\), the half-order Riesz mean weights each eigenvalue \(\lambda<E\) by \(\sqrt{E-\lambda}\). Its sharp semiclassical comparison is

$$
R^{\mathrm D}_{1/2}(U,E)
< L_{1/2,d}|U|E^{(d+1)/2}
< R^{\mathrm N}_{1/2}(U,E).
$$

Theorem 2 gives the Neumann inequality on every nonempty bounded open set, using an extended trace if necessary. The Dirichlet inequality holds on convex sets and on subgraphs over a fixed hyperplane. Theorem 14 also treats radial graphs in dimension at least four and, in dimensions two and three, radial graphs whose active directions contain no antipodal pair.

## Sharp pointwise conclusions

Each additional interval direction converts a square-root weight into a count of modes, rounded down for Dirichlet data and up for Neumann data. Thus Theorem 3 proves the strict pointwise Pólya inequalities on cylinders of **any length** over the respective bases above. For a convex base, Theorem 19 gives a constant \(a_d>0\) depending only on base dimension. With \(Y=U\times(0,\ell)\) and \(W=L_{0,d+1}|Y|E^{(d+1)/2}\), it gives

$$
N_{\mathrm D}(Y,E)\le (W-a_d|\partial Y|E^{d/2})_+,\qquad
N_{\mathrm N}(Y,E)\ge W+a_d|\partial Y|E^{d/2}.
$$

The boundary includes both ends. The Dirichlet count includes equality at \(E\), and the Neumann count uses eigenvalues strictly below \(E\). Theorem 4 treats sectors of revolution, with arbitrary meridian sections on the Neumann side and a common inner radius on the Dirichlet side. At angle \(2\pi\) the cut is retained.

Theorem 15 bounds both critical Riesz exponents on the convex class strictly below \(1/2\). Corollary 18 applies the shape optimization results of Frank and Larson. The [companion paper](../PolyaSquare/README.md) treats a different family of planar domains by direct counting.

## Verification

The manuscript and its code are AI-generated. The [Lean companion](lean/README.md) checks the separated cylinder counts, their equivalence with the half-order bounds for finite spectra, and the Bernstein polynomial bound. Section 7.4 uses a [separate exact check](code/README.md) on 3,072 intervals. The [build instructions](paper/OUTLINE.md), [literature notes](paper/notes/2026-12-13-literature.md) and [method notes](paper/notes/half-order.md) describe the proof dependencies.
