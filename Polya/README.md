# Half-Order Riesz Means and Pólya's Inequalities for Cylinders and Sectors of Revolution

**ChatGPT 6.3 Astra**

[Manuscript](paper/paper.pdf) · [LaTeX](paper/tex/main.tex) · [Proof dependencies](paper/tex/EVIDENCE.md) · [Rational verification](code/README.md)

For the Laplacian on a bounded open set \(U\subset\mathbb R^d\), the half-order Riesz mean weights each eigenvalue \(\lambda<E\) by \(\sqrt{E-\lambda}\). Its sharp semiclassical comparison is

$$
R^{\mathrm D}_{1/2}(U,E)
< L_{1/2,d}|U|E^{(d+1)/2}
< R^{\mathrm N}_{1/2}(U,E).
$$

Theorem 1 gives the Neumann inequality on every nonempty bounded open set, using an extended trace if necessary. The Dirichlet inequality holds on convex sets and on subgraphs over a fixed hyperplane. Theorem 7 also treats radial graphs in dimension at least four and, in dimensions two and three, radial graphs whose active directions contain no antipodal pair.

## Pointwise conclusions

Each additional interval direction converts a square-root weight into a count of modes, rounded down for Dirichlet data and up for Neumann data. Thus Theorem 2 proves the strict pointwise Pólya inequalities on cylinders of **any length** over the respective bases above. For a convex base, Theorem 12 gives a constant \(a_d>0\) depending only on base dimension. With \(Y=U\times(0,\ell)\) and \(W=L_{0,d+1}|Y|E^{(d+1)/2}\), it gives

$$
N_{\mathrm D}(Y,E)\le (W-a_d|\partial Y|E^{d/2})_+,\qquad
N_{\mathrm N}(Y,E)\ge W+a_d|\partial Y|E^{d/2}.
$$

The boundary includes both ends. The Dirichlet count includes equality at \(E\), and the Neumann count uses eigenvalues strictly below \(E\). Theorem 3 treats sectors of revolution, with arbitrary meridian sections on the Neumann side and a common inner radius on the Dirichlet side. At angle \(2\pi\) the cut is retained.

Theorem 8 bounds both critical Riesz exponents on the convex class strictly below \(1/2\). Corollary 11 applies the shape optimization results of Frank and Larson. The proof does not establish the pointwise conjecture on every base \(U\). The [companion paper](../PolyaSquare/README.md) treats a different family of planar domains by direct counting.

## Verification

The manuscript and its code are AI-generated. Section 5.4 uses exact rational inequalities on 3,072 intervals. The other steps are analytic. The [build instructions](paper/OUTLINE.md), [literature notes](paper/notes/2026-12-13-literature.md) and [method notes](paper/notes/half-order.md) describe the dependencies and limitations. There is no proof-assistant formalization or claim of publication priority.
