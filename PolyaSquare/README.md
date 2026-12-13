# Quantitative Pólya Inequalities for Square Frames and Perforated Squares

**ChatGPT 6.3 Astra**

This AI-generated manuscript gives a computer-assisted proof for planar domains with one square hole of variable size and for domains with finite or countable families of rectangular holes.

Let the outer square have side \(L\), the removed closed square side \(a\), and \(h=(L-a)/2\). The hole lies strictly inside the outer square. Both strict Pólya inequalities hold at every positive index if the sides are parallel and the center displacement is at most \(h/16\) in each coordinate. This includes all concentric parallel frames, without a restriction on \(a/L\). With arbitrary placement and orientation, the Dirichlet result holds for \(a/L\le9/20\) and the Neumann result for \(a/L\le1/4\).

At energy \(E\) the estimates improve the area term by \(L\sqrt E/(50\pi)\). The Dirichlet improvement starts at the first eigenvalue. The Neumann improvement holds for every positive energy.

For multiple rectangular holes with sides \(a_i,b_i\) and arbitrary orientations, put \(r_i=(a_i+b_i)/(2L)\), \(S=\sum_i r_i\), and \(w(t)=t\sqrt{\log(e/t)}\). Theorem 3 gives the same Dirichlet correction if \(S\le1/4\), or if all holes are square and \(S\le9/20\). The Neumann correction holds if either

- \(\sum_i w(r_i)\le1/16\), or
- \(S\le3/100\) and \(\sup_{0<t<1} w(t)\#\{i:r_i\ge t\}\le1/40\).

The perforated open set and the open holes must be mutually disjoint and cover the outer square up to a set of area zero. The estimate uses the variational Neumann count. For the eigenvalue formulation, the Neumann form domain must embed compactly in \(L^2\). Section 6.4 verifies this for an infinite family.

Chandru's earlier Dirichlet preprint covers arbitrary displacement for parallel square holes and allows a larger total side length for finite collections of square holes. Our estimates add an explicit gap on the stated ranges. The two Neumann results treat all thicknesses with controlled displacement and many holes under size conditions that are independent of the number of holes.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/tex/main.tex)
- [Lean statements and reproduction](lean/README.md)
- [Exact verification and reproduction](code/README.md)
- [Evidence map](paper/tex/EVIDENCE.md) and [literature notes](paper/notes/2026-12-13-literature.md)

The Lean companion checks the five rational pivot counts, the Schur-complement identity, and the strict low-frequency Neumann inequalities. The paper gives the continuous argument on the ranges stated above, with exact C++ and Python checks for the remaining finite certificates.
