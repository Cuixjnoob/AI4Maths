# Research status

The [paper](paper/paper.pdf) studies the pointwise Dirichlet and Neumann conjectures simultaneously. Theorem 1 gives bounds for every index on unrestricted bounded open sets. In dimension two its factors relative to the individual Weyl benchmark are \(40/43\) for the Dirichlet lower bound and \(10/9\) for the Neumann upper bound. A complete proof with both factors equal to one has not been obtained.

The sharp results concern half-order means, cylinders, sectors and the convex-class optimization problem. Theorem 19 includes both end faces in the cylinder correction. The [finite certificate](code/README.md) for Theorem 14 has been run and its interval counts reproduced.

The two proofs in Sections 4 and 5 address pointwise counting directly. Neither requires the common endpoint used in the Dirichlet half-order argument. Section 10 identifies two strict limitations of applying a universal comparison separately to each transverse section. To go further one would have to use additional information, for example the evolution of the boundary data between successive sections. Inverting a half-order inequality by differentiation would also require an additional sign argument.

The [Lean project](lean/README.md) verifies the classical interval modes, the strict half-order interval estimates and their summation over a family of finite total length, the finite-support coefficient indices for cylinder modes, and the Bernstein lower bound in Section 5.3. The form-domain separation and the higher-dimensional spectral estimates are proved in the manuscript. See the [proof map](paper/tex/EVIDENCE.md), [notes](paper/notes/INDEX.md) and the [square-frame project](../PolyaSquare/README.md).
