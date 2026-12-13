# Research status

- The [manuscript](paper/paper.pdf) proves the minimum and equality classification, linear stability, and the affine corollary. The proof retains an angular term in the reverse Brascamp–Lieb transport bound, then uses different rounding estimates for \(q=1\) and \(q\ge2\).
- The [Gaussian certificate](code/README.md) passes on all 49,152 midpoint nodes. Its rational bounds imply the two angular estimates after the analytic tail and discretization arguments in the paper.
- The [Lean project](lean/README.md) verifies the finite-dimensional reduction from supplied transport and angular estimates, the moment threshold arithmetic, and the resulting block-averaging equality condition. The determinant integral, transport, Hermite expectation, continuous quadrature bounds, and stability geometry are proved in the paper.
- [Literature notes](paper/notes/2026-12-13-literature.md) give the checked relationship to the stated conjecture and the transport method. The record makes no publication-priority determination.
