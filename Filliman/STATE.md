# Research status

- The [manuscript](paper/paper.pdf) proves the minimum and equality classification, linear stability, and the affine corollary. The proof retains an angular term in the reverse Brascamp–Lieb transport bound, then uses different rounding estimates for \(q=1\) and \(q\ge2\).
- The [Gaussian certificate](code/README.md) passes on all 49,152 midpoint nodes. Its rational bounds imply the two angular estimates after the analytic tail and discretization arguments in the paper.
- The [Lean project](lean/README.md) verifies the cone integral over a finite convex hull, the log-determinant remainder, the change-of-variables and Jensen step, the midpoint computation, and the finite-dimensional argument from the transport and angular estimates. The paper supplies the geometric identifications, the Gaussian transport hypotheses, the Hermite expectation, the continuous quadrature bounds and the stability argument.
- [Literature notes](paper/notes/2026-12-13-literature.md) give the checked relationship to the stated conjecture and the transport method. The record makes no publication-priority determination.
