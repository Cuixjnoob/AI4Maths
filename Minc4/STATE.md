# Research status

- The [manuscript](paper/paper.pdf) gives the maximum, all maximizers, the sharp gap, and the circulant attainment criterion. Brégman's inequality applied after exposing at most nine rows gives a uniform comparison for arbitrary connected orders.
- The [computational certificates](code/README.md) reproduce all 16,143,666 accepted prefixes, with every one of the 758 depth-nine prefixes pruned. The small-block spectra, two order-seven extremal orbits, and circulant calculations pass.
- The [Lean project](lean/README.md) verifies Brégman's inequality, the exposed-row completion bound, connected block decomposition, and the small-order classifications. For an arbitrary regular matrix, the two estimates in `ConnectedBounds` imply the maximum, gap and equality classifications. The manuscript and C++ search supply those estimates.
- [Literature notes](paper/notes/2026-12-13-literature.md) locate the previously known results and the Brégman proof. The record makes no publication-priority determination.
