# Square frames and perforated squares

The specific question is whether a square hole may have any relative size while preserving the two pointwise Pólya inequalities. The four papers below were read in full in the indicated versions, including all proof sections. The discussion distinguishes prior results from the argument in this project.

## Thin frames

Kefeng Liu and Liangdi Zhang, [Pólya inequalities on thin planar networks](https://arxiv.org/abs/2611.19186v1)(2611), v1, submitted 14 November 2026, 28 pages. The PDF read for this review has SHA-256 `7f5f24470ef3faad1c4024ffd984d270181d5385b215ff08c42e1d2f55ae0740`.

The authors cut a network neighborhood into rectangular strips and fixed vertex junctions. Mixed boundary conditions give the needed signs on long strips. A fixed-domain Weyl remainder bounds losses on the junctions. The estimates apply to sufficiently thin neighborhoods of polygonal graphs with cycles as well as trees. Longitudinal trial functions on long chains also give smooth approximants whose area and Hausdorff distance converge while their spectra degenerate.

- Theorem 1.3 on page 4, with its proof on page 25, treats rectangular frames with constant thickness \(h\) and inner side lengths \(a_1,a_2\). It suffices that \(a_1+a_2\ge(18+6\sqrt 2)h\) for Dirichlet or \(a_1+a_2\ge200h\) for Neumann.
- Lemma 3.2 on page 7 uses a lower trapezoid estimate on a quarter circle. Section 3.2 of the present paper uses this estimate, supplies a companion upper estimate and records the proof of both.
- Lemmas 5.2 and 5.3 on pages 10–12 and Section 9 on pages 24–25 estimate the corner contributions by relaxing to pure Neumann or pure Dirichlet counts after the cuts. Keeping both half-integer indices, exploiting the two complementary widths on each coordinate axis and switching to a second comparison when the wall is thick are distinct ingredients of the present proof.

## Small holes

Xiang He, Renjin Jiang, Fanghua Lin and Zuoqin Wang, [New Qualitative and Quantitative Estimates for Neumann Eigenvalues toward Pólya's Conjecture](https://arxiv.org/abs/2610.19455v1)(2610), v1, submitted 14 October 2026, 29 pages. The PDF read for this review has SHA-256 `e9d053005bee4d759e3241a5edff5416af035711d571b110e48a0783ca73be7d`.

The paper starts from a Neumann counting estimate with both a uniform positive surplus and a boundary-order term. It shows that sufficiently small holes preserve this estimate. At high energies it subtracts the removed domain's count using variational bracketing. At low energies it restricts finitely many eigenfunctions of the original domain and controls the resulting mass loss. It also treats classes of tilings, products, balls and the disk, with explicit parameters for some domains.

- Theorem 1.1 and the remarks on pages 2–3 state the qualitative removal result, including polygonal holes under the needed remainder estimate. Theorem 1.2 on page 3 treats finitely many cubes.
- Section 3, especially Lemma 3.1 on page 11, gives the high/low energy argument. Theorem 4.4 on page 16 takes a square of side \(\pi\) and, for a single square hole, gives the sufficient side bound \(1/60\).
- Section 6.1 on pages 23–24 uses monomial trial spaces and rational inertia for a disk. Here the enclosing and inscribed squares yield a different pair of forms for uncertain hole locations. The estimates in Section 4 of the manuscript use no small-hole asymptotic constant.

The discussion following Theorem 1.2 on pages 3–4 explains why directly subtracting all removed Neumann counts loses one zero mode per hole. Theorem 3 in the present manuscript keeps only a finite family of holes for this subtraction, estimates all remaining holes together by a weighted trace, and controls the dimension of the lost trial space. This is the basis for a countable family with conditions stated only in terms of its side lengths.

## Dirichlet removal from strip tilings

Renjin Jiang and Fanghua Lin, [Pólya’s conjecture up to \(\epsilon\)-loss and quantitative estimates for the remainder of Weyl’s law](https://arxiv.org/abs/2507.04307v4)(2507), v4, submitted 27 May 2026, 42 pages. PDF SHA-256 is 50daa73c380389932d22185b5420584e755faf6b003aeaa974eef6436d97d2e7.

The authors refine one-dimensional Riesz means to get signed estimates for products and strip tilings. The improvement in the Dirichlet count pays for subtracting complementary cube counts. The later Whitney covering estimates give quantitative Weyl remainders with a loss for general Lipschitz domains.

- Definition 1.14 and Theorem 1.15 on page 9 allow finitely or countably many disjoint cubes. For a square the condition on the sum of relative side lengths is \(S\le1/(2\sqrt2\pi)\).
- Section 3.1 on pages 22–25 proves the planar result, including complementary rectangles. Theorem 3 of our manuscript retains an explicit correction and uses square-specific estimates. The treatment of orientation follows from separation of variables on each complementary rectangle.

## Displaced square holes

R. Arun Chandru, [Pólya inequalities for displaced square holes and perforated squares](https://zenodo.org/records/23019031), Zenodo preprint v2, 28 September 2026, 20 pages. PDF SHA-256 is ccec17c0a04374b26ed1af0271954caadc4ed873b471ae2467b930a8961ae6ec.

- Page 2, (1.2), treats a strictly interior parallel square hole of any size or displacement. Equations (1.4)–(1.5) treat finitely many separated interior square holes of arbitrary orientations up to total relative side \(\sqrt{1-12/(5\pi)}\), approximately 0.48586. The optimality statement concerns the scalar subtraction criterion (1.8) alone. Equation (1.6) allows a parallel rectangular hole with both relative side lengths at least \(11/12\). Page 3 expressly limits the claims to Dirichlet conditions.
- Section 2 gives an indexed gap argument and a piecewise affine map to transfer the gap to displaced holes. Sections 3, 5 and 6 combine mixed boundary counts, transport, and estimates for the two side lengths. Section 4 treats the square deficit and aggregation of several holes. Appendix A smooths the disk for a lattice remainder. Appendices B–D specify exact checks on finite ranges.
- This work was located after the initial all-thickness calculation. Its Dirichlet result overlaps the original geometric aim and is stronger in displacement and in the side-length threshold for finite square holes. The present paper gives a uniform explicit correction on more restricted ranges, as well as Neumann bounds. None of our estimates uses Chandru’s finite certificates, which were not independently rerun.

## Scope of the comparison

For a concentric parallel frame the thickness restriction in Liu and Zhang and the small-hole assumptions of He et al. leave an intermediate regime. The present proof includes that regime and gives one explicit signed counting correction throughout. Searches for Pólya bounds with the terms “square frames”, “rectangular frames”, “square annuli”, “perforated domains” and “square holes” on 13 December 2026 did not establish publication priority. These comparisons concern the precise cited statements.
