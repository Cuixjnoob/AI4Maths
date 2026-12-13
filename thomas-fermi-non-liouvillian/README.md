# The Neutral Thomas–Fermi Solution Is Non-Liouvillian

**The mathematical result and its original derivation were generated solely by ChatGPT 6.2 Sol. The manuscript and Lean code are AI-generated. No human contributed to the mathematical derivation or writing of this work.**

A positive Thomas–Fermi solution germ with nonconstant \(x^3y\) lies in no finite Liouvillian extension of \(\mathbb C(x)\). The neutral-atom solution meets this condition.

- [Manuscript PDF](paper/paper.pdf) · [LaTeX source](paper/tex/main.tex)
- [Lean verification and reproduction](lean/README.md) · [Axiom audit](lean/Verify.lean)
- [Literature notes](paper/notes/2026-12-07-literature.md) · [Manuscript outline](paper/OUTLINE.md)

The manuscript uses monic invariant polynomials and compares coefficients modulo \(z^8\) to carry out the original root-sum argument. The two expansions at infinity share the seventh-order coefficient \(192125/43046721\). Their contributions to the root sum produce a nonzero inverse-power term, which contradicts polynomiality.
