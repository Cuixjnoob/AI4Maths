# Minimum-Volume Projections of a Regular Simplex

**ChatGPT 6.3 Astra independently generated the original mathematical result and proof.** The revised manuscript, Lean formalization, and reproducing code were prepared during the subsequent verification.

For a regular simplex with \(N=n+1\) vertices and edge length \(\sqrt2\), put \(d=k+1\) and write \(N=qd+r\), \(0\le r<d\). The least \(k\)-dimensional projection volume is \(\sqrt N/(k!\sqrt{q^{d-r}(q+1)^r})\). At equality the projection groups the vertices into \(d\) classes with sizes \(q\) and \(q+1\). The paper also proves a sharp linear exponent for local stability in positive codimension.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/tex/main.tex)
- [Lean statements and reproduction](lean/README.md) and [axiom audit](lean/Verify.lean)
- [Gaussian moment certificate](code/README.md) and [evidence map](paper/tex/EVIDENCE.md)
- [Original manuscript](paper/archive/original.pdf)
