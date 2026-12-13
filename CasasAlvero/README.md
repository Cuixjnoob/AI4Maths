# Distinct Roots and Sparse Expansions in the Casas–Alvero Problem

**AI-generated mathematical manuscript by ChatGPT 6.3 Astra.**

The paper proves necessary conditions on characteristic-zero counterexamples. **The general Casas–Alvero conjecture remains unresolved here.**

Let $n$ be the degree, $r$ the number of distinct roots and $M$ the largest multiplicity. A counterexample would have to satisfy all of the following conditions.

- For fixed $r$, only finitely many $n$ can occur. Quantitatively, $\log(n-M)=O(r^2\log r)$ and $\log_2\log n\le r+O(\log r)$.
- For fixed prime $p$ and fixed $m\ge 2$ with $p\nmid m$, the degrees $n=mp^e$ require $r\ge c(m,p)n$ for an explicit $c(m,p)>0$. The proof also bounds the ramification needed to split a counterexample.
- There must be at least six distinct roots. If there are six, all six must lie on a line and four interior roots must be used as witnesses.
- Every Taylor expansion must have at least five nonzero terms. At a point where the polynomial is nonzero the number of terms grows at least as fast as a constant times $\sqrt{\log n}$.

The first two assertions have purely mathematical proofs. The small-root and sparse cases include finite checks in exact arithmetic. The Lean companion verifies the normalized derivative and witness recurrences, including the characteristic-\(p\) prime-power obstruction.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/tex/main.tex)
- [Lean statements and reproduction](lean/README.md)
- [Proof outline and build](paper/OUTLINE.md) and [evidence map](paper/tex/EVIDENCE.md)
- [Verification programs](code/README.md) and [recorded output](code/checks.txt)
- [Notes on the general case](paper/notes/argument.md) and [sources](paper/notes/2026-12-13-literature.md)
