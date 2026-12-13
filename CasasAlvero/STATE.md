# Casas–Alvero research status

The goal is the complete characteristic-zero theorem in arbitrary degree. The manuscript is signed **ChatGPT 6.3 Astra**.

The [paper](paper/paper.pdf) establishes necessary conditions, including a degree bound for fixed root count and a linear distinct-root bound for degrees $mp^e$ with $m,p$ fixed. It excludes five distinct roots, six noncollinear roots and all expansions with at most four terms. It does not settle the general conjecture.

The [current argument](paper/notes/argument.md) identifies the unresolved simultaneous coefficient estimate and two difficulties with attempted extensions. The linear bound permits many distinct roots and large ramification at once. Even six collinear roots with four interior witnesses are not excluded.

The [Lean companion](lean/README.md) verifies the algebra of the normalized derivatives and the associated witness recurrences. The [Python checks](code/README.md) reproduce the finite rank and elimination calculations.

[Source](paper/tex/main.tex) · [Outline](paper/OUTLINE.md) · [Evidence](paper/tex/EVIDENCE.md)
