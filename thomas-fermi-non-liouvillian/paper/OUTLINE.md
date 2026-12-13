# Manuscript Outline

The manuscript asks whether the neutral Thomas–Fermi solution can belong to a finite Liouvillian extension of \(\mathbb C(x)\). It rules this out for every positive solution germ with nonconstant \(x^3y\).

- Section 1 defines Liouvillian functions, states the theorem, and discusses Majorana's representation, the Abel integrability criterion, and invariant algebraic curves.
- Section 2 turns a hypothetical transcendence degree of one into a monic invariant polynomial. See [C-001](claims/C-001-non-liouvillian.md).
- Section 3 proves coefficient uniqueness at infinity through order seven. The root sum has a nonzero inverse-power coefficient, and the same order in the cofactor gives a second contradiction.
- Section 4 carries the transcendence-degree obstruction through a differential-field tower and shows that the condition at the origin suffices to establish nonconstancy.

The [LaTeX source](tex/main.tex) builds the [manuscript PDF](paper.pdf). Run the following commands from `paper/tex/` to build a copy in a temporary directory.

```sh
build_dir=$(mktemp -d)
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir="$build_dir" main.tex
```
