# Manuscript

Build [tex/main.tex](tex/main.tex) from this directory with the following commands.

```sh
build_dir="$(mktemp -d)"
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir="$build_dir" tex/main.tex
```

The [checked PDF](paper.pdf) uses the repository's English article layout. The question is whether the sharp pointwise Pólya bounds hold for all thicknesses of a parallel square frame. Section 1 states the quantitative inequalities and their index form. Section 2 derives the two bracketing estimates. Section 3 proves uniform high-frequency bounds. Section 4 gives low-dimensional variational tests. Section 5 shows how the integer and rational checks cover all remaining parameters. Section 6 proves the multiple-hole theorem using a trace estimate and gives a discrete-spectrum example with infinitely many holes. See the [evidence map](tex/EVIDENCE.md) for the dependencies of each step.
