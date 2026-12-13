# Manuscript

The current source is [tex/main.tex](tex/main.tex). It uses the Thomas–Fermi paper's English article layout and title-page attribution. From this directory, build with `latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=/path/to/build tex/main.tex`. The checked artifact is [paper.pdf](paper.pdf). The [evidence map](tex/EVIDENCE.md) traces each major step.

Sections 1–4 establish the exact minimum by lifting the subspace, deriving a transport remainder, and rounding to integer multiplicities. Section 5 controls the distance to a balanced subspace. Section 6 gives an affine form through Cauchy–Binet. The appendix proves the continuous error bounds and gives the fixed-point calculation and Lean scope.
