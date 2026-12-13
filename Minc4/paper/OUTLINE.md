# Manuscript

The current source is [tex/main.tex](tex/main.tex). It uses the Thomas–Fermi paper's English article layout and title-page attribution. From this directory, build with `latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=/path/to/build tex/main.tex`. The checked artifact is [paper.pdf](paper.pdf). The [evidence map](tex/EVIDENCE.md) traces each major step.

Section 1 states the maximum and gap. Sections 2–3 establish the uniform connected-component bound from the search certificate. Section 4 combines exact small blocks with six replacements. Section 5 classifies circulant attainment. Section 6 describes reproduction and what Lean verifies.
