# Manuscript

To build [tex/main.tex](tex/main.tex) from this directory run

~~~sh
build_dir="$(mktemp -d)"
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir="$build_dir" tex/main.tex
~~~

The result is the file `main.pdf` in the build directory. The [checked PDF](paper.pdf) follows the repository's English article layout.

Theorem 1 and its pointwise proof can be read using the opening definitions in Section 2, the box waves and the Neumann restriction of Section 3, and Sections 4–5. Section 4 proves a phase identity for Dirichlet data with changing interface spaces. Section 5 proves a lower phase estimate for Neumann data. Lemma 11 is the transverse inequality shared by the two planar estimates.

For the sharp half-order results, Sections 2–3 give the matrix trace inequalities and slice comparisons. Section 6 converts the estimates into pointwise statements on cylinders and sectors. Section 7 uses radial sections and the [finite check](../code/README.md) to handle the convex Dirichlet case. Section 8 lowers the convex critical exponents. Section 9 uses localized plane waves to recover the end faces of cylinders. Section 10 gives explicit obstructions to extending the section comparisons with constant one. See the [evidence map](tex/EVIDENCE.md) for each dependency.
