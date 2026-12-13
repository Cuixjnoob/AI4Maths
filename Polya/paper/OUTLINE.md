# Manuscript

To build [tex/main.tex](tex/main.tex) from this directory run

~~~sh
build_dir="$(mktemp -d)"
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir="$build_dir" tex/main.tex
~~~

The result is the file `main.pdf` in the build directory. The [checked PDF](paper.pdf) follows the repository's English article layout.

Sections 1–4 introduce the pointwise question, prove two matrix trace inequalities and carry the sharp constants through slicing, phase averaging and separation of variables. Section 5 replaces parallel slices by radial ones to reach convex domains. The angular sum needs a compensating term in the first four angular dimensions. Section 5.4 isolates the [finite check](../code/README.md). Section 6 proves a uniform gap for bounded inradius and uses it to lower the convex critical exponents. Section 7 uses localized plane waves to recover the end faces of cylinders in the counting remainder. See the [evidence map](tex/EVIDENCE.md) for each dependency.
