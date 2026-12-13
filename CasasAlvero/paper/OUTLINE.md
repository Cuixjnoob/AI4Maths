# Proof outline and build

[Main file](tex/main.tex) · [Compiled paper](paper.pdf) · [Evidence](tex/EVIDENCE.md)

The problem is whether every counterexample in characteristic zero is impossible. The current proofs bound the number of roots and terms from below and exclude some configurations. The unrestricted implication is still open in this work.

| Section | Claim | Argument and status |
|---|---|---|
| 1 | C0 | Define the conjecture and choose normalized derivatives. A shared root can depend on the order. |
| 2 | C1 | A single system in the nodes and their weights encodes all degrees at a fixed root count. The projection to total weight is finite. |
| 3 | C1 | A recurrence over rational functions, specialization outside finitely many indices and divisibility of subset sums give an explicit degree bound. |
| 4 | C2 | For fixed $m,p$, distinct roots grow linearly with $mp^e$. At a suitable scale a short recurrence for the moments of the groups gives a contradiction to a smaller count. |
| 5–6 | C3 | Exact rank and elimination checks exclude five roots. Six roots must be collinear. The case of four interior witnesses is open. |
| 7 | C4 | A binomial divisibility test and two explicit families settle expansions with at most four terms. A separate size argument applies at nonroots. |
| A | C5 | A comparison at auxiliary prime-power degrees gives a divisibility condition for shifts of $n$. |
| B | C6 | A second prime controls normalized roots in a residue class of size at least $p^s$ in degree $p^s+\ell^a$. Existence of that class has an additional hypothesis. |

## Build

Run from this directory with TeX Live, XeLaTeX and latexmk. The build used TeX Live 2026.

```sh
out="$(mktemp -d)"
(cd tex && latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir="$out" main.tex)
cp "$out/main.pdf" paper.pdf
```

The [proof record](notes/argument.md) gives the exact shortfall for C0. The [source history](diffs/INDEX.md) records the version corresponding to this PDF.
