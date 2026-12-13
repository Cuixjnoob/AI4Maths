# Claims and verification

All theorem numbers refer to the [current PDF](../paper.pdf). Sections 2–4 give two separate arguments for finiteness and a strengthening along prime-power progressions. The numerical checks enter only in the root and term exclusions.

| ID | Statement | Evidence and limits |
|---|---|---|
| C0 | Full characteristic-zero conjecture | Unproved here. A simultaneous nonzero coefficient must occur by $n-M$ for the actual translates. Theorem 5 gives a different cutoff. See [argument](../notes/argument.md). |
| C1 | Theorem 1 and Corollary 8 | [Proposition 4](main.tex) uses constructibility and specialization at integral total weight. [Theorem 5 and Lemmas 6–7](recurrence.tex) give the effective estimate. The reduction at each prime dividing $n$ can use a different subset. |
| C2 | Theorem 9, Corollary 10, Proposition 11 | [Moments](moments.tex). Equations (9)–(12) control the loss in grouping roots. The bound depends on both $m$ and $p$. The ramification estimate concerns normalized polynomials over a local field. |
| C3 | Theorem 2 and Proposition 14 | [Five-root argument](five.tex) with [verify_five.py](../../code/verify_five.py) and [six-root argument](six.tex) with [verify_six.py](../../code/verify_six.py). [CoeffRecurrence.lean](../../lean/CasasAlvero/CoeffRecurrence.lean) proves the consecutive-witness obstruction. The two matrix sizes in the small five-root calculation are 46 rows and 36 columns. In the six-root case the check assumes three witnesses in the indicated range. |
| C4 | Theorem 3 | [Sparse case](sparse.tex), Lemmas 16–21 and Theorem 22, with [check_sparse.py](../../code/check_sparse.py) for Proposition 18. The nonroot growth estimate in [terms.tex](terms.tex) uses disjoint dyadic intervals and a bound on changes of the maximal term. |
| C5 | Proposition 23 | [Auxiliary degrees](arithmetic.tex). Integer determinant, Newton identities and interpolation of an indicator divided by the auxiliary polynomial. |
| C6 | Theorem 26 | [Two prime powers](local.tex). Lemma 27 and the sixteen rational values calculated by its displayed recurrence. The large-prime threshold from transfer is qualitative. |

[Program outputs and checksums](../../code/checks.txt) · [Environment and reproduction](../../code/README.md) · [Lean statements](../../lean/README.md) · [Primary sources and locations](../notes/2026-12-13-literature.md)

The proofs and checks are AI-generated. [Appell.lean](../../lean/CasasAlvero/Appell.lean) verifies the normalized derivative identities, the recursion of coefficients from witnesses, and prime-power reduction in characteristic \(p\). The table identifies the independent proof and computation dependencies for the main results.
