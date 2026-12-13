# Lean 4 verification

[Appell.lean](CasasAlvero/Appell.lean) defines the normalized derivative sequence, proves the Hasse-derivative identity, and recovers an arbitrary polynomial from its normalized coefficients in characteristic zero. A witness determines the next coefficient, and all coefficients through the last witness belong to any subring containing the witnesses. For a centered monic polynomial of degree \(p^e\) with integral derivative witnesses, it proves that integral roots reduce to zero in characteristic \(p\).

[CoeffRecurrence.lean](CasasAlvero/CoeffRecurrence.lean) proves the coefficient recurrence for a split polynomial. The translated polynomial after factoring out the witness cannot have a zero window the length of the remaining distinct-root count. This gives the obstruction to consecutive equal witnesses used in Section 5.

The [paper](../paper/paper.pdf) supplies the higher root-count and Taylor-support arguments. The [Python programs](../code/README.md) verify the finite rank, elimination and sparse cases. The general conjecture remains open in this work.

## Reproduction

Run these commands here with the pinned Lean and mathlib versions.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) lists the audited theorems.
