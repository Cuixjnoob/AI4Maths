# Proof and verification map

The supplied [original manuscript](<../../Minc4 (1).pdf>) is the source of the results, proofs and search tables. The revised TeX follows the [Thomas–Fermi article](../../../thomas-fermi-non-liouvillian/paper/tex/main.tex). The initial [revision record](../diffs/INDEX.md) tracks the English edition.

| Claim in the current paper | Mathematical evidence | Computational verification |
|---|---|---|
| Uniform bound for connected components | Sections 2–3, the Brégman bound, coverage under prefix relabeling, and the integer pruning rule | [verify_prefix.cpp](../../code/verify_prefix.cpp) reproduces the complete table. [PrefixWeights.lean](../../lean/Minc4/PrefixWeights.lean) proves the implication of each accepted integer comparison for the true radical weights. |
| Optimal small blocks and all equality types | Section 4, binary mask enumeration and the permutation orbits | [verify_blocks.py](../../code/verify_blocks.py) verifies the spectra and disjoint extremal orbits. [Witnesses.lean](../../lean/Minc4/Witnesses.lean) checks regularity, permanent and the inequivalence of \(F,G\). |
| Maximum at every order and sharp \(444/451\) gap | Section 4, local component ratios and the normal forms after replacement | [BlockPermanent.lean](../../lean/Minc4/BlockPermanent.lean) verifies the matrix conclusions under a supplied decomposition and local certificates. [MatrixAttainment.lean](../../lean/Minc4/MatrixAttainment.lean) constructs actual degree-four witnesses for both bounds. |
| Circulant attainment | Section 5, cyclic symmetry and the finite cases | [verify_blocks.py](../../code/verify_blocks.py) verifies the 35 order-seven circulants and the witnesses at orders five and six. |
