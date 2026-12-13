# C-001 · Non-Liouvillianity of the Neutral Thomas–Fermi Solution

**Claim.** Over any differential subfield containing \(\mathbb C\) as constants, a solution pair \((u,v)\) of the scaled system has relative transcendence degree 0 or 2. Therefore a positive solution germ with nonconstant \(x^3y\) cannot belong to a finite Liouvillian tower over \(\mathbb C(x)\).

**Proof.** If the relative transcendence degree is 1, clear denominators in the minimal relation. Comparing the leading terms lets us take the invariant polynomial to be monic. After substituting \(T=z^{-2}\) and \(Y=z^{-5}h\), the leading term and the invariance equation force the first eight coefficients in \(z\). Both signs give the seventh-order coefficient \(192125/43046721\), and their contributions to the root sum add. Adjoining one field generator lowers the relative transcendence degree by at most one. The [manuscript](../tex/main.tex) gives the proof and coefficient table.

**Prior work.** The case in which the derivation vanishes on the coefficients falls within Demina's root-sum and Puiseux criteria for Liénard systems. The tower argument requires an obstruction over arbitrary differential base fields whose coefficients may have nonzero derivatives. See the [literature notes](../notes/2026-12-07-literature.md) for the scope of the review.

**Provenance.** ChatGPT 6.2 Sol alone generated the mathematical result and its original derivation. The manuscript and Lean code are AI-generated. No human contributed to the mathematical derivation or writing.
