# Verification of the counting constants and the radial estimate

From this directory run

~~~sh
python3 verify_constants.py
python3 verify_radial.py
~~~

## Pointwise counting constants

[verify_constants.py](verify_constants.py) reproduces elementary calculations printed in the proof. It checks the two endpoint values, the support radius and the final bound in Proposition 9, the integrated geometric sum in Theorem 12, and all twenty Bernstein coefficients and the final comparison in Theorem 13. It also checks the two quantitative limitations of the section comparisons in Propositions 21 and 22. The bounds for \(\pi\) use Machin's identity and the alternating arctangent series. The pointwise argument can also be verified directly from the displayed fractions.

~~~text
Verified the planar Dirichlet and Neumann constants.
Verified the 20 positive Bernstein coefficients.
Verified the final 3/5 comparison.
Verified the Dirichlet multiplier gap.
Verified the two-mode Neumann gap.
~~~

## Finite ranges in the radial estimate

[verify_radial.py](verify_radial.py) uses only the Python standard library. The recorded run used Python 3.9.6 on macOS arm64. Inputs are the integer formulas in [Section 7](../paper/paper.pdf). No external data, random sampling or floating-point operations enter the certificate.

For each height interval \([p,q]\) of width \(1/16\), the program bounds the excess of the integrated angular sum over the target volume term from above. Where that upper bound is positive, the program bounds the real-axis loss from below by adding only whole radial cells. The inequality uses \(10\,\text{excess}<9\,\text{loss}\) with both sides rational. Every square root is rounded down to a multiple of \(10^{-10}\) by integer square root. In the angular sum it is subtracted from a larger height before squaring. In the loss integral it multiplies a positive quantity. Those two appearances give the required opposite directions of enclosure.

The ranges end at 64 for angular dimensions 1 and 2, and at 32 for dimensions 3 and 4. The program checks that the last enumerated angular energy exceeds the squared endpoint. Failure of a comparison or of this coverage test raises an exception. The expected output is

~~~text
m=1: 34 direct, 990 with loss, largest ratio at left endpoint 1021/16, all ratios < 9/10
m=2: 36 direct, 988 with loss, largest ratio at left endpoint 103/16, all ratios < 9/10
m=3: 17 direct, 495 with loss, largest ratio at left endpoint 19/16, all ratios < 9/10
m=4: 106 direct, 406 with loss, largest ratio at left endpoint 49/16, all ratios < 9/10
~~~

These are intervals in a one-variable inequality, independent of the domain. Section 7.3 handles the unbounded ranges by analytic inequalities and covers all angular dimensions at least five. The [evidence map](../paper/tex/EVIDENCE.md) records where the verification enters the argument.
