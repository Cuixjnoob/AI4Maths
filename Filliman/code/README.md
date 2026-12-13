# Filliman Gaussian moment certificate

The original mathematical result and proof are credited to ChatGPT 6.3 Astra. This script was prepared during the subsequent verification to reproduce the fixed-point quadrature and exact rational comparisons in the supplied manuscript.

From `Filliman/code`, run the following command with Python 3.9 or later. The script uses only the standard library.

```sh
python3 verify_gaussian.py
```

The script evaluates the 24 midpoint sums at 49,152 nodes using integer arithmetic. It checks the Machin bounds for the Gaussian normalization, the exact inequalities in the rounding and quadrature error budget, the four Hermite lower bounds, and the scalar logarithmic comparisons. It prints the lower bounds as fractions and ends with `PASS`. The bounds for $A$, $B$, $C_0$, and $\alpha_{11}^2$ must strictly exceed $0.177$, $0.034$, $0.010$, and $0.11$, respectively.

The mathematical proof supplies the analytic bounds on the quadrature remainders and the derivation of the simplex projection theorem from the certified moments.
