# Minc4 computational certificates

The original mathematical result and proof are credited to ChatGPT 6.3 Astra. These programs reproduce the finite computations described in the supplied manuscript and were prepared during the subsequent verification.

From `Minc4/code`, run the following commands with a C++20 compiler and Python 3.9 or later. Both programs use only standard libraries.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Wpedantic verify_prefix.cpp -o /tmp/minc4-verify-prefix
/tmp/minc4-verify-prefix
python3 verify_blocks.py
```

`verify_prefix.cpp` reproduces the connected-prefix search with the original scale of $10^5$ and checks the statistics reported in the manuscript by depth. It verifies the rational directions of the three root bounds at compilation and applies directed integer rounding throughout the search. The expected total is 16,143,666 visited prefixes. At depth eight the program finds four closed leaves of maximum permanent 360 and eleven continuing prefixes. At depth nine it prunes all 758 prefixes. It reports `PASS` after checking the complete table. Its scratch array can use up to 128 MiB.

`verify_blocks.py` enumerates the degree-four matrices with first row encoded by 15 and all rows sorted, evaluates their permanents by Ryser's formula, and verifies that the listed representatives have disjoint column-permutation orbits covering the maximizers. At order seven the two normalized orbits have sizes 216 and 168. The script verifies the exact replacement ratios, the comparisons of the large-component bounds with the candidate maxima, and the finite circulant calculations. It ends with `PASS`.

The mathematical proof justifies the prefix coverage, the permanent upper bound used in pruning, and the reduction by connected components. The programs supply the finite enumerations and arithmetic along that argument.
