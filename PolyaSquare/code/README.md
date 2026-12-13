# Exact checks for square frames

Run from this directory with Python 3 and a C++17 compiler supporting a signed 128-bit integer type. The Python check uses only the standard library. The shell-count array takes about 164 MiB.

```sh
build_dir="$(mktemp -d)"
c++ -std=c++17 -O3 -Wall -Wextra verify_square.cpp -o "$build_dir/verify_square"
"$build_dir/verify_square"
python3 verify_ritz.py
```

[verify_square.cpp](verify_square.cpp) counts integer pairs in the square problem and compares all bounds of Lemma 4 on complete intervals of squared radii, including the extra bounds for multiple holes. It then subdivides the two parameter squares in Section 5. All tests use integers, including strict endpoint comparisons, dyadic length enclosures and the rational bounds on \(\pi\). An unresolved box at the minimum width causes a nonzero exit. The expected output is

```text
Verified 85766122 squared-radius intervals.
Aligned comparison: 1219269 nodes, 914452 leaves, depth 17, tail 1974, gap 19, Ritz 146, cosine 0.
Free comparison: 225441 nodes, 169081 leaves, depth 16, tail 552, gap 0, Ritz 0, cosine 99.
```

[verify_ritz.py](verify_ritz.py) uses exact fractions to bound \(\pi\), the sine integrals in Lemma 5 and the Bessel initial data in Lemma 4. It verifies the 38 rational inequalities for the first nonconstant Neumann modes used in Section 6.3. It then counts the positive pivots of five finite matrices. In table order these counts must be 7, 12, 16, 18 and 29. All pivots must be nonzero. The program prints the full pivot sign sequences.

The checks were run on macOS arm64 with Apple Clang 17.0.0 and Python 3.9.6. A second C++ build with `-O2 -fsanitize=undefined -fno-sanitize-recover=all` returned the same counts. The mathematical reductions, including the infinite frequency range, are in the [manuscript](../paper/paper.pdf). The programs use no external numerical data, random inputs or PDE solver.
