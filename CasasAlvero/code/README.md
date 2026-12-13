# Exact checks for the Casas–Alvero manuscript

Run these programs from this directory. The numerical inputs come from the proof, and the scripts require no external data, random seeds or floating-point tolerances. The checked environment was CPython 3.12.13 on macOS 15.6.1, arm64, with python-flint 0.9.0. A temporary environment keeps the compiled dependencies outside the source tree.

```sh
env_dir="$(mktemp -d)"
python3.12 -m venv "$env_dir"
"$env_dir/bin/python" -m pip install -r requirements.txt
"$env_dir/bin/python" verify_five.py
"$env_dir/bin/python" verify_six.py -j 5
"$env_dir/bin/python" check_sparse.py
```

The three programs terminate with an exception if a required calculation fails. Compare successful output to [checks.txt](checks.txt). The default for `verify_six.py` is a single process. Its `--part small` and `--part large` switches separate the two arguments. Changing the worker count only changes the distribution of the words.

## Coverage

- [verify_five.py](verify_five.py) verifies Section 5. For $N=n-M\le 8$ it checks ranks over the field of order $1\,000\,000\,007$ for every admissible multiplicity list, choice of the mean up to equal multiplicities and triple of witnesses. For $N\ge9$ it eliminates the degree and a third label by integer polynomial arithmetic. The exceptional degrees 54 and 15 fail the remaining rank and distinctness tests.
- [verify_six.py](verify_six.py) verifies Proposition 14. For $5\le N\le10$ it allows labels to merge after reduction and tests every resulting word on at most three values. The small-case output gives $N$, the number of degrees and the counts by number of nonzero labels for each degree. For $N\ge11$ it treats all 27,710 normalized words of length eleven using filtered power sums. The divisibility tests at nine specializations accelerate exact elimination. A symbolic resultant handles the words left over. This program does not rule out four interior witnesses.
- [check_sparse.py](check_sparse.py) verifies the finite ranges of Proposition 18 using the Python standard library. For triples with middle index at least three it screens $6\le n<2{,}011{,}000$. It separately checks the middle binomial congruence for odd $3\le m<100{,}000$. The analytical tail estimates and the two surviving families are handled in the [paper](../paper/paper.pdf) in Section 7.

The bounds for arbitrary degrees in Sections 2–4 and the appendices require no computation beyond the displayed formulas and the small rational table in Appendix B.
