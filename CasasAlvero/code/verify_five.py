"""Exact finite checks for the five-root exclusion. Python 3.11, python-flint 0.9.0.

Run with 'python verify_five.py'. No input files or floating-point calculations.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, lcm

from flint import fmpz_mpoly_ctx, fmpz_poly, nmod_mat, nmod_mpoly_ctx


def require(condition):
    if not condition:
        raise ArithmeticError("An exact certificate check failed")


PRIME = 1_000_000_007
FF = nmod_mpoly_ctx.get(("x", "y", "z"), PRIME)


def monomials(d):
    return [(i, j, d-i-j) for i in range(d+1) for j in range(d-i+1)]


COLUMNS = {m: j for j, m in enumerate(monomials(7))}


def multiples(poly, d):
    terms = [(e, int(c)) for e, c in poly.terms()]
    rows = []
    for shift in monomials(7-d):
        row = [0]*len(COLUMNS)
        for e, c in terms:
            row[COLUMNS[tuple(a+b for a, b in zip(e, shift))]] = c
        rows.append(row)
    return rows


def high_multiplicity_system(weights, centre):
    # Set the mean root to zero. Use the mean equation to eliminate
    # the last of the four other root coordinates.
    others = weights[:centre]+weights[centre+1:]
    variables = FF.gens()
    last = -sum(a*x for a, x in zip(others[:3], variables))*pow(others[3], -1, PRIME)
    roots = variables + (last,)
    roots = roots[:centre] + (FF.constant(0),) + roots[centre:]
    n = sum(weights)
    elementary = [FF.constant(1)]
    powers = [None]
    for k in range(1, 5):
        powers.append(sum(a*x**k for a, x in zip(weights, roots)))
        elementary.append(-sum(elementary[k-i]*powers[i] for i in range(1, k+1))
                          * pow(k, -1, PRIME))
    return [
        [multiples(sum(comb(n-i, k-i)*elementary[i]*x**(k-i)
                       for i in range(k+1)), k) for x in roots]
        for k in (2, 3, 4)
    ]


def check_small_defect():
    count = matrices = 0
    for w in combinations_with_replacement(range(1, 9), 4):
        defect = sum(w)
        if defect > 8:
            continue
        bound = lcm(*range(1, defect+1))
        for d in range(defect+w[-1], bound+1):
            if bound % d:
                continue
            weights = w+(d-defect,)
            count += 1
            for j in range(5):
                if weights[j] in weights[:j]:
                    continue
                systems = high_multiplicity_system(weights, j)
                for rows2, rows3, rows4 in product(*systems):
                    matrix = nmod_mat(rows2+rows3+rows4, PRIME)
                    require(matrix.rank() == len(COLUMNS))
                    matrices += 1
    print("Defect <= 8, multiplicity lists, full-rank matrices", count, matrices, flush=True)
    require((count, matrices) == (185, 73625))


ZZ = fmpz_mpoly_ctx.get(("n", "t"))
n, t = ZZ.gens()
zero, one = ZZ.constant(0), ZZ.constant(1)


def moments(word):
    # b[k] = k! times the coefficient of X^(n-k)
    # p[k] = k! times the k-th power sum
    a, b, p = [one], [one], [n]
    falling = one
    for k, symbol in enumerate(word, 1):
        x = (zero, one, t)[symbol]
        a.append(-sum(comb(k, j)*a[j]*x**(k-j) for j in range(k)))
        falling *= n-k+1
        b.append(falling*a[k])
        p.append(-sum(comb(k, j)*b[j]*p[k-j] for j in range(1, k))-k*b[k])
    return [v*(factorial(len(word))//factorial(i)) for i, v in enumerate(p)]


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]))


def minors(word, alphabet):
    p = moments(word)
    if alphabet == 2:
        q = [p[i+1]-p[i] for i in range(len(p)-1)]
    else:
        q = [p[i+2]-(1+t)*p[i+1]+t*p[i] for i in range(len(p)-2)]
    h = 5-alphabet
    rows = [q[i:i+h+1] for i in range(1, h+3)]
    require(len(rows[-1]) == h+1)
    return (det([r[:h] for r in rows[:h]]),
            det(rows[:h]+[rows[h]]),
            det(rows[:h]+[rows[h+1]]))


def candidates(poly):
    require(bool(poly) and poly.degrees()[1] == 0)
    univariate = fmpz_poly([poly[i, 0] for i in range(poly.degrees()[0]+1)])
    return tuple(sorted(int(r) for r, _ in univariate.roots() if r >= 11))


def strip(poly, excluded):
    require(bool(poly) and bool(excluded))
    while True:
        divisor = poly.gcd(excluded)
        if divisor.is_constant():
            return poly
        poly = poly//divisor


def check_binary():
    counts = Counter()
    for tail in product((0, 1), repeat=8):
        word = (0,)+tail
        if any(len(set(word[i:i+4])) == 1 for i in range(6)):
            continue
        D, A, B = minors(word, 2)
        roots = candidates(A.gcd(B))
        counts[roots] += 1
        for r in roots:
            require(D(r, 0) == 0)
    print("Binary words by candidate degrees", dict(counts), flush=True)
    require(counts == {(): 145, (54,): 4})


def check_ternary():
    counts = Counter()
    for tail in product((0, 1, 2), repeat=6):
        word = (0, 1)+tail
        if any(x == y for x, y in zip(word, word[1:])):
            continue
        if word[:5] == (0, 1, 0, 1, 0):
            continue
        D, A, B = minors(word, 3)
        U = t*(t-1)*D
        A, B = strip(A, U), strip(B, U)
        require(min(A.degrees()[1], B.degrees()[1]) > 0)
        roots = candidates(A.resultant(B, 1))
        counts[roots] += 1
        for r in roots:
            H = A.subs({"n": r}).gcd(B.subs({"n": r}))
            require(strip(H, U.subs({"n": r})).is_constant())
    print("Ternary words by candidate degrees", dict(counts), flush=True)
    require(counts == {(): 52, (15,): 4})


if __name__ == "__main__":
    check_binary()
    check_ternary()
    check_small_defect()
