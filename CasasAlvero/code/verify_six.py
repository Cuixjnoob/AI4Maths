"""Six roots and at most three witnesses at orders M through n-1.
Python 3.11 with python-flint 0.9.0. All checks use exact arithmetic.
Run python verify_six.py -j 5. A single process works as well.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, gcd, lcm, isqrt
from multiprocessing import Pool

from flint import fmpz, fmpz_mpoly_ctx, fmpz_poly, nmod_mpoly_ctx, nmod_poly


def require(b, obj):
    if not b:
        raise ArithmeticError(str(obj))


def factors(a):
    f = [(int(p), int(e)) for p, e in fmpz(a).factor()]
    b = 1
    for p, e in f:
        require(fmpz(p).is_prime(), p)
        b *= p**e
    require(b == a, a)
    return f


@lru_cache(maxsize=4096)
def divisors(n):
    ds = [1]
    for p, e in factors(n):
        ds = [a * p**j for a in ds for j in range(e+1)]
    return ds


@lru_cache(maxsize=None)
def possible_degrees(N):
    return [d for d in divisors(lcm(*range(1, N+1))) if d >= N+2
            and all(2*p**e <= N or (d//(p**e)) % p == 1 for p, e in factors(d))]


# Small N. Label 0 denotes the root of maximal multiplicity.
P = 1_000_000_007
FF = nmod_mpoly_ctx.get(("v", "w"), P)
v, w = FF.gens()
coords = FF.constant(0), FF.constant(1), v, w


def small_words(N, word=(), last=0):
    if len(word) == N:
        if last > 0:
            yield word
        return
    for j in range(min(last+1, 3)+1):
        if (j == 0 and last == 3) or (j == 3 and 0 in word):
            continue
        yield from small_words(N, word+(j,), max(last, j))


@lru_cache(maxsize=4096)
def small_jet(word):
    if not word:
        return (FF.constant(1),)
    k = len(word)
    a = small_jet(word[:-1])
    return a + (-sum(comb(k, j)*a[j]*coords[word[-1]]**(k-j) for j in range(k)),)


def poly_in_w(F):
    require(F and F.degrees()[0] == 0, F)
    return nmod_poly([int(F[0,j]) for j in range(F.degrees()[1]+1)], P)


def small_check(word):
    N, s = len(word), max(word)
    a = small_jet(word)
    for d in possible_degrees(N):
        b = [comb(d, j)*a[j] for j in range(N+1)]
        F = sum(b)
        if s == 1:
            require(bool(F), (d, word))
            continue
        V = sum(b[j]*v**(N-j) for j in range(N+1))
        if s == 2:
            require(bool(F) and bool(V) and F.gcd(V).is_constant(), (d, word))
            continue
        W = sum(b[j]*w**(N-j) for j in range(N+1))
        require(V.degrees()[0] > 0 and F and W, (d, word))
        B = poly_in_w(V.resultant(F, 0))
        C = poly_in_w(V.resultant(W, 0))
        require(B.gcd(C).is_constant(), (d, word))
    return N, s


# Large N. The first three labels are 0, 1 and t.
ZZ = fmpz_mpoly_ctx.get(("n", "t"))
n, t = ZZ.gens()
zero, one = ZZ.constant(0), ZZ.constant(1)


def large_words(word=(0,)):
    if len(word) == 11:
        yield word
        return
    for c in range(min(max(word)+2, 3)):
        if word[-4:] != (c,)*4:
            yield from large_words(word+(c,))


@lru_cache(maxsize=4096)
def jets(word):
    if not word:
        return (one,), (one,), (n,)
    k = len(word)
    a, b, p = jets(word[:-1])
    x = (zero, one, t)[word[-1]]
    ak = -sum(comb(k, i)*a[i]*x**(k-i) for i in range(k))
    bk = ak
    for i in range(k):
        bk *= n-i
    pk = -sum(comb(k, i)*b[i]*p[k-i] for i in range(1, k))-k*bk
    return a+(ak,), b+(bk,), p+(pk,)


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]))


def strip(F, U):
    require(U and F, (F, U))
    while True:
        G = F.gcd(U)
        if G.is_constant():
            return F.primitive()[1]
        F = F//G


def integer_roots(F):
    require(F and F.degrees()[1] == 0, F)
    R = fmpz_poly([F[i,0] for i in range(F.degrees()[0]+1)])
    return set(int(r) for r, _ in R.roots() if r >= 13)


def moment_rows(word):
    k = len(word)
    p = [v*(factorial(k)//factorial(i)) for i, v in enumerate(jets(word)[2])]
    q = [p[i+2]-(1+t)*p[i+1]+t*p[i] for i in range(k-1)]
    D = det([q[j:j+3] for j in range(1, 4)])
    return p, [q[j:j+4] for j in range(1, k-4)], t*(t-1)*D


@lru_cache(maxsize=4096)
def consecutive(word):
    _, rows, U = moment_rows(word)
    if not U:
        return zero, zero
    F = det(rows[-4:])
    return U, strip(F, U) if F else zero


def extended(word):
    p, rows, U = moment_rows(word)
    for c in (one, t):
        b = [p[i+1]-c*p[i] for i in range(len(word))]
        U *= det([b[i:i+4] for i in range(1, 5)])
    if not U:
        return zero, []
    F = []
    for indices in ((0,1,2,3), (0,1,2,4), (0,1,2,5),
                    (1,2,3,4), (2,3,4,5), (0,1,4,5)):
        f = det([rows[i] for i in indices])
        if f:
            F.append(strip(f, U))
    F.sort(key=lambda f: (f.degrees()[1], f.degrees()[0]))
    return U, F


# For the specialization n=-i, take the resultant with the original
# degrees in t. Sign is immaterial for divisibility.
def at(F, i):
    d = F.degrees()[1]
    H = F.subs({"n": -i})
    return fmpz_poly([H[0,j] for j in range(d+1)]), d


def value(A, B):
    f, d = A
    g, e = B
    require(d > 0 and e > 0, (d, e))
    if not f or not g or (f.degree() < d and g.degree() < e):
        return 0
    return int(f.resultant(g) * f.leading_coefficient()**(e-g.degree())
               * g.leading_coefficient()**(d-f.degree()))


def smooth_removed(g):
    a = 2*3*5*7*11*13*17*19
    while a > 1:
        a = gcd(g, a)
        while a > 1 and g % a == 0:
            g //= a
    return g


def from_shifts(F, extended_pass):
    # Bit sizes only select inexpensive divisors. The symbolic resultant
    # below handles words with fewer than nine convenient specializations.
    shifts = (0,1,2,3,-1,-2,4,5,6,7,8,9,10,11,12,-9,-10,-11) if extended_pass else range(1,15)
    C, H = {}, {}
    for i in shifts:
        samples = [at(f, i) for f in F]
        g = 0
        for a, b in combinations(samples, 2):
            g = gcd(g, value(a, b))
            if extended_pass and g and g.bit_length() < 1200 and smooth_removed(g).bit_length() < 110:
                break
        if not g:
            continue
        h = smooth_removed(g)
        if h.bit_length() <= (125 if extended_pass else 60) or (
                extended_pass and h.bit_length() <= 235 and isqrt(h)**2 == h):
            C[i], H[i] = g, h
        if len(C) == 9:
            break
    if len(C) < 9:
        return None
    out = set()
    for i, h in H.items():
        L = lcm(*(abs(i-j) for j in C if i != j))
        for b in divisors(h):
            for a in divisors(L):
                d = a*b-i
                if d >= 13 and all(g % (d+j) == 0 for j, g in C.items()):
                    out.add(d)
    return out


def passes(F, U, degrees):
    for d in degrees:
        u = U.subs({"n": d})
        if not u:
            continue
        g = zero
        for f in F:
            g = g.gcd(f.subs({"n": d}))
        if not g or not strip(g, u).is_constant():
            return False
    return True


def large_check(word):
    for extra in (False, True):
        if extra:
            U, F = extended(word)
        else:
            checks = [consecutive(word[:k]) for k in (9, 10, 11)]
            U = checks[0][0]
            F = [f for _, f in checks if f]
        if not U:
            return "rank"
        for f in F:
            if f.degrees()[1] == 0 and passes(F, U, integer_roots(f)):
                return "univariate"
        if len(F) >= 3 and all(f.degrees()[1] > 0 for f in F):
            degrees = from_shifts(F, extra)
            if degrees is not None and passes(F, U, degrees):
                return "extra shifts" if extra else "shifts"
    for a, b in combinations(F, 2):
        if a.degrees()[1] and b.degrees()[1] and a.gcd(b).degrees()[1] == 0:
            R = a.resultant(b, 1)
            if R and passes(F, U, integer_roots(R)):
                return "symbolic"
    raise ArithmeticError(word)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("-j", type=int, default=1, help="parallel processes")
    parser.add_argument("--part", choices=("small", "large", "both"), default="both")
    opt = parser.parse_args()
    with Pool(opt.j) as pool:
        if opt.part != "large":
            for N in range(5, 11):
                counts = Counter(pool.imap_unordered(small_check, small_words(N), chunksize=24))
                print("Small", N, len(possible_degrees(N)), sorted(counts.items()), flush=True)
        if opt.part != "small":
            counts = Counter()
            for j, result in enumerate(pool.imap_unordered(large_check, large_words(), chunksize=20), 1):
                counts[result] += 1
                if j%5000 == 0:
                    print("Checked", j, "large words", flush=True)
            require(sum(counts.values()) == 27710, counts)
            print("Large", sorted(counts.items()), flush=True)


if __name__ == "__main__":
    main()
