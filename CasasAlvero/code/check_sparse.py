"""Exact finite checks for the four-term Casas--Alvero obstruction.

Python 3.9 or later, standard library only.  Run with python3 check_sparse.py.
The program raises an exception with the first tuple surviving any finite check.
"""
from math import comb, gcd, isqrt


def sieve(limit):
    """Return primality flags and the largest prime power dividing each integer."""
    prime = bytearray(b'\x01') * (limit + 1)
    prime[0] = prime[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
    power = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if prime[p]:
            q = p
            while q <= limit:
                for j in range(q, limit + 1, q):
                    if power[j] < q:
                        power[j] = q
                q *= p
    return prime, power


def candidates(n, a, bmax, power):
    """If q>bmax divides n-j for j<a, Kummer forces c mod q <= j."""
    qs = sorted((q for q in power[n-a+1:n+1] if q > bmax), reverse=True)
    if not qs:
        yield from range(a+2, n//2+1)
        return
    q = qs[0]
    j = n % q
    others = [(v, n % v) for v in qs[1:]]
    for start in range(q, n//2+1, q):
        for c in range(start, min(start+j, n//2)+1):
            for v, r in others:
                if c % v > r:
                    break
            else:
                yield c


def check_triples(prime, power):
    count = tested = 0
    last = 5
    for n in range(6, len(prime)):
        if prime[n]:
            last = n
        amin = max(2, n//16384+1)
        amax = min(n-last, n//2-2)
        if amin > amax and n >= 16384:
            continue
        for a in range(1 if n < 16384 else amin, amax+1):
            if a > 1 and a < amin:
                continue
            count += 1
            A = comb(n, a)
            # The bound 2^b <= A-1 is exact, including powers of two.
            bmax = min((A-1).bit_length()-1, n//2-1)
            if bmax <= a:
                continue
            for c in candidates(n, a, bmax, power):
                # If a=1 and b=2 then c=n/2 follows analytically.
                bmin = 3 if a == 1 else a+1
                btop = min(c-1, bmax)
                if btop < bmin:
                    continue
                # The necessary divisibility n | lcm(a,b,c) implies step | b.
                step = n // gcd(n, a * c // gcd(a, c))
                b0 = ((bmin + step-1)//step)*step
                if b0 > btop:
                    continue
                C = comb(n, c)
                for b in range(b0, btop+1, step):
                    tested += 1
                    B = comb(n, b)
                    if ((A-1) % gcd(B, C) == 0 and (B-1) % gcd(A, C) == 0
                            and (C-1) % gcd(A, B) == 0):
                        raise ArithmeticError(('survivor', n, a, b, c))
    print('Pairs (n,a):', count, 'final triples tested:', tested)


def check_middle(prime):
    """Apply Lucas at every prime divisor, then check modulo m itself."""
    eligible = bytearray(b'\x01') * 100000
    for p in range(3, len(eligible), 2):
        if not prime[p]:
            continue
        for m in range(p, len(eligible), 2*p):
            if not eligible[m]:
                continue
            r = m
            value = 1
            while r and value:
                r, d = divmod(r, p)
                value = (value * comb(2*d, d) if 2*d < p else 0) % p
            if value != 1:
                eligible[m] = 0
    remaining = [m for m in range(3, len(eligible), 2) if eligible[m]]
    print('Middle cases after Lucas screening:', remaining, flush=True)
    for m in remaining:
        if comb(2*m, m) % m == 1:
            raise ArithmeticError(('middle', m))


if __name__ == '__main__':
    prime, power = sieve(2010999)
    check_middle(prime)
    check_triples(prime, power)
    print('All finite checks passed.')
