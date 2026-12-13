"""Rational inertia counts and constants for the square-frame proof."""
from fractions import Fraction as F
from math import factorial


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def atan_bounds(x):
    # The sum ending with the negative 12th term is a lower bound.
    lo = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(12))
    return lo, lo + x**25 / 25


def constants():
    a, b = atan_bounds(F(1, 5))
    c, d = atan_bounds(F(1, 239))
    pl, pu = F(3141592653, 10**9), F(3141592654, 10**9)
    check(pl < 16*a - 4*d and 16*b - 4*c < pu, "Machin bounds")
    # For the compressed (2,4),(4,2) eigenspace, r=11/25.
    r = F(11, 25)
    t, u = F(3, 25), F(6, 25)
    lower_a = r - t/2*(1-(t*pl)**2/6+(t*pu)**4/120)
    lower_b = r + u/4*(1-(u*pu)**2/6)

    def cos_upper(v):
        return 1-(v*pl)**2/2+(v*pu)**4/24

    upper_c = (cos_upper(F(3, 50)) + cos_upper(F(9, 50))/3)/pl
    check(lower_a > F(381, 1000) and lower_b > F(494, 1000) and
          upper_c < F(403, 1000), "Dirichlet sine integrals")
    check(F(381*494-403**2, 10**6) > F(1, 40), "Dirichlet gap")
    for n, small, large in [(0, 22, 23), (1, 57, 58)]:
        partial = sum(F((-1)**j, factorial(j)*factorial(j+n)) for j in range(6))
        error = F(1, factorial(6)*factorial(6+n))
        check(F(small, 100) < partial and partial+error < F(large, 100),
              "Bessel initial data")
    print("Verified pi, sine-integral and Bessel bounds.")
    levels = sorted(i*i+j*j for i in range(9) for j in range(9))
    check(levels[38] == 40, "last low Neumann level")
    for k in range(2, 40):
        sigma = F(levels[k-1]) / (1-F(9, 2500)*k)
        gap = k-1-pu*sigma/4
        check(gap > 0 and gap*gap > sigma/2500, f"multiple-hole level {k}")
    print("Verified 38 low Neumann levels for multiple holes.")


def moment(a, b, r):
    """One fourth of the integral over the square with inner side ratio r."""
    if a % 2 or b % 2:
        return F(0)
    return (1-r**(a+b+2))/((a+1)*(b+1))


def positive_count(r, limit, degree):
    modes = [(a, b) for a in range(degree+1) for b in range(degree+1-a)]

    def entry(row, col):
        a, b = row
        c, d = col
        value = limit * moment(a+c, b+d, r)
        if a*c:
            value -= a*c*moment(a+c-2, b+d, F(0))
        if b*d:
            value -= b*d*moment(a+c, b+d-2, F(0))
        return value

    matrix = [[entry(row, col) for col in modes] for row in modes]
    size = len(matrix)
    signs = []
    for i in range(size):
        pivot = matrix[i][i]
        check(pivot != 0, "zero pivot")
        signs.append('+' if pivot > 0 else '-')
        for j in range(i+1, size):
            if matrix[j][i]:
                factor = matrix[j][i] / pivot
                for k in range(i+1, size):
                    matrix[j][k] -= factor * matrix[i][k]
    print(r, limit, degree, ''.join(signs), signs.count('+'))
    return signs.count('+')


if __name__ == "__main__":
    constants()
    for r, threshold, degree, target in [
        (F(7, 10), 17, 7, 7), (F(3, 5), 36, 7, 12),
        (F(2, 3), 59, 10, 16), (F(1, 2), 59, 7, 18),
        (F(5, 8), 118, 10, 29),
    ]:
        check(positive_count(r, threshold, degree) == target, "Ritz inertia")
