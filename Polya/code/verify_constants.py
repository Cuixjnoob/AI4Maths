"""Check the elementary arithmetic in Sections 4.4, 5.2, 5.3 and 10."""
from fractions import Fraction as F
from math import comb, factorial


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def pi_bounds():
    """Machin's identity with alternating-series bounds."""
    def atan_bounds(q):
        lo = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(10))
        return lo, lo + F(1, 21*q**21)

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    lo, hi = F(314159, 100000), F(355, 113)
    check(lo < 16*a - 4*d < 16*b - 4*c < hi, "Bounds on pi")
    return lo, hi


def dirichlet_plane(pi_lower):
    def polynomial(y):
        return ((F(10, 23) - F(2, 25)*(1+y))*(1+y/7)**2
                - F(2, 7) - F(19, 490)*(1+y))

    check(F(450, 5681) < F(2, 25), "Young coefficient")
    check(polynomial(F(-1, 2)) == F(1989, 56350), "Left endpoint")
    check(polynomial(F(9, 10)) == F(5529, 7043750), "Right endpoint")
    # The support radius b satisfies (2*b^2+6)^2 = 77.
    lo, hi = F(117791, 100000), F(117792, 100000)
    check((2*lo**2+6)**2 < 77 < (2*hi**2+6)**2, "Support radius")
    sqrt_two_upper = F(141422, 100000)
    check(sqrt_two_upper**2 > 2, "Upper bound on sqrt(2)")
    integral = 3*hi/2 - lo**3/3 - (lo**5/5 - hi**3/3 + lo/4)/7
    check(2*sqrt_two_upper*integral/pi_lower < F(43, 40), "Planar Dirichlet bound")


def neumann_plane(pi_upper):
    # Integrate (1-p^2) times the first five terms in 1/(1-x).
    integral = F(0)
    for n in range(5):
        for j in range(n+1):
            k = 2*n + 2*j
            coeff = F(5, 29)**n * comb(n, j) * 2**(n-j) * (-1)**j
            integral += coeff * (F(1, k+1) - F(1, k+3))
    check(integral == F(207842739622, 294017418981), "Planar integral")
    check(4*integral/pi_upper > F(9, 10), "Planar Neumann bound")


def bernstein_coefficients():
    d = [F(0)] * 20
    d[0] = F(26, 25) - 2
    d[2] = -F(1, 2)
    for k in range(6):
        d[2*k] += 2 * F(-1, 5)**k / factorial(k)
    for k in range(9):
        d[2*k] -= F(-4, 5)**k / factorial(k)
    for k in range(8):
        integral = F(79, 100) * F(-1, 2)**k / (factorial(k)*(2*k+3))
        d[2*k+3] += integral
        d[2*k+5] += integral / 2
    return [sum(2**k*d[k]*comb(j, k)/comb(19, k) for k in range(j+1))
            for j in range(20)]


def dirichlet_gap(lower, upper):
    s0, s1 = F("1.41421"), F("1.41422")
    check(s0**2 < 2 < s1**2, "Dirichlet comparison gap")
    m = F(3, 4)
    A0, A1 = (m+m/p for p in (upper, lower))
    B0, B1 = (m/2+1/(4*p) for p in (upper, lower))
    c0, c1 = s0*(m/2+1/(2*upper)), s1*(m/2+1/(2*lower))
    check(A0-B1-m*c1**2 > F(".106"), "Dirichlet comparison gap")
    check(2*m*B1**2 < F(".310"), "Dirichlet comparison gap")
    check(A1-m*(c0**2+B0**2) < F(".406"), "Dirichlet comparison gap")
    check(s1*c1*B1/lower < F(".155"), "Dirichlet comparison gap")
    check(A1-B0 < F(".731")**2 and m < F(".867")**2 and c1 < F(".756"), "Dirichlet comparison gap")
    check(F(".448")**2 > F(1, 5), "Dirichlet comparison gap")
    D = F(".106")-F(".031")-F(".00406")-F(".155")*F(".448")
    J = F(".0106")-F(".310")/200-F(".406")/3000-F(".155")*F(".448")/15
    check(D > 0 and J > F(".0042"), "Dirichlet comparison gap")
    gap = F(".0042")/(F(".867")*F(".756")*F(".731"))
    check(gap > upper/400, "Dirichlet comparison gap")
    print("Verified the Dirichlet multiplier gap.")


def neumann_gap(lower, upper):
    x = F(1, 2)
    s0 = F(".479")
    check(x-x**3/6 > s0, "Neumann comparison gap")
    check(F(7, 16) > F(".66")**2, "Neumann comparison gap")
    check(F(5, 8)/lower < F(".2"), "Neumann comparison gap")
    check((1-1/(2*lower))*F(7, 16)-F(".2") > 0, "Neumann comparison gap")
    check((F(5, 4)*s0-F(3, 8))/upper > F(".071"), "Neumann comparison gap")
    check(1/(lower-1) < F(".48"), "Neumann comparison gap")
    check((x-s0)/(lower-(x-s0)) < F(".008"), "Neumann comparison gap")
    check(F(15, 16) < F(".97")**2 and F(7, 16) > F(".66")**2, "Neumann comparison gap")
    check(F(".071")-F(".48")*F(".31")**2/4-F(".008")*F(3, 4) > F(1, 20), "Neumann comparison gap")
    check((F(6, 5)-F(".2")/F(".66"))**2 > F(3, 4), "Neumann comparison gap")
    check(F(1, 20)*F(5, 12) > F(1, 50), "Neumann comparison gap")
    check(F(1, 100) > upper/400, "Neumann comparison gap")
    print("Verified the two-mode Neumann gap.")



if __name__ == "__main__":
    pi_lower, pi_upper = pi_bounds()
    dirichlet_plane(pi_lower)
    neumann_plane(pi_upper)
    print("Verified the planar Dirichlet and Neumann constants.")
    values = [1000*b // 1 for b in bernstein_coefficients()]
    if values != [40, 40, 37, 35, 33, 32, 32, 30, 28, 24,
                  20, 16, 15, 16, 22, 31, 43, 58, 69, 12]:
        raise ArithmeticError(values)
    print("Verified the 20 positive Bernstein coefficients.")
    check(F(800, 27*26) / pi_upper > F(3, 5)**2, "Dimension-independent bound")
    print("Verified the final 3/5 comparison.")
    dirichlet_gap(pi_lower, pi_upper)
    neumann_gap(pi_lower, pi_upper)
