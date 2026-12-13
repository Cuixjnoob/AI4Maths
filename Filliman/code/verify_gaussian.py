"""Reproduce the Gaussian moment certificate using integers and rational arithmetic."""

from fractions import Fraction as Q
from math import factorial


SCALE = 10**40
K = 125331413731550025120788 * 10**17
MESH = 4096
NODE_DENOMINATOR = 2 * MESH
MICRO = Q(1, 10**6)
CENTERS = (
    (408017, 300165, 338583, -184774),
    (300165, 131808, 148117, 123967),
    (160861, 66422, 194398, -20955),
    (131808, 36501, 89292, 121802),
    (73072, 21455, 114657, 5826),
    (66422, 13374, 49061, 97602),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def atan_partial_sum(inverse, terms):
    return sum(Q((-1)**j, (2 * j + 1) * inverse**(2 * j + 1))
               for j in range(terms))


def verify_pointwise_error():
    """Check constants for Machin's identity, Taylor truncation and division errors."""
    k_lower = Q(K, SCALE)
    k_width = Q(1, 10**23)
    pi_lower = 16 * atan_partial_sum(5, 24) - 4 * atan_partial_sum(239, 25)
    pi_upper = 16 * atan_partial_sum(5, 25) - 4 * atan_partial_sum(239, 24)
    require(2 * k_lower**2 < pi_lower <= pi_upper < 2 * (k_lower + k_width)**2,
            "The Machin bounds lie outside the interval for sqrt(pi/2)")

    exp_lower = sum(Q(18**j, factorial(j)) for j in range(81))
    exp_upper = exp_lower + Q(18**81, factorial(81)) / (1 - Q(18, 82))
    require(6 * 10**7 < exp_lower < exp_upper < 10**8, "Unexpected exp(18) bounds")
    # The alternating tail of exp(-x^2/2), |x| <= 6, begins at index 91.
    taylor_error = Q(18**91, factorial(91))
    require(taylor_error < Q(1, 10**25), "Unexpected exponential Taylor remainder")

    # Unrolling the rounded recurrence bounds each term's error by exp(18)/SCALE.
    floor_unit = Q(1, SCALE)
    term_error = exp_upper * floor_unit
    f_error = 90 * term_error + taylor_error
    g_error = k_width + 6 * (90 * (term_error + floor_unit) + taylor_error) + floor_unit
    require(f_error < Q(1, 10**24) and g_error < Q(2, 10**23), "Node error too large")

    denominator_lower = 4 * (1 / exp_upper - f_error)
    u_error = 2 * (4 * f_error + g_error) / denominator_lower + floor_unit
    p_error = f_error / (2 * k_lower) + k_width / (2 * k_lower**2) + floor_unit
    require(denominator_lower > Q(3, 10**8), "Ratio denominator may be too small")
    require(u_error < Q(3, 10**15) and p_error < Q(1, 10**22), "Ratio error too large")

    power_error = 6 * (u_error + floor_unit)
    phi_upper = Q(2, 5)
    require(1 / (2 * k_lower) < phi_upper, "Gaussian density upper bound fails")
    integrand_error = max(35 * (phi_upper * power_error + p_error),
                          2 * phi_upper * power_error + p_error)
    require(integrand_error < Q(1, 10**12), "Integrand error too large")
    return exp_lower, integrand_error


def midpoint_sums():
    """Return fixed-point midpoint sums at x = a / NODE_DENOMINATOR."""
    d = NODE_DENOMINATOR
    d_squared = d**2
    totals = [[0, 0, 0, 0] for _ in CENTERS]
    for a in range(1 - 6 * d, 6 * d, 2):
        a_squared = a**2
        term = f = integrated = SCALE
        for j in range(1, 91):
            term = (-a_squared * term) // (2 * d_squared * j)
            f += term
            integrated += term // (2 * j + 1)
        g = K - (a * integrated) // d
        require(f > 0 and g > 0, f"Nonpositive node approximation at numerator {a}")
        u = SCALE * (4 * f - g) // (4 * f + g)
        p = SCALE * f // (2 * K)
        power = SCALE
        for row in totals:
            power = power * u // SCALE
            weighted_power = p * power
            row[0] += weighted_power * d_squared * SCALE
            row[1] += weighted_power * power * d_squared
            row[2] += weighted_power * a * d * SCALE
            row[3] += weighted_power * (a_squared - d_squared) * SCALE
    return totals


def verify_moment_intervals():
    exp_lower, integrand_error = verify_pointwise_error()
    denominator = MESH * NODE_DENOMINATOR**2 * SCALE**3
    maximum_discrepancy = Q(0)
    for m, (sums, centers) in enumerate(zip(midpoint_sums(), CENTERS), 1):
        for label, total, center in zip("abvw", sums, centers):
            discrepancy = abs(Q(total, denominator) - center * MICRO)
            require(discrepancy < MICRO, f"Mismatched center for {label}_{m}")
            maximum_discrepancy = max(maximum_discrepancy, discrepancy)

    # Square the upper estimates for sqrt(24), sqrt(6) and sqrt(2) before using them.
    sqrt_24, sqrt_6, sqrt_2 = Q(5), Q(5, 2), Q(10, 7)
    require(sqrt_24**2 > 24 and sqrt_6**2 > 6 and sqrt_2**2 > 2,
            "Invalid square-root estimates")
    curvature = sqrt_24 + 84 * sqrt_6 + (Q(49, 4) * 12 * 11 + 300) * sqrt_2
    require(curvature < 3000, "Unexpected upper bound for the curvature integral")

    tail_error = (12 + Q(4, 6)) * Q(2, 5) / exp_lower
    require(tail_error < MICRO, "Gaussian tail estimate too large")
    midpoint_error = curvature / (8 * MESH**2)
    total_error = maximum_discrepancy + midpoint_error + 12 * integrand_error + tail_error
    require(total_error < 25 * MICRO, "Combined error outside the certified intervals")
    # Also check the budget quoted in the manuscript without using the tighter observed errors.
    require(2 * MICRO + Q(3000, 8 * MESH**2) + Q(12, 10**12) < 25 * MICRO,
            "Coarser error budget outside the certified intervals")
    print(f"moment table: {len(CENTERS) * 4} centers on {12 * MESH} nodes verified")


def verify_hermite_bounds():
    a_lower = b_lower = c_lower = Q(0)
    for m, (a, b, v, w) in enumerate(CENTERS, 1):
        a_term = (b - 25) * MICRO - ((abs(a) + 25) * MICRO)**2
        b_term = a_term - ((abs(v) + 25) * MICRO)**2
        c_term = b_term - ((abs(w) + 25) * MICRO)**2 / 2
        a_lower += a_term / m
        b_lower += b_term / m
        c_lower += c_term / m
    first_linear_moment_lower = (CENTERS[0][2] - 25) * MICRO
    require(first_linear_moment_lower > 0, "First Hermite coefficient must be positive")
    bounds = (
        ("A", a_lower, Q(177, 1000)),
        ("B", b_lower, Q(34, 1000)),
        ("C0", c_lower, Q(10, 1000)),
        ("alpha_11^2", first_linear_moment_lower**2, Q(11, 100)),
    )
    for label, bound, target in bounds:
        require(bound > target, f"Insufficient lower bound for {label}")
        print(f"{label} >= {bound} > {target}")


def log_ratio_bounds(q):
    x = Q(1, 2 * q + 1)
    lower = 2 * sum(x**(2 * j + 1) / (2 * j + 1) for j in range(12))
    remainder = 2 * x**25 / (25 * (1 - x**2))
    return lower, lower + remainder


def verify_scalar_comparisons():
    log2_lower, log2_upper = log_ratio_bounds(1)
    _, log_3_over_2_upper = log_ratio_bounds(2)
    require(Q(1, 2) < log2_lower < log2_upper < Q(694, 1000), "log(2) comparison failed")
    require(3 * log_3_over_2_upper - 1 < Q(22, 100), "log(3/2) comparison failed")
    require(16**2 * 2 < 23**2, "Stability constant comparison failed")
    print("scalar comparisons: passed")


if __name__ == "__main__":
    verify_moment_intervals()
    verify_hermite_bounds()
    verify_scalar_comparisons()
    print("PASS")
