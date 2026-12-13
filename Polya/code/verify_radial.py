"""Rational certificate for the four finite ranges of the radial estimate."""
from fractions import Fraction
from math import factorial, isqrt


MESH = 16
SCALE = 10**10


def sqrt_down(value):
    """Greatest multiple of 1/SCALE whose square is at most value."""
    return Fraction(isqrt(value.numerator * SCALE**2 // value.denominator), SCALE)


def spectrum(m, limit):
    """Shifted angular energies and projection diagonals, through one extra level."""
    if m in (1, 2):
        degrees = range(1, limit + 2, 2)
    else:
        degrees = range(limit + 1)
    for degree in degrees:
        energy = Fraction((2 * degree + m - 1)**2 - 1, 4)
        if m == 1:
            density = 4
        else:
            density = ((2 * degree + m - 1) * factorial(degree + m - 2)
                       // (factorial(degree) * factorial(m - 1)))
            if m == 2:
                density *= 2  # Odd extension from one half of the sphere.
        yield energy, density


def verify(m):
    limit = 64 if m <= 2 else 32
    reach = 16 if m == 1 else 4
    c = Fraction(4, factorial(m) * (m + 2))
    levels = list(spectrum(m, limit))
    if levels[-1][0] <= limit**2:
        raise ArithmeticError("Incomplete angular spectrum")
    roots = [sqrt_down(energy) for energy, _ in levels]

    # Index the radial subintervals by their left endpoints in mesh units.
    mesh = [Fraction(j, MESH) for j in range(limit * MESH + 1)]
    cells = {}
    for i, (u, v) in enumerate(zip(mesh, mesh[1:])):
        total = sum(e * g for e, g in levels if e <= u*u)
        if not total:
            continue
        last = max(e for e, _ in levels if e <= v*v)
        cells[i] = (total * (1/u**2 - 1/v**2), total / last)

    direct = with_loss = 0
    largest, left = Fraction(0), None
    for j, (p, q) in enumerate(zip(mesh, mesh[1:])):
        if q*q <= levels[0][0]:
            direct += 1
            continue
        a = sum(g * (1 - e/q**2) for e, g in levels if e < q*q)
        upper_g = sum(g * (p-z)**2 / p for (e, g), z in zip(levels, roots)
                      if e < p*p)
        excess = upper_g - c * p**(m+1) / (m+1) + (q-p) * max(0, a - c*p**m)
        if excess <= 0:
            direct += 1
            continue

        # All omitted contributions are nonnegative. Use only complete cells.
        loss = Fraction(0)
        for i in range(max(0, j - reach * MESH), j):
            if i in cells:
                mass, ratio = cells[i]
                loss += Fraction(2, 3) * mass * min(p - mesh[i+1],
                                                     sqrt_down(ratio / a) / (q - mesh[i]))
        if 10 * excess >= 9 * loss:
            raise ArithmeticError((m, p, q, excess, loss))
        with_loss += 1
        if excess > largest * loss:
            largest, left = excess / loss, p
    print(f"m={m}: {direct} direct, {with_loss} with loss, "
          f"largest ratio at left endpoint {left}, all ratios < 9/10")


if __name__ == "__main__":
    for dimension in range(1, 5):
        verify(dimension)
