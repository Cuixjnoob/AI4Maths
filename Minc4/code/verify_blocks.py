"""Check small block spectra, extremal orbits and gap comparisons exactly."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import prod


REPRESENTATIVES = {
    4: ((15, 15, 15, 15),),
    5: ((15, 23, 27, 29, 30),),
    6: ((15, 23, 39, 57, 58, 60),),
    7: ((15, 15, 23, 105, 114, 116, 120), (15, 23, 39, 89, 106, 116, 120)),
}
EXPECTED_SPECTRA = {
    4: {24: 1},
    5: {44: 1},
    6: {80: 42, 82: 4},
    7: {144: 2768, 148: 384},
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def masks(n, cardinality):
    return sorted(sum(1 << column for column in support)
                  for support in combinations(range(n), cardinality))


def normalized_matrices(n):
    """Generate all degree-four matrices with first row 15 and sorted rows."""
    supports = [tuple(column for column in range(n) if row & (1 << column))
                for row in range(1 << n)]
    allowed_masks = masks(n, 4)
    remaining = [4] * n

    def extend(rows):
        if len(rows) == n:
            yield rows
            return

        choices = (15,) if not rows else allowed_masks
        for row in choices:
            if rows and row < rows[-1]:
                continue
            support = supports[row]
            for column in support:
                remaining[column] -= 1
            rows_left = n - len(rows) - 1
            if all(0 <= degree <= rows_left for degree in remaining):
                yield from extend(rows + (row,))
            for column in support:
                remaining[column] += 1

    yield from extend(())


def permanent(rows):
    """Ryser's inclusion-exclusion formula on column subsets."""
    n = len(rows)
    sizes = [bin(mask).count("1") for mask in range(1 << n)]
    return sum((-1 if (n - sizes[subset]) % 2 else 1) *
               prod(sizes[row & subset] for row in rows)
               for subset in range(1, 1 << n))


def normalized_column_orbit(rows):
    """Permute all columns and sort rows. Keep matrices with first row 15."""
    n = len(rows)
    supports = [tuple(column for column in range(n) if row & (1 << column))
                for row in rows]
    for permutation in permutations(range(n)):
        image = tuple(sorted(sum(1 << permutation[column] for column in support)
                             for support in supports))
        if image[0] == 15:
            yield image


def verify_small_blocks():
    for n, expected in EXPECTED_SPECTRA.items():
        best = max(expected)
        spectrum = Counter()
        maximizing = set()
        for rows in normalized_matrices(n):
            value = permanent(rows)
            spectrum[value] += 1
            if value == best:
                maximizing.add(rows)
        require(spectrum == expected, f"Unexpected spectrum at order {n}: {spectrum}")

        orbits = [set(normalized_column_orbit(rows)) for rows in REPRESENTATIVES[n]]
        combined = set().union(*orbits)
        require(combined == maximizing, f"Extreme orbits miss matrices at order {n}")
        require(sum(map(len, orbits)) == len(combined), f"Equivalent representatives at order {n}")
        print(f"order {n}: spectrum {dict(sorted(spectrum.items()))}; orbit sizes {list(map(len, orbits))}")


def circulant(n, first_row):
    mask = (1 << n) - 1
    return tuple(((first_row << offset) | (first_row >> (n - offset))) & mask
                 for offset in range(n))


def verify_circulants():
    counts_at_seven = Counter(permanent(circulant(7, mask)) for mask in masks(7, 4))
    require(counts_at_seven == {144: 35}, "Unexpected order-seven circulant spectrum")
    for n, zero_mask, expected in ((5, 1, 44), (6, 5, 82)):
        first_row = ((1 << n) - 1) ^ zero_mask
        require(permanent(circulant(n, first_row)) == expected, f"Missing circulant at order {n}")
    print("circulants: witnesses at orders 5 and 6; 35 order-seven matrices with permanent 144")


def verify_comparisons():
    j, d, e, h = 24, 44, 82, 148
    gamma = Fraction(444, 451)
    weak_replacement = Fraction(h * j, d * e)
    require(weak_replacement == gamma, "HJ replacement does not attain gamma")

    strict_ratios = {
        "DD -> JE": Fraction(d * d, j * e),
        "EE -> JJJ": Fraction(e * e, j ** 3),
        "HH' -> JJE": Fraction(h * h, j * j * e),
        "HD -> JJJ": Fraction(h * d, j ** 3),
        "HE -> JJD": Fraction(h * e, j * j * d),
        "nonextremal order-six block": Fraction(80, e),
        "nonextremal order-seven block": Fraction(144, h),
        "connected order-eight bound": Fraction(360, j * j),
    }
    for label, ratio in strict_ratios.items():
        require(ratio < gamma, f"Ratio fails to be strictly below gamma: {label}")

    # Compare each value of B_m/rho^(m-7) by fourth powers (rho^4 = 24).
    fourth_powers = (j ** 7, d ** 4 * j ** 2, e ** 4 * j, Fraction(d * e, j) ** 4)
    require(all(value > fourth_powers[-1] for value in fourth_powers[:-1]),
            "Residue 3 must minimize the normalized candidate")
    require(h ** 4 * j < 360 ** 4, "Pruned order-eight prefix does not give the claimed bound")
    print(f"replacement ratios: strict except HJ -> DE, with ratio {gamma}")


if __name__ == "__main__":
    verify_small_blocks()
    verify_comparisons()
    verify_circulants()
    print("PASS")
