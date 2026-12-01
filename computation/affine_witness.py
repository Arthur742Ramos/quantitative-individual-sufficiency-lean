"""Exact finite checks of the pointwise shift and the two-player affine witness."""
from fractions import Fraction as F
from itertools import product

STATES = (0, 1)
REPORTS = (0, 1, 2)
DECISIONS = (0, 1, 2)
# State and two old reports. Report 2 is admissible and has probability zero.
SOURCE = {(0, 0, 0): F(2, 8), (1, 0, 1): F(1, 8),
          (0, 1, 1): F(1, 8), (1, 1, 0): F(4, 8)}
assert sum(SOURCE.values()) == 1


def times(a, b, q):
    """Product in F2 or F2[X]/(X^2+X+1), in the polynomial basis."""
    modulus = {2: 0b11, 4: 0b111}[q]
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & q:
            a ^= modulus
        b >>= 1
    return result


def token(seed, r, q):
    return times(seed[0], r, q) ^ seed[1]


def raw(x, r, z):
    idx = 2 * x[0] + x[1]
    if r == 0:
        return F((idx + (idx + 1) * z) % 4, 20)
    if r == 1:
        return F(5 + (idx + 2 * z) % 4, 8)
    return F(1)


def normalized(x, r, z):
    return raw(x, r, z) + 1 - max(raw(x, r, t) for t in DECISIONS)


def check_player(player):
    other = 1 - player
    q = 4
    seeds = tuple(product(range(q), repeat=2))
    support = {(state, reports[player], reports[other]): mass
               for (state, *reports), mass in SOURCE.items()}
    best, means = {}, {}
    for r in REPORTS:
        mass = sum(m for (state, row, k), m in support.items() if row == r)
        xs = tuple(product(STATES, (0, 1)))
        p = {x: support.get((x[0], r, x[1]), 0) / mass for x in xs} if mass else {
            x: F(1, len(xs)) for x in xs}
        assert sum(p.values()) == 1
        for x in xs:
            scores = [normalized(x, r, z) for z in DECISIONS]
            assert min(scores) >= 0 and max(scores) == 1
        for test in (raw, normalized):
            means[test, r] = [sum(p[x] * test(x, r, z) for x in xs) for z in DECISIONS]
        best[r] = max(DECISIONS, key=means[raw, r].__getitem__)
        for z, w in product(DECISIONS, repeat=2):
            assert (means[raw, r][z] - means[raw, r][w]
                    == means[normalized, r][z] - means[normalized, r][w])
        assert means[normalized, r][best[r]] >= F(1, len(DECISIONS))

    # All deterministic target-decision assignments on the source support.
    for assignment in product(DECISIONS, repeat=len(support)):
        def gain(test):
            return sum(m * (test((theta, k), r, z) - test((theta, k), r, best[r]))
                       for ((theta, r, k), m), z in zip(support.items(), assignment))
        assert gain(raw) == gain(normalized)

    # The incoming seed belongs to the independent opponent. Enumerate the whole
    # source observation and every payoff-distinct deviating action. Submitted
    # incoming coefficients do not enter the player's own payoff.
    count = 0
    raw_profitable = False
    for r in (0, 1):
        mass = sum(m for (state, row, k), m in support.items() if row == r)
        conditional = [((state, k), m / mass)
                       for (state, row, k), m in support.items() if row == r]
        for genuine, incoming in product(range(q), seeds):
            observed = [(own, foreign) for own, foreign in product(seeds, repeat=2)
                        if token(own, r, q) == genuine and foreign == incoming]
            assert len(observed) == q
            for report, proposed, z in product(REPORTS, range(q), DECISIONS):
                hits = sum(token(own, report, q) == proposed for own, _ in observed)
                accept = F(hits, len(observed))
                if report != r:
                    assert accept == F(1, q)
                value = accept * sum(p * normalized(x, report, z) for x, p in conditional)
                assert value <= means[normalized, r][best[r]]
                if report == 2 and r == 0 and accept > means[raw, r][best[r]]:
                    raw_profitable = True
                count += 1
    assert raw_profitable
    return count


if __name__ == "__main__":
    pairs = 0
    for q in (2, 4):
        for r, r2 in product(range(q), repeat=2):
            if r != r2:
                observed = {(token(seed, r, q), token(seed, r2, q))
                            for seed in product(range(q), repeat=2)}
                assert len(observed) == q * q
                pairs += 1
    checked = sum(check_player(i) for i in (0, 1))
    # Uniformly distributed row with singleton winning actions attains the floor.
    assert max(sum(F(x == z, 3) for x in range(3)) for z in range(3)) == F(1, 3)
    print(f"{pairs} distinct label pairs checked in F2 and F4; {checked} local deviations checked.")
    print("Two-player exact obedience, null-report false deviations, 162 gain controls, "
          "and the tight 1/3 row floor passed in rational arithmetic.")
