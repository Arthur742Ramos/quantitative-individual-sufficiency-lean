"""Check exact rational LP certificates for independent-product information comparisons."""
import argparse
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from finite_lp import Pair, shared_signal


def revelation(Pair, weights, player):
    states = tuple(range(len(weights)))
    carriers = tuple(states if j == player else (0,) for j in range(2))
    old = {(w, (0, 0)): mass for w, mass in enumerate(weights)}
    new = {(w, tuple(w if j == player else 0 for j in range(2))): mass
           for w, mass in enumerate(weights)}
    return Pair(states, ((0,), (0,)), carriers, old, new)


def independent(Pair, left, right):
    def law(a, b):
        return {((w, v), tuple(zip(s, t))): p * q
                for (w, s), p in a.items() for (v, t), q in b.items()}

    def carriers(a, b):
        return tuple(tuple(product(x, y)) for x, y in zip(a, b, strict=True))

    return Pair(tuple(product(left.states, right.states)),
                carriers(left.old, right.old), carriers(left.new, right.new),
                law(left.mu, right.mu), law(left.nu, right.nu))


def crossed_coupling():
    # Independent marginal experiments allow a coupling that swaps the two old bits.
    # Fixing the other old signal at 0 produces the wrong projection kernel.
    bits = (0, 1)
    joint = {(x, y, y, x): F(1, 4) for x, y in product(bits, repeat=2)}
    def marginal(indices):
        result = {}
        for data, mass in joint.items():
            entry = tuple(data[i] for i in indices)
            result[entry] = result.get(entry, 0) + mass
        return result

    independent_bits = {pair: F(1, 4) for pair in product(bits, repeat=2)}
    if marginal((0, 1)) != independent_bits or marginal((2, 3)) != independent_bits:
        raise AssertionError("The two prescribed structure marginals must be independent")
    first, second = marginal((0, 2)), marginal((1, 3))
    if all(joint.get((x, y, u, v), 0) == first[x, u] * second[y, v]
           for x, y, u, v in product(bits, repeat=4)):
        raise AssertionError("This admissible coupling must not factor by comparison")
    for x, u in product(bits, repeat=2):
        averaged = sum(F(1, 2) * int(u == y) for y in bits)
        if first[x, u] != F(1, 2) * averaged:
            raise AssertionError("Projected simulation failed")
    arbitrary_row = F(1, 2) * int(0 == 0)  # Condition on the discarded old bit y=0.
    if arbitrary_row == first[0, 0]:
        raise AssertionError("Fixing the discarded old bit must change this marginal")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--save", type=Path)
    mode.add_argument("--verify", type=Path)
    args = parser.parse_args()

    certificates = {} if args.save else json.loads(args.verify.read_text())
    seen = set()

    def solve(lp, objective):
        key = lp.fingerprint(objective)
        if args.save:
            certificates[key] = lp.discover(objective)
        seen.add(key)
        return lp.check(objective, certificates[key])

    def check(label, pair, expected):
        actual = pair.statistical("eta", solve=solve)
        if actual != expected:
            raise AssertionError((label, actual, expected))
        print(f"{label}: {actual}")

    def compare(label, a, b):
        pa = (1 - a, a)
        pb = (1 - b, b)
        left = revelation(Pair, pa, 0)
        right = revelation(Pair, pb, 0)
        other = revelation(Pair, pb, 1)
        check(label + " left", left, a)
        check(label + " right", right, b)
        check(label + " different active player factor", other, b)
        check(label + " upper", independent(Pair, left, right), 1 - (1-a)*(1-b))
        check(label + " lower", independent(Pair, left, other), max(a,b))

    compare("fair", F(1, 2), F(1, 2))
    compare("biased", F(1, 4), F(1, 3))
    null = revelation(Pair, (F(3, 4), F(1, 4), F(0)), 0)
    # A never-used old private symbol increases the rows the simulator must normalize.
    null = Pair(null.states, ((0, 1), (0,)), null.new, null.mu, null.nu)
    check("null states and null own row", null, F(1, 4))
    check("null factor paired with other revealer",
          independent(Pair, null, revelation(Pair, (F(2, 3), F(1, 3)), 1)), F(1, 3))
    original = shared_signal()
    # Nontrivial unchanged correlated information is independent of the original factor.
    reveal = revelation(Pair, (F(1, 2), F(1, 2)), 0)
    unchanged = Pair(reveal.states, reveal.new, reveal.new, reveal.nu, reveal.nu)
    check("shared-coupling factor", original, F(1, 16))
    check("nonconstant identical factor", unchanged, 0)
    check("identical-factor invariance", independent(Pair, original, unchanged), F(1, 16))
    crossed_coupling()
    if seen != set(certificates):
        raise ValueError("Unmatched certificate")
    if args.save:
        args.save.write_text(json.dumps(certificates, sort_keys=True, separators=(",", ":")) + "\n")
    print(f"Verified {len(seen)} exact LP certificates and the swapped-bit coupling control.")


if __name__ == "__main__":
    main()
