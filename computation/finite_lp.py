"""Finite LPs with rational input and independently checked rational optimum certificates.

The optimizer proposes primal and dual variables in floating point. A result is returned
only after every constraint and both objective values have been checked with Fraction.
"""

import argparse
import hashlib
import json
from pathlib import Path
from dataclasses import dataclass, field
from fractions import Fraction as F
from itertools import product


def add(row, key, value):
    row[key] = row.get(key, F(0)) + value


def dot(row, values):
    return sum((a * values[i] for i, a in row.items()), F(0))


@dataclass
class LinearProgram:
    names: list = field(default_factory=list)
    equalities: list = field(default_factory=list)
    inequalities: list = field(default_factory=list)

    def variable(self, name):
        index = len(self.names)
        self.names.append(name)
        return index

    def fingerprint(self, objective):
        def encode(row):
            return sorted((i, str(F(x))) for i, x in row.items() if x)

        model = [self.names, encode(objective)]
        for group in (self.equalities, self.inequalities):
            model.append([(encode(row), str(F(b))) for row, b in group])
        return hashlib.sha256(
            json.dumps(model, separators=(",", ":")).encode()
        ).hexdigest()

    def discover(self, objective):
        import numpy as np
        from scipy.optimize import linprog

        n = len(self.names)

        def arrays(constraints):
            rows = np.zeros((len(constraints), n))
            for j, (v, _) in enumerate(constraints):
                for i, coefficient in v.items():
                    rows[j, i] = float(coefficient)
            return rows, np.array([float(b) for _, b in constraints])

        aeq, beq = arrays(self.equalities)
        aub, bub = arrays(self.inequalities)
        c = [float(objective.get(i, 0)) for i in range(n)]
        result = linprog(
            c, A_ub=aub, b_ub=bub, A_eq=aeq, b_eq=beq, bounds=(0, None), method="highs"
        )
        if not result.success:
            raise ArithmeticError(result.message)

        def sparse(xs):
            vector = (F(float(x)).limit_denominator(10**7) for x in xs)
            return [[i, str(value)] for i, value in enumerate(vector) if value]

        return [
            sparse(result.x),
            sparse(result.eqlin.marginals),
            sparse(result.ineqlin.marginals),
        ]

    def check(self, objective, certificate):
        def expand(entries, size):
            values = [F(0)] * size
            seen = set()
            for i, value in entries:
                if not isinstance(i, int) or i in seen or not 0 <= i < size:
                    raise ValueError("Invalid sparse certificate index")
                seen.add(i)
                values[i] = F(value)
            return values

        n = len(self.names)
        primal, eq_dual, ineq_dual = certificate
        x = expand(primal, n)
        y = expand(eq_dual, len(self.equalities))
        z = expand(ineq_dual, len(self.inequalities))
        if any(a < 0 for a in x) or any(a > 0 for a in z):
            raise ArithmeticError("Primal or dual sign constraint failed")
        if any(dot(row, x) != b for row, b in self.equalities):
            raise ArithmeticError("Primal equality failed")
        if any(dot(row, x) > b for row, b in self.inequalities):
            raise ArithmeticError("Primal inequality failed")
        dual = [F(0)] * n
        constraints = self.equalities + self.inequalities
        multipliers = y + z
        for (row, _), w in zip(constraints, multipliers):
            for i, v in row.items():
                dual[i] += w * v
        if any(dual[i] > objective.get(i, 0) for i in range(n)):
            raise ArithmeticError("Dual feasibility failed")
        primal_value = dot(objective, x)
        dual_value = sum((b * w for (_, b), w in zip(constraints, multipliers)), F(0))
        if primal_value != dual_value:
            raise ArithmeticError("Duality gap after rational reconstruction")
        return primal_value

    def solve(self, objective):
        return self.check(objective, self.discover(objective))


@dataclass
class Pair:
    states: tuple
    old: tuple
    new: tuple
    mu: dict
    nu: dict

    def __post_init__(self):
        if not self.states or not self.old or len(self.old) != len(self.new):
            raise ValueError(
                "Expected states and equally many nonempty player signal families"
            )
        if not all(self.old + self.new):
            raise ValueError("Empty signal carrier")
        if any(len(set(xs)) != len(xs) for xs in (self.states, *self.old, *self.new)):
            raise ValueError("Repeated label in a declared carrier")
        self.ss = tuple(product(*self.old))
        self.ts = tuple(product(*self.new))
        for weights, carrier in [(self.mu, self.ss), (self.nu, self.ts)]:
            if any(not isinstance(v, (F, int)) for v in weights.values()):
                raise ValueError("Use exact rational masses")
            if not set(weights) <= set(product(self.states, carrier)):
                raise ValueError("Mass outside declared carriers")
            if any(v < 0 for v in weights.values()) or sum(weights.values()) != 1:
                raise ValueError("Invalid probability law")
        for w in self.states:
            if sum(self.mu.get((w, s), 0) for s in self.ss) != sum(
                self.nu.get((w, t), 0) for t in self.ts
            ):
                raise ValueError("State marginals disagree")

    def statistical(self, kind, players=None, *, solve=LinearProgram.solve):
        """delta fixes the actual conditional kernel; eta optimizes the private kernels."""
        if kind not in ("delta", "eta"):
            raise ValueError(kind)
        lp = LinearProgram()
        gamma = {
            (w, s, t): lp.variable(("coupling", w, s, t))
            for w, s, t in product(self.states, self.ss, self.ts)
        }
        for w, s in product(self.states, self.ss):
            lp.equalities.append(
                ({gamma[w, s, t]: 1 for t in self.ts}, self.mu.get((w, s), 0))
            )
        for w, t in product(self.states, self.ts):
            lp.equalities.append(
                ({gamma[w, s, t]: 1 for s in self.ss}, self.nu.get((w, t), 0))
            )
        radius = lp.variable("radius")
        indices = range(len(self.old)) if players is None else players
        for i in indices:
            budget = {radius: -2}
            for r in self.old[i]:
                hidden = [(w, s) for w, s in product(self.states, self.ss) if s[i] == r]
                mass = sum((self.mu.get(x, 0) for x in hidden), F(0))
                g = {}
                if kind == "eta":
                    g = {z: lp.variable(("kernel", i, r, z)) for z in self.new[i]}
                    lp.equalities.append(({v: 1 for v in g.values()}, 1))
                for z in self.new[i]:
                    new_fiber = [t for t in self.ts if t[i] == z]
                    for w, s in hidden:
                        old_weight = self.mu.get((w, s), F(0))
                        expr = {gamma[w, s, t]: F(1) for t in new_fiber}
                        if kind == "eta":
                            add(expr, g[z], -old_weight)
                        else:
                            # Choose a normalized uniform fallback on an impossible original row.
                            post = F(old_weight, mass) if mass else F(1, len(hidden))
                            for u, v in hidden:
                                for t in new_fiber:
                                    add(expr, gamma[u, v, t], -post)
                        absolute = lp.variable(("absolute", i, w, s, z))
                        budget[absolute] = 1
                        for sign in [-1, 1]:
                            row = {k: sign * a for k, a in expr.items()}
                            row[absolute] = -1
                            lp.inequalities.append((row, 0))
            lp.inequalities.append((budget, 0))
        return solve(lp, {radius: 1})

    def fixed_outcome(self, actions, payoff, outcome, *, solve=LinearProgram.solve):
        """Minimum max_i regret at an exact state-action law; each local alternative replaces
        only i's own action. No access to opponents' recommendations or the state."""
        lp = LinearProgram()
        if len(actions) != len(self.old) or any(
            not xs or len(xs) != len(set(xs)) for xs in actions
        ):
            raise ValueError("Declare a nonempty finite action set for each player")
        profiles = tuple(product(*actions))
        if not set(outcome) <= set(product(self.states, profiles)):
            raise ValueError("Outcome has mass outside the declared state/action space")
        if any(not isinstance(v, (F, int)) or v < 0 for v in outcome.values()):
            raise ValueError("Use nonnegative rational outcome masses")
        wvar = {
            (w, t, a): lp.variable(("realization", w, t, a))
            for w, t, a in product(self.states, self.ts, profiles)
        }
        for w, t in product(self.states, self.ts):
            lp.equalities.append(
                ({wvar[w, t, a]: 1 for a in profiles}, self.nu.get((w, t), 0))
            )
        for w, a in product(self.states, profiles):
            lp.equalities.append(
                ({wvar[w, t, a]: 1 for t in self.ts}, outcome.get((w, a), 0))
            )
        radius = lp.variable("regret")
        for i, carrier in enumerate(actions):
            budget = {radius: -1}
            for z, r in product(self.new[i], carrier):
                local = lp.variable(("gain", i, z, r))
                budget[local] = 1
                for b in carrier:
                    expr = {local: -1}
                    for w, t, a in product(self.states, self.ts, profiles):
                        if t[i] == z and a[i] == r:
                            switched = a[:i] + (b,) + a[i + 1 :]
                            u, v = payoff(i, w, switched), payoff(i, w, a)
                            if not 0 <= u <= 1 or not 0 <= v <= 1:
                                raise ValueError("Game payoffs must lie in [0,1]")
                            add(expr, wvar[w, t, a], u - v)
                    lp.inequalities.append((expr, 0))
            lp.inequalities.append((budget, 0))
        return solve(lp, {radius: 1})


def revealing(p):
    return Pair(
        (0, 1),
        ((0,),),
        ((0, 1),),
        {(0, (0,)): 1 - p, (1, (0,)): p},
        {(0, (0,)): 1 - p, (1, (1,)): p},
    )


def shared_signal():
    """Identical single-player experiments. A common original bit becomes conditionally
    independent target bits with the same accuracy; reusing a separate coupling per player fails."""
    states = (0, 1)
    carriers = ((0, 1), (0, 1))
    old = {}
    new = {}
    def probability(state, signal):
        return F(3, 4) if signal == state else F(1, 4)

    for w in states:
        for x in states:
            old[w, (x, x)] = probability(w, x) / 2
        for x, y in product(states, repeat=2):
            new[w, (x, y)] = probability(w, x) * probability(w, y) / 2
    return Pair(states, carriers, carriers, old, new)


def run(solve=LinearProgram.solve):
    for p in [F(0), F(1, 100), F(1, 4), F(1, 2)]:
        model = revealing(p)
        delta = model.statistical("delta", solve=solve)
        eta = model.statistical("eta", solve=solve)
        outcome = {(0, (0,)): 1 - p, (1, (0,)): p}
        reg = model.fixed_outcome(
            ((0, 1),), lambda i, w, a: F(a[i] == w), outcome, solve=solve
        )
        if (delta, eta, reg) != (2 * p * (1 - p), p, p):
            raise AssertionError((p, delta, eta, reg))
        print(f"binary p={p}: delta={delta}, eta={eta}, fixed-outcome regret={reg}")
    model = shared_signal()
    delta = model.statistical("delta", solve=solve)
    eta = model.statistical("eta", solve=solve)
    individual = [model.statistical("eta", [i], solve=solve) for i in range(2)]
    if (delta, eta) != (F(3, 32), F(1, 16)) or individual != [0, 0]:
        raise AssertionError((delta, eta, individual))
    print(
        f"common coupling: delta={delta}, eta={eta}; separately optimal player costs={individual}"
    )
    # Two never-used old symbols and a zero-prior state leave the shared instance unchanged.
    extended = Pair((0, 1, 2), ((0, 1, 2), (0, 1, 2)), model.new, model.mu, model.nu)
    if (
        extended.statistical("delta", solve=solve),
        extended.statistical("eta", solve=solve),
    ) != (delta, eta):
        raise AssertionError("Null extension changed a certified optimum")
    print("Null original signals and a null state leave both optima unchanged.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument(
        "--verify",
        type=Path,
        help="Verify saved rational certificates using only Python's standard library",
    )
    modes.add_argument(
        "--save",
        type=Path,
        help="Use SciPy to discover and save exact rational certificates",
    )
    args = parser.parse_args()
    if args.verify is None and args.save is None:
        run()
        return
    certificates = json.loads(args.verify.read_text()) if args.verify else {}
    used = set()

    def solve(lp, objective):
        key = lp.fingerprint(objective)
        if args.save:
            certificates[key] = lp.discover(objective)
        if key not in certificates:
            raise ValueError(f"Missing certificate for LP {key}")
        used.add(key)
        return lp.check(objective, certificates[key])

    run(solve)
    if set(certificates) != used:
        raise ValueError("Certificate file includes an unmatched LP")
    if args.save:
        args.save.write_text(
            json.dumps(certificates, sort_keys=True, separators=(",", ":")) + "\n"
        )
    print(
        f"Verified {len(used)} distinct LP certificates in exact rational arithmetic."
    )


if __name__ == "__main__":
    main()
