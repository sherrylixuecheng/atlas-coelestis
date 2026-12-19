#!/usr/bin/env python3
"""Recompute selected exact LJ7 claims from a local checkout of RoamingHo/7LJ."""

import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, pairwise, permutations
from pathlib import Path

UPPER = Fraction("-2063173021/125000000")
RADIUS = Fraction(73, 50)
LONG = RADIUS**2
AUXILIARY = (1 + LONG) / 2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def evaluate(coefficients, value):
    result = 0
    for coefficient in reversed(coefficients):
        result = result * value + coefficient
    return result


def sturm_chain(polynomial):
    chain = [polynomial, [i * polynomial[i] for i in range(1, len(polynomial))]]
    while len(chain[-1]) > 1:
        remainder = chain[-2].copy()
        divisor = chain[-1]
        while len(remainder) >= len(divisor):
            shift = len(remainder) - len(divisor)
            factor = remainder[-1] / divisor[-1]
            for index, coefficient in enumerate(divisor, start=shift):
                remainder[index] -= factor * coefficient
            while remainder and remainder[-1] == 0:
                remainder.pop()
        require(remainder, "shape polynomial has a repeated root")
        chain.append([-c for c in remainder])
    return chain


def variations(values):
    signs = [value > 0 for value in values if value]
    return sum(a != b for a, b in pairwise(signs))


def check_resultant(shape, energy, a, b):
    """Verify P divides the cleared numerator of Q(-B²/A) over the rationals."""
    require(len(energy) == 11 and energy[-1] > 0, "wrong energy polynomial degree or sign")
    # D = A t^6(1+t)^6 and B² t^6(1+t)^6 have degree at most 12.
    # Hence D^10 Q(-B²/A) has degree ≤120. A quotient of degree ≤110
    # agreeing at 121 points proves divisibility by the degree-ten P.
    samples = []
    for t in map(Fraction, range(1, 122)):
        p = evaluate(shape, t)
        require(p != 0, "shape root at interpolation node")
        d = a(t) * (t * (1+t))**6
        samples.append(d**10 * evaluate(energy, -b(t)**2 / a(t)) / p)
    for _ in range(111):
        samples = [y - x for x, y in pairwise(samples)]
    require(not any(samples), "energy polynomial does not follow from shape polynomial")


def candidate_energy(data):
    polynomial = list(map(Fraction, data["shape_polynomial_coefficients_ascending"]))
    require(len(polynomial) == 11 and polynomial[-1] > 0, "wrong shape polynomial degree or sign")
    interval = data["shape_root_interval"]
    lo, hi = [Fraction(int(interval[k]["numerator"]), int(interval[k]["denominator"]))
              for k in ("lower", "upper")]
    chain = sturm_chain(polynomial)
    at_zero = variations(row[0] for row in chain)
    at_infinity = variations(row[-1] for row in chain)
    require(at_zero - at_infinity == 1, "expected exactly one positive shape root")
    require(0 < lo < hi and evaluate(polynomial, lo) < 0 < evaluate(polynomial, hi),
            "shape bracket misses the positive root")

    def a(t):
        return Fraction(18, 25) + 10 / (1 + t)**6 + 1 / (4096 * t**6)

    def b(t):
        return 2 + 10 / (1 + t)**3 + 1 / (64 * t**3)

    # Both sides become polynomials of degree at most 16 after multiplication
    # by t^10(1+t)^10, so agreement at 17 distinct points proves the identity.
    for t in map(Fraction, range(1, 18)):
        da = -60 / (1 + t)**7 - 6 / (4096 * t**7)
        db = -30 / (1 + t)**4 - 3 / (64 * t**4)
        require(2 * db * a(t) - b(t) * da ==
                -3 * evaluate(polynomial, t) / (25600 * t**7 * (1 + t)**7),
                "shape polynomial does not match the energy derivative")

    # Both A and B are positive and decreasing. Bound -B(t)^2/A(t)
    # using independent endpoint bounds and compare only exact fractions.
    lower, upper = -b(lo)**2 / a(hi), -b(hi)**2 / a(lo)
    require(lower < upper < UPPER, "candidate does not meet the search cutoff")
    require(Fraction("-16.5053841681") < lower < upper < Fraction("-16.5053841680"),
            "candidate outside the Table 5 root interval")
    check_resultant(polynomial, list(map(Fraction, data["energy_polynomial_coefficients_ascending"])),
                    a, b)
    return lower, upper


def graph_cover(masks, particles):
    pairs = list(combinations(range(particles), 2))
    index = {pair: k for k, pair in enumerate(pairs)}
    # Each adjacent swap exchanges disjoint pairs of bit positions. Group
    # exchanges of the same bit displacement so each swap needs a few XORs.
    swaps = []
    for vertex in range(particles - 1):
        mapping = list(range(particles))
        mapping[vertex:vertex + 2] = [vertex + 1, vertex]
        groups = {}
        for k, (i, j) in enumerate(pairs):
            dest = index[tuple(sorted((mapping[i], mapping[j])))]
            if dest > k:
                shift = dest - k
                groups[shift] = groups.get(shift, 0) | (1 << k)
        swaps.append(tuple(groups.items()))

    visited = bytearray(1 << len(pairs))
    for mask in masks:
        require(type(mask) is int and 0 <= mask < len(visited), "invalid graph representative")
        require(not visited[mask], "duplicate graph orbit")
        visited[mask] = 1
        queue = [mask]
        for current in queue:
            for swap in swaps:
                target = current
                for shift, positions in swap:
                    diff = (current ^ (current >> shift)) & positions
                    target ^= diff | (diff << shift)
                if not visited[target]:
                    visited[target] = 1
                    queue.append(target)
    require(all(visited), "graph atlas is missing an orbit")
    return len(visited)


def colored_cases(masks):
    pairs = list(combinations(range(7), 2))
    regular, cycle = set(), set()
    long_loss = (1 - LONG**-3)**2
    auxiliary_loss = (1 - AUXILIARY**-3)**2
    for mask in masks:
        active = [i for i in range(21) if mask & (1 << i)]
        degree = [sum(v in pairs[i] for i in active) for v in range(7)]
        # The only simple 2-regular graph on five active vertices is C5.
        cases = cycle if sorted(degree) == [0, 0, 2, 2, 2, 2, 2] else regular
        for count in range(2, min(5, len(active)) + 1):
            if count * long_loss + (len(active) - count) * auxiliary_loss <= 21 + UPPER:
                for edges in combinations(active, count):
                    if all(sum(v in pairs[i] for i in edges) <= 2 for v in range(7)):
                        cases.add((mask, edges))
    return regular, cycle


def check(root):
    def read(path):
        return json.loads((root / path).read_bytes())

    lower, upper = candidate_energy(read("results/exact_candidate.json"))
    zero_path = root / "proofs/n7_zero_long/atlas.json"
    zero = read("proofs/n7_zero_long/closure.json")
    atlas_bytes = zero_path.read_bytes()
    atlas = json.loads(atlas_bytes)
    require(sha256(atlas_bytes).hexdigest() == zero["proof_dependencies"]["atlas.json"],
            "zero-long atlas digest differs from its closure record")
    require(atlas["particles"] == 7 and atlas["ambient_dimension"] == 3 and
            atlas["requires_stationarity"] is True and
            atlas["global_LJ7_optimality_proved"] is False and
            Fraction(atlas["parameters"]["D"]) == RADIUS and Fraction(atlas["upper"]) >= UPPER,
            "unexpected zero-long scope")
    masks = [record["mask"] for record in atlas["graphs"]]
    labelled = graph_cover(masks, 7)
    require(len(masks) == zero["representative_graphs"] == 1044 and
            labelled == zero["labelled_graphs_covered"], "wrong zero-long graph count")
    require(Fraction(zero["lower_exact"]) > Fraction(atlas["upper"]), "lost zero-long receipt margin")

    regular, cycle = colored_cases(masks)
    colored = read("proofs/n7_colored/closure.json")
    published = [(r["spec"]["mask"], tuple(r["spec"]["edges"])) for r in colored["verified_cases"]]
    require(len(regular) == len(published) == colored["cases_closed"] == 3586 and
            regular == set(published) and len(cycle) == colored["outside_scope_auxiliary_C5_cases"] == 26,
            "colored closure inventory differs")
    require(Fraction(colored["minimum_leaf_lower_exact"]) > Fraction(colored["upper_exact"]) >= UPPER,
            "lost colored receipt margin")

    weak = read("proofs/n7_weak_c5/receipt.json")
    strong = read("proofs/n7_strong_c5/closure.json")
    domain = read("proofs/n7_candidate/audit_domain.json")
    pairs = list(combinations(range(7), 2))
    actual = [pair for i, pair in enumerate(pairs) if weak["mask"] & (1 << i)]
    atlas_masks = {mask for mask, _ in cycle}
    require(len(atlas_masks) == 1, "expected one residual C5 orbit")
    atlas_mask = next(iter(atlas_masks))
    reference = {pair for i, pair in enumerate(pairs) if atlas_mask & (1 << i)}
    require(weak["mask"] == strong["mask"] == domain["long_mask_combinations_lex_order"] and
            any({tuple(sorted((p[i], p[j]))) for i, j in actual} == reference
                for p in permutations(range(7))), "different C5 domains")
    weak_root = [(AUXILIARY, LONG)] + [(AUXILIARY, 4 * AUXILIARY - Fraction(217, 250)**2)] * 4
    strong_root = [(LONG, 4 * Fraction(domain["short_rmax"])**2 - Fraction(domain["rmin"])**2)] * 5
    require([tuple(map(Fraction, box)) for box in weak["root_intervals"]] == weak_root and
            [tuple(map(Fraction, box)) for box in strong["root_intervals"]] == strong_root,
            "C5 receipt root intervals differ")
    require(Fraction(weak["target_exact"]) == UPPER == Fraction(strong["target_exact"]) and
            Fraction(weak["minimum_verified_lower"]) > UPPER, "lost C5 receipt margin")
    require(weak["requires_stationarity"] is True and weak["minimum_edge_position"] == 0 and
            weak["no_cartesian_or_maximum_radius_anchor_imposed"] is True and
            strong["requires_apex_chart_z3_nonnegative"] is True and
            strong["strong_c5_domain_covered_under_local_chart"] is True and
            strong["shared_proof_statuses"] == {"candidate_hull": "localized"},
            "unexpected weak or strong C5 receipt scope")
    require(weak["status"] == strong["status"] == "closed" and not weak["pending_nodes"] and
            weak["failure"] is None and strong["execution_complete"] is True and
            not strong["pending"] and not strong["unproved_or_error_leaves"] and
            weak["spectral_leaves"] == weak["splits"] + 1 and
            weak["events_verified"] == 2 * weak["splits"] + 1 and
            strong["leaves"] == strong["splits"] + 1 == sum(strong["leaf_status_counts"].values()) and
            strong["events"] == 2 * strong["splits"] + 1, "inconsistent C5 closure counts")
    return lower, upper, labelled


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="path to the extracted 7LJ GitHub source")
    try:
        lower, upper, labelled = check(parser.parse_args().source)
    except (ValueError, KeyError, OSError, ZeroDivisionError, TypeError) as error:
        parser.exit(1, f"7LJ audit failed: {error}\n")
    with localcontext() as context:
        context.prec = 20
        midpoint = (lower + upper) / 2
        print(f"Exact D5h candidate interval encloses energy near "
              f"{Decimal(midpoint.numerator) / Decimal(midpoint.denominator)} below {UPPER}.")
    print(f"Covered {labelled:,} labelled graphs in 1,044 distinct orbits.")
    print("Matched 3,586 colored cases and 26 residual C5 cases to the public records.")
    print("Checked weak and strong C5 root intervals, thresholds and closure counts.")


if __name__ == "__main__":
    main()
