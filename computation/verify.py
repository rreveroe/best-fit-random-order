"""Exact arithmetic for the fixed-batch comparison vectors (Section 8, Appendix G)."""

import argparse
from fractions import Fraction as Q
from itertools import accumulate, permutations, product, zip_longest
from math import comb, factorial
from pathlib import Path


# Table 3: label, special step, counts of (special, +2, -2), positive triples, cap.
TABLES = (
    ("L", 3, (13, 78, 86), 54002, Q(801, 25)),
    ("H", 4, (13, 72, 91), 50044, Q(26)),
)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def grouped(d, counts):
    """Return numerator contributions by subset cardinality and positive triple count."""
    n = sum(counts)
    rows = [[comb(m, t) for t in range(m + 1)] for m in counts]
    positive = [0] * (n + 1)
    terms = 0
    for i, j, ell in product(*(range(m + 1) for m in counts)):
        score = d * i + 2 * (j - ell)
        if score > 0:
            positive[i + j + ell] += score * rows[0][i] * rows[1][j] * rows[2][ell]
            terms += 1
    for r in range(1, n + 1):
        positive[r] *= factorial(r - 1) * factorial(n - r)
    return positive, terms


def test_small():
    # Permutations distinguish positions even when values coincide.
    for d in (3, 4):
        for counts in product(range(3), repeat=3):
            a, b, c = counts
            steps = [d] * a + [2] * b + [-2] * c
            direct = sum(max(accumulate(order, initial=0)) for order in permutations(steps))
            check(direct == sum(grouped(d, counts)[0]), f"brute force: {d}, {counts}")
    print("54 small labelled permutation tests passed")


def table(label, d, counts, expected, cap):
    a, b, c = counts
    n = sum(counts)
    mass = d * a + 2 * b
    shape = (n, mass, mass - 2 * c)
    check(shape == {"L": (177, 195, 23), "H": (176, 196, 14)}[label], label + " shape")
    check((d - 2) * a == {"L": 13, "H": 26}[label], label + " leading sums")
    by_size, terms = grouped(d, counts)
    numerator = sum(by_size)
    check(terms == expected and by_size[0] == 0, label + " term count or empty subset")
    check(numerator * cap.denominator <= cap.numerator * factorial(n), label + " cap")
    mean = Q(numerator, factorial(n))
    check((10**6 * numerator) // factorial(n) == {"L": 32030989, "H": 25944279}[label],
          label + " Appendix G.2 quotient")
    print(f"{label}: N={n}, positive triples={terms}, P={numerator}")
    print(f"  P/{n}! = {mean} (approx. {float(mean):.10f}) <= {cap}")
    return by_size


def constants():
    p, gap = Q(1, 41), Q(1, 20000)
    drift = (Q(1, 4) + p / 6) / (Q(1, 3) - 2 * p)
    slack = 78 * (p - gap) - 1 - drift
    check(gap < p <= Q(3, 100) and drift == Q(25, 28), "far drift")
    check(slack == Q(16307, 2870000) > 0, "far slack")
    print(f"Far: p={p}, drift={drift}, minimum slack={slack}")

    bonus = 3 * Q(78, 6)
    check(bonus == 39 and 2 * 78 + bonus == 195, "bonus and positive mass")
    middle = -bonus + 26 + Q(130, 6) + 156 * p
    large = -bonus + 39 + 312 * p
    check(max(middle, large) < 14, "H total")
    print(f"H total bounds: middle={middle}, large={large}")

    charge = 78 * (5 + Q(4, 3))
    limit = Q(173, 25)
    check(charge == 494, "L charge")
    print("k  J  Dmax  epsilon  scaled charge + epsilon")
    for k in range(78, 85):
        batch = (k + 5) // 6
        deficit = (2 * k - 1) // 41
        bump = max(0, Q(52 * (batch - 1 + deficit), k) - 10)
        bound = charge / k + bump
        check(bound <= limit, f"L rounding at k={k}")
        print(k, batch, deficit, bump, bound, sep="  ")
    # Both branches in the maximum decrease with k.
    slope = charge - Q(52, 6)
    tail = max(charge / 85, Q(52, 6) + 104 * p - 10 + slope / 85)
    check(charge > slope > 0 and tail <= limit, "L from 85")
    print(f"L from 85: {tail} <= {limit}")

    low = limit + TABLES[0][-1] - bonus
    high = max(5 + 2, 5 + 4) + TABLES[1][-1] - bonus
    target = -6 * 78 * gap
    ratio = Q(3, 2) + target / (6 * 78)
    check((low, high) == (Q(-1, 25), -4), "scaled bounds")
    check(max(low, high) <= target == Q(-117, 5000), "scaled target")
    check(ratio == Q(29999, 20000), "ratio")
    print(f"Scaled bounds: L={low}, H={high}; target={target}; ratio={ratio}")


NS = "BFAbsolute.Rank78.FixedBatchCertificate"


def compare(path, imports, namespace, statements):
    """Compare generated lines, not Lean semantics. Skip the generator preamble."""
    lines = [s.strip() for s in path.read_text(encoding="utf-8").splitlines() if s.strip()]
    check(lines[:len(imports)] == imports, f"{path}: imports")
    start = lines.index(f"namespace {namespace}")
    expected = ["open BFAbsolute.Rank78.FixedBatch", *statements, f"end {namespace}"]
    for line, (actual, wanted) in enumerate(zip_longest(lines[start + 1:], expected), 1):
        check(actual == wanted, f"{path}: mismatch at nonblank line {line} after namespace")


def source_table(folder, label, values):
    """Reconstruct the leaf statements and the pairwise addition tree from cardinalities."""
    name = {"L": "small", "H": "high"}[label]
    table_name = name + "Table"
    n = len(values) - 1
    imports = ["import BFAbsolute.Rank78.FixedBatchAssembly"]
    statements = []
    blocks = []

    def node(lo, hi):
        return f"{name}_range_{lo:03}_{hi:03}"

    def claim(lo, hi):
        return f"RangeSum {table_name} {lo} {hi-lo} {sum(values[lo:hi])}"

    for lo in range(1, n + 1, 4):
        hi = min(lo + 4, n + 1)
        stem = f"{label}{lo:03}_{hi:03}"
        namespace = f"{NS}.{stem}"
        imports.append(f"import {namespace}")
        compare(folder / (stem + ".lean"), [f"import {NS}Interface"], namespace, [
            f"private theorem fast_eq : weightedBlockWith Nat.fast_choose {table_name} "
            f"{lo} {hi-lo} = {sum(values[lo:hi])} := by",
            "decide +kernel",
            f"theorem certified : {claim(lo, hi)} :=",
            "RangeSum.of_fast fast_eq",
        ])
        statements.extend([f"private theorem {node(lo, hi)} : {claim(lo, hi)} :=",
                           f"{namespace}.certified"])
        blocks.append((lo, hi))
    leaves = len(blocks)
    while len(blocks) > 1:
        merged = []
        for (lo, mid), (_, hi) in zip(blocks[::2], blocks[1::2]):
            statements.extend([
                f"private theorem {node(lo, hi)} : {claim(lo, hi)} :=",
                f"RangeSum.append (p := {table_name}) (lo := {lo}) (a := {mid-lo}) (b := {hi-mid})",
                f"(x := {sum(values[lo:mid])})",
                f"(y := {sum(values[mid:hi])})",
                f"{node(lo, mid)} {node(mid, hi)}",
            ])
            merged.append((lo, hi))
        if len(blocks) % 2:
            merged.append(blocks[-1])
        blocks = merged
    bound = "25 * small_value ≤ 801" if label == "L" else "high_value ≤ 26"
    statements.extend([
        f"abbrev {name}_value : Nat := {sum(values)}",
        f"theorem {name}_sum : RangeSum {table_name} 1 {n} {name}_value :=",
        node(1, n + 1),
        f"theorem {name}_bound : {bound} * Nat.factorial {n} := by",
        "decide +kernel",
    ])
    compare(folder / (name.title() + ".lean"), imports, NS, statements)
    print(f"{label}: {leaves} leaves covering [1,{n+1}), sums and root match source text")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="Lean project directory (source comparison only)")
    args = parser.parse_args()
    try:
        test_small()
        results = {row[0]: table(*row) for row in TABLES}
        constants()
        if args.lean is not None:
            folder = args.lean / "BFAbsolute" / "Rank78" / "FixedBatchCertificate"
            files = {path.name for path in folder.glob("*.lean")}
            check(len(files - {"Small.lean", "High.lean", "Final.lean"}) == 89,
                  f"{folder}: expected 89 leaf sources")
            for label, values in results.items():
                source_table(folder, label, values)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"FAILED: {exc}\n")
    print("Arithmetic checks passed. No Lean execution or kernel checking.")


if __name__ == "__main__":
    main()
