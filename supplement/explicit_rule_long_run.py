"""The explicit rule of Proposition 4.2 on orbits: does a positive share of pairs stay unmerged?
Prediction P34 (predictions.md, fifteenth round) was written before the first run.

Rule on Z[i]: beta = 2+i; the class of a+bi is (a+3b) mod 5 (the classes of 0, 1, -i, i, -1
are 0, 1, 2, 3, 4); M = (1, -1-i, -3i, -2+i, -3-2i); a_c = (0, -1, i, -i, 1), the unit that makes
M_c*z + a_c divisible by beta for z in the class c; T(z) = (M_c*z + a_c)/beta.
The exponent vector X in Z^4 of the ratio R moves by e_s - e_r when the two orbits are in
the classes s and r (e_0 = 0).

z = a + bi with a and b uniform below 5^K * 2^40, K = 6400. The integers run through all
classes modulo beta^K, so the first K digits of z, and of z + n, are exactly uniform.
Exact Python integers; seed 20270102; standard library only.

Usage: python explicit_rule_long_run.py [output.json]
"""
import json, os, random, sys, time
from math import sqrt
from statistics import median

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "explicit_rule_long_run.json")
t0 = time.time()
rng = random.Random(20270102)

MRE, MIM = (1, -1, 0, -2, -3), (0, -1, -3, 1, -2)
ARE, AIM = (0, -1, 0, 0, 1), (0, 0, 1, -1, 0)
K, NZ = 6400, 600
NS = (("1", 1, 0), ("i", 0, 1), ("1+i", 1, 1), ("2", 2, 0))
MARKS = (25, 100, 400, 1600, 6400)
TOP = 5 ** K << 40


def step(a, b):
    c = (a + 3 * b) % 5
    mr, mi = MRE[c], MIM[c]
    u = mr * a - mi * b + ARE[c]
    v = mr * b + mi * a + AIM[c]
    return (2 * u + v) // 5, (2 * v - u) // 5, c          # (u + vi)(2 - i)/5


# the division is exact: checked on every class with small and large numbers
for a in range(-12, 13):
    for b in range(-12, 13):
        c = (a + 3 * b) % 5
        u = MRE[c] * a - MIM[c] * b + ARE[c]
        v = MRE[c] * b + MIM[c] * a + AIM[c]
        assert (2 * u + v) % 5 == 0 and (2 * v - u) % 5 == 0

merge_time = {n[0]: [] for n in NS}
x_norm_unmerged = {n[0]: [] for n in NS}
merged_with_x_not_zero = 0
digit_count = [0] * 5
active_steps = total_steps = 0
for idx in range(NZ):
    a, b = rng.randrange(TOP), rng.randrange(TOP)
    part = [[a + dn[1], b + dn[2], [0] * 5, None] for dn in NS]
    for t in range(K + 1):
        for P in part:
            if P[3] is None and P[0] == a and P[1] == b:
                P[3] = t
                merged_with_x_not_zero += any(P[2][1:])
        if t == K:
            break
        a, b, r = step(a, b)
        digit_count[r] += 1
        for P in part:
            if P[3] is None:
                P[0], P[1], s = step(P[0], P[1])
                total_steps += 1
                if s != r:
                    active_steps += 1
                    P[2][s] += 1
                    P[2][r] -= 1
    for n, P in zip(NS, part):
        merge_time[n[0]].append(P[3])
        if P[3] is None:
            x_norm_unmerged[n[0]].append(sqrt(sum(v * v for v in P[2][1:])))
    if idx % 50 == 49:
        print(idx + 1, {n: sum(1 for tm in v if tm is not None) for n, v in merge_time.items()},
              round(time.time() - t0, 1), flush=True)

rows = []
for n, _, _ in NS:
    tms = merge_time[n]
    merged = {str(c): sum(1 for tm in tms if tm is not None and tm <= c) / NZ for c in MARKS}
    rows.append({"n": n, "pairs": NZ, "merged_share_after": merged,
                 "unmerged_share_after_6400": 1 - merged["6400"],
                 "growth_of_merged_share_from_1600_to_6400": merged["6400"] - merged["1600"],
                 "latest_merge_step": max((tm for tm in tms if tm is not None), default=None),
                 "median_norm_of_X_unmerged": median(x_norm_unmerged[n]) if x_norm_unmerged[n] else None,
                 "smallest_norm_of_X_unmerged": min(x_norm_unmerged[n]) if x_norm_unmerged[n] else None})
checks = {
    "P34a_expected_unmerged_above_0.50": all(r["unmerged_share_after_6400"] > 0.50 for r in rows),
    "P34b_expected_plateau": all(r["growth_of_merged_share_from_1600_to_6400"] < 0.02 for r in rows),
    "P34c_expected_median_norm_above_30": all(
        r["median_norm_of_X_unmerged"] is not None and r["median_norm_of_X_unmerged"] > 30 for r in rows),
    "P34d_merged_pairs_have_X_zero": merged_with_x_not_zero == 0,
}
out = {"rule": "beta = 2+i, M = (1, -1-i, -3i, -2+i, -3-2i)", "steps": K, "starting_points": NZ,
       "rows": rows, "merge_steps": merge_time,
       "digit_frequencies_of_z": [c / sum(digit_count) for c in digit_count],
       "share_of_steps_that_move_X": active_steps / total_steps,
       "merged_with_X_not_zero": merged_with_x_not_zero, "checks": checks,
       "seconds": round(time.time() - t0, 1)}
with open(OUT, "w") as fh:
    json.dump(out, fh, indent=1)
for r in rows:
    print(r)
print(json.dumps(checks, indent=1))
print("seconds", out["seconds"])
