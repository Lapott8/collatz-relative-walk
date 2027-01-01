"""Theorem 5.7(c) when beta is not a prime power: beta = 3+i = (1+i)(2-i).

Round 16 of predictions.md (P35a-f), written before the first run. The rule is
M_0 = 1, M_1..M_5 = 3, M_6..M_9 = 3+2i, with a_c the Gaussian integer of smallest
norm such that M_c*c + a_c is divisible by beta. Complex starting points m + zeta are
handled with the nearest Gaussian integer, nu(x+iy) = floor(x+1/2) + i*floor(y+1/2).
Everything is exact integer arithmetic: a fractional part is a pair of integers over
a common denominator Q*10^t, and delta_t is kept as the Gaussian integer
Delta_t = P_t * delta_t * beta^t, where P_t is the product of the multipliers of the
first orbit.

Usage: python plane_two_primes.py [output.json]
"""
import json, os, sys, time
from math import sqrt, log

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "plane_two_primes.json")
t0 = time.time()


def cl(a, b):
    return (a - 3 * b) % 10            # i = -3 modulo 3+i


def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def divb(u, v):
    """(u + vi)/(3 + i), which must be exact."""
    p, q = 3 * u + v, 3 * v - u
    assert p % 10 == 0 and q % 10 == 0
    return p // 10, q // 10


MULT = [(1, 0)] + [(3, 0)] * 5 + [(3, 2)] * 4
INV = {1: 1, 3: 7, 7: 3, 9: 9}                      # inverses modulo 10
ADD = []
for c in range(10):
    assert cl(*MULT[c]) in INV                       # (H1): coprime to beta
    need = (-cl(*MULT[c]) * c) % 10
    cands = sorted((a * a + b * b, a, b) for a in range(-3, 4) for b in range(-3, 4) if cl(a, b) == need)
    ADD.append((cands[0][1], cands[0][2]))
LAMBDA = sum(0.5 * log(m[0] ** 2 + m[1] ** 2) for m in MULT) / 10 - 0.5 * log(10)
assert LAMBDA < 0


def g(alpha):
    return sum((sqrt(m[0] ** 2 + m[1] ** 2) / sqrt(10)) ** alpha for m in MULT) / 10


lo, hi = 0.0, 1.0
while g(hi) <= 1:
    hi *= 2
for _ in range(200):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if g(mid) <= 1 else (lo, mid)
ALPHA = lo * 0.999
assert ALPHA > 0 and g(ALPHA) <= 1


def v2(a, b):
    """valuation at 1+i of a nonzero Gaussian integer"""
    v = 0
    while (a + b) % 2 == 0:
        a, b, v = (a + b) // 2, (b - a) // 2, v + 1
    return v


def v5(a, b):
    """valuation at 2-i of a nonzero Gaussian integer"""
    v = 0
    while (2 * a - b) % 5 == 0 and (a + 2 * b) % 5 == 0:
        a, b, v = (2 * a - b) // 5, (a + 2 * b) // 5, v + 1
    return v


assert v2(3, 1) == 1 and v5(3, 1) == 1 and v2(2, -1) == 0 and v5(2, 1) == 0 and v5(2, -1) == 1 and v2(1, 1) == 1


def orbit(m, zeta, k):
    """Digits, carry flags and final value of m + zeta, zeta = (p1, p2, Q)."""
    p1, p2, Q = zeta
    n1, n2 = (2 * p1 + Q) // (2 * Q), (2 * p2 + Q) // (2 * Q)
    N = (m[0] + n1, m[1] + n2)
    F, den = (p1 - n1 * Q, p2 - n2 * Q), Q
    digits, carries = [], []
    for _ in range(k):
        c = cl(*N)
        M, a = MULT[c], ADD[c]
        u = mul(M, N)
        TN = divb(u[0] + a[0], u[1] + a[1])
        W = mul(mul(M, F), (3, -1))
        den *= 10
        nu = ((2 * W[0] + den) // (2 * den), (2 * W[1] + den) // (2 * den))
        N = (TN[0] + nu[0], TN[1] + nu[1])
        F = (W[0] - nu[0] * den, W[1] - nu[1] * den)
        digits.append(c)
        carries.append(nu != (0, 0))
    return tuple(digits), carries, (N, F)


def relation(dx, dy, n, k):
    """Follow (R_t, delta_t) from (1, n) along the digit strings dx, dy.
    Returns: at (1,0) at time k; time of the first mismatch or None; pattern of negative
    valuations after it; whether every rule about the valuations held."""
    P, P2, D, bt = (1, 0), (1, 0), n, (1, 0)          # Delta_t = P_t*delta_t*beta^t, bt = beta^t
    first, pattern, ok = None, None, True
    neg = [False, False]                              # valuation of delta negative at 1+i, at 2-i
    val = [None, None]
    for t in range(k):
        r, s = dx[t], dy[t]
        in_A = D == (0, 0) or (v2(*D) >= t and v5(*D) >= t)
        if in_A:
            G = D
            for _ in range(t):
                G = divb(*G)
            pred = (cl(*P2) * INV[cl(*P)] * r + cl(*G) * INV[cl(*P)]) % 10
            mismatch = pred != s
            if mismatch and first is None:
                first = t
        else:
            mismatch = None
        Mr, Ms, ar, as_ = MULT[r], MULT[s], ADD[r], ADD[s]
        Pn, P2n = mul(P, Mr), mul(P2, Ms)
        x = mul(as_, Pn)
        y = mul(ar, P2n)
        D = mul(mul(Mr, Ms), D)
        e = mul((x[0] - y[0], x[1] - y[1]), bt)
        D = (D[0] + e[0], D[1] + e[1])
        P, P2, bt = Pn, P2n, mul(bt, (3, 1))
        # valuations of delta_{t+1} = Delta_{t+1}/(P*beta^(t+1))
        if D == (0, 0):
            nv = [10 ** 9, 10 ** 9]
        else:
            nv = [v2(*D) - (t + 1), v5(*D) - (t + 1)]
        now_in_A = nv[0] >= 0 and nv[1] >= 0
        if in_A:
            ok &= now_in_A == (not mismatch)          # in A exactly when there was no mismatch
            if mismatch:
                ok &= nv[0] < 0 or nv[1] < 0
                pattern = (nv[0] < 0, nv[1] < 0)
        else:
            ok &= not now_in_A                        # never back in A
            for j in (0, 1):
                if neg[j]:
                    ok &= nv[j] == val[j] - 1         # drops by exactly v(beta) = 1
        neg, val = [nv[0] < 0, nv[1] < 0], nv
    return (P == P2 and D == (0, 0)), first, pattern, ok


def system(k):
    pts = [(0, 0)]
    bj = (1, 0)
    for _ in range(k):
        pts = [(p[0] + d * bj[0], p[1] + d * bj[1]) for d in range(10) for p in pts]
        bj = mul(bj, (3, 1))
    return pts


ZETAS = [("0", (0, 0, 1)), ("(1+i)/20", (1, 1, 20)), ("1/5+i/7", (7, 5, 35)), ("1/3-i/4", (4, -3, 12)),
         ("2/5+2i/5", (2, 2, 5)), ("9/20-9i/20", (9, -9, 20)), ("1/2+i/2", (1, 1, 2))]
NS = [("1", (1, 0)), ("i", (0, 1)), ("1+i", (1, 1)), ("2", (2, 0))]
PLAN = [(4, ZETAS, NS), (5, [ZETAS[0], ZETAS[2], ZETAS[5]], [NS[0], NS[2]])]

rows = []
proved = {"P35a_bijection": True, "P35b_upper_bound_and_shadow": True, "P35c_valuation_rules": True,
          "P35e_lower_bound": True, "P35e_no_mismatch_before_a_carry": True, "P35e_integers_exact": True}
patterns_total = {"only_1+i": 0, "only_2-i": 0, "both": 0}
for k, zetas, ns in PLAN:
    pts = system(k)
    total = len(pts)
    shadow = {}                                        # digits under the integer rule -> merged flags
    f = {}
    for name, zeta in zetas:
        p1, p2, Q = zeta
        n1, n2 = (2 * p1 + Q) // (2 * Q), (2 * p2 + Q) // (2 * Q)
        phi0 = sqrt((p1 - n1 * Q) ** 2 + (p2 - n2 * Q) ** 2) / Q
        seen = set()
        cnt = {nn: {"at_1_0": 0, "equal_not_at_1_0": 0, "mismatch": 0, "carry": 0,
                    "pat": {"only_1+i": 0, "only_2-i": 0, "both": 0}} for nn, _ in ns}
        merged_digits = {nn: [] for nn, _ in ns}
        for m in pts:
            dx, cx, endx = orbit(m, zeta, k)
            seen.add(dx)
            for nn, n in ns:
                dy, cy, endy = orbit((m[0] + n[0], m[1] + n[1]), zeta, k)
                at10, first, pattern, ok = relation(dx, dy, n, k)
                proved["P35c_valuation_rules"] &= ok
                c = cnt[nn]
                carry_times = [t for t in range(k) if cx[t] or cy[t]]
                if carry_times:
                    c["carry"] += 1
                if first is not None:
                    c["mismatch"] += 1
                    proved["P35c_valuation_rules"] &= not at10
                    proved["P35e_no_mismatch_before_a_carry"] &= bool(carry_times) and carry_times[0] < first
                    key = "both" if pattern == (True, True) else ("only_1+i" if pattern[0] else "only_2-i")
                    c["pat"][key] += 1
                    patterns_total[key] += 1
                if at10:
                    c["at_1_0"] += 1
                    proved["P35b_upper_bound_and_shadow"] &= endx == endy
                    merged_digits[nn].append(dx)
                elif endx == endy:
                    c["equal_not_at_1_0"] += 1
        proved["P35a_bijection"] &= len(seen) == total
        if name == "0":
            for nn, _ in ns:
                shadow[nn] = set(merged_digits[nn])
                f[nn] = cnt[nn]["at_1_0"] / total
                proved["P35e_integers_exact"] &= cnt[nn]["carry"] == 0 and cnt[nn]["mismatch"] == 0
        for nn, _ in ns:
            c = cnt[nn]
            e = c["at_1_0"] / total
            bound = f[nn] - 2 * (2 * phi0) ** ALPHA
            proved["P35b_upper_bound_and_shadow"] &= e <= f[nn] and all(d in shadow[nn] for d in merged_digits[nn])
            proved["P35e_lower_bound"] &= e >= bound - 1e-12
            rows.append({"k": k, "zeta": name, "abs_phi0": phi0, "n": nn, "classes": total, "f_k": f[nn], "e_k": e,
                         "lower_bound": bound, "equal_values_not_at_1_0": c["equal_not_at_1_0"],
                         "classes_with_a_carry": c["carry"], "classes_with_a_mismatch": c["mismatch"],
                         "first_mismatch_negative_at": c["pat"]})
        print(k, name, {nn: (round(f[nn], 4), cnt[nn]["at_1_0"] / total) for nn, _ in ns},
              round(time.time() - t0, 1), flush=True)

checks = dict(proved)
checks["P35d_expected_all_three_patterns"] = all(v > 0 for v in patterns_total.values())
r4 = {r["zeta"]: r for r in rows if r["k"] == 4 and r["n"] == "1"}
checks["P35f_expected_strictly_smaller_near_a_corner"] = all(
    r4[z]["e_k"] < r4[z]["f_k"] for z in ("9/20-9i/20", "1/2+i/2"))
checks["P35f_expected_f4_between_0.02_and_0.60"] = 0.02 < r4["0"]["f_k"] < 0.60
out = {"beta": "3+i", "multipliers": MULT, "added_terms": ADD, "lambda": LAMBDA, "alpha": ALPHA,
       "patterns_at_first_mismatch_all_cases": patterns_total, "rows": rows, "checks": checks,
       "seconds": round(time.time() - t0, 1)}
json.dump(out, open(OUT, "w"), indent=1)
print(checks)
print(patterns_total)
