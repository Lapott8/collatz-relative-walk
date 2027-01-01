"""The two rules of rank three of Proposition 4.4: certificates, all classes, chain, long orbits.
Predictions P38 (predictions.md, eighteenth round) were written before the first run of parts 2 and 3.

Rule G on Z[i]: beta = 2+i; the class of a+bi is (a+3b) mod 5; M = (1, -1-i, -3i, -2+i, 2i);
a_c = (0, -1, i, -i, 1).  Rule Z on the integers: beta = 5; M = (1, 6, 11, 16, 1); a_c = (0, 4, 3, 2, 1).
T(z) = (M_c*z + a_c)/beta for z in the class c.  All multipliers are 1 modulo beta.

Part 1: the criterion (4) with k = 1. In the state h = [delta] the increments of X are
xi_r = l(r+h) - l(r); N_h = sum_r xi_r xi_r^T = 5*Sigma. The matrix 5*tr(Q N_h)*Q - 11*Q*N_h*Q is
positive definite exactly when tr(Q Sigma)/lambda_max > 11/5. Exact integers; only the printed
ratio is a floating-point number.
Part 2: for t = 1..6, the number of classes modulo beta^t whose pair (z, z+1) is not at the state
(1, 0) after t steps, by following the orbits of all the classes and by following the chain.
Part 3: 1500 starting points per rule, uniform modulo beta^3201, followed for 3200 steps.
"Merged" means: same point and same product of multipliers, that is the state (1, 0).
In Z[i] the integers 0..5^t-1 are a complete system of residues modulo beta^t.

Exact Python integers and fractions; seed 20270101; standard library only.
Usage: python rank_three_rules.py [output.json]
"""
import json, os, random, sys, time
from fractions import Fraction as Fr
from math import log

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "rank_three_rules.json")
t0 = time.time()

MZ, AZ = (1, 6, 11, 16, 1), (0, 4, 3, 2, 1)
MG = ((1, 0), (-1, -1), (0, -3), (-2, 1), (0, 2))
AG = ((0, 0), (-1, 0), (0, 1), (0, -1), (1, 0))
# labels: exponents of the three independent multipliers (classes 1, 2, 3)
LAB = {"Z": ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)),
       "G": ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0))}
Q = {"Z": ((3, 1, 0), (1, 4, 1), (0, 1, 3)), "G": ((2, 1, 2), (1, 6, 2), (2, 2, 8))}


def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def div_beta(u, v):                                   # (u + vi)/(2 + i), exact
    p, q = 2 * u + v, 2 * v - u
    assert p % 5 == 0 and q % 5 == 0
    return p // 5, q // 5


def step_z(z):
    c = z % 5
    w = MZ[c] * z + AZ[c]
    assert w % 5 == 0
    return w // 5, c


def step_g(z):
    c = (z[0] + 3 * z[1]) % 5
    u, v = mul(MG[c], z)
    return div_beta(u + AG[c][0], v + AG[c][1]), c


STEP = {"Z": step_z, "G": step_g}
START = {"Z": lambda r: r, "G": lambda r: (r, 0)}
NEXT = {"Z": lambda z: z + 1, "G": lambda z: (z[0] + 1, z[1])}


# ---- part 1: certificates -------------------------------------------------------------------
def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def minors(m):
    d2 = m[0][0] * m[1][1] - m[0][1] * m[1][0]
    d3 = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
          - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
          + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    return [m[0][0], d2, d3]


def certificate(kind):
    lab, q, out = LAB[kind], Q[kind], {"Q": Q[kind], "minors_of_Q": minors(Q[kind]), "states": {}}
    worst = None
    for h in range(1, 5):
        xi = [[lab[(r + h) % 5][i] - lab[r][i] for i in range(3)] for r in range(5)]
        assert all(sum(x[i] for x in xi) == 0 for i in range(3))
        n = [[sum(x[i] * x[j] for x in xi) for j in range(3)] for i in range(3)]
        qn = matmul(q, n)
        qnq = matmul(qn, q)
        tr = sum(qn[i][i] for i in range(3))
        cert = [[5 * tr * q[i][j] - 11 * qnq[i][j] for j in range(3)] for i in range(3)]
        ms = minors(cert)
        assert all(m > 0 for m in ms)
        lo, hi = 1.0, 3.0                            # largest c with tr*Q - c*QNQ positive definite
        for _ in range(60):
            c = (lo + hi) / 2
            ok = all(m > 0 for m in minors([[tr * q[i][j] - c * qnq[i][j] for j in range(3)] for i in range(3)]))
            lo, hi = (c, hi) if ok else (lo, c)
        out["states"][h] = {"N_h": n, "trace_Q_N": tr, "minors_of_certificate": ms, "ratio": round(lo, 6)}
        worst = lo if worst is None else min(worst, lo)
    out["smallest_ratio"] = round(worst, 6)
    return out


res = {"seed": 20270101}
res["certificates"] = {k: certificate(k) for k in ("G", "Z")}
assert (MG[1][0] ** 2 - MG[1][1] ** 2, 2 * MG[1][0] * MG[1][1]) == MG[4]      # 2i = (-1-i)^2
prod_norm, prod = 1, 1
for a, b in MG:
    prod_norm *= a * a + b * b
for m in MZ:
    prod *= m
res["mean_log_growth"] = {"G": {"product_of_norms": prod_norm, "lambda": round(log(prod_norm / 5 ** 5) / 10, 4)},
                          "Z": {"product": prod, "lambda": round(log(prod / 5 ** 5) / 5, 4)}}
for k in ("G", "Z"):
    print(k, res["mean_log_growth"][k], res["certificates"][k])


# ---- part 2: all classes, and the chain -----------------------------------------------------
def run_pair(kind, z, w, times):
    """For each time in `times`: is the pair (z, w) not yet at the state (1, 0)?"""
    step, lab, x, out, t, merged = STEP[kind], LAB[kind], [0, 0, 0], [], 0, False
    for top in times:
        while t < top and not merged:
            z, c = step(z)
            w, d = step(w)
            for i in range(3):
                x[i] += lab[d][i] - lab[c][i]
            t += 1
            if z == w and x == [0, 0, 0]:
                merged = True
        out.append(not merged)
    return out


def exhaustive(kind, t):
    return sum(run_pair(kind, START[kind](r), NEXT[kind](START[kind](r)), [t])[0] for r in range(5 ** t))


def chain_z(tmax):
    st, out = {(Fr(1), Fr(1)): 1}, []
    mod5 = lambda q: q.numerator * pow(q.denominator, -1, 5) % 5
    for t in range(1, tmax + 1):
        new = {}
        for (r_, d_), cnt in st.items():
            for r in range(5):
                s = (mod5(r_) * r + mod5(d_)) % 5
                r2 = r_ * MZ[s] / MZ[r]
                key = (r2, (MZ[s] * d_ + AZ[s] - r2 * AZ[r]) / 5)
                new[key] = new.get(key, 0) + cnt
        st = new
        out.append(5 ** t - st.get((Fr(1), Fr(0)), 0))
    return out


def chain_g(tmax):
    """States without denominators: p1*y = p2*x + D, with p1, p2 the two products of multipliers."""
    st, merged, out = [((1, 0), (1, 0), (1, 0))], 0, []
    for t in range(1, tmax + 1):
        merged, new = 5 * merged, []
        for p1, p2, d in st:
            h = (d[0] + 3 * d[1]) % 5
            for r in range(5):
                s = (r + h) % 5
                q1, q2 = mul(MG[r], p1), mul(MG[s], p2)
                a, b, c = mul(mul(MG[r], MG[s]), d), mul(q1, AG[s]), mul(q2, AG[r])
                d2 = div_beta(a[0] + b[0] - c[0], a[1] + b[1] - c[1])
                if q1 == q2 and d2 == (0, 0):
                    merged += 1
                else:
                    new.append((q1, q2, d2))
        st = new
        assert len(st) + merged == 5 ** t
        out.append(len(st))
    return out


res["unmerged_classes_t1_to_6"] = {}
for kind, chain in (("Z", chain_z), ("G", chain_g)):
    ex, ch = [exhaustive(kind, t) for t in range(1, 7)], chain(6)
    res["unmerged_classes_t1_to_6"][kind] = {"orbits": ex, "chain": ch, "equal": ex == ch}
    print(kind, res["unmerged_classes_t1_to_6"][kind], flush=True)

# meeting is weaker than merging: T(-3) = T(-2) = -6 with the multipliers 11 and 16
res["meeting_example"] = {"T(-3)": step_z(-3)[0], "T(-2)": step_z(-2)[0],
                          "multipliers": [MZ[-3 % 5], MZ[-2 % 5]]}
print(res["meeting_example"])

# ---- part 3: long orbits --------------------------------------------------------------------
random.seed(20270101)
TIMES, N = [10, 50, 200, 800, 3200], 1500
res["sample"] = {}
for kind in ("Z", "G"):
    cnt = [0] * len(TIMES)
    for _ in range(N):
        z = START[kind](random.randrange(5 ** 3201))
        for i, b in enumerate(run_pair(kind, z, NEXT[kind](z), TIMES)):
            cnt[i] += b
    res["sample"][kind] = {"pairs": N, "times": TIMES, "unmerged": cnt, "share": [round(c / N, 4) for c in cnt],
                           "standard_error_at_last_time": round((cnt[-1] / N * (1 - cnt[-1] / N) / N) ** 0.5, 4)}
    print(kind, res["sample"][kind], flush=True)

res["seconds"] = round(time.time() - t0, 1)
json.dump(res, open(OUT, "w"), indent=1)
print("done in", res["seconds"], "s")
