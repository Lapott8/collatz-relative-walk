"""Attempts to refute the statements of Sections 5.1-5.4 on all residue classes.
Prediction P33 (predictions.md, fourteenth round) was written before the first run.

Rule on the real line: U(x) = x/2 if floor(x) is even, (3x+1)/2 if floor(x) is odd.
A starting point is x = m + p/Q with integers m, p, Q (so phi0 = p/Q when 0 <= p < Q;
a shifted point x + h has another p). The number x_t = U^t(x) is stored as the integer
    X_t = x_t * Q * 2^t,      so      floor(x_t) = X_t // (Q * 2^t),
    even step: X_{t+1} = X_t,          odd step: X_{t+1} = 3 * X_t + Q * 2^t.
Parts a-d use numpy int64 arrays over all classes; before each run the program checks
that (max|m| + |p|/Q + 2) * 3^k * Q < 2^62, which bounds every value. A second
implementation with Python fractions repeats part c for k = 8. Part e and the search
of part d use Python integers. Seed 20270101. Standard library and numpy only.

Usage: python section5_exhaustive.py [output.json]
"""
import json, os, random, sys, time
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "section5_exhaustive.json")
t0 = time.time()
rng = random.Random(20270101)
out = {}
checks = {}


def run(m, p, Q, k, detail=False, marks=()):
    """Orbits of x = m + p/Q for k steps (m: int64 array).
    Returns X (numerators over Q*2^k), word (parities as bits), odd (number of odd steps).
    With detail=True (needs 0 <= p < Q) also the checks of Lemma 5.4."""
    m = np.asarray(m, dtype=np.int64)
    bound = (int(np.abs(m).max()) + abs(p) // Q + 2) * 3 ** k * Q
    assert bound < 2 ** 62, "values could leave int64"
    X = m * Q + p
    D = Q
    word = np.zeros(m.shape, dtype=np.int64)
    odd = np.zeros(m.shape, dtype=np.int64)
    res = {}
    if detail:
        nocarry = np.ones(m.shape, dtype=bool)
        bad = {"carry_not_0_or_1": 0, "phi_grows_too_much": 0, "phi_not_phi0_W": 0,
               "first_carry_with_phi0_W_below_1": 0}
        share = {}
    for t in range(k):
        fl = X // D
        par = fl & 1
        Xn = np.where(par == 1, 3 * X + D, X)
        if detail:
            F = X - fl * D                                   # phi_t = F / D
            bad["phi_not_phi0_W"] += int((nocarry & (F != p * 3 ** odd)).sum())
            Ufl = np.where(par == 1, (3 * fl + 1) // 2, fl // 2)   # U(floor(x_t)), an integer
            fl2 = Xn // (2 * D)
            carry = fl2 - Ufl
            F2 = Xn - fl2 * (2 * D)                          # phi_{t+1} = F2 / (2D)
            bad["carry_not_0_or_1"] += int(((carry < 0) | (carry > 1)).sum())
            bad["phi_grows_too_much"] += int((F2 > (1 + 2 * par) * F).sum())
            first = nocarry & (carry == 1)
            # phi0 * W_{t+1} >= 1  <=>  p * 3^(odd steps up to t) >= Q * 2^(t+1)
            bad["first_carry_with_phi0_W_below_1"] += int(
                (first & (p * 3 ** (odd + par) < Q * 2 ** (t + 1))).sum())
            nocarry &= carry == 0
            if t + 1 in marks:
                share[t + 1] = int((~nocarry).sum())
        word |= par << t
        odd += par
        X = Xn
        D *= 2
    res.update(X=X, word=word, odd=odd, D=D)
    if detail:
        fl = X // D
        bad["phi_not_phi0_W"] += int((nocarry & (X - fl * D != p * 3 ** odd)).sum())
        res.update(bad=bad, carry_classes=share)
    return res


# ---------- part a: Lemma 5.3 (digits) ----------
KA = 16
mA = np.arange(1 << KA, dtype=np.int64)
shift = np.array([rng.randint(-512, 512) for _ in range(1 << KA)], dtype=np.int64) << KA
rows = []
for p, Q in ((0, 1), (1, 7), (1, 3), (1, 2), (2, 3), (9, 10), (99, 100)):
    w = run(mA, p, Q, KA)["word"]
    w2 = run(mA + shift, p, Q, KA)["word"]
    rows.append({"phi0": f"{p}/{Q}", "k": KA, "different_words": int(np.unique(w).size),
                 "classes": 1 << KA, "word_changes_under_shift": int((w != w2).sum())})
out["a_lemma_5_3"] = rows
checks["P33a_bijection_and_class_only"] = all(
    r["different_words"] == r["classes"] and r["word_changes_under_shift"] == 0 for r in rows)
print("a", checks["P33a_bijection_and_class_only"], round(time.time() - t0, 1), flush=True)

# ---------- part b: Lemma 5.4 (fractional parts, carries) ----------
KB = 18
mB = np.arange(1 << KB, dtype=np.int64)
rows = []
for p, Q in ((1, 7), (1, 3), (1, 2), (2, 3), (9, 10), (99, 100)):
    r = run(mB, p, Q, KB, detail=True, marks=(6, 10, 14, 18))
    row = {"phi0": f"{p}/{Q}", "k": KB, "violations": r["bad"],
           "share_with_a_carry_within": {str(k): c / (1 << KB) for k, c in r["carry_classes"].items()},
           "classes_with_a_carry_within_18": r["carry_classes"][18],
           "share_at_most_phi0": r["carry_classes"][18] * Q <= p * (1 << KB),
           "share_at_least_half_phi0": 2 * r["carry_classes"][18] * Q >= p * (1 << KB)}
    rows.append(row)
out["b_lemma_5_4"] = rows
checks["P33b_proved_items"] = all(sum(r["violations"].values()) == 0 and r["share_at_most_phi0"] for r in rows)
checks["P33b_expected_share_at_least_half_phi0_for_phi0_from_1/3"] = all(
    r["share_at_least_half_phi0"] for r in rows if r["phi0"] != "1/7")
print("b", checks["P33b_proved_items"], round(time.time() - t0, 1), flush=True)

# ---------- part c: Theorem 5.2 (exact merging) ----------
PHI_C = ((1, 20), (1, 7), (1, 4), (1, 3), (1, 2), (3, 5), (13, 20), (2, 3), (7, 10), (9, 10))


def merged_state(m, n, p, Q, k):
    a = run(m, p, Q, k)
    b = run(m + n, p, Q, k)
    same = a["X"] == b["X"]
    st = same & (a["odd"] == b["odd"])          # state (R, delta) = (1, 0)
    return st, int((same & ~st).sum()), a["word"]


def U(x):
    return x / 2 if (x.numerator // x.denominator) % 2 == 0 else (3 * x + 1) / 2


def merged_fractions(n, phi, k):
    """Second implementation, Python fractions: number of m < 2^k in the state (1, 0) at step k."""
    c = 0
    for m in range(1 << k):
        x = Fraction(m) + phi
        y = x + n
        ax = ay = 0
        for _ in range(k):
            ax += (x.numerator // x.denominator) % 2
            ay += (y.numerator // y.denominator) % 2
            x, y = U(x), U(y)
        c += ax == ay and x == y
    return c


rows = []
agree = True
for n, ks in ((1, (8, 12, 16, 20)), (2, (8, 16)), (3, (8, 16)), (5, (8, 16)), (6, (8, 16)),
              (-1, (8, 16)), (-3, (8, 16))):
    for k in ks:
        m = np.arange(1 << k, dtype=np.int64)
        st_int, coin_int, w_int = merged_state(m, n, 0, 1, k)
        inv = np.full(1 << k, -1, dtype=np.int64)
        inv[w_int] = m
        assert (inv >= 0).all()
        fc = int(st_int.sum())
        for p, Q in PHI_C:
            st, coin, w = merged_state(m, n, p, Q, k)
            ec = int(st.sum())
            row = {"n": n, "k": k, "phi0": f"{p}/{Q}", "f_k": fc / (1 << k), "e_k": ec / (1 << k),
                   "merged_classes_integers": fc, "merged_classes": ec,
                   "equal_values_with_R_not_1": coin,
                   "merged_but_integer_class_with_same_parities_not_merged": int((st & ~st_int[inv[w]]).sum()),
                   "upper_bound_holds": ec <= fc,
                   "lower_bound_holds": fc * Q - 2 * p * (1 << k) <= ec * Q}
            if k == 8:
                row["merged_classes_fractions"] = merged_fractions(n, Fraction(p, Q), 8)
                agree &= row["merged_classes_fractions"] == ec
            rows.append(row)
out["c_theorem_5_2"] = rows
checks["P33c_bounds_and_shadow"] = all(
    r["upper_bound_holds"] and r["lower_bound_holds"]
    and r["merged_but_integer_class_with_same_parities_not_merged"] == 0 for r in rows)
checks["P33c_zero_for_n1_phi0_from_2/3"] = all(
    r["merged_classes"] == 0 for r in rows if r["n"] == 1 and r["phi0"] in ("2/3", "7/10", "9/10"))
checks["P33c_two_implementations_agree_at_k8"] = bool(agree)
checks["P33c_expected_positive_at_13/20"] = any(
    r["merged_classes"] > 0 for r in rows if r["n"] == 1 and r["k"] == 16 and r["phi0"] == "13/20")
print("c", checks["P33c_bounds_and_shadow"], checks["P33c_zero_for_n1_phi0_from_2/3"],
      round(time.time() - t0, 1), flush=True)

# ---------- part d: closeness (Theorem 5.1 and the paragraph after Theorem 5.2) ----------
EPS = 10                       # eps = 1/10
cases = (("phi0 = 1/3, h = 1/2", 2, 5, 6), ("phi0 = 1/7, h = 141/100", 100, 1087, 700))
rows = []
for label, px, py, Q in cases:
    row = {"case": label, "eps": "1/10", "share": {}}
    for k in (8, 12, 16, 20):
        m = np.arange(1 << k, dtype=np.int64)

        def events(mm):
            a = run(mm, px, Q, k)
            b = run(mm, py, Q, k)
            D = a["D"]
            thr = -(-D // EPS)                         # ceil(D / 10): |v| < D/10 <=> |v| < thr
            fx, fy = a["X"] // D, b["X"] // D
            close = (fx == fy) & (np.abs(a["X"] - b["X"]) < thr)
            cert = (a["odd"] == b["odd"]) & (fx == fy) & (a["X"] - fx * D < thr) & (b["X"] - fy * D < thr)
            return close, cert

        close, cert = events(m)
        row["share"][str(k)] = {"close": float(close.mean()), "certified": float(cert.mean()),
                                "certified_not_close": int((cert & ~close).sum())}
        if k in (12, 16):
            sh = np.array([rng.randint(-16, 16) for _ in range(1 << k)], dtype=np.int64) << k
            row["share"][str(k)]["certified_changes_under_shift"] = int((events(m + sh)[1] != cert).sum())
    # search: close at one step, at distance >= 1 at a later step (Python integers)
    T, M0, CNT = 80, 10 ** 6, 1 << 13
    ever_close, lost, example = 0, 0, None
    for mm in range(M0, M0 + CNT):
        X, Y, D, k1 = mm * Q + px, mm * Q + py, Q, None
        for t in range(T + 1):
            fx, fy = X // D, Y // D
            d = abs(X - Y)
            if k1 is None:
                if fx == fy and d * EPS < D:
                    k1, rec = t, (float(Fraction(X, D)), float(Fraction(Y, D)))
            elif d >= D:
                lost += 1
                if example is None:
                    example = {"m": mm, "close_at_step": k1, "x_y_there": rec, "far_at_step": t,
                               "x_y_far": (float(Fraction(X, D)), float(Fraction(Y, D)))}
                break
            X, Y, D = (3 * X + D if fx & 1 else X), (3 * Y + D if fy & 1 else Y), 2 * D
        ever_close += k1 is not None
    row["search"] = {"starting_points": CNT, "first_m": M0, "steps": T, "close_at_some_step": ever_close,
                     "close_and_later_at_distance_at_least_1": lost, "first_example": example}
    rows.append(row)
out["d_closeness"] = rows
checks["P33d_certified_event_depends_on_class_only"] = all(
    v.get("certified_changes_under_shift", 0) == 0 and v["certified_not_close"] == 0
    for r in rows for v in r["share"].values())
checks["P33d_expected_closeness_can_be_lost"] = all(
    r["search"]["close_and_later_at_distance_at_least_1"] > 0 for r in rows)
print("d", checks["P33d_certified_event_depends_on_class_only"], checks["P33d_expected_closeness_can_be_lost"],
      round(time.time() - t0, 1), flush=True)

# ---------- part e: Lemma 5.5 (integer pairs N' = R*N + D in a general position) ----------
KE, NE = 6400, 300
MARKS = (100, 400, 1600, 6400)
states = (("R = 3, D = 5", 1, lambda u: (u, 3 * u + 5)),
          ("R = 9, D = 1", 2, lambda u: (u, 9 * u + 1)),
          ("R = 27, D = 4", 3, lambda u: (u, 27 * u + 4)),
          ("R = 3, D = 0", 1, lambda u: (u, 3 * u)),
          ("R = 1/3, D = 1/3", -1, lambda u: (3 * u - 1, u)),
          ("R = 1/9, D = 2/9", -2, lambda u: (9 * u - 2, u)),
          ("R = 1, D = 1 (control)", 0, lambda u: (u, u + 1)),
          ("R = 1, D = 7 (control)", 0, lambda u: (u, u + 7)))
rows = []
for label, x0, make in states:
    times, coincid = [], 0
    for _ in range(NE):
        N, N2 = make(rng.getrandbits(KE + 64))
        X, tm = x0, None
        for t in range(KE + 1):
            if N == N2:
                if X == 0:
                    tm = t
                    break
                coincid += 1
            if t == KE:
                break
            a, b = N & 1, N2 & 1
            N = (3 * N + 1) >> 1 if a else N >> 1
            N2 = (3 * N2 + 1) >> 1 if b else N2 >> 1
            X += b - a
        times.append(tm)
    un = {str(c): sum(1 for tm in times if tm is None or tm > c) / NE for c in MARKS}
    rows.append({"state": label, "pairs": NE, "unmerged_share_after": un,
                 "ratio_6400_over_400": un["6400"] / un["400"] if un["400"] else None,
                 "equal_values_with_R_not_1": coincid})
    print("e", label, un, round(time.time() - t0, 1), flush=True)
out["e_lemma_5_5"] = rows
checks["P33e_expected_decreasing"] = all(
    r["unmerged_share_after"]["100"] > r["unmerged_share_after"]["400"] > r["unmerged_share_after"]["1600"]
    > r["unmerged_share_after"]["6400"] for r in rows)
checks["P33e_expected_below_0.50_at_6400"] = all(r["unmerged_share_after"]["6400"] < 0.50 for r in rows)
checks["P33e_expected_ratio_between_0.10_and_0.70"] = all(
    r["ratio_6400_over_400"] is not None and 0.10 <= r["ratio_6400_over_400"] <= 0.70 for r in rows)
checks["P33e_expected_control_between_0.11_and_0.20"] = 0.11 <= rows[6]["unmerged_share_after"]["6400"] <= 0.20

out["checks"] = checks
out["seconds"] = round(time.time() - t0, 1)
with open(OUT, "w") as fh:
    json.dump(out, fh, indent=1)
print(json.dumps(checks, indent=1))
print("seconds", out["seconds"])
