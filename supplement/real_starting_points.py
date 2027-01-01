"""Checks for the exact statement on real (and complex) starting points.
Prediction P31 (predictions.md, twelfth round) was written before the first run.
Exact integer arithmetic throughout; seed 20261231.
Real rule:    T(x) = x/2 if floor(x) is even, (3x+1)/2 if floor(x) is odd.
Complex rule: S(z) = z/b if N is even, (3z+u(N))/b if N is odd, b = 1+i, where N is the
              integer part of z (nearest Gaussian integer, or floor of Re and Im) and
              u(N) is the unit congruent to N modulo b^3.
"""
import json, os, random, time
HERE = os.path.dirname(os.path.abspath(__file__))
t0 = time.time()
rng = random.Random(20261231)
P = 40
out = {}

# ---------- part a: all 2^16 classes ----------
KA = 16
def word_state(n, s, k):
    w = a = 0
    for t in range(k):
        if (n >> s) & 1:
            w |= 1 << t; a += 1
            n = 3 * n + (1 << s)
        s += 1
    return w, a, n
integer_merged = {}
for m in range(1 << KA):
    w, a, n = word_state(m, 0, KA)
    w2, a2, n2 = word_state(m + 1, 0, KA)
    integer_merged[w] = (a == a2 and n == n2)
F = sum(integer_merged.values())
rows = []
for f in (0.05, 0.2, 0.4, 0.6, 0.7, 0.9):
    p = int(round(f * 2 ** P)) | 1
    words, E, inside = set(), 0, True
    for m in range(1 << KA):
        w, a, n = word_state((m << P) + p, P, KA)
        w2, a2, n2 = word_state(((m + 1) << P) + p, P, KA)
        words.add(w)
        if a == a2 and n == n2:
            E += 1
            inside = inside and integer_merged[w]
    rows.append({"f": f, "distinct_words": len(words), "E": E / 2 ** KA, "F": F / 2 ** KA,
                 "lower_bound": F / 2 ** KA - 2 * f, "contained": inside})
out["all_classes_16"] = rows
ok_a = (len(integer_merged) == 1 << KA and all(
    r["distinct_words"] == 1 << KA and r["contained"] and r["lower_bound"] <= r["E"] <= r["F"]
    and (r["f"] < 2 / 3 or r["E"] == 0) for r in rows))

# ---------- parts b, c: long orbits on the line ----------
K, NP, CHECK = 6400, 800, (400, 1600, 6400)
def run_real(nx, ny):
    s, res, late = P, [], 0
    fx = nx & ((1 << P) - 1); fy = ny & ((1 << P) - 1)   # numerators of the fractional parts
    for t in range(K):
        px = (nx >> s) & 1; py = (ny >> s) & 1
        one = 1 << s
        if px: nx = 3 * nx + one; fx *= 3
        if py: ny = 3 * ny + one; fy *= 3
        s += 1
        cx = fx >> s; cy = fy >> s                         # carry into the integer part
        if cx: fx -= cx << s
        if cy: fy -= cy << s
        if (cx or cy) and t >= K // 2: late += 1
        if t + 1 in CHECK:
            res.append(abs(nx - ny) >> (s - 10) == 0)
    return res, late
MS = [rng.getrandbits(K + 100) | (1 << (K + 100)) for _ in range(NP)]
FR = [rng.getrandbits(P) | 1 for _ in range(NP)]
rows = []
for name, h, frac in (("1, integers", 1.0, False), ("1", 1.0, True), ("1/2", 0.5, True),
                      ("sqrt 2", 2 ** 0.5, True), ("10.3", 10.3, True)):
    H = int(round(h * 2 ** P))
    r = [run_real((m << P) + (p if frac else 0), (m << P) + (p if frac else 0) + H)
         for m, p in zip(MS, FR)]
    far = [1 - sum(q[0][j] for q in r) / NP for j in range(3)]
    rows.append({"h": name, "far": dict(zip(map(str, CHECK), far)),
                 "ratio_6400_1600": far[2] / far[1], "pairs_with_late_carry": sum(q[1] > 0 for q in r)})
    print(rows[-1], round(time.time() - t0, 1), flush=True)
out["line"] = rows
ok_b = all(r["far"]["6400"] <= 0.25 and 0.40 <= r["ratio_6400_1600"] <= 0.72 for r in rows)
ok_c = all(r["pairs_with_late_carry"] == 0 for r in rows)

# ---------- part d: published rule on the plane ----------
KD, CD = 3200, (200, 800, 3200)
UN = {}
for ur, ui in ((1, 0), (-1, 0), (0, 1), (0, -1)):          # unit congruent to N mod (1+i)^3
    for a in range(4):
        for b in range(4):
            dr, di = a - ur, b - ui
            # divisible by (1+i)^3 = -2+2i  <=>  d * (-2-2i) divisible by 8
            if (-2 * dr + 2 * di) % 8 == 0 and (-2 * dr - 2 * di) % 8 == 0:
                UN[a, b] = (ur, ui)
assert len(UN) == 8
def run_plane(m, fr, near):
    """z = m + fr/2^P. Keep N (Gaussian integer) and the fractional part times 2^(P+t)."""
    (a, b), (fa, fb) = m, fr
    D = 1 << P
    traj, late = [], 0
    def norm(a, b, fa, fb, D):
        if near:
            ca = (2 * fa + D) // (2 * D); cb = (2 * fb + D) // (2 * D)
        else:
            ca = fa // D; cb = fb // D
        return a + ca, b + cb, fa - ca * D, fb - cb * D, (ca != 0 or cb != 0)
    a, b, fa, fb, _ = norm(a, b, fa, fb, D)
    for t in range(KD):
        if (a + b) & 1:
            ur, ui = UN[a & 3, b & 3]
            a, b, fa, fb = 3 * a + ur, 3 * b + ui, 3 * fa, 3 * fb
        a, b = (a + b) >> 1, (b - a) >> 1                   # exact division by 1+i
        fa, fb = fa + fb, fb - fa                           # over 2D
        D <<= 1
        a, b, fa, fb, c = norm(a, b, fa, fb, D)
        if c and t >= KD // 2: late = 1
        if t + 1 in CD: traj.append((a, b, fa, fb, D))
    return traj, late
def close(p, q):
    D = p[4]
    da = abs(((p[0] - q[0]) * D + p[2] - q[2])); db = abs(((p[1] - q[1]) * D + p[3] - q[3]))
    return max(da, db) << 10 < D
MD = [(rng.getrandbits(KD // 2 + 100), rng.getrandbits(KD // 2 + 100)) for _ in range(NP)]
FD = [(rng.getrandbits(P) | 1, rng.getrandbits(P) | 1) for _ in range(NP)]
rows = []
for name, near, frac in (("integers", True, False), ("nearest", True, True), ("floor", False, True)):
    cnt, late, n_orb = [0] * 3, 0, 0
    for m, fr in zip(MD, FD):
        fr = fr if frac else (0, 0)
        tx, lx = run_plane(m, fr, near); ty, ly = run_plane((m[0] + 1, m[1]), fr, near)
        for j in range(3): cnt[j] += close(tx[j], ty[j])
        late += lx + ly; n_orb += 2
    rows.append({"integer_part": name, "close": dict(zip(map(str, CD), [c / NP for c in cnt])),
                 "orbits_with_late_carry": late / n_orb})
    print(rows[-1], round(time.time() - t0, 1), flush=True)
out["plane"] = rows
I, N_, FL = rows
ok_d = (N_["orbits_with_late_carry"] == 0 and N_["close"]["3200"] >= I["close"]["3200"] - 0.10
        and FL["orbits_with_late_carry"] >= 0.90)
out["checks"] = {"P31a": ok_a, "P31b": ok_b, "P31c": ok_c, "P31d": ok_d}
out["seconds"] = round(time.time() - t0, 1)
json.dump(out, open(os.path.join(HERE, "real_starting_points.json"), "w"), indent=1)
print(json.dumps(out["all_classes_16"], indent=0)); print(out["checks"], out["seconds"])
