"""Why prediction P31d failed: longer orbits and the share of odd steps (prediction P32,
predictions.md, thirteenth round, written before the first run). Published rule on Z[i],
extended to complex points; exact integer arithmetic; seed 20261232."""
import json, os, random, time
HERE = os.path.dirname(os.path.abspath(__file__))
t0 = time.time(); rng = random.Random(20261232); P = 40; NP = 400; odd = [0, 0]
# ---------- part d: published rule on the plane ----------
KD, CD = 12800, (800, 3200, 12800)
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
        odd[1] += 1
        if (a + b) & 1:
            odd[0] += 1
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
for name, near, frac, n in (("integers", True, False, NP), ("nearest", True, True, NP), ("floor", False, True, 40)):
    cnt = [0] * 3; odd[:] = [0, 0]
    for m, fr in zip(MD[:n], FD[:n]):
        fr = fr if frac else (0, 0)
        tx, _ = run_plane(m, fr, near); ty, _ = run_plane((m[0] + 1, m[1]), fr, near)
        for j in range(3): cnt[j] += close(tx[j], ty[j])
    rows.append({"integer_part": name, "pairs": n, "far": dict(zip(map(str, CD), [1 - c / n for c in cnt])),
                 "odd_share": odd[0] / odd[1]})
    print(rows[-1], round(time.time() - t0, 1), flush=True)
N_, FL = rows[1], rows[2]
ck = {"P32a": 0.40 <= N_["far"]["12800"] / N_["far"]["3200"] <= 0.72,
      "P32b": abs(N_["odd_share"] - 0.25) <= 0.02 and abs(FL["odd_share"] - 0.5) <= 0.02}
json.dump({"plane": rows, "checks": ck}, open(os.path.join(HERE, "plane_long_run.json"), "w"), indent=1)
print(ck, round(time.time() - t0, 1))
