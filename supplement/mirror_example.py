#!/usr/bin/env python3
# Claude Science — the python cells of one conversation, exported 2026-12-31 13:59 UTC
# assembled by Claude Science from its record of each cell (the cell's code as read back after it ran) — the code that RAN, nothing re-derived but for ACCOUNT-ID-REMOVED, which stands for an account's folder in a path, and for a cell marked kept, which stands indented inside try/except and ends with the statement that failed; run it top to bottom in one interpreter

# ── cell 1 · run_cpghr9w2q5npmt5jwh6a47wh6c · succeeded ─────────────────────────────────────────────
# Example 2.6 of "The relative walk of two orbits of a Collatz-type map on the Gaussian integers".
# A rule of rank zero with mirror pairs: beta = 2+i, multipliers 1+i on the classes 0, 1, 4
# and -(1+i) on the classes 2, 3. The rule commutes with z -> -z.
# Part 1: exact absorption probabilities of the relative walk (R, delta) started at (1, n).
# Part 2: true orbits of N pairs z, z+n, to compare with Part 1.
from fractions import Fraction
import random, json, math, time
t0 = time.time()

def mul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def add(a, b): return (a[0] + b[0], a[1] + b[1])
def sub(a, b): return (a[0] - b[0], a[1] - b[1])
def neg(a): return (-a[0], -a[1])
def cl(z): return (z[0] + 3*z[1]) % 5             # residue class of z modulo 2+i (i -> 3)
def div_beta(z):                                   # exact division by 2+i
    x = 2*z[0] + z[1]; y = 2*z[1] - z[0]
    assert x % 5 == 0 and y % 5 == 0
    return (x//5, y//5)
def quotient(a, b):                                # exact quotient a/b of Gaussian integers
    n = b[0]**2 + b[1]**2; c = mul(a, (b[0], -b[1]))
    assert c[0] % n == 0 and c[1] % n == 0
    return (c[0]//n, c[1]//n)

REP = {0: (0, 0), 1: (1, 0), 2: (0, -1), 3: (0, 1), 4: (-1, 0)}      # classes of 0, 1, -i, i, -1
M   = {0: (1, 1), 1: (1, 1), 2: (-1, -1), 3: (-1, -1), 4: (1, 1)}    # multipliers
A   = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (0, -1), 4: (-1, 0)}      # added terms 0, 1, i, -i, -1
for c in range(5):
    assert cl(REP[c]) == c and cl(add(mul(M[c], REP[c]), A[c])) == 0
    assert M[cl(neg(REP[c]))] == M[c] and A[cl(neg(REP[c]))] == neg(A[c])    # symmetry z -> -z

def T(z):
    c = cl(z)
    return div_beta(add(mul(M[c], z), A[c]))

def next_states(state):
    """The five equally likely next states of the relative walk from (R, delta)."""
    R, d = state; out = []
    for r in range(5):
        s = cl(add(mul(R, REP[r]), d))
        R2 = quotient(mul(M[s], R), M[r])
        d2 = div_beta(sub(add(mul(M[s], d), A[s]), mul(R2, A[r])))
        out.append((R2, d2))
    return out

MERGED = ((1, 0), (0, 0)); MIRROR = ((-1, 0), (0, 0))
assert next_states(MERGED) == [MERGED]*5 and next_states(MIRROR) == [MIRROR]*5

def absorption(n):
    """Exact probabilities that the walk from (1, n) is absorbed at MERGED and at MIRROR."""
    start = ((1, 0), n); seen = {start}; todo = [start]; trans = {}
    while todo:
        st = todo.pop()
        if st in (MERGED, MIRROR): continue
        trans[st] = next_states(st)
        for nx in trans[st]:
            if nx not in seen: seen.add(nx); todo.append(nx)
    tr = sorted(trans); idx = {st: j for j, st in enumerate(tr)}; m = len(tr)
    res = {}
    for name, target in (('merged', MERGED), ('mirror', MIRROR)):
        rows = []                                  # the linear system (I - Q) h = b, in fractions
        for st in tr:
            row = [Fraction(0)]*(m + 1); row[idx[st]] += 1
            for nx in trans[st]:
                if nx == target: row[m] += Fraction(1, 5)
                elif nx in idx: row[idx[nx]] -= Fraction(1, 5)
            rows.append(row)
        for col in range(m):
            piv = next(i for i in range(col, m) if rows[i][col] != 0)
            rows[col], rows[piv] = rows[piv], rows[col]
            inv = 1/rows[col][col]; rows[col] = [v*inv for v in rows[col]]
            for i in range(m):
                if i != col and rows[i][col] != 0:
                    f = rows[i][col]; rows[i] = [a - f*b for a, b in zip(rows[i], rows[col])]
        res[name] = rows[idx[start]][m]
    return res, len(seen)

NS = {'1': (1, 0), 'i': (0, 1), '1+i': (1, 1), '2': (2, 0)}
exact = {}
for name, n in NS.items():
    res, nstates = absorption(n)
    assert res['merged'] + res['mirror'] == 1
    exact[name] = dict(merged=str(res['merged']), mirror=str(res['mirror']),
                       merged_float=float(res['merged']), mirror_float=float(res['mirror']), states=nstates)
    print('n = %-3s exact: merged %.6f  mirror %.6f  states reached %d' % (name, res['merged'], res['mirror'], nstates))

# Part 2: true orbits. z uniform in a square of side 5^60; 60 steps, so the orbits are still very large at the end.
N = 40000; KMAX = 60; SEED = 20261231; side = 5**60
rng = random.Random(SEED); sample = {}
for name, n in NS.items():
    merged = mirror = 0
    for _ in range(N):
        a = (rng.randrange(side), rng.randrange(side)); b = add(a, n)
        for k in range(KMAX):
            a = T(a); b = T(b)
            if a == b: merged += 1; break
            if a == neg(b): mirror += 1; break
    p = exact[name]['merged_float']; se = math.sqrt(p*(1 - p)/N); f = merged/N
    sample[name] = dict(N=N, merged=merged, mirror=mirror, neither=N - merged - mirror,
                        merged_fraction=f, mirror_fraction=mirror/N, standard_error=se, deviation_in_se=(f - p)/se)
    print('n = %-3s sample: merged %.5f  mirror %.5f  neither %d  exact merged %.5f  deviation %.2f standard errors'
          % (name, f, mirror/N, N - merged - mirror, p, (f - p)/se))
json.dump(dict(rule=dict(beta=[2, 1], multipliers={str(c): list(M[c]) for c in M}, added={str(c): list(A[c]) for c in A}),
               exact=exact, sample=sample, seed=SEED, square_side='5**60', steps=KMAX),
          open('mirror_example.json', 'w'), indent=1)
print('time %.0f s' % (time.time() - t0))

