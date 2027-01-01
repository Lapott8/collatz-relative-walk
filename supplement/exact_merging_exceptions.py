"""Round 17. Single pairs of the real-line rule U that become equal with R != 1.

U(x) = x/2 if floor(x) is even, (3x+1)/2 if floor(x) is odd.
Starting points x = m + p/Q and y = x + n. Exact integer arithmetic:
x_t = a_t / (Q * 2^t), so x_t = y_t exactly when the two numerators agree.

Checks (predictions.md, round 17):
  P36a  the example m = -16, phi0 = 3/4, n = 13: equal at step 2 with R_2 = 9
  P36b  n odd and phi0 >= 2/3: the state (R, delta) is never (1, 0);
        in the three controls it is reached by some m
  P36c  for each string of k parities at most one m of the window has equal
        values at step k with R_k != 1
  P36d  such exceptional m exist for (n, phi0) = (13, 3/4) and are fewer
        than 1% of the m of the window in each of the 12 cases

Standard library only. Output: exact_merging_exceptions.json in the
current folder.
"""
import json
import time
from fractions import Fraction

MMAX = 4096          # window |m| <= MMAX
KMAX = 32            # steps
KGROUP = 12          # P36c is checked for k = 1..KGROUP
CASES = [(n, p, Q) for n in (1, 3, 13, -1) for (p, Q) in ((2, 3), (3, 4), (9, 10))]
CONTROLS = [(2, 3, 4), (13, 1, 4), (1, 1, 4)]


def U(x):
    """The rule on exact rationals (used for P36a only)."""
    n = x.numerator // x.denominator          # floor
    return x / 2 if n % 2 == 0 else (3 * x + 1) / 2


def pair(m, n, p, Q, kmax):
    """Follow x = m + p/Q and y = x + n.

    Returns three lists indexed by t = 0..kmax: parity r_t of floor(x_t),
    exponent X_t of 3 in R_t, and whether x_t == y_t.
    """
    a = m * Q + p
    b = (m + n) * Q + p
    D = Q
    X = 0
    rs, Xs, eqs = [], [], []
    for t in range(kmax + 1):
        r = (a // D) & 1
        s = (b // D) & 1
        rs.append(r)
        Xs.append(X)
        eqs.append(a == b)
        if t == kmax:
            break
        if r:
            a = 3 * a + D
        if s:
            b = 3 * b + D
        X += s - r
        D *= 2
    return rs, Xs, eqs


def run_case(n, p, Q):
    at_10 = 0                 # m that are at the state (1, 0) at some step
    exceptional = []          # (m, first step with equal values and R != 1, X there)
    worst = 0                 # P36c: largest count of exceptional m per parity string
    per_string = [dict() for _ in range(KGROUP + 1)]
    for m in range(-MMAX, MMAX + 1):
        rs, Xs, eqs = pair(m, n, p, Q, KMAX)
        first = next((t for t in range(KMAX + 1) if eqs[t]), None)
        if first is not None:
            if Xs[first] == 0:
                at_10 += 1
            else:
                exceptional.append((m, first, Xs[first]))
        for k in range(1, KGROUP + 1):
            if eqs[k] and Xs[k] != 0:
                key = tuple(rs[:k])
                c = per_string[k].get(key, 0) + 1
                per_string[k][key] = c
                worst = max(worst, c)
    return {
        "n": n, "phi0": f"{p}/{Q}",
        "m_in_window": 2 * MMAX + 1,
        "at_state_1_0": at_10,
        "equal_with_R_not_1": len(exceptional),
        "share_equal_with_R_not_1": len(exceptional) / (2 * MMAX + 1),
        "largest_count_per_parity_string": worst,
        "X_at_first_equality": {str(v): sum(1 for e in exceptional if e[2] == v)
                                for v in sorted({e[2] for e in exceptional})},
        "first_equality_step_min_max": ([min(e[1] for e in exceptional),
                                         max(e[1] for e in exceptional)]
                                        if exceptional else None),
        "examples": exceptional[:12],
    }


def main():
    t0 = time.time()
    # P36a
    x, y = Fraction(-61, 4), Fraction(-9, 4)
    x1, y1 = U(x), U(y)
    x2, y2 = U(x1), U(y1)
    rs, Xs, eqs = pair(-16, 13, 3, 4, 4)
    example = {
        "x": [str(x), str(x1), str(x2)], "y": [str(y), str(y1), str(y2)],
        "equal_at_step_2": x2 == y2, "equal_at_step_1": x1 == y1,
        "R_2": 3 ** Xs[2] if Xs[2] >= 0 else f"3^{Xs[2]}",
        "integer_version_agrees": eqs[2] and not eqs[1],
    }
    cases = [run_case(*c) for c in CASES]
    controls = [run_case(*c) for c in CONTROLS]
    case_13 = next(c for c in cases if c["n"] == 13 and c["phi0"] == "3/4")
    checks = {
        "P36a_example": example["equal_at_step_2"] and not example["equal_at_step_1"]
                        and x2 == Fraction(-61, 16) and example["R_2"] == 9
                        and example["integer_version_agrees"],
        "P36b_never_at_1_0": all(c["at_state_1_0"] == 0 for c in cases),
        "P36b_controls_reach_1_0": all(c["at_state_1_0"] > 0 for c in controls),
        "P36c_at_most_one_per_string": all(
            c["largest_count_per_parity_string"] <= 1 for c in cases + controls),
        "P36d_exist_for_13_and_three_quarters": case_13["equal_with_R_not_1"] >= 1,
        "P36d_fewer_than_one_percent": all(
            c["share_equal_with_R_not_1"] < 0.01 for c in cases),
    }
    out = {
        "round": 17, "window": f"|m| <= {MMAX}", "steps": KMAX,
        "example": example, "cases": cases, "controls": controls,
        "checks": checks, "seconds": round(time.time() - t0, 1),
    }
    with open("exact_merging_exceptions.json", "w") as f:
        json.dump(out, f, indent=1)
    print("example:", example)
    for c in cases:
        print("case   n=%3d phi0=%-5s at(1,0)=%5d  equal with R!=1: %3d  worst/string=%d  X:%s steps:%s"
              % (c["n"], c["phi0"], c["at_state_1_0"], c["equal_with_R_not_1"],
                 c["largest_count_per_parity_string"], c["X_at_first_equality"],
                 c["first_equality_step_min_max"]))
    for c in controls:
        print("control n=%3d phi0=%-5s at(1,0)=%5d  equal with R!=1: %3d  worst/string=%d  %s"
              % (c["n"], c["phi0"], c["at_state_1_0"], c["equal_with_R_not_1"],
                 c["largest_count_per_parity_string"], c["examples"][:4]))
    for k, v in checks.items():
        print(k, v)
    print("seconds", out["seconds"])


if __name__ == "__main__":
    main()
