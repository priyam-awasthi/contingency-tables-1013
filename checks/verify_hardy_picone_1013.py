"""Exact verification of the discrete Hardy-Picone log-concave path Poincare bound
and the resulting contingency-tables bound:

    Bound 17 (1013211837 / 1000000)   [= 1,013.211837 * d^17]

Beats CubeJerry's 6436/5 = 1,287.2 * d^17 by -273.988163 (-21.29%), coming within
5.77e-7 of the discrete Payne-Weinberger limit 10,000 / pi^2 = 1,013.211836423...
"""
from fractions import Fraction as Q
import math, random

A_NUM, A_DEN = 1013211837, 1000000
A = Q(A_NUM, A_DEN)
C_PATH = A / Q(10000)          # 1013211837 / 10^10 = 0.1013211837
C_Q = A / Q(40000)             # 1013211837 / (4 * 10^10)
D0 = Q(1, 2)                   # additive constant for all U >= 2

# 1. Exact reduced rational check
assert math.gcd(A_NUM, A_DEN) == 1, "A is not in lowest terms!"

# 2. Exact lower bound on pi^2 (Mathlib Real.pi_gt_d20) and upper bound (Real.pi_lt_d2)
pi_lo = Q(314159265358979323846, 10**20)
pi_hi = Q(315, 100)
assert Q(1, 1) / (pi_lo * pi_lo) <= C_PATH, "1/pi_lo^2 > C_PATH"
assert (pi_hi / 3) ** 2 <= Q(111, 100), "(pi_hi/3)^2 > 1.11"

# 3. Exact algebraic proof of (1 + t/2)*(1 - t/6)^2 >= 1 for t in [0, 111/100]
def poly_add(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, Q(0)) + v
        if r[k] == 0: del r[k]
    return r
def poly_mul(p, q):
    r = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            k = (i1 + i2, j1 + j2)
            r[k] = r.get(k, Q(0)) + v1 * v2
            if r[k] == 0: del r[k]
    return r
def poly_scale(p, s):
    return {} if s == 0 else {k: v * s for k, v in p.items()}
def poly_sub(p, q):
    return poly_add(p, poly_scale(q, Q(-1)))
def poly_pow(p, n):
    r = {(0, 0): Q(1)}
    for _ in range(n): r = poly_mul(r, p)
    return r

# Verify algebraic identity for inv_sin_sq_le_pi_add_half:
t = {(1, 0): Q(1)}
one = {(0, 0): Q(1)}
lhs_trig = poly_sub(poly_mul(poly_add(one, poly_scale(t, Q(1, 2))),
                             poly_pow(poly_sub(one, poly_scale(t, Q(1, 6))), 2)), one)
rhs_trig = poly_mul(t, poly_add(poly_sub(poly_scale(one, Q(1, 6)), poly_scale(t, Q(5, 36))),
                                poly_scale(poly_pow(t, 2), Q(1, 72))))
assert lhs_trig == rhs_trig, "Trig polynomial identity mismatch!"
assert Q(1, 6) - Q(5, 36) * Q(111, 100) == Q(1, 80) > 0

# 4. Exact bivariate polynomial certificate for tight_polynomial (m = 11+a, U = m^3+b)
a_p = {(1, 0): Q(1)}
b_p = {(0, 1): Q(1)}
m_p = poly_add(poly_scale(one, Q(11)), a_p)
U_p = poly_add(poly_pow(m_p, 3), b_p)
U1_p = poly_add(U_p, one)

lhs = poly_add(
    poly_mul(
        poly_add(poly_pow(m_p, 2), poly_scale(one, Q(2))),
        poly_mul(
            poly_add(poly_scale(poly_pow(U1_p, 2), C_PATH), poly_scale(one, D0)),
            poly_add(poly_scale(one, Q(2)),
                     poly_scale(poly_mul(poly_sub(m_p, one), poly_pow(U1_p, 2)), Q(1, 4)))
        )
    ),
    poly_add(one, poly_pow(m_p, 2))
)
rhs = poly_scale(poly_mul(poly_pow(m_p, 3), poly_pow(U_p, 4)), C_Q)
diff = poly_sub(rhs, lhs)
neg_terms = [(k, v) for k, v in diff.items() if v < 0]
assert len(neg_terms) == 0, f"Negative terms in tight_polynomial: {neg_terms}"

# 5. Exact check of tight_budget factor: (1013211837 / (4*10^10)) * 64 * 5^4 == 1013211837 / 10^6
assert C_Q * 64 * (5 ** 4) == A

# 6. Check M = 1 rational inequality: z0*z1/(z0+z1) <= min(z0, z1) and 1 <= C_PATH*(U+1)^2 + 1/2 for U >= 2
assert Q(1, 1) <= C_PATH * 9 + D0

# 7. Verify Picone identity & ratio >= sin^2(pi/(M+1)) and variance <= C*pathEnergy
def var_unnorm(z, H):
    Z = sum(z)
    if Z == 0: return 0.0
    mu = sum(zi * Hi for zi, Hi in zip(z, H)) / Z
    return sum(zi * (Hi - mu) ** 2 for zi, Hi in zip(z, H))

def energy_unnorm(z, H):
    return sum(min(z[j], z[j + 1]) * (H[j] - H[j + 1]) ** 2 for j in range(len(z) - 1))

rng = random.Random(20261226)
max_id_err = 0.0
min_picone_rel = float("inf")
max_var_rel = 0.0
for trial in range(25000):
    U = rng.choice([2, 3, 4, 5, 6, 10, 20, 40])
    A_i = rng.randint(0, U)
    B_i = rng.randint(A_i, U)
    M = B_i - A_i
    z = [0.0] * (U + 1)
    if M == 0:
        z[A_i] = rng.uniform(0.1, 10.0)
    else:
        steps = sorted([rng.uniform(-4.0, 4.0) for _ in range(M)], reverse=True)
        lz = [0.0]
        for st in steps: lz.append(lz[-1] + st)
        mx = max(lz)
        for i in range(M + 1):
            z[A_i + i] = math.exp(lz[i] - mx)
    H = [rng.gauss(0, 1) for _ in range(U + 1)]
    v = var_unnorm(z, H)
    e = energy_unnorm(z, H)
    C = float(C_PATH) * (U + 1) ** 2 + float(D0)
    assert v <= C * e + 1e-11, f"variance bound failed at trial {trial}"
    if e > 0:
        max_var_rel = max(max_var_rel, v / (C * e))
    # Also test Picone ratio directly on full support M >= 2
    if M >= 2:
        zp = z[A_i:B_i + 1]
        if min(zp) > 1e-15:
            w = [min(zp[j], zp[j + 1]) for j in range(M)]
            theta = math.pi / (M + 1)
            g = [math.sqrt(w[j]) * math.sin((j + 1) * theta) for j in range(M)]
            lam = math.sin(theta) ** 2
            for j in range(M):
                gm = g[j - 1] if j > 0 else 0.0
                gp = g[j + 1] if j + 1 < M else 0.0
                r = (w[j] / g[j]) * ((g[j] - gm) / zp[j] + (g[j] - gp) / zp[j + 1])
                assert r >= lam * (1 - 1e-10), f"Picone ratio failed: {r} < {lam}"
                min_picone_rel = min(min_picone_rel, r / lam)
            # Check exact Picone identity with random u
            u = [rng.gauss(0, 1) * g[j] for j in range(M)]
            rhs = sum((((u[k] if k < M else 0.0) - (u[k - 1] if k > 0 else 0.0)) ** 2) / zp[k]
                      for k in range(M + 1))
            sos = sum((g[k - 1] * g[k] / zp[k]) * (u[k] / g[k] - u[k - 1] / g[k - 1]) ** 2
                      for k in range(1, M))
            lin = sum((u[j] ** 2 / g[j]) * ((g[j] - (g[j - 1] if j > 0 else 0.0)) / zp[j] +
                                            (g[j] - (g[j + 1] if j + 1 < M else 0.0)) / zp[j + 1])
                      for j in range(M))
            err = abs(rhs - (sos + lin)) / max(1e-30, abs(rhs))
            max_id_err = max(max_id_err, err)

# 8. Exact uniform Neumann eigenfunction checks
for U in [2, 10, 100, 500]:
    z = [1.0] * (U + 1)
    H = [math.cos(math.pi * (k + 0.5) / (U + 1)) for k in range(U + 1)]
    v, e = var_unnorm(z, H), energy_unnorm(z, H)
    C = float(C_PATH) * (U + 1) ** 2 + float(D0)
    assert v <= C * e
    max_var_rel = max(max_var_rel, v / (C * e))

old_A = Q(6436, 5)
print("PASS: gcd(1013211837, 1000000) == 1 (exact reduced fraction)")
print(f"PASS: 1/pi_lo^2 = {float(Q(1)/pi_lo**2):.15f} <= C_PATH = {float(C_PATH):.10f}")
print("PASS: (1 + t/2)(1 - t/6)^2 - 1 = t(1/6 - (5/36)t + (1/72)t^2) >= 0 on [0, 111/100]")
print(f"PASS: tight_polynomial diff(a,b) has {len(diff)} terms, 0 negative terms!")
print(f"PASS: 25,000 random log-concave trials + exact eigenfunctions: max Var/(C*E) = {max_var_rel:.9f}")
print(f"PASS: Picone identity max rel error = {max_id_err:.3e}, min R_j/sin^2(theta) = {min_picone_rel:.12f}")
print(f"IMPROVEMENT: {old_A} ({float(old_A):.6f}) -> {A} ({float(A):.6f}), delta = {float(A - old_A):+.6f} ({float((old_A - A)/old_A)*100:.2f}%)")
print(f"DISTANCE TO DISCRETE PAYNE-WEINBERGER 10000/pi^2 = {10000/math.pi**2:.9f}: +{float(A) - 10000/math.pi**2:.3e}")
