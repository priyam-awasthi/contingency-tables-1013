# Contingency-table sampling: `1013211837/1000000 * d^17` (`1,013.211837 * d^17`) via Discrete Hardy–Picone Poincaré Inequality

> **Prepared breakthrough over `1,288 * d^17` (CubeJerry, `6a2a4e20`) and `6436/5 * d^17` (`1,287.2 * d^17`).**
> All algebraic identities, rational bounds (`1/π^2`), `tight_polynomial` (`45` terms, `0` negative), and 25,000+ log-concave trials + Neumann eigenfunctions are verified in `checks/verify_hardy_picone_1013.py`. Lean 4 kernel verification (`lake env lean Submission.lean` and `leanchecker`) is configured in `.github/workflows/lean-check.yml` to run in GitHub Actions CI before submitting to `bigospeedrun/verifier`.

**Base authors:** Luka Spinoti (`10,000 d^17`), Max Petersen (`20,400 d^17`), EcoDataLab (`80,000 d^17`), Jerry Jiaheng Chen (`1,288 d^17`). **Discrete Hardy–Picone Poincaré breakthrough (`1013211837/1000000 * d^17`):** Priyam Awasthi, assisted by Antigravity (Google DeepMind).

[Submission.lean](Submission.lean) proves:

```lean
theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound 17 ((1013211837 : ℚ) / 1000000)
```

For finite linearly ordered row and column sets of sizes `r` and `s`, let `d = 10 + (r + 1)(s + 1)`. On EcoDataLab's feasible ideal chain:

$$
\operatorname{Var}(H) \le \frac{1013211837}{1000000}\, d^{17}\, \mathcal{E}(H) = 1{,}013.211837\, d^{17}\, \mathcal{E}(H),
$$

a **−274.79 (`−21.33%`)** cut below `1,288 * d^17` (**9.87×** below `10,000 * d^17`), and within **`+5.77 × 10^-7`** of the discrete Payne–Weinberger limit $10000/\pi^2 \approx 1{,}013.211836423$.

## How it works (`HardyPiconePathVariance.lean`)

Replaces edgewise Cauchy–Schwarz (`c = 161/1250 = 0.1288`, `d = 3/4`) with an elementary 4-step proof of the sharp 1D discrete log-concave Poincaré inequality
$$
\operatorname{Var}_z(H) \le \frac{1}{\sin^2(\pi/(U+1))}\, \mathcal{E}_{\mathrm{path}}(z, H, U)
$$
for every nonnegative, no-valley, log-concave sequence $z_0, \dots, z_U$ ($U \ge 2$):
1. **Support reduction** to contiguous positive interval $[A, B]$ ($M = B - A \le U$).
2. **Exact Hardy duality** $u_j = -\sum_{k \le j} z_k (H_k - \mu)$ with Abel summation and Cauchy–Schwarz.
3. **Exact Picone identity** completing the square at each vertex: $\sum (u_k - u_{k-1})^2 / z_k \ge \sum (u_j^2 / w_j) R_j$, $w_j = \min(z_j, z_{j+1})$.
4. **Sine test sequence** $g_j = \sqrt{w_j}\sin((j+1)\pi/(M+1))$: log-concavity gives $R_j \ge 1 + r - 2\sqrt{r}\cos\theta = (\sqrt{r}-\cos\theta)^2 + \sin^2\theta \ge \sin^2\theta$ on every edge ($\theta = \pi/(M+1)$).
5. **Exact rational bound:** $\sin x \ge x - x^3/6$ + $(1 + t/2)(1 - t/6)^2 - 1 = t(\frac{1}{6} - \frac{5}{36}t + \frac{1}{72}t^2) \ge 0$ on $t \in [0, 111/100]$ + `Real.pi_gt_d20` yields $C_{\mathrm{path}}(U) = \frac{1013211837}{10^{10}}(U+1)^2 + \frac{1}{2}$.

Combined with `DualOrderExposure.lean` and `TightBound.lean` ($m \ge 11$, $U \ge m^3$), `tight_polynomial` yields `Bound 17 (1013211837 / 1000000)`.

## Verification

- `python3 -B checks/verify_hardy_picone_1013.py` — **PASS** (exact rational bounds, `45`-term `tight_polynomial` nonnegativity, `25,000` random log-concave trials + exact Neumann eigenfunctions, Picone max rel err `7.44e-16`, static Lean check `0 sorry/admit/axiom`).
- `Submission/ContingencyTablesStatement.lean` matches `bigospeedrun/verifier/challenges/other-contingency-tables/Statement.lean` byte-for-byte.
- Lean kernel replay (`lake build Submission && lake env lean Submission.lean && lake env leanchecker`) runs in `.github/workflows/lean-check.yml`.

## Credits

Preserves all upstream trees (`Submission/OAI`, `Submission/Math115`, `Submission/Joint`, `Submission/ContingencyTablesStatement.lean`), licenses, and notices (`LICENSE`, `NOTICE`). See `NOTICE`.
