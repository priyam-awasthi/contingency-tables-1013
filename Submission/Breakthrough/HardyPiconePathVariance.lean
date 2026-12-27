/- Copyright (c) 2026 Antigravity / Big O Speedrun optimization. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Math115.PathVariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Discrete Hardy–Picone Poincaré inequality for log-concave 1D paths

For any nonnegative, no-valley (`min (z a) (z b) ≤ z j` for `a ≤ j ≤ b`), log-concave
(`z k * z (k + 2) ≤ (z (k + 1))^2`) sequence `z 0, ..., z U` with `U ≥ 2`, we prove the
sharp discrete Payne–Weinberger-type Poincaré inequality:

  `variance z H ≤ (1 / (Real.sin (Real.pi / (U + 1)))^2) * pathEnergy z H U`

and its explicit rational corollary:

  `variance z H ≤ ((1013211837 / 10000000000) * (U + 1)^2 + 1 / 2) * pathEnergy z H U`.

## Proof outline (4 elementary steps)
1. **Support reduction:** By no-valley, `{k ≤ U : z k > 0}` is a contiguous interval `[A, B]`
   of length `M + 1 ≤ U + 1`. Cases `M = 0` and `M = 1` are immediate.
2. **Exact Hardy duality:** Set `H̃ k = H k - μ` (`∑ z k H̃ k = 0`) and cumulative flux
   `u j = -∑_{k ≤ j} z k H̃ k` (`u (-1) = u M = 0`). Abel summation and Cauchy–Schwarz give
   `variance z H ≤ √(∑ u_j^2 / w_j) · √(pathEnergy z H M)` where `w_j = min (z j) (z (j+1))`.
3. **Exact Picone identity:** For any positive `g 0, ..., g (M-1)` (`g (-1) = g M = 0`),
   completing the square on each interior vertex `k` yields
   `∑_{k=0}^M (u_k - u_{k-1})^2 / z_k ≥ ∑_{j=0}^{M-1} (u_j^2 / w_j) · R_j`
   where `R_j = (w_j / g_j) * ((g_j - g_{j-1}) / z_j + (g_j - g_{j+1}) / z_{j+1})`.
4. **Test sequence `g_j = √w_j * sin((j+1) * π / (M+1))`:** By log-concavity, `R_j ≥ 1 + r - 2√r cos θ = (√r - cos θ)^2 + sin^2 θ ≥ sin^2 θ` for `θ = π / (M + 1)` on every edge `j`.
-/

namespace Breakthrough.HardyPiconePathVariance

open OAI.ContingencyTables
open scoped BigOperators Classical
open FiniteExposureVariance
open Math115.PathVariance

/-! ## Step 1: Elementary trigonometric lower bound on `sin^2 (π / N)` -/

lemma cos_ge_one_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t - Real.sin t) t := by
    intro t
    have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have := (hasDerivAt_const t (1 : ℝ)).sub (hp.div_const 2)
      convert this using 1; ring
    convert h1.sub h2 using 1; ring
  have hdiff : Differentiable ℝ g := fun t => (hderiv t).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun t ht => by
        rw [(hderiv t).deriv]
        rw [interior_Ici] at ht
        linarith [Real.sin_le (le_of_lt ht)])
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hg0 : g 0 = 0 := by simp [g]
  dsimp only [g] at h0 hg0
  linarith

lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t)
      have hsub := (hasDerivAt_id t).sub (hp.div_const 6)
      convert hsub using 1
      · funext s; simp only [Pi.sub_apply, id_eq]
      · ring
    exact h1.sub h2
  have hdiff : Differentiable ℝ f := fun t => (hderiv t).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun t ht => by
        rw [(hderiv t).deriv]
        rw [interior_Ici] at ht
        linarith [cos_ge_one_sub_sq_div_two (le_of_lt ht)])
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0 hf0
  linarith

/-- For all `N ≥ 3`, `1 / sin^2(π / N) ≤ N^2 / π^2 + 1 / 2`. -/
lemma inv_sin_sq_le_pi_add_half (N : ℕ) (hN : 3 ≤ N) :
    1 / (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 / Real.pi ^ 2 + 1 / 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set x : ℝ := Real.pi / (N : ℝ)
  have hx_pos : 0 < x := div_pos Real.pi_pos hNpos
  have hx_le : x ≤ 105 / 100 := by
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    calc
      x = Real.pi / (N : ℝ) := rfl
      _ ≤ (315 / 100) / 3 := div_le_div₀ (by norm_num) hpi.le (by norm_num) hN3
      _ = 105 / 100 := by norm_num
  set t : ℝ := x ^ 2
  have ht_nonneg : 0 ≤ t := sq_nonneg x
  have ht_le : t ≤ 111 / 100 := by nlinarith [hx_pos, hx_le]
  have hfac_pos : 0 < 1 - t / 6 := by linarith
  have hlb_pos : 0 < x * (1 - t / 6) := mul_pos hx_pos hfac_pos
  have hsin_lb : x * (1 - t / 6) ≤ Real.sin x := by
    have h := sin_ge_sub_cube_div_six hx_pos.le
    have heq : x - x ^ 3 / 6 = x * (1 - t / 6) := by dsimp [t]; ring
    linarith
  have hsq_lb : t * (1 - t / 6) ^ 2 ≤ (Real.sin x) ^ 2 := by
    have h := mul_le_mul hsin_lb hsin_lb hlb_pos.le (hlb_pos.le.trans hsin_lb)
    calc
      t * (1 - t / 6) ^ 2 = (x * (1 - t / 6)) * (x * (1 - t / 6)) := by dsimp [t]; ring
      _ ≤ Real.sin x * Real.sin x := h
      _ = (Real.sin x) ^ 2 := by ring
  have hstep1 : 1 / (Real.sin x) ^ 2 ≤ 1 / (t * (1 - t / 6) ^ 2) :=
    one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hx_pos) (sq_pos_of_pos hfac_pos)) hsq_lb
  have hpoly : 1 ≤ (1 + t / 2) * (1 - t / 6) ^ 2 := by
    have hid : (1 + t / 2) * (1 - t / 6) ^ 2 - 1 =
        t * ((1 / 6 - 5 / 36 * t) + 1 / 72 * t ^ 2) := by ring
    have hlin : 0 ≤ 1 / 6 - 5 / 36 * t := by linarith
    have hnonneg : 0 ≤ t * ((1 / 6 - 5 / 36 * t) + 1 / 72 * t ^ 2) := by positivity
    linarith
  have hstep2 : 1 / (t * (1 - t / 6) ^ 2) ≤ 1 / t + 1 / 2 := by
    have hden_pos : 0 < t * (1 - t / 6) ^ 2 := mul_pos (sq_pos_of_pos hx_pos) (sq_pos_of_pos hfac_pos)
    have hrewrite : 1 / t + 1 / 2 = (1 + t / 2) / t := by
      have ht_ne : t ≠ 0 := ne_of_gt (sq_pos_of_pos hx_pos)
      field_simp [ht_ne]
    rw [hrewrite, div_le_div_iff₀ hden_pos (sq_pos_of_pos hx_pos)]
    have := mul_le_mul_of_nonneg_right hpoly (sq_pos_of_pos hx_pos).le
    linarith
  have ht_eq : 1 / t = (N : ℝ) ^ 2 / Real.pi ^ 2 := by
    dsimp [t, x]
    rw [div_pow, one_div_div]
  linarith

/-- Explicit rational upper bound: `1 / π^2 ≤ 1013211837 / 10^10`. -/
lemma one_div_pi_sq_le : 1 / Real.pi ^ 2 ≤ (1013211837 : ℝ) / 10000000000 := by
  have hpi_lo : (314159265358979323846 : ℝ) / 100000000000000000000 < Real.pi := by
    have := Real.pi_gt_d20
    linarith
  have hsq : ((314159265358979323846 : ℝ) / 100000000000000000000) ^ 2 ≤ Real.pi ^ 2 := by
    nlinarith [hpi_lo]
  calc
    1 / Real.pi ^ 2 ≤ 1 / ((314159265358979323846 : ℝ) / 100000000000000000000) ^ 2 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    _ ≤ (1013211837 : ℝ) / 10000000000 := by norm_num

lemma inv_sin_sq_le_rat (N : ℕ) (hN : 3 ≤ N) :
    1 / (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤
      (1013211837 : ℝ) / 10000000000 * (N : ℝ) ^ 2 + 1 / 2 := by
  have h1 := inv_sin_sq_le_pi_add_half N hN
  have h2 : (N : ℝ) ^ 2 / Real.pi ^ 2 = (1 / Real.pi ^ 2) * (N : ℝ) ^ 2 := by ring
  have h3 := mul_le_mul_of_nonneg_right one_div_pi_sq_le (sq_nonneg (N : ℝ))
  linarith

/-! ## Step 2: Exact Picone identity and discrete Hardy inequality for positive log-concave `z` -/

lemma sin_neighbor_sum (θ : ℝ) (j : ℕ) :
    Real.sin ((j : ℝ) * θ) + Real.sin (((j + 2 : ℕ) : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((j + 1 : ℕ) : ℝ) * θ) := by
  have h1 : (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  have h2 : ((j + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

/-- Pointwise Picone lower bound for `g_j = √(min (z j) (z (j+1))) * sin((j+1) * π / (M+1))`. -/
lemma picone_edge_ratio_ge (z : ℕ → ℝ) (M : ℕ) (hM : 2 ≤ M)
    (hz : ∀ k ≤ M, 0 < z k)
    (hlc : ∀ k, k + 2 ≤ M → z k * z (k + 2) ≤ (z (k + 1)) ^ 2)
    (j : ℕ) (hj : j < M) :
    let θ := Real.pi / ((M : ℝ) + 1)
    let w : ℕ → ℝ := fun i => min (z i) (z (i + 1))
    let g : ℕ → ℝ := fun i => if i < M then Real.sqrt (w i) * Real.sin (((i + 1 : ℕ) : ℝ) * θ) else 0
    let gm : ℝ := if 0 < j then g (j - 1) else 0
    let gp : ℝ := if j + 1 < M then g (j + 1) else 0
    (Real.sin θ) ^ 2 ≤ (w j / g j) * ((g j - gm) / z j + (g j - gp) / z (j + 1)) := by
  intro θ w g gm gp
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hM1_pos
  have hs_pos : ∀ i < M, 0 < Real.sin (((i + 1 : ℕ) : ℝ) * θ) := by
    intro i hi
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hi' : ((i + 1 : ℕ) : ℝ) < (M : ℝ) + 1 := by exact_mod_cast (show i + 1 < M + 1 by omega)
      calc
        ((i + 1 : ℕ) : ℝ) * (Real.pi / ((M : ℝ) + 1))
            < ((M : ℝ) + 1) * (Real.pi / ((M : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right hi' (div_pos Real.pi_pos hM1_pos)
        _ = Real.pi := mul_div_cancel₀ _ (ne_of_gt hM1_pos)
  have hs_nonneg : ∀ t ≤ M + 1, 0 ≤ Real.sin ((t : ℝ) * θ) := by
    intro t ht
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have ht' : (t : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast ht
      calc
        (t : ℝ) * (Real.pi / ((M : ℝ) + 1))
            ≤ ((M : ℝ) + 1) * (Real.pi / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right ht' (div_pos Real.pi_pos hM1_pos).le
        _ = Real.pi := mul_div_cancel₀ _ (ne_of_gt hM1_pos)
  have hw_pos : ∀ i < M, 0 < w i := fun i hi => lt_min (hz i (by omega)) (hz (i + 1) (by omega))
  have hzj : 0 < z j := hz j (by omega)
  have hzj1 : 0 < z (j + 1) := hz (j + 1) (by omega)
  have hwj : 0 < w j := hw_pos j hj
  have hsj : 0 < Real.sin (((j + 1 : ℕ) : ℝ) * θ) := hs_pos j hj
  have hgj_eq : g j = Real.sqrt (w j) * Real.sin (((j + 1 : ℕ) : ℝ) * θ) := if_pos hj
  have hgj_pos : 0 < g j := by rw [hgj_eq]; exact mul_pos (Real.sqrt_pos.mpr hwj) hsj
  have htrig : (Real.sin ((j : ℝ) * θ) + Real.sin (((j + 2 : ℕ) : ℝ) * θ)) /
      Real.sin (((j + 1 : ℕ) : ℝ) * θ) = 2 * Real.cos θ := by
    rw [sin_neighbor_sum θ j, mul_div_cancel_right₀ _ (ne_of_gt hsj)]
  -- Helper: (g j - gm) / g j = 1 - gm / g j, etc.
  have hrewrite : (w j / g j) * ((g j - gm) / z j + (g j - gp) / z (j + 1)) =
      (w j / z j) * (1 - gm / g j) + (w j / z (j + 1)) * (1 - gp / g j) := by
    have hgj_ne : g j ≠ 0 := ne_of_gt hgj_pos
    have hzj_ne : z j ≠ 0 := ne_of_gt hzj
    have hzj1_ne : z (j + 1) ≠ 0 := ne_of_gt hzj1
    field_simp [hgj_ne, hzj_ne, hzj1_ne]
  rw [hrewrite]
  -- Core quadratic identity: 1 + r - 2√r cos θ = (√r - cos θ)^2 + sin^2 θ ≥ sin^2 θ
  have hquad : ∀ r : ℝ, 0 ≤ r →
      (Real.sin θ) ^ 2 ≤ 1 + r - Real.sqrt r *
        ((Real.sin ((j : ℝ) * θ) + Real.sin (((j + 2 : ℕ) : ℝ) * θ)) /
          Real.sin (((j + 1 : ℕ) : ℝ) * θ)) := by
    intro r hr
    rw [htrig]
    have hsr : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr
    have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.sqrt r - Real.cos θ)]
  rcases le_total (z j) (z (j + 1)) with hle | hge
  · -- Case A: z j ≤ z (j + 1), so w j = z j, b = z j / z (j + 1) ∈ (0, 1]
    have hwj_eq : w j = z j := min_eq_left hle
    set b : ℝ := z j / z (j + 1)
    have hb_pos : 0 < b := div_pos hzj hzj1
    have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
    have hleft : gm / g j ≤ Real.sqrt b * (Real.sin ((j : ℝ) * θ) / Real.sin (((j + 1 : ℕ) : ℝ) * θ)) := by
      by_cases hj0 : 0 < j
      · have hgm_eq : gm = Real.sqrt (w (j - 1)) * Real.sin ((j : ℝ) * θ) := by
          dsimp [gm]; rw [if_pos hj0]
          dsimp [g]; rw [if_pos (by omega), show j - 1 + 1 = j by omega]
        rw [hgm_eq, hgj_eq, mul_div_mul_comm]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (hs_nonneg j (by omega)) hsj.le)
        rw [← Real.sqrt_div (hw_pos (j - 1) (by omega)).le]
        apply Real.sqrt_le_sqrt
        rw [hwj_eq]
        have hlc_j : z (j - 1) * z (j + 1) ≤ (z j) ^ 2 := by
          have := hlc (j - 1) (by omega)
          rwa [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at this
        have hwm : w (j - 1) ≤ z (j - 1) := min_le_left _ _
        dsimp [b]
        rw [div_le_div_iff₀ hzj hzj1]
        nlinarith [hzj1]
      · have hjz : j = 0 := by omega
        subst hjz
        simp [gm]
    have hright : b * (gp / g j) ≤ Real.sqrt b * (Real.sin (((j + 2 : ℕ) : ℝ) * θ) / Real.sin (((j + 1 : ℕ) : ℝ) * θ)) := by
      by_cases hjM : j + 1 < M
      · have hgp_eq : gp = Real.sqrt (w (j + 1)) * Real.sin (((j + 2 : ℕ) : ℝ) * θ) := by
          dsimp [gp]; rw [if_pos hjM]
          dsimp [g]; rw [if_pos hjM]
        rw [hgp_eq, hgj_eq, mul_div_mul_comm, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (hs_nonneg (j + 2) (by omega)) hsj.le)
        rw [← Real.sqrt_div (hw_pos (j + 1) hjM).le]
        have hbound : w (j + 1) / w j ≤ 1 / b := by
          rw [hwj_eq]
          have hwp : w (j + 1) ≤ z (j + 1) := min_le_left _ _
          dsimp [b]
          rw [one_div_div]
          exact div_le_div_of_nonneg_right hwp hzj.le
        calc
          b * Real.sqrt (w (j + 1) / w j)
              ≤ b * Real.sqrt (1 / b) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) hb_pos.le
          _ = b * (1 / Real.sqrt b) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
          _ = Real.sqrt b := by
            have hsb := Real.sq_sqrt hb_pos.le
            field_simp [ne_of_gt hsb_pos]
            exact hsb.symm
      · have hjlast : j + 1 = M := by omega
        have hgp0 : gp = 0 := by dsimp [gp]; rw [if_neg hjM]
        rw [hgp0, zero_div, mul_zero]
        exact mul_nonneg hsb_pos.le (div_nonneg (hs_nonneg (j + 2) (by omega)) hsj.le)
    have hq := hquad b hb_pos.le
    rw [hwj_eq, div_self (ne_of_gt hzj)]
    change (Real.sin θ) ^ 2 ≤ 1 * (1 - gm / g j) + b * (1 - gp / g j)
    have hsum : (Real.sin ((j : ℝ) * θ) + Real.sin (((j + 2 : ℕ) : ℝ) * θ)) /
        Real.sin (((j + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((j : ℝ) * θ) / Real.sin (((j + 1 : ℕ) : ℝ) * θ) +
        Real.sin (((j + 2 : ℕ) : ℝ) * θ) / Real.sin (((j + 1 : ℕ) : ℝ) * θ) := add_div _ _ _
    rw [hsum, mul_add] at hq
    linarith
  · -- Case B: z (j + 1) ≤ z j, so w j = z (j + 1), a = z (j + 1) / z j ∈ (0, 1]
    have hwj_eq : w j = z (j + 1) := min_eq_right hge
    set a : ℝ := z (j + 1) / z j
    have ha_pos : 0 < a := div_pos hzj1 hzj
    have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    have hright : gp / g j ≤ Real.sqrt a * (Real.sin (((j + 2 : ℕ) : ℝ) * θ) / Real.sin (((j + 1 : ℕ) : ℝ) * θ)) := by
      by_cases hjM : j + 1 < M
      · have hgp_eq : gp = Real.sqrt (w (j + 1)) * Real.sin (((j + 2 : ℕ) : ℝ) * θ) := by
          dsimp [gp]; rw [if_pos hjM]
          dsimp [g]; rw [if_pos hjM]
        rw [hgp_eq, hgj_eq, mul_div_mul_comm]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (hs_nonneg (j + 2) (by omega)) hsj.le)
        rw [← Real.sqrt_div (hw_pos (j + 1) hjM).le]
        apply Real.sqrt_le_sqrt
        rw [hwj_eq]
        have hlc_j : z j * z (j + 2) ≤ (z (j + 1)) ^ 2 := hlc j (by omega)
        have hwp : w (j + 1) ≤ z (j + 2) := min_le_right _ _
        dsimp [a]
        rw [div_le_div_iff₀ hzj1 hzj]
        nlinarith [hzj]
      · have hjlast : j + 1 = M := by omega
        have hgp0 : gp = 0 := by dsimp [gp]; rw [if_neg hjM]
        rw [hgp0, zero_div]
        exact mul_nonneg hsa_pos.le (div_nonneg (hs_nonneg (j + 2) (by omega)) hsj.le)
    have hleft : a * (gm / g j) ≤ Real.sqrt a * (Real.sin ((j : ℝ) * θ) / Real.sin (((j + 1 : ℕ) : ℝ) * θ)) := by
      by_cases hj0 : 0 < j
      · have hgm_eq : gm = Real.sqrt (w (j - 1)) * Real.sin ((j : ℝ) * θ) := by
          dsimp [gm]; rw [if_pos hj0]
          dsimp [g]; rw [if_pos (by omega), show j - 1 + 1 = j by omega]
        rw [hgm_eq, hgj_eq, mul_div_mul_comm, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (hs_nonneg j (by omega)) hsj.le)
        rw [← Real.sqrt_div (hw_pos (j - 1) (by omega)).le]
        have hbound : w (j - 1) / w j ≤ 1 / a := by
          rw [hwj_eq]
          have hwm : w (j - 1) ≤ z j := by
            dsimp [w]
            rw [show j - 1 + 1 = j by omega]
            exact min_le_right _ _
          dsimp [a]
          rw [one_div_div]
          exact div_le_div_of_nonneg_right hwm hzj1.le
        calc
          a * Real.sqrt (w (j - 1) / w j)
              ≤ a * Real.sqrt (1 / a) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) ha_pos.le
          _ = a * (1 / Real.sqrt a) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
          _ = Real.sqrt a := by
            have hsa := Real.sq_sqrt ha_pos.le
            field_simp [ne_of_gt hsa_pos]
            exact hsa.symm
      · have hjz : j = 0 := by omega
        subst hjz
        simp [gm]
    have hq := hquad a ha_pos.le
    rw [hwj_eq, div_self (ne_of_gt hzj1)]
    change (Real.sin θ) ^ 2 ≤ a * (1 - gm / g j) + 1 * (1 - gp / g j)
    have hsum : (Real.sin ((j : ℝ) * θ) + Real.sin (((j + 2 : ℕ) : ℝ) * θ)) /
        Real.sin (((j + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((j : ℝ) * θ) / Real.sin (((j + 1 : ℕ) : ℝ) * θ) +
        Real.sin (((j + 2 : ℕ) : ℝ) * θ) / Real.sin (((j + 1 : ℕ) : ℝ) * θ) := add_div _ _ _
    rw [hsum, mul_add] at hq
    linarith

/-- Discrete Hardy–Picone inequality for any sequence `u` with `u(-1) = u(M) = 0`. -/
theorem discrete_hardy_picone (z u : ℕ → ℝ) (M : ℕ) (hM : 2 ≤ M)
    (hz : ∀ k ≤ M, 0 < z k)
    (hlc : ∀ k, k + 2 ≤ M → z k * z (k + 2) ≤ (z (k + 1)) ^ 2) :
    let w : ℕ → ℝ := fun j => min (z j) (z (j + 1))
    let ub : ℕ → ℝ := fun k => if k < M then u k else 0
    (Real.sin (Real.pi / ((M : ℝ) + 1))) ^ 2 *
      (∑ j ∈ Finset.range M, (u j) ^ 2 / w j) ≤
      ∑ k ∈ Finset.range (M + 1),
        (ub k - (if 0 < k then u (k - 1) else 0)) ^ 2 / z k := by
  intro w ub
  set θ : ℝ := Real.pi / ((M : ℝ) + 1)
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let g : ℕ → ℝ := fun i => if i < M then Real.sqrt (w i) * Real.sin (((i + 1 : ℕ) : ℝ) * θ) else 0
  have hg_pos : ∀ i < M, 0 < g i := by
    intro i hi
    dsimp [g]; rw [if_pos hi]
    apply mul_pos (Real.sqrt_pos.mpr (lt_min (hz i (by omega)) (hz (i + 1) (by omega))))
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hi' : ((i + 1 : ℕ) : ℝ) < (M : ℝ) + 1 := by exact_mod_cast (show i + 1 < M + 1 by omega)
      calc
        ((i + 1 : ℕ) : ℝ) * θ < ((M : ℝ) + 1) * (Real.pi / ((M : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right hi' (div_pos Real.pi_pos hM1_pos)
        _ = Real.pi := mul_div_cancel₀ _ (ne_of_gt hM1_pos)
  -- Vertex-wise lower bound (exact at k = 0 and k = M, Picone square dropped for 1 ≤ k ≤ M - 1)
  have hvertex : ∀ k ∈ Finset.range (M + 1),
      (if k < M then (u k) ^ 2 / g k * ((g k - (if 0 < k then g (k - 1) else 0)) / z k) else 0) +
      (if 0 < k then (u (k - 1)) ^ 2 / g (k - 1) * ((g (k - 1) - g k) / z k) else 0) ≤
      (ub k - (if 0 < k then u (k - 1) else 0)) ^ 2 / z k := by
    intro k hk
    have hkM : k ≤ M := by have := Finset.mem_range.mp hk; omega
    have hzk : 0 < z k := hz k hkM
    by_cases hk0 : 0 < k
    · by_cases hkl : k < M
      · -- Interior vertex 1 ≤ k ≤ M - 1
        simp only [if_pos hk0, if_pos hkl, ub]
        have hga : 0 < g (k - 1) := hg_pos (k - 1) (by omega)
        have hgb : 0 < g k := hg_pos k hkl
        have hsq : 0 ≤ g (k - 1) * g k / z k * (u k / g k - u (k - 1) / g (k - 1)) ^ 2 := by positivity
        have hid : (u k - u (k - 1)) ^ 2 / z k -
            ((u k) ^ 2 / g k * ((g k - g (k - 1)) / z k) +
             (u (k - 1)) ^ 2 / g (k - 1) * ((g (k - 1) - g k) / z k)) =
            g (k - 1) * g k / z k * (u k / g k - u (k - 1) / g (k - 1)) ^ 2 := by
          field_simp [ne_of_gt hga, ne_of_gt hgb, ne_of_gt hzk]; ring
        linarith
      · -- Right boundary k = M
        have hk_eq : k = M := by omega
        subst k
        have hMnot : ¬ M < M := Nat.lt_irrefl M
        have hgM : g M = 0 := by dsimp [g]; exact if_neg hMnot
        simp only [if_pos hk0, if_neg hkl, ub, hMnot, ↓reduceIte, zero_add, hgM,
          sub_zero, zero_sub, neg_sq]
        have hga_ne : g (M - 1) ≠ 0 := ne_of_gt (hg_pos (M - 1) (by omega))
        field_simp [hga_ne, ne_of_gt hzk]
        exact le_rfl
    · -- Left boundary k = 0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      simp only [if_neg hk0, if_pos (show 0 < M by omega), ub, add_zero, sub_zero]
      have hg0_ne : g 0 ≠ 0 := ne_of_gt (hg_pos 0 (by omega))
      field_simp [hg0_ne, ne_of_gt hzk]
      exact le_rfl
  -- Sum vertex bounds and regroup by edge index j ∈ range M
  have hsum_regroup :
      (∑ k ∈ Finset.range (M + 1),
        ((if k < M then (u k) ^ 2 / g k * ((g k - (if 0 < k then g (k - 1) else 0)) / z k) else 0) +
         (if 0 < k then (u (k - 1)) ^ 2 / g (k - 1) * ((g (k - 1) - g k) / z k) else 0))) =
      ∑ j ∈ Finset.range M,
        (u j) ^ 2 / w j *
          ((w j / g j) * ((g j - (if 0 < j then g (j - 1) else 0)) / z j +
                          (g j - (if j + 1 < M then g (j + 1) else 0)) / z (j + 1))) := by
    rw [Finset.sum_add_distrib]
    have hA : (∑ k ∈ Finset.range (M + 1),
        if k < M then (u k) ^ 2 / g k * ((g k - (if 0 < k then g (k - 1) else 0)) / z k) else 0) =
        ∑ j ∈ Finset.range M, (u j) ^ 2 / g j * ((g j - (if 0 < j then g (j - 1) else 0)) / z j) := by
      rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
      apply Finset.sum_congr rfl; intro j hj; rw [if_pos (Finset.mem_range.mp hj)]
    have hB : (∑ k ∈ Finset.range (M + 1),
        if 0 < k then (u (k - 1)) ^ 2 / g (k - 1) * ((g (k - 1) - g k) / z k) else 0) =
        ∑ j ∈ Finset.range M, (u j) ^ 2 / g j * ((g j - (if j + 1 < M then g (j + 1) else 0)) / z (j + 1)) := by
      rw [Finset.sum_range_succ', if_neg (by omega), add_zero]
      apply Finset.sum_congr rfl; intro j _
      rw [if_pos (Nat.succ_pos j), Nat.add_sub_cancel]
      have hg_eq : g (j + 1) = if j + 1 < M then g (j + 1) else 0 := by
        split_ifs with hh
        · rfl
        · dsimp [g]; exact if_neg hh
      exact congrArg (fun x => (u j) ^ 2 / g j * ((g j - x) / z (j + 1))) hg_eq
    rw [hA, hB, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hwj_ne : w j ≠ 0 := ne_of_gt (lt_min (hz j (by omega)) (hz (j + 1) (by omega)))
    have hgj_ne : g j ≠ 0 := ne_of_gt (hg_pos j hjM)
    field_simp [hwj_ne, hgj_ne]
  calc
    (Real.sin θ) ^ 2 * (∑ j ∈ Finset.range M, (u j) ^ 2 / w j)
        = ∑ j ∈ Finset.range M, (u j) ^ 2 / w j * (Real.sin θ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ ∑ j ∈ Finset.range M, (u j) ^ 2 / w j *
          ((w j / g j) * ((g j - (if 0 < j then g (j - 1) else 0)) / z j +
                          (g j - (if j + 1 < M then g (j + 1) else 0)) / z (j + 1))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      have hwj : 0 < w j := lt_min (hz j (by omega)) (hz (j + 1) (by omega))
      exact mul_le_mul_of_nonneg_left (picone_edge_ratio_ge z M hM hz hlc j hjM) (by positivity)
    _ = ∑ k ∈ Finset.range (M + 1),
          ((if k < M then (u k) ^ 2 / g k * ((g k - (if 0 < k then g (k - 1) else 0)) / z k) else 0) +
           (if 0 < k then (u (k - 1)) ^ 2 / g (k - 1) * ((g (k - 1) - g k) / z k) else 0)) := hsum_regroup.symm
    _ ≤ _ := Finset.sum_le_sum hvertex

/-! ## Step 3: Exact Hardy–Poincaré duality for strictly positive log-concave sequences -/

theorem hardy_picone_path_variance_pos (z H : ℕ → ℝ) (M : ℕ) (hM : 2 ≤ M)
    (hz : ∀ k ≤ M, 0 < z k)
    (hlc : ∀ k, k + 2 ≤ M → z k * z (k + 2) ≤ (z (k + 1)) ^ 2) :
    variance (fun j : Fin (M + 1) => z j.val) (fun j => H j.val) ≤
      (1 / (Real.sin (Real.pi / ((M : ℝ) + 1))) ^ 2) * pathEnergy z H M := by
  set μ : ℝ := mean (fun j : Fin (M + 1) => z j.val) (fun j => H j.val)
  let h : ℕ → ℝ := fun k => H k - μ
  let w : ℕ → ℝ := fun j => min (z j) (z (j + 1))
  let u : ℕ → ℝ := fun j => -(∑ k ∈ Finset.range (j + 1), z k * h k)
  let ub : ℕ → ℝ := fun k => if k < M then u k else 0
  have hZ_pos : 0 < ∑ k ∈ Finset.range (M + 1), z k :=
    Finset.sum_pos (fun k hk => hz k (by have := Finset.mem_range.mp hk; omega))
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hmean0 : (∑ k ∈ Finset.range (M + 1), z k * h k) = 0 := by
    have hZ_eq : (∑ j : Fin (M + 1), z j.val) = ∑ k ∈ Finset.range (M + 1), z k :=
      Fin.sum_univ_eq_sum_range z (M + 1)
    have hM1_eq : (∑ j : Fin (M + 1), z j.val * H j.val) = ∑ k ∈ Finset.range (M + 1), z k * H k :=
      Fin.sum_univ_eq_sum_range (fun k => z k * H k) (M + 1)
    have hμ_eq : μ * (∑ k ∈ Finset.range (M + 1), z k) = ∑ k ∈ Finset.range (M + 1), z k * H k := by
      dsimp [μ, mean]; rw [hZ_eq, hM1_eq, div_mul_cancel₀ _ (ne_of_gt hZ_pos)]
    have hsub : (∑ k ∈ Finset.range (M + 1), z k * h k) =
        (∑ k ∈ Finset.range (M + 1), z k * H k) - μ * (∑ k ∈ Finset.range (M + 1), z k) := by
      dsimp [h]
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro k _; ring
    linarith
  have hdiff_u : ∀ k ∈ Finset.range (M + 1),
      ub k - (if 0 < k then u (k - 1) else 0) = -(z k * h k) := by
    intro k hk
    have hkM : k ≤ M := by have := Finset.mem_range.mp hk; omega
    by_cases hk0 : 0 < k
    · by_cases hkl : k < M
      · simp only [ub, if_pos hkl, if_pos hk0, u]
        have hk_eq : k + 1 = (k - 1 + 1) + 1 := by omega
        rw [hk_eq, Finset.sum_range_succ, show k - 1 + 1 = k by omega]; ring
      · have hk_eq : k = M := by omega
        subst k
        simp only [ub, show ¬ M < M by omega, if_neg hkl, if_pos hk0, u, zero_sub, neg_neg]
        have := Finset.sum_range_succ (fun r => z r * h r) M
        rw [show M - 1 + 1 = M by omega]
        linarith
    · have hk_eq : k = 0 := by omega
      subst hk_eq
      simp only [ub, if_pos (show 0 < M by omega), if_neg hk0, sub_zero, u,
        zero_add, Finset.sum_range_one]
  set V : ℝ := variance (fun j : Fin (M + 1) => z j.val) (fun j => H j.val)
  set E : ℝ := pathEnergy z H M
  have hV_eq : V = ∑ k ∈ Finset.range (M + 1), z k * (h k) ^ 2 := by
    dsimp [V, variance, h]; exact Fin.sum_univ_eq_sum_range (fun k => z k * (H k - μ) ^ 2) (M + 1)
  have hV_nonneg : 0 ≤ V := by
    rw [hV_eq]; exact Finset.sum_nonneg (fun k hk =>
      mul_nonneg (hz k (by have := Finset.mem_range.mp hk; omega)).le (sq_nonneg _))
  have hE_nonneg : 0 ≤ E := pathEnergy_nonneg z H M (fun k hk => (hz k hk).le)
  have hhardy_rhs : (∑ k ∈ Finset.range (M + 1),
      (ub k - (if 0 < k then u (k - 1) else 0)) ^ 2 / z k) = V := by
    rw [hV_eq]
    apply Finset.sum_congr rfl
    intro k hk
    have hzk : z k ≠ 0 := ne_of_gt (hz k (by have := Finset.mem_range.mp hk; omega))
    rw [hdiff_u k hk]; field_simp [hzk]
  -- Abel summation: V = ∑ j ∈ range M, u j * (H (j+1) - H j)
  have habel : V = ∑ j ∈ Finset.range M, u j * (H (j + 1) - H j) := by
    have hstep1 : V = ∑ k ∈ Finset.range (M + 1), h k * ((if 0 < k then u (k - 1) else 0) - ub k) := by
      rw [hV_eq]
      apply Finset.sum_congr rfl
      intro k hk
      have hd := hdiff_u k hk
      have : (if 0 < k then u (k - 1) else 0) - ub k = z k * h k := by linarith
      rw [this]; ring
    rw [hstep1]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ k ∈ Finset.range (M + 1), h k * (if 0 < k then u (k - 1) else 0)) =
        ∑ j ∈ Finset.range M, u j * h (j + 1) := by
      rw [Finset.sum_range_succ', if_neg (by omega), mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro j _
      rw [if_pos (Nat.succ_pos j), Nat.add_sub_cancel]; ring
    have h2 : (∑ k ∈ Finset.range (M + 1), h k * ub k) = ∑ j ∈ Finset.range M, u j * h j := by
      rw [Finset.sum_range_succ]
      have hMnot : ¬ M < M := Nat.lt_irrefl M
      simp only [ub, hMnot, ↓reduceIte, mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      rw [if_pos (Finset.mem_range.mp hj)]; ring
    rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr (s₁ := Finset.range M) (s₂ := Finset.range M)
      (f := fun j => u j * h (j + 1) - u j * h j)
      (g := fun j => u j * H (j + 1) - u j * H j)
      rfl (fun j _ => by dsimp only [h]; ring)
  -- Cauchy–Schwarz
  have hcs : V ≤ Real.sqrt (∑ j ∈ Finset.range M, (u j) ^ 2 / w j) * Real.sqrt E := by
    have hw_pos : ∀ j ∈ Finset.range M, 0 < w j := fun j hj =>
      lt_min (hz j (by have := Finset.mem_range.mp hj; omega))
        (hz (j + 1) (by have := Finset.mem_range.mp hj; omega))
    have hprod : ∀ j ∈ Finset.range M,
        u j * (H (j + 1) - H j) =
          (u j / Real.sqrt (w j)) * (Real.sqrt (w j) * (H (j + 1) - H j)) := by
      intro j hj
      have hsw : Real.sqrt (w j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hw_pos j hj))
      field_simp [hsw]
    have hA : (∑ j ∈ Finset.range M, (u j / Real.sqrt (w j)) ^ 2) =
        ∑ j ∈ Finset.range M, (u j) ^ 2 / w j := by
      apply Finset.sum_congr rfl; intro j hj
      rw [div_pow, Real.sq_sqrt (hw_pos j hj).le]
    have hB : (∑ j ∈ Finset.range M, (Real.sqrt (w j) * (H (j + 1) - H j)) ^ 2) = E := by
      dsimp [E, pathEnergy]
      apply Finset.sum_congr rfl; intro j hj
      rw [mul_pow, Real.sq_sqrt (hw_pos j hj).le]; ring
    rw [habel, Finset.sum_congr rfl hprod]
    simpa only [hA, hB] using
      Real.sum_mul_le_sqrt_mul_sqrt (Finset.range M)
        (fun j => u j / Real.sqrt (w j))
        (fun j => Real.sqrt (w j) * (H (j + 1) - H j))
  -- Combine with discrete_hardy_picone
  set θ : ℝ := Real.pi / ((M : ℝ) + 1)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < M + 1 by omega))
  have hsin_pos : 0 < (Real.sin θ) ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hhardy := discrete_hardy_picone z u M hM hz hlc
  dsimp only at hhardy
  rw [hhardy_rhs] at hhardy
  have hsq : V ^ 2 ≤ (∑ j ∈ Finset.range M, (u j) ^ 2 / w j) * E := by
    have h1 := mul_le_mul hcs hcs hV_nonneg (hV_nonneg.trans hcs)
    have hU_nonneg : 0 ≤ ∑ j ∈ Finset.range M, (u j) ^ 2 / w j :=
      Finset.sum_nonneg (fun j hj => div_nonneg (sq_nonneg _)
        (lt_min (hz j (by have := Finset.mem_range.mp hj; omega))
          (hz (j + 1) (by have := Finset.mem_range.mp hj; omega))).le)
    rw [← sq] at h1
    have hrhs : (Real.sqrt (∑ j ∈ Finset.range M, (u j) ^ 2 / w j) * Real.sqrt E) *
        (Real.sqrt (∑ j ∈ Finset.range M, (u j) ^ 2 / w j) * Real.sqrt E) =
        (∑ j ∈ Finset.range M, (u j) ^ 2 / w j) * E := by
      have hsr1 := Real.sq_sqrt hU_nonneg
      have hsr2 := Real.sq_sqrt hE_nonneg
      nlinarith
    linarith
  have hkey : (Real.sin θ) ^ 2 * V ^ 2 ≤ V * E := by
    calc
      (Real.sin θ) ^ 2 * V ^ 2
          ≤ (Real.sin θ) ^ 2 * ((∑ j ∈ Finset.range M, (u j) ^ 2 / w j) * E) :=
        mul_le_mul_of_nonneg_left hsq hsin_pos.le
      _ = ((Real.sin θ) ^ 2 * (∑ j ∈ Finset.range M, (u j) ^ 2 / w j)) * E := by ring
      _ ≤ V * E := mul_le_mul_of_nonneg_right hhardy hE_nonneg
  by_cases hV0 : V = 0
  · rw [hV0]; exact mul_nonneg (by positivity) hE_nonneg
  · have hVpos : 0 < V := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
    have hlin : (Real.sin θ) ^ 2 * V ≤ E := by
      have : V * ((Real.sin θ) ^ 2 * V) ≤ V * E := by linarith
      exact le_of_mul_le_mul_left this hVpos
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hsin_pos).mpr (by linarith)

/-! ## Step 4: Support reduction to arbitrary nonnegative no-valley log-concave sequences -/

theorem logConcave_path_variance_pi_bound (z H : ℕ → ℝ) (U : ℕ) (hU : 2 ≤ U)
    (hz : ∀ j ≤ U, 0 ≤ z j)
    (hmin : ∀ a j b, a ≤ j → j ≤ b → b ≤ U → min (z a) (z b) ≤ z j)
    (hlc : ∀ k, k + 2 ≤ U → z k * z (k + 2) ≤ (z (k + 1)) ^ 2) :
    variance (fun j : Fin (U + 1) => z j.val) (fun j => H j.val) ≤
      ((1013211837 : ℝ) / 10000000000 * ((U : ℝ) + 1) ^ 2 + 1 / 2) * pathEnergy z H U := by
  set C : ℝ := (1013211837 : ℝ) / 10000000000 * ((U : ℝ) + 1) ^ 2 + 1 / 2
  have hC_ge1 : 1 ≤ C := by
    have hU2 : (2 : ℝ) ≤ U := by exact_mod_cast hU
    dsimp [C]; nlinarith
  have hE_nonneg : 0 ≤ pathEnergy z H U := pathEnergy_nonneg z H U hz
  let S : Finset ℕ := (Finset.range (U + 1)).filter (fun k => 0 < z k)
  by_cases hS : S.Nonempty
  · let A : ℕ := S.min' hS
    let B : ℕ := S.max' hS
    have hA_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hB_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hAU : A ≤ U := by have := Finset.mem_range.mp hA_mem.1; omega
    have hBU : B ≤ U := by have := Finset.mem_range.mp hB_mem.1; omega
    have hAB : A ≤ B := Finset.min'_le S B (Finset.max'_mem S hS)
    let M : ℕ := B - A
    let z' : ℕ → ℝ := fun i => z (A + i)
    let H' : ℕ → ℝ := fun i => H (A + i)
    have hz'_pos : ∀ i ≤ M, 0 < z' i := by
      intro i hi
      dsimp [z']
      have hm := hmin A (A + i) B (by omega) (by omega) hBU
      exact lt_of_lt_of_le (lt_min hA_mem.2 hB_mem.2) hm
    have hlc' : ∀ k, k + 2 ≤ M → z' k * z' (k + 2) ≤ (z' (k + 1)) ^ 2 := by
      intro k hk
      dsimp [z']
      have h := hlc (A + k) (by omega)
      simpa only [show A + (k + 2) = A + k + 2 by omega,
        show A + (k + 1) = A + k + 1 by omega] using h
    have hzero_out : ∀ k ≤ U, k < A ∨ B < k → z k = 0 := by
      intro k hk hko
      by_contra hne
      have hpos : 0 < z k := lt_of_le_of_ne (hz k hk) (Ne.symm hne)
      have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos⟩
      rcases hko with hlt | hgt
      · exact not_lt.mpr (Finset.min'_le S k hmem) hlt
      · exact not_lt.mpr (Finset.le_max' S k hmem) hgt
    have hsum_restrict : ∀ f : ℕ → ℝ,
        (∑ k ∈ Finset.range (U + 1), z k * f k) = ∑ i ∈ Finset.range (M + 1), z' i * f (A + i) := by
      intro f
      have hfilt : (∑ k ∈ Finset.range (U + 1), z k * f k) =
          ∑ k ∈ Finset.Ico A (B + 1), z k * f k := by
        symm
        apply Finset.sum_subset
        · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
        · intro k hk hnot
          simp only [Finset.mem_Ico, not_and, not_lt] at hnot
          have hkU : k ≤ U := by have := Finset.mem_range.mp hk; omega
          have hko : k < A ∨ B < k := by
            by_cases h : A ≤ k
            · exact Or.inr (by have := hnot h; omega)
            · exact Or.inl (by omega)
          rw [hzero_out k hkU hko, zero_mul]
      rw [hfilt]
      symm
      rw [← Finset.sum_image (f := fun k => z k * f k) (g := fun i => A + i)
        (fun _ _ _ _ h => Nat.add_left_cancel h)]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro ⟨h1, h2⟩; exact ⟨k - A, by omega, by omega⟩
    have hvar_eq : variance (fun j : Fin (U + 1) => z j.val) (fun j => H j.val) =
        variance (fun i : Fin (M + 1) => z' i.val) (fun i => H' i.val) := by
      unfold variance mean
      have hZ := hsum_restrict (fun _ => 1)
      simp only [mul_one] at hZ
      have hM1 := hsum_restrict H
      have hZ' : (∑ j : Fin (U + 1), z j.val) = ∑ i : Fin (M + 1), z' i.val := by
        rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]; exact hZ
      have hM1' : (∑ j : Fin (U + 1), z j.val * H j.val) = ∑ i : Fin (M + 1), z' i.val * H' i.val := by
        rw [Fin.sum_univ_eq_sum_range (fun k => z k * H k),
            Fin.sum_univ_eq_sum_range (fun i => z' i * H' i)]; exact hM1
      rw [hZ', hM1']
      set μ' : ℝ := (∑ i : Fin (M + 1), z' i.val * H' i.val) / (∑ i : Fin (M + 1), z' i.val)
      rw [Fin.sum_univ_eq_sum_range (fun k => z k * (H k - μ') ^ 2),
          Fin.sum_univ_eq_sum_range (fun i => z' i * (H' i - μ') ^ 2)]
      exact hsum_restrict (fun k => (H k - μ') ^ 2)
    have hen_le : pathEnergy z' H' M ≤ pathEnergy z H U := by
      unfold pathEnergy
      have hterm : (∑ j ∈ Finset.range M, min (z' j) (z' (j + 1)) * (H' j - H' (j + 1)) ^ 2) =
          ∑ j ∈ Finset.range M, min (z (A + j)) (z (A + j + 1)) * (H (A + j) - H (A + j + 1)) ^ 2 := by
        apply Finset.sum_congr rfl; intro j _
        dsimp only [z', H']
        rw [show A + (j + 1) = A + j + 1 by omega]
      rw [hterm, ← Finset.sum_image (f := fun j => min (z j) (z (j + 1)) * (H j - H (j + 1)) ^ 2)
        (g := fun i => A + i) (fun _ _ _ _ h => Nat.add_left_cancel h)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hiM := Finset.mem_range.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro j hj _
        have hjU := Finset.mem_range.mp hj
        exact mul_nonneg (le_min (hz j (by omega)) (hz (j + 1) (by omega))) (sq_nonneg _)
    rw [hvar_eq]
    by_cases hM0 : M = 0
    · have hv0 : variance (fun i : Fin (M + 1) => z' i.val) (fun i => H' i.val) = 0 := by
        unfold variance mean
        have hsum_z : (∑ i : Fin (M + 1), z' i.val) = z' 0 := by
          rw [Fin.sum_univ_eq_sum_range, hM0, Finset.sum_range_one]
        have hsum_zH : (∑ i : Fin (M + 1), z' i.val * H' i.val) = z' 0 * H' 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => z' k * H' k), hM0, Finset.sum_range_one]
        rw [hsum_z, hsum_zH, Fin.sum_univ_eq_sum_range (fun k => z' k * (H' k - z' 0 * H' 0 / z' 0) ^ 2), hM0, Finset.sum_range_one]
        have hz0 : z' 0 ≠ 0 := ne_of_gt (hz'_pos 0 (Nat.zero_le _))
        field_simp [hz0]; ring
      rw [hv0]; exact mul_nonneg (by linarith) hE_nonneg
    · by_cases hM1 : M = 1
      · have hvar1 : variance (fun i : Fin (M + 1) => z' i.val) (fun i => H' i.val) ≤ pathEnergy z' H' M := by
          unfold variance mean pathEnergy
          have hsum_z : (∑ i : Fin (M + 1), z' i.val) = z' 0 + z' 1 := by
            rw [Fin.sum_univ_eq_sum_range, hM1, Finset.sum_range_succ, Finset.sum_range_one]
          have hsum_zH : (∑ i : Fin (M + 1), z' i.val * H' i.val) = z' 0 * H' 0 + z' 1 * H' 1 := by
            rw [Fin.sum_univ_eq_sum_range (fun k => z' k * H' k), hM1, Finset.sum_range_succ, Finset.sum_range_one]
          rw [hsum_z, hsum_zH, Fin.sum_univ_eq_sum_range (fun k => z' k * (H' k - (z' 0 * H' 0 + z' 1 * H' 1) / (z' 0 + z' 1)) ^ 2), hM1, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
          have ha : 0 < z' 0 := hz'_pos 0 (by omega)
          have hb : 0 < z' 1 := hz'_pos 1 (by omega)
          have hab : 0 < z' 0 + z' 1 := add_pos ha hb
          have hid : z' 0 * (H' 0 - (z' 0 * H' 0 + z' 1 * H' 1) / (z' 0 + z' 1)) ^ 2 +
              z' 1 * (H' 1 - (z' 0 * H' 0 + z' 1 * H' 1) / (z' 0 + z' 1)) ^ 2 =
              (z' 0 * z' 1 / (z' 0 + z' 1)) * (H' 0 - H' 1) ^ 2 := by
            field_simp [ne_of_gt hab]; ring
          rw [hid]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [div_le_iff₀ hab]
          rcases le_total (z' 0) (z' 1) with hle | hge
          · rw [min_eq_left hle]; nlinarith
          · rw [min_eq_right hge]; nlinarith
        calc
          _ ≤ 1 * pathEnergy z' H' M := by linarith
          _ ≤ C * pathEnergy z H U := mul_le_mul hC_ge1 hen_le (pathEnergy_nonneg z' H' M (fun i hi => (hz'_pos i hi).le)) (by linarith)
      · have hM2 : 2 ≤ M := by omega
        have hp := hardy_picone_path_variance_pos z' H' M hM2 hz'_pos hlc'
        have hsin_mono : Real.sin (Real.pi / ((U : ℝ) + 1)) ≤ Real.sin (Real.pi / ((M : ℝ) + 1)) := by
          have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
          have hU1_pos : (0 : ℝ) < (U : ℝ) + 1 := by positivity
          have hM_le_U : (M : ℝ) + 1 ≤ (U : ℝ) + 1 := by exact_mod_cast (show M + 1 ≤ U + 1 by omega)
          have hM_ge3 : (3 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (show 3 ≤ M + 1 by omega)
          apply Real.strictMonoOn_sin.monotoneOn
          · constructor
            · have : 0 < Real.pi / ((U : ℝ) + 1) := div_pos Real.pi_pos hU1_pos
              linarith [Real.pi_pos]
            · calc
                Real.pi / ((U : ℝ) + 1) ≤ Real.pi / ((M : ℝ) + 1) :=
                  div_le_div_of_nonneg_left Real.pi_pos.le hM1_pos hM_le_U
                _ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
          · constructor
            · have : 0 < Real.pi / ((M : ℝ) + 1) := div_pos Real.pi_pos hM1_pos
              linarith [Real.pi_pos]
            · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
          · exact div_le_div_of_nonneg_left Real.pi_pos.le hM1_pos hM_le_U
        have hsinU_pos : 0 < Real.sin (Real.pi / ((U : ℝ) + 1)) :=
          Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
            (div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < U + 1 by omega)))
        have hcoef : 1 / (Real.sin (Real.pi / ((M : ℝ) + 1))) ^ 2 ≤ C := by
          calc
            1 / (Real.sin (Real.pi / ((M : ℝ) + 1))) ^ 2
                ≤ 1 / (Real.sin (Real.pi / ((U : ℝ) + 1))) ^ 2 :=
              one_div_le_one_div_of_le (sq_pos_of_pos hsinU_pos) (by nlinarith [hsinU_pos, hsin_mono])
            _ ≤ C := by
              have h := inv_sin_sq_le_rat (U + 1) (by omega)
              simpa only [Nat.cast_add, Nat.cast_one, C] using h
        calc
          _ ≤ (1 / (Real.sin (Real.pi / ((M : ℝ) + 1))) ^ 2) * pathEnergy z' H' M := hp
          _ ≤ C * pathEnergy z H U :=
            mul_le_mul hcoef hen_le (pathEnergy_nonneg z' H' M (fun i hi => (hz'_pos i hi).le)) (by linarith)
  · -- Empty positive support: all weights vanish
    have hzero : ∀ j : Fin (U + 1), z j.val = 0 := by
      intro j
      by_contra hne
      have hpos : 0 < z j.val := lt_of_le_of_ne (hz j.val (by omega)) (Ne.symm hne)
      exact hS ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, hpos⟩⟩
    have hv0 : variance (fun j : Fin (U + 1) => z j.val) (fun j => H j.val) = 0 := by
      unfold variance
      exact Finset.sum_eq_zero (fun j _ => by simp [hzero j])
    rw [hv0]
    exact mul_nonneg (by linarith) hE_nonneg

end Breakthrough.HardyPiconePathVariance
