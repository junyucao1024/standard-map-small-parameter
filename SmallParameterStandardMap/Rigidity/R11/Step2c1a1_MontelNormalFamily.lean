module

public import SmallParameterStandardMap.Rigidity.R11.Step2b2b_CompensatedPoly4
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1a1): Power-Series Montel Theorem on a Complex Disk

Exports:
- `cauchy_coeff_bound_and_series`: Cauchy coefficient bounds and Taylor series on `ball 0 r₁`.
- `holo_normal_family_subseq_C`: power-series Montel theorem for uniformly bounded holomorphic
  sequences `f_n : ℂ → ℂ` on `ball 0 r`.
- `holo_normal_family_subseq_C2`: power-series Montel theorem for `f_n : ℂ → ℂ × ℂ` on `ball 0 r`.
- `analyticOnNhd_real_of_holo_C` and `analyticOnNhd_real_of_holo_C2`: real restriction of a
  holomorphic map on `ball 0 r` is real-analytic on `Ioo (-r) r`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R23

/-- Cauchy coefficient bound: if `f : ℂ → E` is holomorphic on `ball 0 r` with `‖f ζ‖ ≤ M`,
then for `0 < r₁ < r`, `‖(m! : ℂ)⁻¹ • iteratedDeriv m f 0‖ ≤ M / r₁ ^ m` and `f w` equals
its power series on `ball 0 r₁`. -/
lemma cauchy_coeff_bound_and_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {r r₁ M : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ < r)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) r))
    (hbd : ∀ ζ ∈ ball (0 : ℂ) r, ‖f ζ‖ ≤ M) :
    (∀ m : ℕ, ‖((m.factorial : ℂ)⁻¹) • iteratedDeriv m f 0‖ ≤ M / r₁ ^ m) ∧
    (∀ w ∈ ball (0 : ℂ) r₁,
      HasSum (fun m : ℕ => (w ^ m) • (((m.factorial : ℂ)⁻¹) • iteratedDeriv m f 0)) (f w)) := by
  have hcb_sub : closedBall (0 : ℂ) r₁ ⊆ ball (0 : ℂ) r := closedBall_subset_ball hrr
  have hdiff_cb : DifferentiableOn ℂ f (closedBall (0 : ℂ) r₁) := hf.mono hcb_sub
  refine ⟨fun m => ?_, fun w hw => ?_⟩
  · have hci := hdiff_cb.circleIntegral_one_div_sub_center_pow_smul hr₁ m
    have hnorm_ci : ‖∮ z in C((0 : ℂ), r₁), (1 / (z - 0) ^ (m + 1)) • f z‖ ≤
        2 * Real.pi * r₁ * (M / r₁ ^ (m + 1)) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr₁.le fun z hz => ?_
      have hzn : ‖z‖ = r₁ := by simpa [mem_sphere_zero_iff_norm] using hz
      have hzb : z ∈ ball (0 : ℂ) r := hcb_sub (sphere_subset_closedBall hz)
      rw [sub_zero, norm_smul, one_div, norm_inv, norm_pow, hzn]
      calc (r₁ ^ (m + 1))⁻¹ * ‖f z‖ ≤ (r₁ ^ (m + 1))⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hbd z hzb) (by positivity)
        _ = M / r₁ ^ (m + 1) := by ring
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hci, norm_smul, norm_div, norm_mul, norm_mul, h2,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_natCast] at hnorm_ci
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : (2 * Real.pi) * ((m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m f 0‖) ≤
        (2 * Real.pi) * (M / r₁ ^ m) := by
      have hpow : r₁ * (M / r₁ ^ (m + 1)) = M / r₁ ^ m := by
        rw [pow_succ]; field_simp [hr₁.ne']
      calc (2 * Real.pi) * ((m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m f 0‖)
          = 2 * Real.pi / (m.factorial : ℝ) * ‖iteratedDeriv m f 0‖ := by ring
        _ ≤ 2 * Real.pi * r₁ * (M / r₁ ^ (m + 1)) := hnorm_ci
        _ = (2 * Real.pi) * (M / r₁ ^ m) := by rw [mul_assoc, hpow]
    exact le_of_mul_le_mul_left h1 h2pi_pos
  · let r₁_nn : ℝ≥0 := ⟨r₁, hr₁.le⟩
    have hfps := hdiff_cb.hasFPowerSeriesOnBall (R := r₁_nn) (show (0 : ℝ≥0) < r₁_nn from hr₁)
    have hwb : w ∈ Metric.eball (0 : ℂ) (r₁_nn : ℝ≥0∞) := by
      have hr1_eq : (r₁_nn : ℝ≥0∞) = ENNReal.ofReal r₁ := (ENNReal.ofReal_eq_coe_nnreal hr₁.le).symm
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, hr1_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₁).mpr (mem_ball_zero_iff.mp hw)
    have hs := hfps.hasSum hwb
    rw [zero_add] at hs
    refine hs.congr_fun fun m => ?_
    have hfac := hfps.factorial_smul (1 : ℂ) m
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfac
    have hcoeff : cauchyPowerSeries f 0 r₁_nn m (fun _ => (1 : ℂ)) =
        ((m.factorial : ℂ)⁻¹) • iteratedDeriv m f 0 := by
      rw [← hfac, ← Nat.cast_smul_eq_nsmul ℂ,
        inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
    have hhom : cauchyPowerSeries f 0 r₁_nn m (fun _ => w) =
        w ^ m • cauchyPowerSeries f 0 r₁_nn m (fun _ => (1 : ℂ)) := by
      simpa only [Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_one] using
        (cauchyPowerSeries f 0 r₁_nn m).map_smul_univ (fun _ : Fin m => w) (fun _ => (1 : ℂ))
    rw [hhom, hcoeff]

/-- Power-series Montel theorem for `ℂ → ℂ`: a uniformly bounded sequence of holomorphic maps
`f_n : ℂ → ℂ` on `ball 0 r` admits a strictly increasing subsequence converging uniformly on
`closedBall 0 (r / 2)` together with all derivatives at `0` to a holomorphic map on
`ball 0 (3 * r / 4)`. -/
theorem holo_normal_family_subseq_C
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (f : ℕ → ℂ → ℂ)
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) r))
    (hbd : ∀ n, ∀ ζ ∈ ball (0 : ℂ) r, ‖f n ζ‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (f_lim : ℂ → ℂ),
      StrictMono φ ∧
      DifferentiableOn ℂ f_lim (ball (0 : ℂ) (3 * r / 4)) ∧
      (∀ k : ℕ, Tendsto (fun n => iteratedDeriv k (f (φ n)) 0) atTop (𝓝 (iteratedDeriv k f_lim 0))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) (r / 2), ‖f (φ n) w - f_lim w‖ < ε) := by
  let r₁ : ℝ := 3 * r / 4
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hrr : r₁ < r := by dsimp [r₁]; linarith
  let c : ℕ → ℕ → ℂ := fun n m => ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (f n) 0
  have hc_bd : ∀ n m, ‖c n m‖ ≤ M / r₁ ^ m := fun n m => by
    simpa [c, smul_eq_mul] using (cauchy_coeff_bound_and_series hr₁ hrr (hdiff n) (hbd n)).1 m
  have hser : ∀ n, ∀ w ∈ ball (0 : ℂ) r₁, HasSum (fun m => w ^ m * c n m) (f n w) := fun n w hw => by
    simpa [c, smul_eq_mul] using (cauchy_coeff_bound_and_series hr₁ hrr (hdiff n) (hbd n)).2 w hw
  let K : Set (ℕ → ℂ) := Set.pi Set.univ fun m : ℕ => closedBall (0 : ℂ) (M / r₁ ^ m)
  have hK_comp : IsCompact K := isCompact_univ_pi fun m => isCompact_closedBall 0 (M / r₁ ^ m)
  have hc_mem : ∀ n : ℕ, c n ∈ K := fun n m _ => by
    rw [mem_closedBall_zero_iff]; exact hc_bd n m
  obtain ⟨c_lim, hc_lim_mem, φ, hφ_mono, hc_tend⟩ := hK_comp.tendsto_subseq hc_mem
  have hclim_bd : ∀ m : ℕ, ‖c_lim m‖ ≤ M / r₁ ^ m := fun m => by
    simpa [mem_closedBall_zero_iff] using hc_lim_mem m (mem_univ m)
  have hcoord : ∀ m : ℕ, Tendsto (fun n => c (φ n) m) atTop (𝓝 (c_lim m)) := fun m =>
    (continuous_apply m).continuousAt.tendsto.comp hc_tend
  let f_lim : ℂ → ℂ := fun w => ∑' m : ℕ, w ^ m * c_lim m
  have hf_diff : DifferentiableOn ℂ f_lim (ball (0 : ℂ) r₁) := by
    intro w₀ hw₀
    have hw₀_lt : ‖w₀‖ < r₁ := by simpa [mem_ball, dist_zero_right] using hw₀
    obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hw₀_lt
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg w₀) hρ_gt
    have hdiff_ρ : DifferentiableOn ℂ f_lim (ball (0 : ℂ) ρ) := by
      refine differentiableOn_ball_tsum_C hρ_pos
        (h := fun m w => w ^ m * c_lim m) (u := fun m => M * (ρ / r₁) ^ m)
        (fun m => (differentiableOn_id.pow m).mul_const (c_lim m))
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr₁).mpr hρ_lt)).mul_left M)
        (fun m w hw => ?_)
      have hwn : ‖w‖ ≤ ρ := (mem_ball_zero_iff.mp hw).le
      rw [norm_mul, norm_pow]
      have hdiv : ρ ^ m / r₁ ^ m = (ρ / r₁) ^ m := (div_pow ρ r₁ m).symm
      calc ‖w‖ ^ m * ‖c_lim m‖ ≤ ρ ^ m * (M / r₁ ^ m) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwn m) (hclim_bd m) (norm_nonneg _) (by positivity)
        _ = M * (ρ ^ m / r₁ ^ m) := by ring
        _ = M * (ρ / r₁) ^ m := by rw [hdiv]
    exact (hdiff_ρ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hρ_gt))).differentiableWithinAt
  have hrat : (r / 2) / r₁ = 2 / 3 := by dsimp [r₁]; field_simp [hr.ne']; ring
  have hpow_alg : ∀ (a : ℝ) (m : ℕ), (r / 2) ^ m * (a / r₁ ^ m) = a * ((2 : ℝ) / 3) ^ m := fun a m => by
    have h1 : (r / 2) ^ m / r₁ ^ m = ((r / 2) / r₁) ^ m := (div_pow (r / 2) r₁ m).symm
    calc (r / 2) ^ m * (a / r₁ ^ m) = a * ((r / 2) ^ m / r₁ ^ m) := by ring
      _ = a * ((r / 2) / r₁) ^ m := by rw [h1]
      _ = a * ((2 : ℝ) / 3) ^ m := by rw [hrat]
  have hsum_lim : ∀ w ∈ closedBall (0 : ℂ) (r / 2), HasSum (fun m => w ^ m * c_lim m) (f_lim w) := fun w hw => by
    have hwn : ‖w‖ ≤ r / 2 := mem_closedBall_zero_iff.mp hw
    have hsumm : Summable (fun m : ℕ => w ^ m * c_lim m) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ => M * ((2 : ℝ) / 3) ^ m)
        ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left M) fun m => ?_
      rw [norm_mul, norm_pow]
      calc ‖w‖ ^ m * ‖c_lim m‖ ≤ (r / 2) ^ m * (M / r₁ ^ m) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwn m) (hclim_bd m) (norm_nonneg _) (by positivity)
        _ = M * ((2 : ℝ) / 3) ^ m := hpow_alg M m
    exact hsumm.hasSum
  have hfps_lim : ∀ k : ℕ, iteratedDeriv k f_lim 0 = (k.factorial : ℂ) * c_lim k := fun k => by
    let r2_nn : ℝ≥0 := ⟨r / 2, by positivity⟩
    have hr2_pos : (0 : ℝ≥0) < r2_nn := by change (0 : ℝ) < r / 2; linarith
    let p_lim : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c_lim
    have hfps2 : HasFPowerSeriesOnBall f_lim p_lim 0 (r2_nn : ℝ≥0∞) :=
      { r_le := FormalMultilinearSeries.le_radius_of_bound p_lim M fun m => by
          have hnorm_p : ‖p_lim m‖ ≤ ‖c_lim m‖ := by
            refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
            simp [p_lim, norm_prod, mul_comm]
          have hr2_val : (r2_nn : ℝ) = r / 2 := rfl
          rw [hr2_val]
          calc ‖p_lim m‖ * (r / 2) ^ m ≤ (M / r₁ ^ m) * (r / 2) ^ m :=
                mul_le_mul_of_nonneg_right (hnorm_p.trans (hclim_bd m)) (by positivity)
            _ = (r / 2) ^ m * (M / r₁ ^ m) := mul_comm _ _
            _ = M * ((2 : ℝ) / 3) ^ m := hpow_alg M m
            _ ≤ M := mul_le_of_le_one_right hM (pow_le_one₀ (by positivity) (by norm_num))
        r_pos := ENNReal.coe_pos.2 hr2_pos
        hasSum := fun {w} hw => by
          have hwb : w ∈ closedBall (0 : ℂ) (r / 2) := by
            have hr2_eq : (r2_nn : ℝ≥0∞) = ENNReal.ofReal (r / 2) :=
              (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
            rw [mem_closedBall_zero_iff]
            rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, hr2_eq] at hw
            have hlt := (ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < r / 2 by linarith)).mp hw
            exact hlt.le
          rw [zero_add]
          exact (hsum_lim w hwb).congr_fun fun m => by
            simp [p_lim, Finset.prod_const] }
    have hfac := hfps2.factorial_smul (1 : ℂ) k
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfac
    simpa [p_lim, FormalMultilinearSeries.ofScalars_apply_eq, nsmul_eq_mul] using hfac.symm
  refine ⟨φ, f_lim, hφ_mono, hf_diff, fun k => ?_, fun ε hε => ?_⟩
  · rw [hfps_lim k]
    have h1 := (hcoord k).const_mul (k.factorial : ℂ)
    exact h1.congr fun n => by
      dsimp only [c]
      rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  · have hbound_dom : ∀ (n m : ℕ), ‖c (φ n) m - c_lim m‖ * (r / 2) ^ m ≤ 2 * M * ((2 : ℝ) / 3) ^ m := fun n m => by
      have hc2 : ‖c (φ n) m - c_lim m‖ ≤ 2 * M / r₁ ^ m := by
        calc ‖c (φ n) m - c_lim m‖ ≤ ‖c (φ n) m‖ + ‖c_lim m‖ := norm_sub_le _ _
          _ ≤ M / r₁ ^ m + M / r₁ ^ m := add_le_add (hc_bd (φ n) m) (hclim_bd m)
          _ = 2 * M / r₁ ^ m := by ring
      calc ‖c (φ n) m - c_lim m‖ * (r / 2) ^ m ≤ (2 * M / r₁ ^ m) * (r / 2) ^ m :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = (r / 2) ^ m * (2 * M / r₁ ^ m) := mul_comm _ _
        _ = 2 * M * ((2 : ℝ) / 3) ^ m := hpow_alg (2 * M) m
    have hdom_sum : Summable (fun m : ℕ => 2 * M * ((2 : ℝ) / 3) ^ m) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (2 * M)
    have htend_tail : Tendsto (fun n : ℕ => ∑' m : ℕ, ‖c (φ n) m - c_lim m‖ * (r / 2) ^ m) atTop (𝓝 0) := by
      have h0 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
        (f := fun n m => ‖c (φ n) m - c_lim m‖ * (r / 2) ^ m) (g := fun _ => (0 : ℝ)) hdom_sum
        (fun m => by
          have h := ((hcoord m).sub_const (c_lim m)).norm.mul_const ((r / 2) ^ m)
          simpa [sub_self, norm_zero, zero_mul] using h)
        (Eventually.of_forall fun n m => by rw [Real.norm_of_nonneg (by positivity)]; exact hbound_dom n m)
      simpa [tsum_zero] using h0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_tail ε hε
    filter_upwards [eventually_ge_atTop N] with n hn w hw
    have hn_lt := hN n hn
    have hwn : ‖w‖ ≤ r / 2 := mem_closedBall_zero_iff.mp hw
    have hw_r1 : w ∈ ball (0 : ℂ) r₁ := by
      rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hwn (by dsimp [r₁]; linarith)
    have hsum_fn := hser (φ n) w hw_r1
    have hsum_fl := hsum_lim w hw
    have hsum_sub : HasSum (fun m => w ^ m * (c (φ n) m - c_lim m)) (f (φ n) w - f_lim w) := by
      have h := hsum_fn.sub hsum_fl
      exact h.congr_fun fun m => mul_sub _ _ _
    have hsumm_norm : Summable (fun m => ‖c (φ n) m - c_lim m‖ * (r / 2) ^ m) :=
      Summable.of_nonneg_of_le (fun m => by positivity) (hbound_dom n) hdom_sum
    have hterm_le : ∀ m : ℕ, ‖w ^ m * (c (φ n) m - c_lim m)‖ ≤ ‖c (φ n) m - c_lim m‖ * (r / 2) ^ m := fun m => by
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwn m) (norm_nonneg _)
    have hle : ‖f (φ n) w - f_lim w‖ ≤ ∑' m, ‖c (φ n) m - c_lim m‖ * (r / 2) ^ m := by
      rw [← hsum_sub.tsum_eq]
      have hsumm_w : Summable (fun m => ‖w ^ m * (c (φ n) m - c_lim m)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsumm_norm
      exact (norm_tsum_le_tsum_norm hsumm_w).trans (Summable.tsum_le_tsum hterm_le hsumm_w hsumm_norm)
    have hsum_lt : ∑' m, ‖c (φ n) m - c_lim m‖ * (r / 2) ^ m < ε := by
      have hnn : 0 ≤ ∑' m, ‖c (φ n) m - c_lim m‖ * (r / 2) ^ m := tsum_nonneg fun m => by positivity
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hn_lt
    exact lt_of_le_of_lt hle hsum_lt

private lemma differentiableOn_iteratedDeriv_ball {g : ℂ → ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) r)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k g) (ball (0 : ℂ) r)
  | 0 => hg
  | k + 1 => by
      have h := (differentiableOn_iteratedDeriv_ball hg k).deriv isOpen_ball
      simpa only [iteratedDeriv_succ] using h

private lemma iteratedDeriv_prodMk_of_holo {g1 g2 : ℂ → ℂ} {r : ℝ}
    (hg1 : DifferentiableOn ℂ g1 (ball (0 : ℂ) r))
    (hg2 : DifferentiableOn ℂ g2 (ball (0 : ℂ) r)) :
    ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      iteratedDeriv k (fun w => (g1 w, g2 w)) z = (iteratedDeriv k g1 z, iteratedDeriv k g2 z) := by
  intro k
  induction k with
  | zero => intro z _; rfl
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun w => (g1 w, g2 w)) =ᶠ[𝓝 z]
        fun w => (iteratedDeriv k g1 w, iteratedDeriv k g2 w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hd1 : DifferentiableAt ℂ (iteratedDeriv k g1) z :=
      (differentiableOn_iteratedDeriv_ball hg1 k).differentiableAt (isOpen_ball.mem_nhds hz)
    have hd2 : DifferentiableAt ℂ (iteratedDeriv k g2) z :=
      (differentiableOn_iteratedDeriv_ball hg2 k).differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hd1.hasDerivAt.prodMk hd2.hasDerivAt).deriv

/-- Power-series Montel theorem for `ℂ → ℂ × ℂ`. -/
theorem holo_normal_family_subseq_C2
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (f : ℕ → ℂ → ℂ × ℂ)
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) r))
    (hbd : ∀ n, ∀ ζ ∈ ball (0 : ℂ) r, ‖f n ζ‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (f_lim : ℂ → ℂ × ℂ),
      StrictMono φ ∧
      DifferentiableOn ℂ f_lim (ball (0 : ℂ) (3 * r / 4)) ∧
      (∀ k : ℕ, Tendsto (fun n => iteratedDeriv k (f (φ n)) 0) atTop (𝓝 (iteratedDeriv k f_lim 0))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) (r / 2), ‖f (φ n) w - f_lim w‖ < ε) := by
  have hdiff1 : ∀ n, DifferentiableOn ℂ (fun ζ => (f n ζ).1) (ball (0 : ℂ) r) := fun n =>
    (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn (hdiff n)
  have hdiff2 : ∀ n, DifferentiableOn ℂ (fun ζ => (f n ζ).2) (ball (0 : ℂ) r) := fun n =>
    (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn (hdiff n)
  have hbd1 : ∀ n, ∀ ζ ∈ ball (0 : ℂ) r, ‖(f n ζ).1‖ ≤ M := fun n ζ hζ =>
    (le_max_left _ _).trans (hbd n ζ hζ)
  have hbd2 : ∀ n, ∀ ζ ∈ ball (0 : ℂ) r, ‖(f n ζ).2‖ ≤ M := fun n ζ hζ =>
    (le_max_right _ _).trans (hbd n ζ hζ)
  obtain ⟨φ₁, g1, hφ₁_mono, hg1_diff, hg1_der, hg1_unif⟩ :=
    holo_normal_family_subseq_C hr hM (fun n ζ => (f n ζ).1) hdiff1 hbd1
  obtain ⟨φ₂, g2, hφ₂_mono, hg2_diff, hg2_der, hg2_unif⟩ :=
    holo_normal_family_subseq_C hr hM (fun n ζ => (f (φ₁ n) ζ).2)
      (fun n => hdiff2 (φ₁ n)) (fun n => hbd2 (φ₁ n))
  refine ⟨φ₁ ∘ φ₂, fun ζ => (g1 ζ, g2 ζ), hφ₁_mono.comp hφ₂_mono, hg1_diff.prodMk hg2_diff, ?_, ?_⟩
  · intro k
    have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    have h0r1 : (0 : ℂ) ∈ ball (0 : ℂ) (3 * r / 4) := mem_ball_self (by linarith)
    rw [iteratedDeriv_prodMk_of_holo hg1_diff hg2_diff k 0 h0r1]
    have h1 := (hg1_der k).comp hφ₂_mono.tendsto_atTop
    have h2 := hg2_der k
    exact (h1.prodMk_nhds h2).congr fun n => by
      exact (iteratedDeriv_prodMk_of_holo (hdiff1 (φ₁ (φ₂ n))) (hdiff2 (φ₁ (φ₂ n))) k 0 h0r).symm
  · intro ε hε
    have h1 := hφ₂_mono.tendsto_atTop.eventually (hg1_unif ε hε)
    have h2 := hg2_unif ε hε
    filter_upwards [h1, h2] with n hn1 hn2 w hw
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨hn1 w hw, hn2 w hw⟩

/-- Real restriction of a holomorphic map `F : ℂ → ℂ` is real-analytic on `Ioo (-r) r`. -/
lemma analyticOnNhd_real_of_holo_C {F : ℂ → ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) r)) :
    AnalyticOnNhd ℝ (fun t : ℝ => (F (t : ℂ)).re) (Ioo (-r) r) := by
  intro t₀ ht₀
  have hmem : (t₀ : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ht₀
  have hca : AnalyticAt ℂ F (t₀ : ℂ) := hF.analyticAt (isOpen_ball.mem_nhds hmem)
  have hra : AnalyticAt ℝ (fun t : ℝ => F (t : ℂ)) t₀ :=
    hca.restrictScalars.comp (Complex.ofRealCLM.analyticAt t₀)
  have hre : AnalyticAt ℝ (fun z : ℂ => z.re) (F (t₀ : ℂ)) := Complex.reCLM.analyticAt (F (t₀ : ℂ))
  exact hre.comp_of_eq hra rfl

/-- Real restriction of a holomorphic map `F : ℂ → ℂ × ℂ` is real-analytic on `Ioo (-r) r`. -/
lemma analyticOnNhd_real_of_holo_C2 {F : ℂ → ℂ × ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) r)) :
    AnalyticOnNhd ℝ (fun t : ℝ => ((F (t : ℂ)).1.re, (F (t : ℂ)).2.re)) (Ioo (-r) r) := by
  have h1 : AnalyticOnNhd ℝ (fun t : ℝ => ((F (t : ℂ)).1).re) (Ioo (-r) r) :=
    analyticOnNhd_real_of_holo_C ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hF)
  have h2 : AnalyticOnNhd ℝ (fun t : ℝ => ((F (t : ℂ)).2).re) (Ioo (-r) r) :=
    analyticOnNhd_real_of_holo_C ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hF)
  exact fun t ht => (h1 t ht).prod (h2 t ht)

end SmallParameterStandardMap.Rigidity.R11
