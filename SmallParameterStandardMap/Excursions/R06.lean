module

public import SmallParameterStandardMap.Defs
public import SmallParameterStandardMap.KAM.Strip
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Record `R06` (`062adf3cf486762a`): Relative Analytic Transfer Disks Along Area Segments

Core holomorphic disk, probability tail, and iterative shrinkage estimates from `R06`:
1. Complex Cauchy/Schwarz linear factor estimate on closed disks (reusing
   `SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall`): if `g : ℂ → E` is holomorphic on `closedBall 0 R`
   with `g 0 = 0` and `‖g z‖ ≤ M`, then `‖g z‖ ≤ (2 M / R) ‖z‖` on `closedBall 0 (R / 2)`.
2. Segment step-bound union tail estimate: for `P : StationarySL2Process` and `Q > 0`, choosing
   `c_Q = (Q + 1) / P.tailc + 1`, the failure probability of `max_{0 ≤ i < N} B_i ≤ N^{c_Q}`
   along a segment of length `N ≥ 2` is bounded by `P.tailC * N^{-Q}`.
3. Iterative radius shrinkage schedule `R_s = (M')⁻¹ N^{-10 c_P b} (N^{-A} / 1000)^s` (`b = ⌈√N⌉`):
   after `b` stages, `2 r / M_a ≤ R_b` for `r = exp(-C_P √N log N)` with `C_P` independent of `N ≥ 2`
   and `M_a ≥ 1`, yielding the relative transfer bound `(1 / 10) ‖T_{ij}‖ M_a |ζ| / r ≤ (1 / 10) ‖T_{ij}‖`.
-/

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter Metric
open scoped ENNReal BigOperators Topology

/-! ### 1. Cauchy–Schwarz linear factor bound on complex disks -/

/-- If `g : ℂ → E` is holomorphic on `closedBall 0 R` (`R > 0`) with `g 0 = 0` and `‖g w‖ ≤ M`,
then on `closedBall 0 (R / 2)` its derivative is bounded by `2 M / R` and `‖g z‖ ≤ (2 M / R) * ‖z‖`. -/
theorem holomorphic_closedBall_linear_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (closedBall 0 R))
    (hg0 : g 0 = 0)
    (hM : ∀ w ∈ closedBall 0 R, ‖g w‖ ≤ M) :
    (∀ z ∈ closedBall 0 (R / 2), ‖deriv g z‖ ≤ 2 * M / R) ∧
    (∀ z ∈ closedBall 0 (R / 2), ‖g z‖ ≤ (2 * M / R) * ‖z‖) := by
  have hR2 : 0 < R / 2 := half_pos hR
  have hsub : ∀ z ∈ closedBall (0 : ℂ) (R / 2), closedBall z (R / 2) ⊆ closedBall 0 R := by
    intro z hz w hw
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R / 2 + R / 2 := add_le_add hw hz
      _ = R := add_halves R
  have hderiv : ∀ z ∈ closedBall (0 : ℂ) (R / 2), ‖deriv g z‖ ≤ 2 * M / R := by
    intro z hz
    have hcauchy := SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hg hR2 (hsub z hz)
      (fun w hw => hM w (hsub z hz hw))
    have hrew : M / (R / 2) = 2 * M / R := by ring
    rwa [hrew] at hcauchy
  refine ⟨hderiv, fun z hz => ?_⟩
  have hopen_sub : ball (0 : ℂ) R ⊆ closedBall (0 : ℂ) R := ball_subset_closedBall
  have hdiff_half : ∀ x ∈ closedBall (0 : ℂ) (R / 2), DifferentiableAt ℂ g x := by
    intro x hx
    have hx_ball : x ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]
      rw [mem_closedBall, dist_zero_right] at hx
      linarith
    exact (hg.mono hopen_sub).differentiableAt (isOpen_ball.mem_nhds hx_ball)
  have hmvt := (convex_closedBall (0 : ℂ) (R / 2)).norm_image_sub_le_of_norm_deriv_le
    hdiff_half hderiv (mem_closedBall_self hR2.le) hz
  simpa only [hg0, sub_zero] using hmvt

/-! ### 2. Stationary segment polynomial step-bound tail (`R06` L34) -/

/-- Along an `N`-step stationary segment (`N ≥ 2`), for any `Q > 0` and `c_Q = (Q + 1) / tailc`,
each single-step failure `{stepBound (shift^i ω) > N^{c_Q}}` has outer probability at most
`tailC * N^{-(Q + 1)}` whenever `shift^i` preserves `μ`. -/
theorem stationary_stepBound_power_tail (P : StationarySL2Process)
    {Q : ℝ} (hQ : 0 < Q) {N : ℕ} (hN : 2 ≤ N) :
    let c_Q : ℝ := (Q + 1) / P.tailc
    0 < c_Q ∧
    (P.μ { ω | (N : ℝ) ^ c_Q < P.stepBound ω }).toReal ≤ P.tailC * (N : ℝ) ^ (-(Q + 1)) := by
  let _ : MeasurableSpace P.Ω := P.mΩ
  have _ : IsProbabilityMeasure P.μ := P.isProb
  intro c_Q
  have hc_pos : 0 < P.tailc := P.tail_pos.2
  have hcQ_pos : 0 < c_Q := div_pos (by linarith) hc_pos
  refine ⟨hcQ_pos, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let t : ℝ := c_Q * Real.log (N : ℝ)
  have ht_nn : 0 ≤ t := mul_nonneg hcQ_pos.le (Real.log_nonneg hN_ge1)
  have hsub : { ω | (N : ℝ) ^ c_Q < P.stepBound ω } ⊆
      { ω | t < Real.log (P.stepBound ω) } := by
    intro ω hω
    change (N : ℝ) ^ c_Q < P.stepBound ω at hω
    change t < Real.log (P.stepBound ω)
    have hpow_pos : 0 < (N : ℝ) ^ c_Q := Real.rpow_pos_of_pos hN_pos c_Q
    have hlog := Real.log_lt_log hpow_pos hω
    rwa [Real.log_rpow hN_pos] at hlog
  have hmono : (P.μ { ω | (N : ℝ) ^ c_Q < P.stepBound ω }).toReal ≤
      (P.μ { ω | t < Real.log (P.stepBound ω) }).toReal :=
    ENNReal.toReal_mono (measure_ne_top P.μ _) (measure_mono hsub)
  have htail := P.log_tail t ht_nn
  have hexp_eq : Real.exp (-P.tailc * t) = (N : ℝ) ^ (-(Q + 1)) := by
    have hmul : -P.tailc * t = -(Q + 1) * Real.log (N : ℝ) := by
      dsimp only [t, c_Q]
      field_simp [hc_pos.ne']
    rw [hmul, Real.rpow_def_of_pos hN_pos, mul_comm]
  rw [hexp_eq] at htail
  exact hmono.trans htail

/-! ### 3. Iterative block radius shrinkage schedule (`R06` Sec 2, L60–69) -/

/-- Iterative shrinkage schedule of `R06` (`R_0 = (M')⁻¹ N^{-10 c_P b}`,
`R_s = R_0 (N^{-A} / 1000)^s` for `b = ⌈√N⌉` stages): for `C_P = 30 * c_P + 3 * A + 30`,
every `N ≥ 2` and dyadic bin `M_a ≤ M' < 2 M_a` (`M_a ≥ 1`) satisfies `0 < r ≤ 1`,
`2 r / M_a ≤ R_b`, and the linear transfer error bound `(1/10) ‖T‖ M_a ζ / r ≤ (1/10) ‖T‖`. -/
theorem transfer_disk_shrinkage_schedule {c_P : ℝ} (hc_P : 2 ≤ c_P) {A : ℕ} (hA : 2 ≤ A) :
    let C_P : ℝ := 30 * c_P + 3 * (A : ℝ) + 30
    0 < C_P ∧
    ∀ (N : ℕ), 2 ≤ N →
      let b : ℕ := Nat.ceil (Real.sqrt (N : ℝ))
      let r : ℝ := Real.exp (-C_P * Real.sqrt (N : ℝ) * Real.log (N : ℝ))
      0 < r ∧ r ≤ 1 ∧
      ∀ {M_a M' : ℝ}, 1 ≤ M_a → M_a ≤ M' → M' < 2 * M_a →
        let R_0 : ℝ := (M')⁻¹ * (N : ℝ) ^ (-(10 * c_P * (b : ℝ)))
        let R_b : ℝ := R_0 * ((N : ℝ) ^ (-(A : ℝ)) / 1000) ^ b
        2 * r / M_a ≤ R_b ∧
        ∀ {ζ T_norm : ℝ}, 0 ≤ ζ → ζ ≤ r / M_a → 0 ≤ T_norm →
          (1 / 10 : ℝ) * T_norm * M_a * ζ / r ≤ (1 / 10 : ℝ) * T_norm := by
  intro C_P
  have hCP_pos : 0 < C_P := by dsimp only [C_P]; linarith
  refine ⟨hCP_pos, fun N hN => ?_⟩
  intro b r
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN_ge2
  -- Note `log 1000 < 10 * log 2` since `1000 < 1024 = 2^10`
  have hlog1000 : Real.log 1000 ≤ 10 * Real.log (N : ℝ) := by
    have h1000_lt : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have h1 : Real.log 1000 ≤ Real.log ((2 : ℝ) ^ (10 : ℕ)) :=
      Real.log_le_log (by norm_num) h1000_lt
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    nlinarith
  -- Also `√N ≥ √2 > 1`, so `b = ⌈√N⌉ ≤ 2 √N`
  have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hb_le : (b : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hlt : (b : ℝ) < Real.sqrt (N : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ C_P * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by positivity
    linarith
  refine ⟨hr_pos, hr_le1, fun {M_a M'} hMa1 hMaM' hM'2 => ?_⟩
  intro R_0 R_b
  have hMa_pos : 0 < M_a := lt_of_lt_of_le zero_lt_one hMa1
  have hM'_pos : 0 < M' := lt_of_lt_of_le hMa_pos hMaM'
  constructor
  · -- Show `2 * r / M_a ≤ R_b`, equivalent to `4 * r ≤ M' * R_b` since `M' < 2 * M_a`
    have hratio : 2 * r / M_a ≤ 4 * r / M' := by
      rw [div_le_div_iff₀ hMa_pos hM'_pos]
      nlinarith
    refine hratio.trans ?_
    rw [div_le_iff₀ hM'_pos]
    -- Compute `R_b * M' = exp(-(10 c_P b + A b) log N - b log 1000)`
    have hRbM' : R_b * M' =
        Real.exp (-((10 * c_P + (A : ℝ)) * (b : ℝ) * Real.log (N : ℝ) +
          (b : ℝ) * Real.log 1000)) := by
      dsimp only [R_b, R_0]
      have hterm1 : (N : ℝ) ^ (-(10 * c_P * (b : ℝ))) =
          Real.exp (-(10 * c_P * (b : ℝ)) * Real.log (N : ℝ)) := by
        rw [Real.rpow_def_of_pos hN_pos, mul_comm]
      have hterm2 : ((N : ℝ) ^ (-(A : ℝ)) / 1000) ^ b =
          Real.exp (-((A : ℝ) * (b : ℝ) * Real.log (N : ℝ) + (b : ℝ) * Real.log 1000)) := by
        have hbase : (N : ℝ) ^ (-(A : ℝ)) / 1000 =
            Real.exp (-(A : ℝ) * Real.log (N : ℝ) - Real.log 1000) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1000),
            ← div_eq_mul_inv, Real.rpow_def_of_pos hN_pos, mul_comm]
        rw [hbase, ← Real.exp_natCast_mul]
        congr 1
        ring
      calc (M')⁻¹ * (N : ℝ) ^ (-(10 * c_P * (b : ℝ))) * ((N : ℝ) ^ (-(A : ℝ)) / 1000) ^ b * M'
          = (N : ℝ) ^ (-(10 * c_P * (b : ℝ))) * ((N : ℝ) ^ (-(A : ℝ)) / 1000) ^ b := by
            field_simp [hM'_pos.ne']
        _ = _ := by
            rw [hterm1, hterm2, ← Real.exp_add]
            congr 1
            ring
    rw [hRbM']
    have h4r : 4 * r = Real.exp (Real.log 4 - C_P * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
      dsimp only [r]
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      congr 2
      ring
    rw [h4r]
    apply Real.exp_le_exp.mpr
    have hlog4 : Real.log 4 ≤ 2 * Real.log (N : ℝ) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow, Nat.cast_ofNat]
      nlinarith
    have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have h1 : (10 * c_P + (A : ℝ)) * (b : ℝ) * Real.log (N : ℝ) ≤
        (20 * c_P + 2 * (A : ℝ)) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have : (10 * c_P + (A : ℝ)) * (b : ℝ) ≤ (20 * c_P + 2 * (A : ℝ)) * Real.sqrt (N : ℝ) := by
        nlinarith [hb_le, hc_P, hA_nn]
      exact mul_le_mul_of_nonneg_right this hlogN_pos.le
    have h2 : (b : ℝ) * Real.log 1000 ≤ 20 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      calc (b : ℝ) * Real.log 1000
          ≤ (b : ℝ) * (10 * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hlog1000 hb_nn
        _ ≤ (2 * Real.sqrt (N : ℝ)) * (10 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hb_le (by positivity)
        _ = 20 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
    have h3 : Real.log 4 ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      nlinarith [hlog4, hsqrt_ge1, hlogN_pos]
    dsimp only [C_P]
    have hprod_nn : 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by positivity
    have h4 : (22 + 20 * c_P + 2 * (A : ℝ)) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
        (30 * c_P + 3 * (A : ℝ) + 30) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hprod_nn
    linarith [h1, h2, h3, h4]
  · intro ζ T_norm hζ0 hζr hT0
    have hMa_ζ : M_a * ζ ≤ r := (le_div_iff₀' hMa_pos).mp hζr
    have hdiv1 : M_a * ζ / r ≤ 1 := (div_le_one hr_pos).mpr hMa_ζ
    have hcoeff_nn : 0 ≤ (1 / 10 : ℝ) * T_norm := by positivity
    calc (1 / 10 : ℝ) * T_norm * M_a * ζ / r
        = ((1 / 10 : ℝ) * T_norm) * (M_a * ζ / r) := by ring
      _ ≤ ((1 / 10 : ℝ) * T_norm) * 1 := mul_le_mul_of_nonneg_left hdiv1 hcoeff_nn
      _ = (1 / 10 : ℝ) * T_norm := mul_one _

end SmallParameterStandardMap.Excursions
