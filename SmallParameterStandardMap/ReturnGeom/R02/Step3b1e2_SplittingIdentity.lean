module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3b1e1_TangentDecay

@[expose] public section

/-!
# `R02` Stage 3b1e2: Exact Splitting Identity and Exponential Upper Bound on `b(k)`

Builds on `Step3b1e1_TangentDecay` to prove:
1. `splitting_identity_eventually`: for all sufficiently small `k > 0` and both sheets `i : Bool`,
   the derivative `D_t(t₀, 0)` of the outside flight map at the symmetric crossing satisfies
   `aScale k * (jacMat S ((t₀ : ℂ), 0) 1 0).re = -(X_t ^ 2) * d_i` with `X_t → 2 * sheetSign i / 3`.
2. `splitting_slope_asymp_and_b_bound`: under `SplittingHypothesis d_plus d_minus h_mult b`,
   `-(h_mult k * (jacMat S ((t₀ : ℂ), 0) 1 0).re) / (2 * Real.pi * b k) - normSlope d_i b k → 0`
   and `∃ C_b > 0, ∀ᶠ k in 𝓝[>] 0, b k ≤ C_b * Real.exp (-2 * Real.pi * ρ₂_s / h_mult k)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Exact splitting identity `aScale k * (jacMat S (t₀, 0) 1 0).re = -(X_t ^ 2) * d_i`
eventually for `k ↓ 0` on both sheets `i : Bool`. -/
theorem splitting_identity_eventually {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult : ℝ → ℝ}
    (hconn : IsSymmetricConnectionData d_plus d_minus h_mult) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let K := SmallParameterStandardMap.K k
      let h := Splitting.R01.hSaddle K
      0 < K ∧ K ≤ loc.K₀' ∧ h_mult k = h ∧
      ∀ i : Bool,
        let sgn := sheetSign i
        let d_i := if i then d_plus k else d_minus k
        let t₀ := symCrossingTime pack ρ₂_s loc K sgn
        let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
        let X_t := (jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0).re
        aScale k * (jacMat S ((t₀ : ℂ), 0) 1 0).re = -(X_t ^ 2) * d_i := by
  obtain ⟨K_sym, hKsym, hsym_all⟩ := exists_unique_symCrossing hρ_pos hρ_lt loc
  obtain ⟨K_spd, hKspd, hspd_all⟩ := halfFlight_speed_limit hρ_pos hρ_lt loc (1 / 3) (by norm_num)
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      change 0 < 2 * Real.pi * k; positivity
  have hK_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ), K k ≤ min K_sym K_spd :=
    hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (by positivity)))
  filter_upwards [self_mem_nhdsWithin, orb_matches_symCrossing hρ_pos hρ_lt loc hconn, hK_sm] with
      k (hk0 : 0 < k) hmatch hK_le
  obtain ⟨hK0, hKK', hhm_eq, hsheets⟩ := hmatch
  set K := SmallParameterStandardMap.K k
  have hKKsym : K ≤ K_sym := hK_le.trans (min_le_left _ _)
  have hKKspd : K ≤ K_spd := hK_le.trans (min_le_right _ _)
  refine ⟨hK0, hKK', hhm_eq, fun i => ?_⟩
  obtain ⟨orb, v_pos, v_neg, hstep, horb0_1, hrev, hvp_s, hvn_s, hvp0, hvn0, hvp_l, hvn_l, hdi,
    _, _, hz_tail, _, _⟩ := hsheets i
  set sgn := sheetSign i
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases i <;> simp [sgn, sheetSign]
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set M := flightHalfSteps loc.H K
  obtain ⟨ht₀_lt, hSt₀, _, _, hzmid_1, _, hrad_1, _⟩ := hsym_all hK0 (le_min hKK' hKKsym) sgn hsgn
  obtain ⟨hFf_d, _, _, _, _, _, hvs1, hvs2, _, hcross_re⟩ :=
    halfFlight_rev_and_cross_prod hρ_pos loc hK0 hKK' hsgn ht₀_lt hSt₀ hzmid_1 hrad_1
  set vuR : ℝ × ℝ :=
    ((jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0).re,
     (jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 1 0).re)
  set vsR : ℝ × ℝ :=
    ((jacMat (halfFlightBwd pack loc K sgn) (-(t₀ : ℂ), 0) 0 0).re,
     (jacMat (halfFlightBwd pack loc K sgn) (-(t₀ : ℂ), 0) 1 0).re)
  have hXt_ne : vuR.1 ≠ 0 := by
    have hsp := hspd_all hK0 (le_min hKK' hKKspd) sgn hsgn
    dsimp only at hsp
    intro h0; dsimp only [vuR] at h0; rw [h0] at hsp
    rcases hsgn with h1 | h1 <;> rw [h1] at hsp <;> norm_num at hsp
  have hvsR_1 : vsR.1 = vuR.1 := congrArg Complex.re hvs1
  have hvsR_2 : vsR.2 = -vuR.2 + K * vuR.1 := by
    have h := congrArg Complex.re hvs2
    simpa [vuR, vsR, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h
  set u_seq := tangentOrbitFromZero k orb vuR
  have hu_step := tangentOrbitFromZero_step k orb vuR
  have hu_dec := tangent_backward_decay hρ_pos loc hk0 hKK' hsgn hstep ht₀_lt hz_tail hFf_d
  have hvn_sub : Tendsto (fun m : ℕ => norm2 (v_neg (-(3 * (M + m : ℤ))))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ => 3 * (M + m)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => by omega⟩
    exact (hvn_l.comp hsub).congr fun m => by
      dsimp only [Function.comp_apply]; congr 1
  have hslope_u : vuR.2 / vuR.1 = (v_neg 0).2 / (v_neg 0).1 :=
    slope_eq_of_const_det2_and_decay (φ := fun m : ℕ => -(3 * (M + m : ℤ)))
      (det2_const_along_orbit hu_step hvn_s) hu_dec hvn_sub hXt_ne hvn0
  set s_seq : ℤ → ℝ × ℝ := fun n => -matApp (radianRevMat k (orb (-n)).1) (u_seq (-n))
  have hs_step : ∀ n : ℤ, s_seq (n + 1) = matApp (standardRadianDeriv k (orb n)) (s_seq n) := fun n => by
    dsimp only [s_seq]
    rw [matApp_neg, ← matApp_mul]
    have hneg_step : orb (-n) = standardRadianLift k (orb (-(n + 1))) := by
      have := hstep (-(n + 1)); rwa [show -(n + 1) + 1 = -n by ring] at this
    have horbn : orb n = radianReverser k (standardRadianLift k (orb (-(n + 1)))) := by
      have h1 := hrev (-n); rw [neg_neg] at h1; rw [h1, hneg_step]
    have hu_n : u_seq (-n) = matApp (standardRadianDeriv k (orb (-(n + 1)))) (u_seq (-(n + 1))) := by
      have := hu_step (-(n + 1)); rwa [show -(n + 1) + 1 = -n by ring] at this
    rw [hu_n, ← matApp_mul, horbn, hneg_step, standardRadianDeriv_rev_intertwine]
  have hs0 : s_seq 0 = vsR := by
    dsimp only [s_seq]; rw [neg_zero]
    change -matApp (radianRevMat k (orb 0).1) vuR = vsR
    rw [horb0_1]; unfold radianRevMat matApp
    ext <;> simp [Real.cos_pi, hvsR_1, hvsR_2, K]
  have hs_dec : Tendsto (fun m : ℕ => norm2 (s_seq (3 * (M + m : ℤ)))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun m => norm2_neg_matApp_radianRevMat hK0 (u_seq (-(3 * (M + m : ℤ)))))
      (by simpa using hu_dec.const_mul (2 + K))
  have hvp_sub : Tendsto (fun m : ℕ => norm2 (v_pos (3 * (M + m : ℤ)))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ => 3 * (M + m)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => by omega⟩
    exact (hvp_l.comp hsub).congr fun m => by
      dsimp only [Function.comp_apply]; congr 1
  have hslope_s : vsR.2 / vsR.1 = (v_pos 0).2 / (v_pos 0).1 := by
    have h := slope_eq_of_const_det2_and_decay (φ := fun m : ℕ => 3 * (M + m : ℤ))
      (det2_const_along_orbit hs_step hvp_s) hs_dec hvp_sub (by rw [hs0, hvsR_1]; exact hXt_ne) hvp0
    rwa [hs0] at h
  rw [← aOfK_K_eq_aScale]
  change aOfK K * (jacMat (flightMapRaw pack K sgn loc.d (flightSteps loc.H K)) ((t₀ : ℂ), 0) 1 0).re = _
  rw [hcross_re]
  change vsR.1 * vuR.2 - vsR.2 * vuR.1 = -(vuR.1 ^ 2) * (if i = true then d_plus k else d_minus k)
  rw [hdi, ← hslope_s, ← hslope_u, hvsR_1]
  field_simp [hXt_ne]; ring

/-- Under `SplittingHypothesis`, the normalized kick slope `-h D_t(t₀, 0) / (2π b)` is asymptotic
to `normSlope d_i b k`, and `b k ≤ C_b * exp(-2π ρ₂_s / h_mult k)` eventually as `k ↓ 0`. -/
theorem splitting_slope_asymp_and_b_bound {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b) :
    (∀ i : Bool,
      let sgn := sheetSign i
      let d_i := if i then d_plus else d_minus
      Tendsto (fun k =>
        -(h_mult k * (jacMat (flightMapRaw pack (K k) sgn loc.d (flightSteps loc.H (K k)))
            ((symCrossingTime pack ρ₂_s loc (K k) sgn : ℂ), 0) 1 0).re) / (2 * Real.pi * b k) -
          normSlope d_i b k) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    ∃ C_b > 0, ∀ᶠ k in 𝓝[>] (0 : ℝ), b k ≤ C_b * Real.exp (-2 * Real.pi * ρ₂_s / h_mult k) := by
  obtain ⟨c_star, D_star, hc_pos, _, hbds⟩ := hsplit.bounds
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      change 0 < 2 * Real.pi * k; positivity
  have hspeed : ∀ i : Bool,
      Tendsto (fun k => (jacMat (halfFlightFwd pack loc (K k) (sheetSign i))
        ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign i) : ℂ), 0) 0 0).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * sheetSign i / 3)) := fun i => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K_ε, hKε, hlim⟩ := halfFlight_speed_limit hρ_pos hρ_lt loc (ε / 2) (by positivity)
    filter_upwards [self_mem_nhdsWithin,
      hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (by have := loc.hK₀'_pos; positivity : 0 < min loc.K₀' K_ε)))] with
        k (hk0 : 0 < k) hK_le
    rw [Real.dist_eq]
    have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
    exact (hlim (by unfold K; positivity) hK_le (sheetSign i) hsgn).trans_lt (by linarith)
  have hfac_lim : ∀ i : Bool,
      Tendsto (fun k =>
        (h_mult k / (3 * aScale k)) *
          ((9 / 4 : ℝ) * ((jacMat (halfFlightFwd pack loc (K k) (sheetSign i))
            ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign i) : ℂ), 0) 0 0).re) ^ 2) - 1)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := fun i => by
    have hsq : Tendsto (fun k => ((jacMat (halfFlightFwd pack loc (K k) (sheetSign i))
        ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign i) : ℂ), 0) 0 0).re) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 * sheetSign i / 3) ^ 2)) := (hspeed i).pow 2
    have h94 : (9 / 4 : ℝ) * (2 * sheetSign i / 3) ^ 2 = 1 := by
      cases i <;> simp [sheetSign] <;> norm_num
    have h1 := ((hsplit.h_asymp.mul (hsq.const_mul (9 / 4 : ℝ))).sub_const 1)
    simpa [h94] using h1
  have halg : ∀ i : Bool, ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let sgn := sheetSign i
      let d_i := if i then d_plus else d_minus;
      -(h_mult k * (jacMat (flightMapRaw pack (K k) sgn loc.d (flightSteps loc.H (K k)))
          ((symCrossingTime pack ρ₂_s loc (K k) sgn : ℂ), 0) 1 0).re) / (2 * Real.pi * b k) =
        ((h_mult k / (3 * aScale k)) *
          ((9 / 4 : ℝ) * ((jacMat (halfFlightFwd pack loc (K k) sgn)
            ((symCrossingTime pack ρ₂_s loc (K k) sgn : ℂ), 0) 0 0).re) ^ 2)) * normSlope d_i b k := fun i => by
    filter_upwards [self_mem_nhdsWithin, hsplit.pos_b,
      splitting_identity_eventually hρ_pos hρ_lt loc hsplit.conn_data] with k (hk0 : 0 < k) hb0 hid
    have ha0 : 0 < aScale k := by rw [← aOfK_K_eq_aScale]; exact aOfK_pos hid.1
    have hdi := hid.2.2.2 i
    have hdi_eq : (if i = true then d_plus k else d_minus k) = (if i then d_plus else d_minus) k := by cases i <;> rfl
    rw [hdi_eq] at hdi
    unfold normSlope
    set Dt := (jacMat (flightMapRaw pack (K k) (sheetSign i) loc.d (flightSteps loc.H (K k)))
      ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign i) : ℂ), 0) 1 0).re
    set Xt := (jacMat (halfFlightFwd pack loc (K k) (sheetSign i))
      ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign i) : ℂ), 0) 0 0).re
    have hDt_eq : Dt = -(Xt ^ 2) * (if i then d_plus else d_minus) k / aScale k :=
      (eq_div_iff ha0.ne').mpr (by linarith [hdi])
    change -(h_mult k * Dt) / (2 * Real.pi * b k) =
      h_mult k / (3 * aScale k) * (9 / 4 * Xt ^ 2) * (2 * (if i = true then d_plus else d_minus) k / (3 * Real.pi * b k))
    rw [hDt_eq]; field_simp [ha0.ne', hb0.ne', Real.pi_pos.ne']; ring
  have hslope_lim : ∀ i : Bool,
      let sgn := sheetSign i
      let d_i := if i then d_plus else d_minus
      Tendsto (fun k =>
        -(h_mult k * (jacMat (flightMapRaw pack (K k) sgn loc.d (flightSteps loc.H (K k)))
            ((symCrossingTime pack ρ₂_s loc (K k) sgn : ℂ), 0) 1 0).re) / (2 * Real.pi * b k) -
          normSlope d_i b k) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun i => by
    have hdom : Tendsto (fun k =>
        D_star * |(h_mult k / (3 * aScale k)) *
          ((9 / 4 : ℝ) * ((jacMat (halfFlightFwd pack loc (K k) (sheetSign i))
            ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign i) : ℂ), 0) 0 0).re) ^ 2) - 1|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((hfac_lim i).abs.const_mul D_star)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [halg i, hbds] with k hEq hB
    rw [Real.norm_eq_abs, hEq, show ∀ a x : ℝ, a * x - x = (a - 1) * x by intro a x; ring, abs_mul]
    have hDi_le : |normSlope (if i then d_plus else d_minus) b k| ≤ D_star := by
      cases i
      · exact (le_max_right _ _).trans hB.2
      · exact (le_max_left _ _).trans hB.2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hDi_le (abs_nonneg _)
  refine ⟨hslope_lim, ?_⟩
  obtain ⟨K_d, hKd, C_d, hCd, hder_all⟩ := flightMap_deriv_exp_bounds hρ_pos loc (L := 0) le_rfl
  obtain ⟨K_sym, hKsym, hsym_all⟩ := exists_unique_symCrossing hρ_pos hρ_lt loc
  refine ⟨C_d / (Real.pi * c_star), by positivity, ?_⟩
  have hK_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ), K k ≤ min loc.K₀' (min K_d K_sym) :=
    hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (by have := loc.hK₀'_pos; positivity)))
  filter_upwards [self_mem_nhdsWithin, hsplit.pos_b, hbds, hK_sm,
    splitting_identity_eventually hρ_pos hρ_lt loc hsplit.conn_data,
    (hslope_lim true).eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < c_star / 2)),
    (hslope_lim false).eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < c_star / 2))] with
      k (hk0 : 0 < k) hb0 hB hK_le hid hsl_t hsl_f
  have hK0 : 0 < K k := hid.1
  have hKK' : K k ≤ loc.K₀' := hid.2.1
  have hhm : h_mult k = Splitting.R01.hSaddle (K k) := hid.2.2.1
  have hKKd : K k ≤ K_d := (hK_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hKKsym : K k ≤ K_sym := (hK_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hh0 : 0 < Splitting.R01.hSaddle (K k) := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  have hbd_sheet : ∀ i : Bool,
      |-(h_mult k * (jacMat (flightMapRaw pack (K k) (sheetSign i) loc.d (flightSteps loc.H (K k)))
          ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign i) : ℂ), 0) 1 0).re) / (2 * Real.pi * b k)| ≤
        C_d * Real.exp (-2 * Real.pi * ρ₂_s / h_mult k) / (2 * Real.pi * b k) := fun i => by
    have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
    have ht_lt := (hsym_all hK0 (le_min hKK' hKKsym) (sheetSign i) hsgn).1
    have hDt := (hder_all hK0 (le_min hKK' hKKd) (sheetSign i) hsgn
      ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign i) : ℂ), 0)
      (by simp; linarith) (by simp) (by simp; exact div_nonneg loc.hrE_pos.le (by norm_num))).2.1
    have hDt_re : |(jacMat (flightMapRaw pack (K k) (sheetSign i) loc.d (flightSteps loc.H (K k)))
        ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign i) : ℂ), 0) 1 0).re| ≤
        C_d * Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (K k)) / Splitting.R01.hSaddle (K k) :=
      (Complex.abs_re_le_norm _).trans hDt
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * b k), hhm, abs_of_pos hh0]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc Splitting.R01.hSaddle (K k) * |(jacMat _ _ 1 0).re|
        ≤ Splitting.R01.hSaddle (K k) * (C_d * Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (K k)) / Splitting.R01.hSaddle (K k)) :=
            mul_le_mul_of_nonneg_left hDt_re hh0.le
      _ = C_d * Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (K k)) := by field_simp [hh0.ne']
  have hge_half : c_star / 2 ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h_mult k) / (2 * Real.pi * b k) := by
    simp only [Real.dist_eq, sub_zero, Bool.false_eq_true, ite_true, ite_false] at hsl_t hsl_f
    rcases le_total |normSlope d_plus b k| |normSlope d_minus b k| with hle | hle
    · have hD : c_star ≤ |normSlope d_minus b k| := by
        have hB1 := hB.1; rwa [max_eq_right hle] at hB1
      have htri := abs_sub_abs_le_abs_sub
        (normSlope d_minus b k)
        (-(h_mult k * (jacMat (flightMapRaw pack (K k) (sheetSign false) loc.d (flightSteps loc.H (K k)))
          ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign false) : ℂ), 0) 1 0).re) / (2 * Real.pi * b k))
      rw [abs_sub_comm] at htri
      have hb := hbd_sheet false
      linarith
    · have hD : c_star ≤ |normSlope d_plus b k| := by
        have hB1 := hB.1; rwa [max_eq_left hle] at hB1
      have htri := abs_sub_abs_le_abs_sub
        (normSlope d_plus b k)
        (-(h_mult k * (jacMat (flightMapRaw pack (K k) (sheetSign true) loc.d (flightSteps loc.H (K k)))
          ((symCrossingTime pack ρ₂_s loc (K k) (sheetSign true) : ℂ), 0) 1 0).re) / (2 * Real.pi * b k))
      rw [abs_sub_comm] at htri
      have hb := hbd_sheet true
      linarith
  rw [le_div_iff₀ (by positivity)] at hge_half
  calc b k = (c_star / 2 * (2 * Real.pi * b k)) / (Real.pi * c_star) := by
        field_simp [hc_pos.ne', Real.pi_pos.ne']
    _ ≤ (C_d * Real.exp (-2 * Real.pi * ρ₂_s / h_mult k)) / (Real.pi * c_star) :=
        div_le_div_of_nonneg_right hge_half (by positivity)
    _ = C_d / (Real.pi * c_star) * Real.exp (-2 * Real.pi * ρ₂_s / h_mult k) := by ring

end SmallParameterStandardMap.ReturnGeom.R02
