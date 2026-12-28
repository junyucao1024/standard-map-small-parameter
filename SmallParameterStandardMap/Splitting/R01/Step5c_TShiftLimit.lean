module

public import SmallParameterStandardMap.Splitting.R01.Step5c_StripGreen

@[expose] public section

/-! # `R01` Stage 5c (Part 3): Shifted-Line `a → 0⁺` UHP Limits of Convolutions and `scalarGreenStrip` -/
namespace SmallParameterStandardMap
namespace Splitting
namespace R01
open Set Filter Metric MeasureTheory
open scoped Topology Interval

lemma tShift_re_im (a b : ℝ) (s : ℂ) :
    (tShift a b s).re = s.re ∧ (tShift a b s).im = s.im - (Real.pi / (2 * a) - b) := by
  unfold tShift
  exact ⟨by rw [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring,
    by rw [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring⟩

theorem tendsto_conv_strip_tShift {K : ℝ → ℂ} {b d C_g : ℝ} {g : ℝ → ℂ → ℂ} {g0 : ℂ → ℂ} {s : ℂ}
    (hK : RapidKernel K) (hb : 1 ≤ b) (hd : 0 ≤ d) (hCg : 0 ≤ C_g) (hs : s ∈ uhp)
    (hg_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ContinuousOn (g a) (stripS a b) ∧
      ∀ u ∈ stripS a b, ‖g a u‖ ≤ C_g * (rhoS a u) ^ (-d) * tailL a u)
    (hg_lim : ∀ w ∈ uhp, Tendsto (fun a : ℝ => g a (tShift a b w)) (𝓝[>] (0 : ℝ)) (𝓝 (g0 w))) :
    Tendsto (fun a : ℝ => ∫ τ : ℝ, K τ * g a (tShift a b s - (τ : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ τ : ℝ, K τ * g0 (s - (τ : ℂ)))) := by
  have hs_im : 0 ≤ s.im := hs
  have ha_win : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a ∧ a * b ≤ 1 / 2 ∧ tShift a b s ∈ stripS a b := by
    have hpos : 0 < min (1 / (2 * b)) (Real.pi / (2 * (2 * b + s.im + 1))) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with a ⟨ha0, ha_ub⟩
    have hab : a * b ≤ 1 / 2 :=
      (le_div_iff₀ (by linarith)).mp ((ha_ub.trans_le (min_le_left _ _)).le.trans_eq (by ring))
    have h2 : a * (2 * (2 * b + s.im + 1)) < Real.pi :=
      (lt_div_iff₀ (by positivity : 0 < 2 * (2 * b + s.im + 1))).mp (ha_ub.trans_le (min_le_right _ _))
    have hH : s.im ≤ 2 * (Real.pi / (2 * a) - b) := by
      have : (2 * b + s.im) < Real.pi / (2 * a) := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mpr (by linarith)
      linarith
    refine ⟨ha0, hab, ?_⟩
    rw [mem_stripS, (tShift_re_im a b s).2, abs_le]; exact ⟨by linarith, by linarith⟩
  have hint_K : Integrable (fun τ : ℝ => C_g * ‖K τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using (integrable_rapidKernel_mul_rpow hK le_rfl).const_mul C_g
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun τ => C_g * ‖K τ‖) ?_ ?_ hint_K ?_
  · filter_upwards [hg_ev, ha_win] with a ⟨hga_c, _⟩ ⟨_, _, hs_mem⟩
    exact (hK.1.mul (hga_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
      fun τ => sub_real_mem_stripS hs_mem τ)).aestronglyMeasurable
  · filter_upwards [hg_ev, ha_win] with a ⟨_, hga_b⟩ ⟨ha0, hab, hs_mem⟩
    refine Eventually.of_forall fun τ => ?_
    have hu := sub_real_mem_stripS hs_mem τ
    have hr1 : 1 ≤ rhoS a (tShift a b s - (τ : ℂ)) := hb.trans (b_le_rhoS ha0 hab hu)
    rw [norm_mul, mul_comm C_g]
    refine mul_le_mul_of_nonneg_left ((hga_b _ hu).trans ?_) (norm_nonneg _)
    calc C_g * (rhoS a (tShift a b s - (τ : ℂ))) ^ (-d) * tailL a (tShift a b s - (τ : ℂ))
        ≤ C_g * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (neg_nonpos.mpr hd)).trans_eq (Real.one_rpow _)) hCg)
          (tailL_le_one ha0.le _) (tailL_pos ha0.le _).le (by positivity)
      _ = C_g := by ring
  · refine Eventually.of_forall fun τ => ?_
    have hw : s - (τ : ℂ) ∈ uhp := by simpa [uhp] using hs_im
    have hshift : ∀ a : ℝ, tShift a b s - (τ : ℂ) = tShift a b (s - (τ : ℂ)) := fun a => by unfold tShift; ring
    simpa only [hshift] using (hg_lim _ hw).const_mul (K τ)

private lemma integral_eq_sub_of_hasDerivAt_Ioc {L : ℝ} {f f' : ℝ → ℂ} (hL : 0 < L)
    (hf : ContinuousOn f (Icc 0 L)) (hf' : ContinuousOn f' (Icc 0 L))
    (hd : ∀ y ∈ Ioc 0 L, HasDerivAt f (f' y) y) :
    (∫ y : ℝ in (0 : ℝ)..L, f' y) = f L - f 0 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  have heq_eps : ∀ ε ∈ Ioo (0 : ℝ) L, (∫ y : ℝ in ε..L, f' y) = f L - f ε := fun ε hε => by
    have hsub : [[ε, L]] ⊆ Ioc 0 L := by
      rw [uIcc_of_le hε.2.le]; exact fun y hy => ⟨lt_of_lt_of_le hε.1 hy.1, hy.2⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd y (hsub hy))
      (hf'.mono (by rw [uIcc_of_le hε.2.le]; exact Icc_subset_Icc hε.1.le le_rfl)).intervalIntegrable
  have hlhs : Tendsto (fun ε : ℝ => ∫ y : ℝ in ε..L, f' y) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y : ℝ in (0 : ℝ)..L, f' y)) := by
    have hsmall : Tendsto (fun ε : ℝ => ∫ y : ℝ in (0 : ℝ)..ε, f' y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hub : Tendsto (fun ε : ℝ => B * |ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ => B * |ε|) := continuous_const.mul continuous_abs
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub
      filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ε) (C := B) fun y hy =>
        hB y (by rw [uIoc_of_le hε.1.le] at hy; exact ⟨hy.1.le, hy.2.trans hε.2.le⟩)
      rwa [sub_zero] at h
    have hdiff := (tendsto_const_nhds (x := ∫ y : ℝ in (0 : ℝ)..L, f' y)).sub hsmall
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
    have hi1 : IntervalIntegrable f' volume 0 ε :=
      (hf'.mono (by rw [uIcc_of_le hε.1.le]; exact Icc_subset_Icc le_rfl hε.2.le)).intervalIntegrable
    have hi2 : IntervalIntegrable f' volume ε L :=
      (hf'.mono (by rw [uIcc_of_le hε.2.le]; exact Icc_subset_Icc hε.1.le le_rfl)).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linear_combination -hadj
  have hrhs : Tendsto (fun ε : ℝ => f L - f ε) (𝓝[>] (0 : ℝ)) (𝓝 (f L - f 0)) :=
    tendsto_const_nhds.sub ((hf 0 ⟨le_rfl, hL.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds)
        (Filter.Eventually.mono (Ioo_mem_nhdsGT hL) fun ε hε => ⟨hε.1.le, hε.2.le⟩)))
  exact tendsto_nhds_unique (hlhs.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hL) heq_eps)) hrhs

theorem tendsto_scalarGreenStrip_tShift {b C_F : ℝ} {F : ℝ → ℂ → ℂ} {F0 : ℂ → ℂ}
    (hb : 1 ≤ b) (hCF : 0 ≤ C_F)
    (hF_ev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      ContinuousOn (F a) (stripS a b) ∧ DifferentiableOn ℂ (F a) (openStripS a b) ∧
      (∀ t ∈ stripS a b, F a (-t) = -F a t) ∧ (∀ x : ℝ, (F a (x : ℂ)).im = 0) ∧
      (∀ t ∈ stripS a b, ‖F a t‖ ≤ C_F * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t))
    (hF_lim : ∀ w ∈ uhp, Tendsto (fun a : ℝ => F a (tShift a b w)) (𝓝[>] (0 : ℝ)) (𝓝 (F0 w))) :
    ∀ s ∈ uhp,
      Tendsto (fun a : ℝ => scalarGreenStrip a (F a) (tShift a b s)) (𝓝[>] (0 : ℝ))
        (𝓝 (scalarGreenUhp b F0 s)) ∧
      Tendsto (fun a : ℝ => scalarGreenStripDeriv a (F a) (tShift a b s)) (𝓝[>] (0 : ℝ))
        (𝓝 (scalarGreenUhpDeriv b F0 s)) := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hCin_pos : 0 < C_in_strip := by unfold C_in_strip; positivity
  have hK0_pos : 0 < K_0_strip := by unfold K_0_strip C_in_strip; positivity
  have hhalf_pi : ∀ {a : ℝ}, 0 < a → (1 / 2 : ℝ) * (Real.pi / (2 * a)) ≤ 1 / a := fun {a} ha0 => by
    rw [show (1 / 2 : ℝ) * (Real.pi / (2 * a)) = Real.pi / (4 * a) by ring,
      div_le_div_iff₀ (by positivity) ha0]
    nlinarith [Real.pi_lt_four, ha0]
  have hinner_lim : ∀ w ∈ uhp,
      Tendsto (fun a : ℝ => innerGreenStrip a (F a) (tShift a b w)) (𝓝[>] (0 : ℝ))
        (𝓝 (innerGreenUhp b F0 w)) := by
    intro w hw
    have hw_im : 0 ≤ w.im := hw
    have ha_win : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        0 < a ∧ a ≤ 1 ∧ a * b ≤ 1 / 2 ∧ w.im < Real.pi / (2 * a) - b := by
      have hpos : 0 < min 1 (min (1 / (2 * b)) (Real.pi / (2 * (b + w.im + 1)))) := by positivity
      filter_upwards [Ioo_mem_nhdsGT hpos] with a ⟨ha0, ha_ub⟩
      have ha1 : a ≤ 1 := (ha_ub.trans_le (min_le_left _ _)).le
      have hab : a * b ≤ 1 / 2 :=
        (le_div_iff₀ (by linarith)).mp ((ha_ub.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le.trans_eq (by ring))
      have h3 : a * (2 * (b + w.im + 1)) < Real.pi :=
        (lt_div_iff₀ (by positivity : 0 < 2 * (b + w.im + 1))).mp
          (ha_ub.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hH : w.im < Real.pi / (2 * a) - b := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity : 0 < 2 * a)]; linarith
      exact ⟨ha0, ha1, hab, hH⟩
    have hmid_zero : Tendsto (fun a : ℝ => innerGreenStrip a (F a) (w.re : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hub : Tendsto (fun a : ℝ => (C_in_strip * C_F) * a ^ ((10 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rw [Real.zero_rpow (by norm_num)] at h0
        simpa using h0.const_mul (C_in_strip * C_F)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub
      filter_upwards [hF_ev, ha_win] with a ⟨hFc, hFd, hFo, hFr, hFb⟩ ⟨ha0, ha1, hab, _⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hin_b, _, _, _, _⟩ :=
        inner_and_quotDerivStrip_spec ha0 ha1 hb hab hCF hFc hFd hFo hFr hFb
      have hH_pos := (openStripS_props ha0 hab).1
      have hr_nn : 0 ≤ rhoS a (w.re : ℂ) := by rw [rhoS_ofReal ha0]; positivity
      have h1 := (hin_b (w.re : ℂ) (by simp [hH_pos.le])).trans
        ((mul_le_mul_of_nonneg_left (tailL_le_one ha0.le _) (by positivity)).trans_eq (mul_one _))
      rwa [rhoS_ofReal ha0 w.re, show (-(10 : ℝ) / 3) = -((10 : ℝ) / 3) by ring,
        one_div, Real.inv_rpow ha0.le, Real.rpow_neg ha0.le, inv_inv] at h1
    let maj_y : ℝ → ℝ := fun y => (192 * C_F) * (y + (b + w.im)) ^ (-(13 : ℝ) / 3)
    have hmaj_int : IntegrableOn maj_y (Ioi (0 : ℝ)) volume :=
      (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith : -(b + w.im) < 0)).const_mul _
    let ind_fn : ℝ → ℝ → ℂ := fun a y =>
      (Ioc (0 : ℝ) (Real.pi / (2 * a) - b - w.im)).indicator
        (fun u => phiStrip a (tShift a b (w + (u : ℂ) * Complex.I)) *
          F a (tShift a b (w + (u : ℂ) * Complex.I))) y
    have hray_lim : Tendsto (fun a : ℝ => ∫ y : ℝ in Ioi (0 : ℝ), ind_fn a y) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ y : ℝ in Ioi (0 : ℝ), phi0Uhp b (w + (y : ℂ) * Complex.I) * F0 (w + (y : ℂ) * Complex.I))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence maj_y ?_ ?_ hmaj_int ?_
      · filter_upwards [hF_ev, ha_win] with a ⟨hFc, _, _, _, _⟩ ⟨ha0, _, _, _⟩
        have hphi_c : ContinuousOn (phiStrip a) (stripS a b) := fun t ht =>
          (hasDerivAt_phiStrip (stripS_im_lt ha0 hb ht)).1.continuousAt.continuousWithinAt
        have hpath_c : Continuous (fun u : ℝ => tShift a b (w + (u : ℂ) * Complex.I)) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
        have hsub : ∀ u ∈ Ioc (0 : ℝ) (Real.pi / (2 * a) - b - w.im),
            tShift a b (w + (u : ℂ) * Complex.I) ∈ stripS a b := fun u hu => by
          rw [mem_stripS, (tShift_re_im a b (w + (u : ℂ) * Complex.I)).2, abs_le]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
            Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
          (((hphi_c.mul hFc).comp hpath_c.continuousOn hsub).aestronglyMeasurable
            measurableSet_Ioc)).mono_measure Measure.restrict_le_self
      · filter_upwards [hF_ev, ha_win] with a ⟨_, _, _, _, hFb⟩ ⟨ha0, _, hab, _⟩
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy0 : 0 < y) => ?_
        dsimp [ind_fn]; rw [norm_indicator_eq_indicator_norm]
        by_cases hy : y ∈ Ioc (0 : ℝ) (Real.pi / (2 * a) - b - w.im)
        · rw [indicator_of_mem hy, norm_mul]
          set t := tShift a b (w + (y : ℂ) * Complex.I)
          have ht_im : t.im = w.im + y - (Real.pi / (2 * a) - b) := by
            rw [(tShift_re_im a b (w + (y : ℂ) * Complex.I)).2]; simp
          have ht_mem : t ∈ stripS a b := by
            rw [mem_stripS, ht_im, abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hrho_lb : (1 / 2 : ℝ) * (y + (b + w.im)) ≤ rhoS a t := by
            unfold rhoS; refine le_min ?_ ?_
            · exact (by linarith [hy.2] : (1 / 2 : ℝ) * (y + (b + w.im)) ≤ (1 / 2 : ℝ) * (Real.pi / (2 * a))).trans
                (hhalf_pi ha0)
            · rw [ht_im, abs_of_nonpos (by linarith [hy.2])]
              linarith [abs_nonneg t.re, hy0, hb_pos, hw_im]
          have hr_pos := rhoS_pos ha0 hb hab ht_mem
          have h13 : (rhoS a t) ^ (-(13 : ℝ) / 3) ≤ 32 * (y + (b + w.im)) ^ (-(13 : ℝ) / 3) := by
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hrho_lb (by norm_num : -(13 : ℝ) / 3 ≤ 0)
            rw [Real.mul_rpow (by norm_num) (by positivity), one_div, Real.inv_rpow zero_le_two,
              show (-(13 : ℝ) / 3) = -((13 : ℝ) / 3) by ring, Real.rpow_neg zero_le_two, inv_inv,
              show -((13 : ℝ) / 3) = -(13 : ℝ) / 3 by ring] at h1
            have h2 : (2 : ℝ) ^ ((13 : ℝ) / 3) ≤ 32 :=
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (13 : ℝ) / 3 ≤ 5)).trans_eq (by norm_num)
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _))
          calc ‖phiStrip a t‖ * ‖F a t‖
              ≤ (6 * (rhoS a t)⁻¹) * (C_F * (rhoS a t) ^ (-(10 : ℝ) / 3) * 1) :=
                mul_le_mul (base_separatrix_strip_bounds ha0 hb hab ht_mem).2.2
                  ((hFb t ht_mem).trans (mul_le_mul_of_nonneg_left (tailL_le_one ha0.le t) (by positivity)))
                  (norm_nonneg _) (by positivity)
            _ = (6 * C_F) * (rhoS a t) ^ (-(13 : ℝ) / 3) := by
                rw [← Real.rpow_neg_one, mul_one,
                  show (6 * (rhoS a t) ^ (-1 : ℝ)) * (C_F * (rhoS a t) ^ (-(10 : ℝ) / 3)) =
                    (6 * C_F) * ((rhoS a t) ^ (-1 : ℝ) * (rhoS a t) ^ (-(10 : ℝ) / 3)) by ring,
                  ← Real.rpow_add hr_pos]; congr 2; norm_num
            _ ≤ maj_y y := by
                dsimp [maj_y]; linarith [mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ 6 * C_F)]
        · rw [indicator_of_notMem hy]; dsimp [maj_y]; positivity
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy0 : 0 < y) => ?_
        have hwy : w + (y : ℂ) * Complex.I ∈ uhp := by simp [uhp]; linarith
        have hprod_lim := (tendsto_phiStrip_tShift hb_pos hwy).mul (hF_lim _ hwy)
        refine hprod_lim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / (2 * (b + w.im + y + 1)))] with a ⟨ha0, ha_ub⟩
        have h1 : a * (2 * (b + w.im + y + 1)) < Real.pi :=
          (lt_div_iff₀ (by positivity : 0 < 2 * (b + w.im + y + 1))).mp ha_ub
        have hy_le : y ≤ Real.pi / (2 * a) - b - w.im := by
          have : b + w.im + y < Real.pi / (2 * a) := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mpr (by linarith)
          linarith
        dsimp [ind_fn, phi0Uhp]
        rw [indicator_of_mem (show y ∈ Ioc (0 : ℝ) (Real.pi / (2 * a) - b - w.im) from ⟨hy0, hy_le⟩)]
    have hsum := hmid_zero.add (hray_lim.const_mul Complex.I)
    rw [zero_add] at hsum; unfold innerGreenUhp
    refine hsum.congr' ?_
    filter_upwards [hF_ev, ha_win] with a ⟨hFc, hFd, hFo, hFr, hFb⟩ ⟨ha0, ha1, hab, hH⟩
    obtain ⟨_, hin_c, hd_in, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      inner_and_quotDerivStrip_spec ha0 ha1 hb hab hCF hFc hFd hFo hFr hFb
    set L := Real.pi / (2 * a) - b - w.im
    have hL : 0 < L := by dsimp [L]; linarith
    let γ : ℝ → ℂ := fun u => tShift a b (w + (u : ℂ) * Complex.I)
    have hγ_im : ∀ u : ℝ, (γ u).im = w.im + u - (Real.pi / (2 * a) - b) := fun u => by
      dsimp [γ]; rw [(tShift_re_im a b (w + (u : ℂ) * Complex.I)).2]; simp
    have hγ_mem : ∀ u ∈ Icc (0 : ℝ) L, γ u ∈ stripS a b := fun u hu => by
      rw [mem_stripS, hγ_im u, abs_le]; exact ⟨by linarith [hu.1], by dsimp [L] at hu; linarith [hu.2]⟩
    have hγ_open : ∀ u ∈ Ioc (0 : ℝ) L, γ u ∈ openStripS a b := fun u hu => by
      rw [mem_openStripS, hγ_im u, abs_lt]
      exact ⟨by linarith [hu.1], by dsimp [L] at hu; linarith [hu.2, (openStripS_props ha0 hab).1]⟩
    have hphi_c : ContinuousOn (phiStrip a) (stripS a b) := fun t ht =>
      (hasDerivAt_phiStrip (stripS_im_lt ha0 hb ht)).1.continuousAt.continuousWithinAt
    have hγ_c : Continuous γ :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
    have hftc : (∫ u : ℝ in (0 : ℝ)..L, -Complex.I * (phiStrip a (γ u) * F a (γ u))) =
        innerGreenStrip a (F a) (γ L) - innerGreenStrip a (F a) (γ 0) :=
      integral_eq_sub_of_hasDerivAt_Ioc hL (hin_c.comp hγ_c.continuousOn hγ_mem)
        (((hphi_c.mul hFc).comp hγ_c.continuousOn hγ_mem).const_mul (-Complex.I)) fun u hu => by
          have hd_γ : HasDerivAt γ Complex.I u := by
            have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) Complex.I u := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
            simpa [γ, tShift] using
              (h1.const_add w).sub_const (Complex.I * (((Real.pi / (2 * a) - b : ℝ)) : ℂ))
          change HasDerivAt ((innerGreenStrip a (F a)) ∘ γ) _ u
          exact ((hd_in _ (hγ_open u hu)).scomp u hd_γ).congr_deriv (by simp only [smul_eq_mul]; ring)
    have hγL : γ L = (w.re : ℂ) := by
      apply Complex.ext
      · rw [(tShift_re_im a b (w + (L : ℂ) * Complex.I)).1]; simp
      · rw [hγ_im L]; dsimp [L]; simp
    have hγ0 : γ 0 = tShift a b w := by simp [γ]
    rw [hγL, hγ0, intervalIntegral.integral_const_mul] at hftc
    have hind_eq : (∫ y : ℝ in Ioi (0 : ℝ), ind_fn a y) =
        ∫ u : ℝ in (0 : ℝ)..L, phiStrip a (γ u) * F a (γ u) := by
      dsimp [ind_fn, γ]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        show Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) L = Ioc (0 : ℝ) L by ext x; simp,
        intervalIntegral.integral_of_le hL.le]
    rw [hind_eq]
    linear_combination -hftc
  intro s hs
  have hs_im : 0 ≤ s.im := hs
  have hphi0_ne : ∀ w ∈ uhp, phi0Uhp b w ≠ 0 := fun w hw =>
    div_ne_zero two_ne_zero (mul_ne_zero (by norm_num)
      (Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb_pos hw)))
  have hqd_lim : ∀ w ∈ uhp,
      Tendsto (fun a : ℝ => quotDerivStrip a (F a) (tShift a b w)) (𝓝[>] (0 : ℝ))
        (𝓝 (quotDerivUhp b F0 w)) := fun w hw => by
    unfold quotDerivStrip quotDerivUhp
    exact (((tendsto_phiStrip_tShift hb_pos hw).inv₀ (hphi0_ne w hw)).pow 2).mul (hinner_lim w hw)
  have ha_win : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      0 < a ∧ a ≤ 1 ∧ a * b ≤ 1 / 2 ∧ s.im < Real.pi / (2 * a) - b ∧ a * |s.re| ≤ 1 := by
    have hpos : 0 < min 1 (min ((|s.re| + 1)⁻¹) (min (1 / (2 * b)) (Real.pi / (2 * (b + s.im + 1))))) := by
      positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with a ⟨ha0, ha_ub⟩
    have ha1 : a ≤ 1 := (ha_ub.trans_le (min_le_left _ _)).le
    have hare : a * |s.re| ≤ 1 := by
      have h1 : a ≤ (|s.re| + 1)⁻¹ := (ha_ub.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)] at h1; nlinarith [abs_nonneg s.re]
    have hab : a * b ≤ 1 / 2 := (le_div_iff₀ (by linarith)).mp
      ((ha_ub.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le.trans_eq (by ring))
    have h3 : a * (2 * (b + s.im + 1)) < Real.pi :=
      (lt_div_iff₀ (by positivity : 0 < 2 * (b + s.im + 1))).mp
        (ha_ub.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hH : s.im < Real.pi / (2 * a) - b := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity : 0 < 2 * a)]; linarith
    exact ⟨ha0, ha1, hab, hH, hare⟩
  have hQ_lim : Tendsto (fun a : ℝ => quotStrip a (F a) (tShift a b s)) (𝓝[>] (0 : ℝ))
      (𝓝 (quotUhp b F0 s)) := by
    have hh_zero : Tendsto (fun a : ℝ => ∫ x : ℝ in (0 : ℝ)..s.re, quotDerivStrip a (F a) (x : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hub : Tendsto (fun a : ℝ => ((4 * K_0_strip * C_F) * a ^ ((4 : ℝ) / 3)) * |s.re - 0|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rw [Real.zero_rpow (by norm_num)] at h0
        simpa using (h0.const_mul (4 * K_0_strip * C_F)).mul_const |s.re - 0|
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub
      filter_upwards [hF_ev, ha_win] with a ⟨hFc, hFd, hFo, hFr, hFb⟩ ⟨ha0, ha1, hab, _, hare⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hqd1, _, _⟩ :=
        inner_and_quotDerivStrip_spec ha0 ha1 hb hab hCF hFc hFd hFo hFr hFb
      have hH_pos := (openStripS_props ha0 hab).1
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      have hx_le : a * |x| ≤ 1 :=
        (mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hx)) ha0.le).trans hare
      have hr_nn : 0 ≤ rhoS a (x : ℂ) := by rw [rhoS_ofReal ha0]; positivity
      have h1 := (hqd1 (w := (x : ℂ)) (by simp [hH_pos.le]) (by simpa using hx_le)).trans
        ((mul_le_mul_of_nonneg_left (tailL_le_one ha0.le _) (by positivity)).trans_eq (mul_one _))
      rw [rhoS_ofReal ha0 x, show (-(4 : ℝ) / 3) = -((4 : ℝ) / 3) by ring,
        one_div, Real.inv_rpow ha0.le, Real.rpow_neg ha0.le, inv_inv] at h1
      calc ‖quotDerivStrip a (F a) (x : ℂ)‖ ≤ (K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) := h1
        _ ≤ (4 * K_0_strip * C_F) * a ^ ((4 : ℝ) / 3) := by
            have : 0 ≤ K_0_strip * C_F * a ^ ((4 : ℝ) / 3) := by positivity
            linarith
    let maj_q : ℝ → ℝ := fun y => (4 * K_0_strip * C_F) * (y + (b + s.im)) ^ (-(4 : ℝ) / 3)
    have hmaj_q_int : IntegrableOn maj_q (Ioi (0 : ℝ)) volume :=
      (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith : -(b + s.im) < 0)).const_mul _
    let ind_q : ℝ → ℝ → ℂ := fun a y =>
      (Ioc (0 : ℝ) (Real.pi / (2 * a) - b - s.im)).indicator
        (fun u => quotDerivStrip a (F a) (tShift a b (s + (u : ℂ) * Complex.I))) y
    have hv_lim : Tendsto (fun a : ℝ => ∫ y : ℝ in Ioi (0 : ℝ), ind_q a y) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ y : ℝ in Ioi (0 : ℝ), quotDerivUhp b F0 (s + (y : ℂ) * Complex.I))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence maj_q ?_ ?_ hmaj_q_int ?_
      · filter_upwards [hF_ev, ha_win] with a ⟨hFc, hFd, hFo, hFr, hFb⟩ ⟨ha0, ha1, hab, _, _⟩
        obtain ⟨_, _, _, _, _, hqc, _, _, _, _, _, _, _, _⟩ :=
          inner_and_quotDerivStrip_spec ha0 ha1 hb hab hCF hFc hFd hFo hFr hFb
        have hpath_c : Continuous (fun u : ℝ => tShift a b (s + (u : ℂ) * Complex.I)) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
        have hsub : ∀ u ∈ Ioc (0 : ℝ) (Real.pi / (2 * a) - b - s.im),
            tShift a b (s + (u : ℂ) * Complex.I) ∈ stripS a b := fun u hu => by
          rw [mem_stripS, (tShift_re_im a b (s + (u : ℂ) * Complex.I)).2, abs_le]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
            Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
          ((hqc.comp hpath_c.continuousOn hsub).aestronglyMeasurable
            measurableSet_Ioc)).mono_measure Measure.restrict_le_self
      · filter_upwards [hF_ev, ha_win] with a ⟨hFc, hFd, hFo, hFr, hFb⟩ ⟨ha0, ha1, hab, _, hare⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hqd1, _, _⟩ :=
          inner_and_quotDerivStrip_spec ha0 ha1 hb hab hCF hFc hFd hFo hFr hFb
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy0 : 0 < y) => ?_
        dsimp [ind_q]; rw [norm_indicator_eq_indicator_norm]
        by_cases hy : y ∈ Ioc (0 : ℝ) (Real.pi / (2 * a) - b - s.im)
        · rw [indicator_of_mem hy]
          set t := tShift a b (s + (y : ℂ) * Complex.I)
          have ht_im : t.im = s.im + y - (Real.pi / (2 * a) - b) := by
            rw [(tShift_re_im a b (s + (y : ℂ) * Complex.I)).2]; simp
          have ht_re : t.re = s.re := by rw [(tShift_re_im a b (s + (y : ℂ) * Complex.I)).1]; simp
          have ht_mem : t ∈ stripS a b := by
            rw [mem_stripS, ht_im, abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hr_pos := rhoS_pos ha0 hb hab ht_mem
          have hrho_lb : (1 / 2 : ℝ) * (y + (b + s.im)) ≤ rhoS a t := by
            unfold rhoS; refine le_min ?_ ?_
            · exact (by linarith [hy.2] : (1 / 2 : ℝ) * (y + (b + s.im)) ≤ (1 / 2 : ℝ) * (Real.pi / (2 * a))).trans
                (hhalf_pi ha0)
            · rw [ht_im, abs_of_nonpos (by linarith [hy.2])]; linarith [abs_nonneg t.re, hy0, hb_pos, hs_im]
          have h1 := (hqd1 ht_mem (by rwa [ht_re])).trans
            ((mul_le_mul_of_nonneg_left (tailL_le_one ha0.le t) (by positivity)).trans_eq (mul_one _))
          have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hrho_lb (by norm_num : -(4 : ℝ) / 3 ≤ 0)
          rw [Real.mul_rpow (by norm_num) (by positivity), one_div, Real.inv_rpow zero_le_two,
            show (-(4 : ℝ) / 3) = -((4 : ℝ) / 3) by ring, Real.rpow_neg zero_le_two, inv_inv,
            show -((4 : ℝ) / 3) = -(4 : ℝ) / 3 by ring] at h2
          have h4 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (4 : ℝ) / 3 ≤ 2)).trans_eq (by norm_num)
          have h3 := h2.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by positivity) _))
          refine h1.trans ?_; dsimp [maj_q]
          linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ K_0_strip * C_F)]
        · rw [indicator_of_notMem hy]; dsimp [maj_q]; positivity
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy0 : 0 < y) => ?_
        have hsy : s + (y : ℂ) * Complex.I ∈ uhp := by simp [uhp]; linarith
        refine (hqd_lim _ hsy).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / (2 * (b + s.im + y + 1)))] with a ⟨ha0, ha_ub⟩
        have h1 : a * (2 * (b + s.im + y + 1)) < Real.pi :=
          (lt_div_iff₀ (by positivity : 0 < 2 * (b + s.im + y + 1))).mp ha_ub
        have hy_le : y ≤ Real.pi / (2 * a) - b - s.im := by
          have : b + s.im + y < Real.pi / (2 * a) := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mpr (by linarith)
          linarith
        dsimp [ind_q]
        rw [indicator_of_mem (show y ∈ Ioc (0 : ℝ) (Real.pi / (2 * a) - b - s.im) from ⟨hy0, hy_le⟩)]
    have hsum := hh_zero.sub (hv_lim.const_mul Complex.I)
    rw [zero_sub] at hsum; unfold quotUhp
    refine hsum.congr' ?_
    filter_upwards [ha_win] with a ⟨_, _, _, hH, _⟩
    unfold quotStrip; rw [wedgeIntegral_zero_apply]
    set L := Real.pi / (2 * a) - b - s.im
    have hL : 0 < L := by dsimp [L]; linarith
    have hre : (tShift a b s).re = s.re := (tShift_re_im a b s).1
    have him : (tShift a b s).im = -L := by rw [(tShift_re_im a b s).2]; dsimp [L]; ring
    rw [hre, him]
    have hind_eq : (∫ y : ℝ in Ioi (0 : ℝ), ind_q a y) =
        ∫ y : ℝ in (0 : ℝ)..L, quotDerivStrip a (F a) (tShift a b (s + (y : ℂ) * Complex.I)) := by
      dsimp [ind_q]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        show Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) L = Ioc (0 : ℝ) L by ext x; simp,
        intervalIntegral.integral_of_le hL.le]
    have hshift_int : (∫ u : ℝ in (0 : ℝ)..(-L), quotDerivStrip a (F a) ((s.re : ℂ) + (u : ℂ) * Complex.I)) =
        -(∫ y : ℝ in (0 : ℝ)..L, quotDerivStrip a (F a) (tShift a b (s + (y : ℂ) * Complex.I))) := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun u : ℝ => quotDerivStrip a (F a) ((s.re : ℂ) + (u : ℂ) * Complex.I)) (-L) (a := (0 : ℝ)) (b := L)
      rw [zero_add, add_neg_cancel, intervalIntegral.integral_symm 0 (-L)] at hc
      have hcongr : (∫ y : ℝ in (0 : ℝ)..L,
          quotDerivStrip a (F a) ((s.re : ℂ) + ((y + -L : ℝ) : ℂ) * Complex.I)) =
          ∫ y : ℝ in (0 : ℝ)..L, quotDerivStrip a (F a) (tShift a b (s + (y : ℂ) * Complex.I)) :=
        intervalIntegral.integral_congr fun y _ => by
          congr 1; apply Complex.ext
          · rw [(tShift_re_im a b (s + (y : ℂ) * Complex.I)).1]; simp
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
            rw [(tShift_re_im a b (s + (y : ℂ) * Complex.I)).2]
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
            dsimp [L]; ring
      rw [← hcongr]; linear_combination hc
    rw [hind_eq, hshift_int]; ring
  have hphi_s : Tendsto (fun a : ℝ => phiStrip a (tShift a b s)) (𝓝[>] (0 : ℝ)) (𝓝 (phi0Uhp b s)) :=
    tendsto_phiStrip_tShift hb_pos hs
  have hphi'_s : Tendsto (fun a : ℝ => -(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a (tShift a b s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (phi0UhpDeriv b s)) := by
    have hcos_lim : Tendsto (fun a : ℝ => Complex.cos ((a : ℂ) * zLim b s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h0 : Tendsto (fun a : ℝ => (a : ℂ) * zLim b s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const (zLim b s)
      have hc := (Complex.continuous_cos.tendsto 0).comp h0
      rw [Complex.cos_zero] at hc; exact hc
    have hm := (hcos_lim.const_mul ((3 * Complex.I / 2 : ℂ))).mul (hphi_s.pow 2)
    have hval : ((3 * Complex.I / 2 : ℂ) * 1) * (phi0Uhp b s) ^ 2 = phi0UhpDeriv b s := by
      unfold phi0Uhp phi0UhpDeriv
      have hzne : zLim b s ≠ 0 := Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb_pos hs)
      field_simp [hzne]
    rw [hval] at hm
    refine hm.congr' ?_
    filter_upwards [ha_win] with a ⟨ha0, _, _, hH, _⟩
    have ht_mem : tShift a b s ∈ stripS a b := by
      rw [mem_stripS, (tShift_re_im a b s).2, abs_le]; exact ⟨by linarith, by linarith⟩
    have hw_lt := stripS_im_lt ha0 hb ht_mem
    have hc_ne : Complex.cosh ((a : ℂ) * tShift a b s) ≠ 0 := fun h0 => by
      have hs1 := sepUnit_re_pos_of_abs_im_lt hw_lt; rw [h0, Complex.zero_re] at hs1; exact lt_irrefl 0 hs1.1
    obtain ⟨_, hsh⟩ := cosh_sinh_tShift ha0.ne' s
    have hsh_eq : Complex.sinh ((a : ℂ) * tShift a b s) = -Complex.I * Complex.cos ((a : ℂ) * zLim b s) := by
      calc Complex.sinh ((a : ℂ) * tShift a b s)
          = -(Complex.I * Complex.I) * Complex.sinh ((a : ℂ) * tShift a b s) := by
            rw [Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I * (Complex.I * Complex.sinh ((a : ℂ) * tShift a b s)) := by ring
        _ = -Complex.I * Complex.cos ((a : ℂ) * zLim b s) := by rw [hsh]
    rw [(cos_sin_three_fStrip hw_lt).2, hsh_eq]; unfold phiStrip
    push_cast; field_simp [hc_ne]
  exact ⟨by simpa only [scalarGreenStrip, scalarGreenUhp] using hphi_s.mul hQ_lim,
    by simpa only [scalarGreenStripDeriv, scalarGreenUhpDeriv] using
      (hphi'_s.mul hQ_lim).add ((hphi_s.inv₀ (hphi0_ne s hs)).mul (hinner_lim s hs))⟩

end R01
end Splitting
end SmallParameterStandardMap
