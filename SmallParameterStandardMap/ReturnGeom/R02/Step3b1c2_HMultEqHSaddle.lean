module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3b1c1_ChartCentersAndTrace
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public section

/-!
# `R02` Stage 3b1c2: Exact Identification `h_mult k = Splitting.R01.hSaddle (K k)`

Builds on `Step3b1c1_ChartCentersAndTrace` to prove `h_mult_eq_hSaddle_of_conn_data`:
any `IsSymmetricConnectionData d_plus d_minus h_mult` satisfies
`h_mult k = Splitting.R01.hSaddle (SmallParameterStandardMap.K k)` eventually as `k ↓ 0`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

private lemma tendsto_Q_conn_atTop_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => Q_conn 1 (a * (3 * (m : ℝ)))) atTop (𝓝 (2 * ω)) := by
  have hmul : Tendsto (fun m : ℕ => a * (3 * (m : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop ha (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hatan : Tendsto (fun m : ℕ => Real.arctan (Real.exp (a * (3 * (m : ℝ))))) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (Real.tendsto_exp_atTop.comp hmul)
  have h1 := (((((hatan.const_mul 4).sub_const Real.pi).const_mul (1 : ℝ)).div_const 3).const_add Real.pi)
  have hval : Real.pi + 1 * (4 * (Real.pi / 2) - Real.pi) / 3 = 2 * ω := by unfold ω; ring
  simpa only [Q_conn, hval] using h1

private lemma tendsto_Y_conn_atTop_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => Y_conn 1 (a * (3 * (m : ℝ)))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun m : ℕ => a * (3 * (m : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop ha (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hneg : Tendsto (fun m : ℕ => Real.exp (-(a * (3 * (m : ℝ))))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hdom : Tendsto (fun m : ℕ => (4 / 3 : ℝ) * Real.exp (-(a * (3 * (m : ℝ))))) atTop (𝓝 0) := by
    simpa using hneg.const_mul (4 / 3 : ℝ)
  refine squeeze_zero_norm (fun m : ℕ => ?_) hdom
  rw [Real.norm_eq_abs]; unfold Y_conn
  have hpos : 0 < Real.exp (a * (3 * (m : ℝ))) := Real.exp_pos _
  have hnonneg : 0 ≤ 1 * (4 / 3) * (Real.exp (a * (3 * (m : ℝ))) / (1 + Real.exp (2 * (a * (3 * (m : ℝ)))))) := by positivity
  rw [abs_of_nonneg hnonneg, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2 : Real.exp (2 * (a * (3 * (m : ℝ)))) = Real.exp (a * (3 * (m : ℝ))) * Real.exp (a * (3 * (m : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) hpos, one_mul]
  nlinarith

private lemma exp_add_exp_neg_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (heq : Real.exp x + Real.exp (-x) = Real.exp y + Real.exp (-y)) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hdiff : (Real.exp y + Real.exp (-y)) - (Real.exp x + Real.exp (-x)) =
        (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring
    have hf1 : 0 < Real.exp y - Real.exp x := sub_pos.mpr (Real.exp_lt_exp.mpr hlt)
    have hf2 : 0 < 1 - Real.exp (-(x + y)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    linarith [mul_pos hf1 hf2]
  · rfl
  · have hdiff : (Real.exp x + Real.exp (-x)) - (Real.exp y + Real.exp (-y)) =
        (Real.exp x - Real.exp y) * (1 - Real.exp (-(y + x))) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring
    have hf1 : 0 < Real.exp x - Real.exp y := sub_pos.mpr (Real.exp_lt_exp.mpr hgt)
    have hf2 : 0 < 1 - Real.exp (-(y + x)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    linarith [mul_pos hf1 hf2]

private lemma radianStep3_fix_of_torus_fix {k X_s p_s : ℝ}
    (hk0 : 0 < k) (hK32 : SmallParameterStandardMap.K k ≤ 1 / 32)
    (hps_ω : |p_s - ω| ≤ 1 / 4)
    (htor3 : radianToTorus ((Splitting.R01.radianStep (SmallParameterStandardMap.K k))^[3] (X_s, p_s)) = radianToTorus (X_s, p_s)) :
    (Splitting.R01.radianStep (SmallParameterStandardMap.K k))^[3] (X_s, p_s) = (X_s + 2 * Real.pi, p_s) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  set s1 := Splitting.R01.radianStep K (X_s, p_s)
  set s2 := Splitting.R01.radianStep K s1
  set s3 := Splitting.R01.radianStep K s2
  have htor_eq' : radianToTorus s3 = radianToTorus (X_s, p_s) := htor3
  have hX_int : ∃ m : ℤ, s3.1 - X_s = (m : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Prod.fst htor_eq'
    unfold radianToTorus at h1; dsimp only at h1
    rw [QuotientAddGroup.eq_iff_sub_mem] at h1
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
    refine ⟨m, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hm
    have hsub : (s3.1 - X_s) / (2 * Real.pi) = (m : ℝ) := by
      have hdiv : (s3.1 - X_s) / (2 * Real.pi) = s3.1 / (2 * Real.pi) - X_s / (2 * Real.pi) := by ring
      linarith [hm]
    exact (div_eq_iff Real.two_pi_pos.ne').mp hsub
  have hp_int : ∃ m : ℤ, s3.2 - p_s = (m : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Prod.snd htor_eq'
    unfold radianToTorus at h1; dsimp only at h1
    rw [QuotientAddGroup.eq_iff_sub_mem] at h1
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
    refine ⟨m, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hm
    have hsub : (s3.2 - p_s) / (2 * Real.pi) = (m : ℝ) := by
      have hdiv : (s3.2 - p_s) / (2 * Real.pi) = s3.2 / (2 * Real.pi) - p_s / (2 * Real.pi) := by ring
      linarith [hm]
    exact (div_eq_iff Real.two_pi_pos.ne').mp hsub
  have hp1 : |s1.2 - p_s| ≤ K := by
    dsimp [s1, Splitting.R01.radianStep]; rw [add_sub_cancel_left, abs_mul, abs_of_pos hK0]
    nlinarith [Real.abs_sin_le_one X_s]
  have hp2 : |s2.2 - s1.2| ≤ K := by
    dsimp [s2, Splitting.R01.radianStep]; rw [add_sub_cancel_left, abs_mul, abs_of_pos hK0]
    nlinarith [Real.abs_sin_le_one s1.1]
  have hp3 : |s3.2 - s2.2| ≤ K := by
    dsimp [s3, Splitting.R01.radianStep]; rw [add_sub_cancel_left, abs_mul, abs_of_pos hK0]
    nlinarith [Real.abs_sin_le_one s2.1]
  have hdp : |s3.2 - p_s| ≤ 3 * K := by
    have t1 := abs_sub_le s3.2 s2.2 p_s; have t2 := abs_sub_le s2.2 s1.2 p_s; linarith
  have hX_sum : s3.1 - X_s = s1.2 + s2.2 + s3.2 := by dsimp [s3, s2, s1, Splitting.R01.radianStep]; ring
  have hdX : |(s3.1 - X_s) - 2 * Real.pi| ≤ 1 := by
    have h3ω : 2 * Real.pi = ω + ω + ω := by unfold ω; ring
    rw [hX_sum, h3ω]
    have hrew : s1.2 + s2.2 + s3.2 - (ω + ω + ω) = (s1.2 - ω) + (s2.2 - ω) + (s3.2 - ω) := by ring
    rw [hrew]
    have a1 : |s1.2 - ω| ≤ 1 / 4 + K := by have := abs_sub_le s1.2 p_s ω; linarith
    have a2 : |s2.2 - ω| ≤ 1 / 4 + 2 * K := by have := abs_sub_le s2.2 s1.2 ω; linarith
    have a3 : |s3.2 - ω| ≤ 1 / 4 + 3 * K := by have := abs_sub_le s3.2 s2.2 ω; linarith
    have t1 := abs_add_le ((s1.2 - ω) + (s2.2 - ω)) (s3.2 - ω)
    have t2 := abs_add_le (s1.2 - ω) (s2.2 - ω)
    linarith
  obtain ⟨mX, hmX⟩ := hX_int; obtain ⟨mp, hmp⟩ := hp_int
  have hmp0 : mp = 0 := by
    rw [hmp, abs_mul, abs_of_pos Real.two_pi_pos] at hdp
    have hlt : |(mp : ℝ)| < 1 := by nlinarith [Real.pi_gt_three]
    have hltZ : |mp| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at hltZ; omega
  have hmX1 : mX = 1 := by
    rw [hmX] at hdX
    have hrew : (mX : ℝ) * (2 * Real.pi) - 2 * Real.pi = ((mX - 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hrew, abs_mul, abs_of_pos Real.two_pi_pos] at hdX
    have hlt : |((mX - 1 : ℤ) : ℝ)| < 1 := by nlinarith [Real.pi_gt_three]
    have hltZ : |mX - 1| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at hltZ; omega
  subst hmp0; subst hmX1
  simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul] at hmp hmX
  change s3 = (X_s + 2 * Real.pi, p_s)
  exact Prod.ext (by linarith only [hmX]) (by linarith only [hmp])

private lemma slowStep3_fix_of_radianStep3_fix {k X_s p_s : ℝ}
    (hk0 : 0 < k) (hKinv5 : SmallParameterStandardMap.K k ≤ kMaxInv 5)
    (hrad3 : (Splitting.R01.radianStep (SmallParameterStandardMap.K k))^[3] (X_s, p_s) = (X_s + 2 * Real.pi, p_s)) :
    slowStep3 (SmallParameterStandardMap.K k) (radToSlow (SmallParameterStandardMap.K k) ((X_s : ℂ), (p_s : ℂ))) =
      radToSlow (SmallParameterStandardMap.K k) ((X_s : ℂ), (p_s : ℂ)) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have hKinv5' : |K| ≤ kMaxInv 5 := by rwa [abs_of_pos hK0]
  have hKinv0 : |K| ≤ kMaxInv 0 := hKinv5'.trans (by unfold kMaxInv; gcongr; norm_num)
  have hrad_real : ∀ z : ℝ × ℝ,
      radianStepC K ((z.1 : ℂ), (z.2 : ℂ)) =
        (((Splitting.R01.radianStep K z).1 : ℂ), ((Splitting.R01.radianStep K z).2 : ℂ)) := fun z => by
    unfold radianStepC Splitting.R01.radianStep; dsimp only
    refine Prod.ext ?_ ?_ <;> (push_cast; rfl)
  have h1 : ∀ z : ℝ × ℝ, slowStep K (radToSlow K ((z.1 : ℂ), (z.2 : ℂ))) =
      radToSlow K (((Splitting.R01.radianStep K z).1 : ℂ), ((Splitting.R01.radianStep K z).2 : ℂ)) := fun z => by
    unfold slowStep; rw [slowToRad_radToSlow (ρ := 0) le_rfl hK0 (by simp) hKinv0, hrad_real]
  change slowStep3 K (radToSlow K ((X_s : ℂ), (p_s : ℂ))) = radToSlow K ((X_s : ℂ), (p_s : ℂ))
  unfold slowStep3; dsimp only
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  rw [h1 (X_s, p_s), h1, h1]
  have h3 : Splitting.R01.radianStep K (Splitting.R01.radianStep K (Splitting.R01.radianStep K (X_s, p_s))) =
      (X_s + 2 * Real.pi, p_s) := hrad3
  rw [h3]
  have hadd := radToSlow_add_two_pi (ρ := 0) (K := K) (z := ((X_s : ℂ), (p_s : ℂ))) le_rfl (by simp) hKinv0
  have hcast : ((X_s + 2 * Real.pi : ℝ) : ℂ) = (X_s : ℂ) + 2 * (Real.pi : ℂ) := by push_cast; ring
  rw [hcast, hadd]; simp

/-- Any `IsSymmetricConnectionData d_plus d_minus h_mult` has `h_mult k = Splitting.R01.hSaddle (K k)`
eventually for `k ↓ 0`. -/
theorem h_mult_eq_hSaddle_of_conn_data (pack : SaddleChartsPack)
    {d_plus d_minus h_mult : ℝ → ℝ}
    (hconn : IsSymmetricConnectionData d_plus d_minus h_mult) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), h_mult k = Splitting.R01.hSaddle (SmallParameterStandardMap.K k) := by
  obtain ⟨hpos, _, err, herr_lim, hdata⟩ := hconn
  obtain ⟨K_z, hKz, hΨ0⟩ := psiChart12_zero_eq pack
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      change 0 < 2 * Real.pi * k; positivity
  set δ_z : ℝ := min (pack.r_inv / 4) (min (pack.ρ₂ / 8) (pack.r_inv / 128) / (pack.L_inv + 1))
  have hδz_pos : 0 < δ_z := by
    dsimp [δ_z]; have := pack.hr_inv; have := pack.hρ₂; have := pack.hLinv_pos; positivity
  have herr_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ), err k < min (δ_z / 8) (1 / 16) :=
    herr_lim.eventually (Iio_mem_nhds (by positivity))
  have hK_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      K k ≤ min (min pack.K₀ K_z) (min (kMaxInv 5) (min (1 / 32) ((δ_z / 800) ^ 2))) :=
    hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (by have := pack.hK₀; have := kMaxInv_pos 5; positivity)))
  have hh_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ), Splitting.R01.hSaddle (K k) < 1 / 4 :=
    (Splitting.R01.tendsto_hSaddle_zero.comp hKt).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [self_mem_nhdsWithin, hpos, hdata, herr_sm, hK_sm, hh_sm] with
      k (hk0 : 0 < k) hhm_pos hp0_data herr_lt hK_le hh_lt
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  have ha0 : 0 < aScale k := by rw [← aOfK_K_eq_aScale]; exact aOfK_pos hK0
  have hKK₀ : K ≤ pack.K₀ := hK_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKKz : K ≤ K_z := hK_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKinv5 : K ≤ kMaxInv 5 := hK_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hK32 : K ≤ 1 / 32 := hK_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hKsq : Real.sqrt K ≤ δ_z / 800 := by
    have h1 : K ≤ (δ_z / 800) ^ 2 := hK_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc Real.sqrt K ≤ Real.sqrt ((δ_z / 800) ^ 2) := Real.sqrt_le_sqrt h1
      _ = δ_z / 800 := Real.sqrt_sq (by positivity)
  obtain ⟨p0, _, hp0_3, hp0_tr, hsheets⟩ := hp0_data
  obtain ⟨orb, _, _, _, horb_bd, ⟨r_plus, _, hlim_plus, _⟩, _⟩ := hsheets true
  set q_rad : ℕ → ℝ := fun m => (orb (3 * (m : ℤ))).1 - (m : ℝ) * (2 * Real.pi)
  set p_rad : ℕ → ℝ := fun m => (orb (3 * (m : ℤ))).2
  have hq_bd : ∀ m : ℕ, |q_rad m - Q_conn 1 (aScale k * (3 * (m : ℝ)))| ≤ err k := fun m => by
    have h1 := (horb_bd (3 * (m : ℤ))).1
    have h3ω : ((3 * (m : ℤ) : ℤ) : ℝ) * ω = (m : ℝ) * (2 * Real.pi) := by unfold ω; push_cast; ring
    have heq : q_rad m - Q_conn 1 (aScale k * (3 * (m : ℝ))) =
        (orb (3 * (m : ℤ))).1 - (((3 * (m : ℤ) : ℤ) : ℝ) * ω + Q_conn 1 (aScale k * ((3 * (m : ℤ) : ℤ) : ℝ))) := by
      dsimp only [q_rad]; rw [h3ω]; push_cast; ring
    rw [heq]; exact h1
  have hp_bd : ∀ m : ℕ, |(p_rad m - P_K k (q_rad m)) / aScale k - Y_conn 1 (aScale k * (3 * (m : ℝ)))| ≤ err k := fun m => by
    have h1 := (horb_bd (3 * (m : ℤ))).2
    have hPK : P_K k (orb (3 * (m : ℤ))).1 = P_K k (q_rad m) := by
      have heq : (orb (3 * (m : ℤ))).1 = q_rad m + ((m : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [q_rad]; push_cast; ring
      rw [heq, P_K_add_two_pi_int]
    have h3m : aScale k * ((3 * (m : ℤ) : ℤ) : ℝ) = aScale k * (3 * (m : ℝ)) := by push_cast; ring
    rw [hPK, h3m] at h1; exact h1
  have hQ_lim := tendsto_Q_conn_atTop_pos ha0
  have hY_lim := tendsto_Y_conn_atTop_zero ha0
  have hPK_bd : ∀ x : ℝ, |P_K k x - ω| ≤ K := fun x => by
    rw [P_K_eq_sub_omega]; simp only [sub_sub_cancel_left, abs_neg, abs_mul, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [show |SmallParameterStandardMap.K k| = K from abs_of_pos hK0]
    have h1 := Real.abs_sin_le_one x; have h2 := Real.abs_sin_le_one (x - ω)
    have h3 : |Real.sin x - Real.sin (x - ω)| ≤ 2 := by
      have := abs_sub (Real.sin x) (Real.sin (x - ω)); linarith
    nlinarith
  have ha_le1 : aScale k ≤ 1 := by
    have hsq : aScale k ^ 2 = K ^ 3 / 8 := by rw [← aOfK_K_eq_aScale]; exact aOfK_sq hK0.le
    nlinarith [sq_nonneg K]
  have hcomp_ev : ∀ᶠ m : ℕ in atTop,
      (q_rad m, p_rad m) ∈ Icc (2 * ω - 1) (2 * ω + 1) ×ˢ Icc (ω - 2) (ω + 2) := by
    filter_upwards [hQ_lim.eventually (Metric.ball_mem_nhds (2 * ω) (by norm_num : (0 : ℝ) < 1 / 2)),
      hY_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with m hmQ hmY
    simp only [Real.dist_eq, sub_zero] at hmQ hmY
    have hmY' : |Y_conn 1 (aScale k * (3 * (m : ℝ)))| < 1 / 2 := hmY
    have hq1 := hq_bd m; have hp1 := hp_bd m
    have herr16 : err k < 1 / 16 := herr_lt.trans_le (min_le_right _ _)
    have hq_dist : |q_rad m - 2 * ω| ≤ 1 := by
      have := abs_sub_le (q_rad m) (Q_conn 1 (aScale k * (3 * (m : ℝ)))) (2 * ω); linarith
    have hp_dist : |p_rad m - ω| ≤ 2 := by
      have hdiv : |(p_rad m - P_K k (q_rad m)) / aScale k| ≤ 1 := by
        have := abs_sub_le ((p_rad m - P_K k (q_rad m)) / aScale k) (Y_conn 1 (aScale k * (3 * (m : ℝ)))) 0
        rw [sub_zero, sub_zero] at this; linarith
      rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0] at hdiv
      have hPK1 := hPK_bd (q_rad m)
      have := abs_sub_le (p_rad m) (P_K k (q_rad m)) ω; linarith
    exact ⟨⟨by linarith [(abs_le.mp hq_dist).1], by linarith [(abs_le.mp hq_dist).2]⟩,
           ⟨by linarith [(abs_le.mp hp_dist).1], by linarith [(abs_le.mp hp_dist).2]⟩⟩
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hcomp_ev
  have hcomp : IsCompact (Icc (2 * ω - 1) (2 * ω + 1) ×ˢ Icc (ω - 2) (ω + 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨X_s, p_s⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun n : ℕ => hm₀ (n + m₀) (Nat.le_add_left m₀ n))
  have hshift_top : Tendsto (fun j : ℕ => φ j + m₀) atTop atTop :=
    (tendsto_add_atTop_nat m₀).comp hφ_mono.tendsto_atTop
  have hX_lim : Tendsto (fun j => q_rad (φ j + m₀)) atTop (𝓝 X_s) := continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hp_lim : Tendsto (fun j => p_rad (φ j + m₀)) atTop (𝓝 p_s) := continuous_snd.continuousAt.tendsto.comp hφ_lim
  have htor_eq : radianToTorus (X_s, p_s) = (standardMap k)^[r_plus.val] p0 := by
    have hcont : Continuous radianToTorus := by unfold radianToTorus; fun_prop
    have h1 : Tendsto (fun j => radianToTorus (q_rad (φ j + m₀), p_rad (φ j + m₀))) atTop (𝓝 (radianToTorus (X_s, p_s))) :=
      hcont.continuousAt.tendsto.comp hφ_lim
    have h2 : ∀ j, radianToTorus (q_rad (φ j + m₀), p_rad (φ j + m₀)) = radianToTorus (orb (3 * ((φ j + m₀ : ℕ) : ℤ))) := fun j => by
      have heq : (orb (3 * ((φ j + m₀ : ℕ) : ℤ))) =
          (q_rad (φ j + m₀) + ((φ j + m₀ : ℤ) : ℝ) * (2 * Real.pi), p_rad (φ j + m₀)) := by
        ext <;> simp [q_rad, p_rad]
      rw [heq]; unfold radianToTorus; ext
      · dsimp only
        have hdiv : (q_rad (φ j + m₀) + ((φ j + m₀ : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
            q_rad (φ j + m₀) / (2 * Real.pi) + ((φ j + m₀ : ℤ) : ℤ) • (1 : ℝ) := by
          simp only [zsmul_eq_mul, mul_one]; field_simp [Real.pi_pos.ne']
        rw [hdiv, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
      · rfl
    simp_rw [h2] at h1
    exact tendsto_nhds_unique h1 (hlim_plus.comp hshift_top)
  have hXs_bd : |X_s - 2 * ω| ≤ err k :=
    le_of_tendsto ((hX_lim.sub (hQ_lim.comp hshift_top)).abs) (Eventually.of_forall fun j => hq_bd (φ j + m₀))
  have hps_bd : |(p_s - P_K k X_s) / aScale k| ≤ err k := by
    have hPK_cont : Continuous (P_K k) := by unfold P_K; fun_prop
    have hlim_lhs : Tendsto (fun j => |(p_rad (φ j + m₀) - P_K k (q_rad (φ j + m₀))) / aScale k -
        Y_conn 1 (aScale k * (3 * ((φ j + m₀ : ℕ) : ℝ)))|) atTop (𝓝 |(p_s - P_K k X_s) / aScale k - 0|) :=
      (((hp_lim.sub (hPK_cont.continuousAt.tendsto.comp hX_lim)).div_const (aScale k)).sub
        (hY_lim.comp hshift_top)).abs
    rw [sub_zero] at hlim_lhs
    exact le_of_tendsto hlim_lhs (Eventually.of_forall fun j => hp_bd (φ j + m₀))
  have hps_ω : |p_s - ω| ≤ 1 / 4 := by
    have herr16 : err k < 1 / 16 := herr_lt.trans_le (min_le_right _ _)
    have h1 : |p_s - P_K k X_s| ≤ err k * aScale k := by rwa [abs_div, abs_of_pos ha0, div_le_iff₀ ha0] at hps_bd
    have h2 := hPK_bd X_s
    have htri := abs_sub_le p_s (P_K k X_s) ω; nlinarith [ha0]
  have htor3 : radianToTorus ((Splitting.R01.radianStep K)^[3] (X_s, p_s)) = radianToTorus (X_s, p_s) := by
    have hf : ∀ n : ℕ, radianToTorus ((Splitting.R01.radianStep K)^[n] (X_s, p_s)) =
        (standardMap k)^[n] (radianToTorus (X_s, p_s)) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← standardMap_radianToTorus, ih]
    rw [hf 3, htor_eq, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hp0_3]
  have hstep3_zs : slowStep3 K (radToSlow K ((X_s : ℂ), (p_s : ℂ))) = radToSlow K ((X_s : ℂ), (p_s : ℂ)) :=
    slowStep3_fix_of_radianStep3_fix hk0 hKinv5 (radianStep3_fix_of_torus_fix hk0 hK32 hps_ω htor3)
  set z_s := radToSlow K ((X_s : ℂ), (p_s : ℂ))
  set z₂ : ℂ × ℂ := (2 * (ω : ℂ), 0)
  have hzs_cl : ‖z_s - z₂‖ < δ_z := by
    have h1 := radToSlow_close_of_PK hk0 hKinv5 hXs_bd (by simpa using hps_bd) (by norm_num : |(0 : ℝ)| ≤ 2)
    have herr_8 : err k < δ_z / 8 := herr_lt.trans_le (min_le_left _ _)
    have hcast : (((2 * ω : ℝ) : ℂ), ((0 : ℝ) : ℂ)) = z₂ := by simp [z₂]
    rw [hcast] at h1; linarith
  have hΨ2_0 := (hΨ0 hK0 (le_min hKK₀ hKKz)).2
  have hzs_ball : z_s ∈ ball z₂ (pack.r_inv / 2) := by
    rw [mem_ball, dist_eq_norm]
    exact hzs_cl.trans_le ((min_le_left _ _).trans (by linarith [pack.hr_inv]))
  set u_s := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) 2 z_s
  have hΨinv_z2 : psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) 2 z₂ = (0, 0) := by
    rw [← hΨ2_0]; exact (pack.Ψinv_left hK0 hKK₀ (0, 0) (mem_ball_self (by have := pack.hr_inv; positivity))).2
  have hus_in : u_s ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) := by
    rw [mem_ball_zero_iff]
    have hlip := (pack.Ψinv_lip hK0 hKK₀).2 z_s hzs_ball z₂ (mem_ball_self (by have := pack.hr_inv; positivity))
    rw [hΨinv_z2] at hlip
    change ‖u_s - 0‖ ≤ pack.L_inv * ‖z_s - z₂‖ at hlip
    rw [sub_zero] at hlip
    have hδ_le : δ_z ≤ min (pack.ρ₂ / 8) (pack.r_inv / 128) / (pack.L_inv + 1) := min_le_right _ _
    have h1 : pack.L_inv * δ_z < min (pack.ρ₂ / 8) (pack.r_inv / 128) := by
      have h3 : (pack.L_inv + 1) * δ_z ≤ min (pack.ρ₂ / 8) (pack.r_inv / 128) := by
        rwa [le_div_iff₀ (by linarith [pack.hLinv_pos]), mul_comm] at hδ_le
      nlinarith [hδz_pos]
    have h2 := hlip.trans_lt ((mul_lt_mul_of_pos_left hzs_cl pack.hLinv_pos).trans h1)
    exact lt_min (h2.trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂])))
      (h2.trans_le ((min_le_right _ _).trans (by linarith [pack.hr_inv])))
  have hΨu : psiChart K (pack.Φ_sym K) (pack.A_can K) 2 u_s = z_s :=
    (pack.Ψinv2_props hK0 hKK₀ z_s (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv) hzs_ball)).2.2.2
  have hΨsig : psiChart K (pack.Φ_sym K) (pack.A_can K) 2 (sigmaCan (Splitting.R01.hSaddle K) (pack.A_can K) u_s) = z_s := by
    rw [← pack.Ψ_step3 hK0 hKK₀ 2 u_s (ball_subset_ball (min_le_left _ _) hus_in), hΨu, hstep3_zs]
  obtain ⟨hprod_RA, hsig_in⟩ := sigmaCan_ball64_to_ball32 hK0 hKK₀ hh_lt.le hus_in
  have hfix : sigmaCan (Splitting.R01.hSaddle K) (pack.A_can K) u_s = u_s := by
    have h1 := congrArg (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) 2) hΨsig
    rwa [(pack.Ψinv_left hK0 hKK₀ _ hsig_in).2] at h1
  have hu0 : u_s = (0, 0) :=
    sigmaCan_fixed_eq_zero (pack.hSaddle_bds hK0 hKK₀).1 hprod_RA (pack.A_bd hK0 hKK₀) hfix
  have hzs_eq : z_s = z₂ := by rw [← hΨu, hu0, hΨ2_0]
  have hrad_eq : ((X_s : ℂ), (p_s : ℂ)) = slowToRad K z₂ := by
    have hKinv0 : |K| ≤ kMaxInv 0 := (by rwa [abs_of_pos hK0] : |K| ≤ kMaxInv 5).trans (by unfold kMaxInv; gcongr; norm_num)
    rw [← hzs_eq]; exact (slowToRad_radToSlow (ρ := 0) le_rfl hK0 (by simp) hKinv0).symm
  have hp_eq : radianToTorus ((slowToRad K z₂).1.re, (slowToRad K z₂).2.re) = (standardMap k)^[r_plus.val] p0 := by
    rw [← hrad_eq]; simpa using htor_eq
  have htr_eq : Real.exp (h_mult k) + Real.exp (-h_mult k) =
      Real.exp (Splitting.R01.hSaddle K) + Real.exp (-Splitting.R01.hSaddle K) := by
    rw [← hp0_tr, ← cocycleProd3_trace_shift (standardMap k) (standardDerivMat k) hp0_3 r_plus, ← hp_eq]
    exact trace_saddle_slowToRad_z2 pack hk0 hKK₀ hKinv5 hΨ2_0
  exact exp_add_exp_neg_inj hhm_pos (pack.hSaddle_bds hK0 hKK₀).1 htr_eq

end SmallParameterStandardMap.ReturnGeom.R02
