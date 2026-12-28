module

public import SmallParameterStandardMap.TwoPeak.R18.Step6b_CenteredGerm
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a1b_GermDetOne

@[expose] public section

/-!
# `R18` Step 7b1b1: Finite-Window Germ Convergence, Displaced `fastLift` & Terminal Continuation

Provides the finite-window analytic and real-orbit convergence bridges for `R07` L18, L92, L111–137:
1. Exact entire inverse `limitingCenteredPhysicalStepInv` of `limitingCenteredPhysicalStep` and
   `actionFrame` inverse formula.
2. Real displaced-orbit `fastLift` & `returnDeriv` convergence (`real_displaced_fastLift_tendsto`)
   from `F.analytic_germs` delay asymptotics + `Step6b_CenteredGerm.centered_step_and_deriv_tendsto`.
3. Forward and backward real branch consistency on `goodCarrier` (`real_step_consistency_fwd` /
   `real_step_consistency_bwd`).
4. Bounded terminal-segment holomorphic continuation on small complex disks (`terminal_holo_continuation`)
   with `det = 1`, uniform entry bounds, and real-orbit step convergence (`terminal_real_step_tendsto`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. `actionFrame` Inverse & Exact Entire Inverse of `limitingCenteredPhysicalStep` -/

lemma actionFrame_det_eq (s : ℝ) : (actionFrame s).det = -s / (2 * Real.pi) ^ 2 := by
  simp only [actionFrame, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

lemma matAppComplex_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    matAppComplex (A * B) z = matAppComplex A (matAppComplex B z) := by
  ext <;> simp only [matAppComplex, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring

lemma matAppComplex_one (z : ℂ × ℂ) : matAppComplex (1 : Matrix (Fin 2) (Fin 2) ℝ) z = z := by
  ext <;> simp [matAppComplex]

/-- Explicit entire inverse of `limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀` on `ℂ × ℂ`. -/
def limitingCenteredPhysicalStepInv (D_plus D_minus s : ℝ) (i : Bool)
    (q₀ _p₀ : ℝ) (ζ : ℂ × ℂ) : ℂ × ℂ :=
  let B := actionFrame s
  let dq_dp := matAppComplex B⁻¹ ζ
  let K : ℝ := 2 * Real.pi * (sheetD D_plus D_minus i / |s|)
  let dq_prev : ℂ := dq_dp.2
  let dp_prev : ℂ := 2 * dq_dp.2 - dq_dp.1 +
    (K : ℂ) * (Complex.sin ((q₀ : ℂ) + dq_dp.2) - Complex.sin (q₀ : ℂ))
  matAppComplex B (dq_prev, dp_prev)

lemma limitingCenteredPhysicalStep_left_inv (D_plus D_minus : ℝ) {s : ℝ} (hs : s ≠ 0)
    (i : Bool) (q₀ p₀ : ℝ) (ζ : ℂ × ℂ) :
    limitingCenteredPhysicalStepInv D_plus D_minus s i q₀ p₀
      (limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀ ζ) = ζ := by
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hdet : (actionFrame s).det ≠ 0 := by rw [actionFrame_det_eq]; exact div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 hpi)
  have hinvL : (actionFrame s)⁻¹ * actionFrame s = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hinvR : actionFrame s * (actionFrame s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  dsimp only [limitingCenteredPhysicalStepInv, limitingCenteredPhysicalStep, limitingComplexStep]
  rw [← matAppComplex_mul, hinvL, matAppComplex_one]
  set w := matAppComplex (actionFrame s)⁻¹ ζ
  have hpair :
      ((2 * ((q₀ : ℂ) + w.1) - ((p₀ : ℂ) + w.2) +
            2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin ((q₀ : ℂ) + w.1) -
          (2 * (q₀ : ℂ) - (p₀ : ℂ) + 2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin (q₀ : ℂ)),
        (q₀ : ℂ) + w.1 - (q₀ : ℂ)).2,
      2 * (2 * ((q₀ : ℂ) + w.1) - ((p₀ : ℂ) + w.2) +
            2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin ((q₀ : ℂ) + w.1) -
          (2 * (q₀ : ℂ) - (p₀ : ℂ) + 2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin (q₀ : ℂ)),
        (q₀ : ℂ) + w.1 - (q₀ : ℂ)).2 -
      (2 * ((q₀ : ℂ) + w.1) - ((p₀ : ℂ) + w.2) +
            2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin ((q₀ : ℂ) + w.1) -
          (2 * (q₀ : ℂ) - (p₀ : ℂ) + 2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin (q₀ : ℂ)),
        (q₀ : ℂ) + w.1 - (q₀ : ℂ)).1 +
      ((2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℝ) : ℂ) *
        (Complex.sin ((q₀ : ℂ) + (2 * ((q₀ : ℂ) + w.1) - ((p₀ : ℂ) + w.2) +
            2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin ((q₀ : ℂ) + w.1) -
          (2 * (q₀ : ℂ) - (p₀ : ℂ) + 2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin (q₀ : ℂ)),
        (q₀ : ℂ) + w.1 - (q₀ : ℂ)).2) - Complex.sin (q₀ : ℂ))) = w := by
    ext
    · dsimp only; simp only [add_sub_cancel_left]
    · dsimp only; simp only [add_sub_cancel_left]; push_cast; ring
  rw [hpair, ← matAppComplex_mul, hinvR, matAppComplex_one]

lemma limitingCenteredPhysicalStep_right_inv (D_plus D_minus : ℝ) {s : ℝ} (hs : s ≠ 0)
    (i : Bool) (q₀ p₀ : ℝ) (ζ : ℂ × ℂ) :
    limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀
      (limitingCenteredPhysicalStepInv D_plus D_minus s i q₀ p₀ ζ) = ζ := by
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hdet : (actionFrame s).det ≠ 0 := by rw [actionFrame_det_eq]; exact div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 hpi)
  have hinvL : (actionFrame s)⁻¹ * actionFrame s = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hinvR : actionFrame s * (actionFrame s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  dsimp only [limitingCenteredPhysicalStep, limitingCenteredPhysicalStepInv, limitingComplexStep]
  rw [← matAppComplex_mul, hinvL, matAppComplex_one]
  set w := matAppComplex (actionFrame s)⁻¹ ζ
  set u := (w.2, 2 * w.2 - w.1 + ((2 * Real.pi * (sheetD D_plus D_minus i / |s|) : ℝ) : ℂ) *
    (Complex.sin ((q₀ : ℂ) + w.2) - Complex.sin (q₀ : ℂ)))
  have hpair :
      (2 * ((q₀ : ℂ) + u.1) - ((p₀ : ℂ) + u.2) +
          2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin ((q₀ : ℂ) + u.1) -
        (2 * (q₀ : ℂ) - (p₀ : ℂ) + 2 * (Real.pi : ℂ) * ((sheetD D_plus D_minus i : ℂ) / ((|s| : ℝ) : ℂ)) * Complex.sin (q₀ : ℂ)),
      (q₀ : ℂ) + u.1 - (q₀ : ℂ)) = w := by
    ext <;> dsimp only [u] <;> push_cast <;> ring
  rw [hpair, ← matAppComplex_mul, hinvR, matAppComplex_one]

lemma continuous_limitingCenteredPhysicalStep (D_plus D_minus s : ℝ) (i : Bool) (q₀ p₀ : ℝ) :
    Continuous (limitingCenteredPhysicalStep D_plus D_minus s i q₀ p₀) := by
  unfold limitingCenteredPhysicalStep limitingComplexStep matAppComplex; fun_prop

lemma continuous_limitingCenteredPhysicalStepInv (D_plus D_minus s : ℝ) (i : Bool) (q₀ p₀ : ℝ) :
    Continuous (limitingCenteredPhysicalStepInv D_plus D_minus s i q₀ p₀) := by
  unfold limitingCenteredPhysicalStepInv matAppComplex; fun_prop

/-! ## 2. Real Displaced-Orbit `fastLift` & `returnDeriv` Compatibility (`R07` L18, L132) -/

/-- If `zs n → x₀ = (s₀, i₀, q₀, p₀)` (`0 < |s₀| ≤ C`) and `zs' n` is on the same sheet with real
lifted displacement `(du_n, dv_n) → (u, v)`, then `fastLift (zs' n)` converges to `x₀` translated
by `matApp (actionFrame s₀)⁻¹ (u, v)`, and `(F.sec (ks n)).returnDeriv (zs' n)` converges to the
limiting physical derivative at the translated point. -/
theorem real_displaced_fastLift_tendsto {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {zs zs' : ℕ → Torus} {m_int : ℕ → ℤ} {s₀ q₀ p₀ u v : ℝ} {i₀ : Bool}
    (hs₀ : s₀ ≠ 0) (hs₀_le : |s₀| ≤ C)
    (hz'g : ∀ n, zs' n ∈ F.goodCarrier (ks n))
    (hfast : Tendsto (fun n => fastLiftOf h_mult F (ks n) (zs n)) atTop
      (𝓝 (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle))))
    (hsh : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (zs' n) = (F.sec (ks n)).sheet (zs n))
    (hdu : Tendsto (fun n => F.phaseLift (ks n) (zs' n) + (m_int n : ℝ) - F.phaseLift (ks n) (zs n)) atTop (𝓝 u))
    (hdv : Tendsto (fun n => (F.sec (ks n)).energy (zs' n) - (F.sec (ks n)).energy (zs n)) atTop (𝓝 v)) :
    let dqp := matApp (actionFrame s₀)⁻¹ (u, v)
    let x_disp : LimitingState := (s₀, i₀, ((q₀ + dqp.1 : ℝ) : RadianCircle), ((p₀ + dqp.2 : ℝ) : RadianCircle))
    Tendsto (fun n => fastLiftOf h_mult F (ks n) (zs' n)) atTop (𝓝 x_disp) ∧
    Tendsto (fun n => (F.sec (ks n)).returnDeriv (zs' n)) atTop
      (𝓝 (limitingPhysDeriv D_plus D_minus x_disp)) := by
  intro dqp x_disp
  have hs_lim : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 s₀) :=
    (continuous_fst.tendsto _).comp hfast
  have hsh_z : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (zs n) = i₀ :=
    (((continuous_fst.comp continuous_snd).tendsto _).comp hfast).eventually
      (show ∀ᶠ y : Bool in 𝓝 i₀, y = i₀ by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl)
  have hsh_z' : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (zs' n) = i₀ :=
    hsh.and hsh_z |>.mono fun _ h => h.1.trans h.2
  have hq_lim : Tendsto (fun n => (fastLiftOf h_mult F (ks n) (zs n)).2.2.1) atTop (𝓝 (q₀ : RadianCircle)) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hfast
  have hp_lim : Tendsto (fun n => (fastLiftOf h_mult F (ks n) (zs n)).2.2.2) atTop (𝓝 (p₀ : RadianCircle)) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hfast
  have hs'_lim : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (zs' n)) atTop (𝓝 s₀) := by
    have hmul : Tendsto (fun n => h_mult (ks n) * ((F.sec (ks n)).energy (zs' n) - (F.sec (ks n)).energy (zs n)))
        atTop (𝓝 (0 * v)) := hh_lim.mul hdv
    rw [zero_mul] at hmul
    simpa only [add_zero] using (hs_lim.add hmul).congr fun n => by
      dsimp only [ReturnSection.action]; ring
  have hsgn_eq : ∀ᶠ n in atTop,
      ((F.sec (ks n)).action (h_mult (ks n)) (zs' n) < 0 ↔ (F.sec (ks n)).action (h_mult (ks n)) (zs n) < 0) := by
    rcases lt_or_gt_of_ne hs₀ with hneg | hpos
    · exact ((hs'_lim.eventually (Iio_mem_nhds hneg)).and (hs_lim.eventually (Iio_mem_nhds hneg))).mono
        fun _ ⟨h1, h2⟩ => ⟨fun _ => h2, fun _ => h1⟩
    · exact ((hs'_lim.eventually (Ioi_mem_nhds hpos)).and (hs_lim.eventually (Ioi_mem_nhds hpos))).mono
        fun _ ⟨h1, h2⟩ => ⟨fun hc => absurd hc (not_lt.mpr h1.le), fun hc => absurd hc (not_lt.mpr h2.le)⟩
  have h2pi_m : ∀ (m : ℤ), ((2 * Real.pi * (m : ℝ) : ℝ) : RadianCircle) = 0 := fun m => by
    have h1 : (2 * Real.pi * (m : ℝ) : ℝ) = (m : ℤ) • (2 * Real.pi) := by rw [zsmul_eq_mul]; ring
    rw [h1]
    change QuotientAddGroup.mk ((m : ℤ) • (2 * Real.pi)) = 0
    rw [QuotientAddGroup.mk_zsmul]
    have hp0 : ((2 * Real.pi : ℝ) : RadianCircle) = 0 := AddCircle.coe_period (2 * Real.pi)
    change m • ((2 * Real.pi : ℝ) : RadianCircle) = 0
    rw [hp0, smul_zero]
  have hdqp_eq : dqp = (2 * Real.pi * u, 2 * Real.pi * u - 2 * Real.pi * (v / s₀)) := by
    dsimp only [dqp]; rw [actionFrame_inv_eq hs₀]; ext
    · simp [matApp]
    · simp [matApp]; ring
  -- Phase `q` convergence
  have hq'_lim : Tendsto (fun n => (fastLiftOf h_mult F (ks n) (zs' n)).2.2.1) atTop
      (𝓝 (((q₀ + dqp.1 : ℝ) : RadianCircle))) := by
    have hadd : Tendsto (fun n => (fastLiftOf h_mult F (ks n) (zs n)).2.2.1 +
        ((2 * Real.pi * (F.phaseLift (ks n) (zs' n) + (m_int n : ℝ) - F.phaseLift (ks n) (zs n)) : ℝ) : RadianCircle))
        atTop (𝓝 ((q₀ : RadianCircle) + ((2 * Real.pi * u : ℝ) : RadianCircle))) :=
      hq_lim.add ((continuous_quot_mk.comp (continuous_const.mul continuous_id)).tendsto u |>.comp hdu)
    rw [show (q₀ : RadianCircle) + ((2 * Real.pi * u : ℝ) : RadianCircle) = ((q₀ + dqp.1 : ℝ) : RadianCircle) by
      rw [hdqp_eq, ← QuotientAddGroup.mk_add]] at hadd
    refine hadd.congr' (hsgn_eq.mono fun n hsgn => ?_)
    dsimp only [fastLiftOf]
    rw [← QuotientAddGroup.mk_add]
    have hite : (if (F.sec (ks n)).action (h_mult (ks n)) (zs' n) < 0 then (1 / 2 : ℝ) else 0) =
        (if (F.sec (ks n)).action (h_mult (ks n)) (zs n) < 0 then (1 / 2 : ℝ) else 0) :=
      if_congr hsgn rfl rfl
    rw [hite]
    have hdiff : 2 * Real.pi * (F.phaseLift (ks n) (zs n) +
          if (F.sec (ks n)).action (h_mult (ks n)) (zs n) < 0 then 1 / 2 else 0) +
        2 * Real.pi * (F.phaseLift (ks n) (zs' n) + (m_int n : ℝ) - F.phaseLift (ks n) (zs n)) =
        2 * Real.pi * (F.phaseLift (ks n) (zs' n) +
          if (F.sec (ks n)).action (h_mult (ks n)) (zs n) < 0 then 1 / 2 else 0) +
        2 * Real.pi * (m_int n : ℝ) := by ring
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [hdiff, QuotientAddGroup.mk_add, h2pi_m (m_int n), add_zero]
  -- Delay difference convergence via `F.analytic_germs`
  have hdel_diff : Tendsto (fun n => F.delay (ks n) ((F.sec (ks n)).sheet (zs' n)) ((F.sec (ks n)).energy (zs' n)) -
      F.delay (ks n) ((F.sec (ks n)).sheet (zs n)) ((F.sec (ks n)).energy (zs n))) atTop (𝓝 (v / s₀)) := by
    obtain ⟨c_delay, c_exp, M_del, hc_exp, hM_del, hgerms⟩ := F.analytic_germs
    have hks_nhds : Tendsto ks atTop (𝓝[>] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_lim
      (Eventually.of_forall hks_pos)
    have hgerms_ev := hks_nhds.eventually hgerms
    have hs_half : ∀ᶠ n in atTop, |s₀| / 2 < |(F.sec (ks n)).action (h_mult (ks n)) (zs n)| ∧
        |(F.sec (ks n)).action (h_mult (ks n)) (zs n)| < 3 * C / 2 :=
      (hs_lim.abs.eventually (Ioo_mem_nhds (by linarith [abs_pos.mpr hs₀]) (by linarith [abs_pos.mpr hs₀, (SD 0).hC_pos])))
    have hs'_half : ∀ᶠ n in atTop, |s₀| / 2 < |(F.sec (ks n)).action (h_mult (ks n)) (zs' n)| ∧
        |(F.sec (ks n)).action (h_mult (ks n)) (zs' n)| < 3 * C / 2 :=
      (hs'_lim.abs.eventually (Ioo_mem_nhds (by linarith [abs_pos.mpr hs₀]) (by linarith [abs_pos.mpr hs₀, (SD 0).hC_pos])))
    have hlog_lim : Tendsto (fun n => (h_mult (ks n))⁻¹ *
        (Real.log |(F.sec (ks n)).energy (zs' n)| - Real.log |(F.sec (ks n)).energy (zs n)|)) atTop (𝓝 (v / s₀)) := by
      have hrat_lim : Tendsto (fun n => (h_mult (ks n) * ((F.sec (ks n)).energy (zs' n) - (F.sec (ks n)).energy (zs n))) /
          (F.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (h_mult (ks n) * ((F.sec (ks n)).energy (zs' n) - (F.sec (ks n)).energy (zs n))) /
            (F.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 (0 * v / s₀)) :=
          (hh_lim.mul hdv).div hs_lim hs₀
        simpa only [zero_mul, zero_div] using h1
      -- Direct bound `|h⁻¹ log(1 + h dv / s) - dv / s| ≤ |h| * (dv / s)^2 → 0`
      have hlim_dv_s : Tendsto (fun n => ((F.sec (ks n)).energy (zs' n) - (F.sec (ks n)).energy (zs n)) /
          (F.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 (v / s₀)) := hdv.div hs_lim hs₀
      have hdiff0 : Tendsto (fun n => (h_mult (ks n))⁻¹ *
          (Real.log |(F.sec (ks n)).energy (zs' n)| - Real.log |(F.sec (ks n)).energy (zs n)|) -
          ((F.sec (ks n)).energy (zs' n) - (F.sec (ks n)).energy (zs n)) /
            (F.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 0) := by
        have hsq0 : Tendsto (fun n => 2 * h_mult (ks n) * (((F.sec (ks n)).energy (zs' n) - (F.sec (ks n)).energy (zs n)) /
            (F.sec (ks n)).action (h_mult (ks n)) (zs n)) ^ 2) atTop (𝓝 0) := by
          simpa only [mul_zero, zero_mul] using (hh_lim.const_mul 2).mul (hlim_dv_s.pow 2)
        refine squeeze_zero_norm' ?_ hsq0
        filter_upwards [hs_half, hrat_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with n hsh_n hrat_n
        rw [dist_zero_right, Real.norm_eq_abs] at hrat_n
        rw [Real.norm_eq_abs]
        dsimp only [ReturnSection.action] at hsh_n hrat_n ⊢
        set h := h_mult (ks n)
        set w := (F.sec (ks n)).energy (zs n)
        set w' := (F.sec (ks n)).energy (zs' n)
        set s := h * w
        set x := h * (w' - w) / s
        have hh_pos : 0 < h := (SD n).hh_pos
        have hs_ne : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hsh_n; linarith [abs_pos.mpr hs₀]
        have hw_ne : w ≠ 0 := fun h0 => hs_ne (by simp [s, h0])
        have h1x_pos : 0 < 1 + x := by linarith [(abs_lt.mp hrat_n).1]
        have hw'_eq : w' = w * (1 + x) := by dsimp only [x, s]; field_simp [hh_pos.ne', hw_ne]; ring
        have hlog_eq : Real.log |w'| - Real.log |w| = Real.log (1 + x) := by
          rw [hw'_eq, abs_mul, abs_of_pos h1x_pos, Real.log_mul (abs_ne_zero.mpr hw_ne) h1x_pos.ne', add_sub_cancel_left]
        have hlog_ub : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1x_pos]
        have hlog_lb : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
          rw [Real.log_inv] at h1
          have h2 : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp [h1x_pos.ne']; ring
          rw [h2, neg_div] at h1
          have h3 : x / (1 + x) ≤ Real.log (1 + x) := by linarith
          have h4 : x - 2 * x ^ 2 ≤ x / (1 + x) := by
            rw [le_div_iff₀ h1x_pos]
            have hx_ge : -(1 / 2 : ℝ) < x := (abs_lt.mp hrat_n).1
            nlinarith [sq_nonneg x]
          linarith
        have hlog_err : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩
        rw [hlog_eq]
        have hrew : h⁻¹ * Real.log (1 + x) - (w' - w) / s = h⁻¹ * (Real.log (1 + x) - x) := by
          dsimp only [x]; field_simp [hh_pos.ne', hs_ne]
        rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
        calc h⁻¹ * |Real.log (1 + x) - x| ≤ h⁻¹ * (2 * x ^ 2) := mul_le_mul_of_nonneg_left hlog_err (inv_nonneg.mpr hh_pos.le)
          _ = 2 * h * ((w' - w) / s) ^ 2 := by dsimp only [x]; field_simp [hh_pos.ne', hs_ne]
      simpa only [zero_add] using (hdiff0.add hlim_dv_s).congr fun n => by ring
    have hexp0 : Tendsto (fun n => 2 * M_del * Real.exp (-c_exp / h_mult (ks n))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n => c_exp / h_mult (ks n)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc_exp
          (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim
            (Eventually.of_forall fun n => (SD n).hh_pos)))
      have he0 : Tendsto (fun n => Real.exp (-c_exp / h_mult (ks n))) atTop (𝓝 0) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv).congr fun n => by dsimp only [Function.comp_apply]; rw [neg_div]
      simpa only [mul_zero] using he0.const_mul (2 * M_del)
    have hdiff_del : Tendsto (fun n =>
        (F.delay (ks n) ((F.sec (ks n)).sheet (zs' n)) ((F.sec (ks n)).energy (zs' n)) -
          F.delay (ks n) ((F.sec (ks n)).sheet (zs n)) ((F.sec (ks n)).energy (zs n))) -
        (h_mult (ks n))⁻¹ * (Real.log |(F.sec (ks n)).energy (zs' n)| - Real.log |(F.sec (ks n)).energy (zs n)|))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hexp0
      filter_upwards [hgerms_ev, hsh, hs_half, hs'_half, hsgn_eq] with n hg hsh_n hs_n hs'_n hsgn_n
      rw [Real.norm_eq_abs, hsh_n]
      dsimp only [ReturnSection.action] at hs_n hs'_n hsgn_n
      have hh_pos := (SD n).hh_pos
      have hw_ne : (F.sec (ks n)).energy (zs n) ≠ 0 := fun h0 => by
        have := hs_n.1; rw [h0, mul_zero, abs_zero] at this; linarith [abs_pos.mpr hs₀]
      have hw'_ne : (F.sec (ks n)).energy (zs' n) ≠ 0 := fun h0 => by
        have := hs'_n.1; rw [h0, mul_zero, abs_zero] at this; linarith [abs_pos.mpr hs₀]
      have h1 := hg.2.1 ((F.sec (ks n)).sheet (zs n)) ((F.sec (ks n)).energy (zs n)) hw_ne (by linarith [hs_n.2, (SD n).hC_pos])
      have h2 := hg.2.1 ((F.sec (ks n)).sheet (zs n)) ((F.sec (ks n)).energy (zs' n)) hw'_ne (by linarith [hs'_n.2, (SD n).hC_pos])
      have hsgn_w : (0 < (F.sec (ks n)).energy (zs' n)) ↔ (0 < (F.sec (ks n)).energy (zs n)) := by
        have hneg_iff : ∀ w : ℝ, (h_mult (ks n) * w < 0) ↔ (w < 0) := fun w => by
          constructor <;> intro h <;> nlinarith
        rw [hneg_iff, hneg_iff] at hsgn_n
        constructor <;> intro h <;> by_contra hno
        · exact (not_lt.mpr h.le) (hsgn_n.mpr (lt_of_le_of_ne (not_lt.mp hno) hw_ne))
        · exact (not_lt.mpr h.le) (hsgn_n.mp (lt_of_le_of_ne (not_lt.mp hno) hw'_ne))
      have hj_eq : (if 0 < (F.sec (ks n)).energy (zs' n) then (F.sec (ks n)).sheet (zs n) else !((F.sec (ks n)).sheet (zs n))) =
          (if 0 < (F.sec (ks n)).energy (zs n) then (F.sec (ks n)).sheet (zs n) else !((F.sec (ks n)).sheet (zs n))) :=
        if_congr hsgn_w rfl rfl
      rw [hj_eq] at h2
      exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).2, (abs_le.mp h2).1],
        by linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]⟩
    simpa only [zero_add] using (hdiff_del.add hlog_lim).congr fun n => by ring
  -- Momentum `p` convergence
  have hp'_lim : Tendsto (fun n => (fastLiftOf h_mult F (ks n) (zs' n)).2.2.2) atTop
      (𝓝 (((p₀ + dqp.2 : ℝ) : RadianCircle))) := by
    have hadd : Tendsto (fun n => (fastLiftOf h_mult F (ks n) (zs n)).2.2.2 +
        ((2 * Real.pi * (F.phaseLift (ks n) (zs' n) + (m_int n : ℝ) - F.phaseLift (ks n) (zs n)) -
          2 * Real.pi * (F.delay (ks n) ((F.sec (ks n)).sheet (zs' n)) ((F.sec (ks n)).energy (zs' n)) -
            F.delay (ks n) ((F.sec (ks n)).sheet (zs n)) ((F.sec (ks n)).energy (zs n))) : ℝ) : RadianCircle))
        atTop (𝓝 ((p₀ : RadianCircle) + ((2 * Real.pi * u - 2 * Real.pi * (v / s₀) : ℝ) : RadianCircle))) :=
      hp_lim.add (continuous_quot_mk.tendsto _ |>.comp ((hdu.const_mul (2 * Real.pi)).sub (hdel_diff.const_mul (2 * Real.pi))))
    rw [show (p₀ : RadianCircle) + ((2 * Real.pi * u - 2 * Real.pi * (v / s₀) : ℝ) : RadianCircle) =
      ((p₀ + dqp.2 : ℝ) : RadianCircle) by rw [hdqp_eq, ← QuotientAddGroup.mk_add]] at hadd
    refine hadd.congr' (hsgn_eq.mono fun n hsgn => ?_)
    dsimp only [fastLiftOf]; rw [← QuotientAddGroup.mk_add]
    have hite : (if (F.sec (ks n)).action (h_mult (ks n)) (zs' n) < 0 then (1 / 2 : ℝ) else 0) =
        (if (F.sec (ks n)).action (h_mult (ks n)) (zs n) < 0 then (1 / 2 : ℝ) else 0) :=
      if_congr hsgn rfl rfl
    rw [hite]
    have hdiff : (2 * Real.pi * (F.phaseLift (ks n) (zs n) +
            if (F.sec (ks n)).action (h_mult (ks n)) (zs n) < 0 then 1 / 2 else 0) -
          2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet (zs n)) ((F.sec (ks n)).energy (zs n))) +
        (2 * Real.pi * (F.phaseLift (ks n) (zs' n) + (m_int n : ℝ) - F.phaseLift (ks n) (zs n)) -
          2 * Real.pi * (F.delay (ks n) ((F.sec (ks n)).sheet (zs' n)) ((F.sec (ks n)).energy (zs' n)) -
            F.delay (ks n) ((F.sec (ks n)).sheet (zs n)) ((F.sec (ks n)).energy (zs n)))) =
        (2 * Real.pi * (F.phaseLift (ks n) (zs' n) +
            if (F.sec (ks n)).action (h_mult (ks n)) (zs n) < 0 then 1 / 2 else 0) -
          2 * Real.pi * F.delay (ks n) ((F.sec (ks n)).sheet (zs' n)) ((F.sec (ks n)).energy (zs' n))) +
        2 * Real.pi * (m_int n : ℝ) := by ring
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [hdiff, QuotientAddGroup.mk_add, h2pi_m (m_int n), add_zero]
  have hfast' : Tendsto (fun n => fastLiftOf h_mult F (ks n) (zs' n)) atTop (𝓝 x_disp) :=
    hs'_lim.prodMk_nhds ((tendsto_const_nhds.congr' (hsh_z'.mono fun _ h => h.symm)).prodMk_nhds
      (hq'_lim.prodMk_nhds hp'_lim))
  exact ⟨hfast', (centered_step_and_deriv_tendsto hks_pos hks_lim hDp hDm SD hz'g hs₀ hs₀_le hfast').2.2.2⟩

/-! ## 3. Bounded Terminal-Segment Holomorphic Continuation (`R07` L92, L145) -/

/-- One-step `cNorm` growth on a `cBall r` from `‖fderiv ℂ g ζ‖ ≤ B`: `cNorm (g ζ) ≤ 2 * B * cNorm ζ`. -/
private lemma cNorm_le_two_mul_fderiv_of_zero {g : ℂ × ℂ → ℂ × ℂ} {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (h0 : g (0, 0) = (0, 0))
    (hdiff : DifferentiableOn ℂ g (cBall r)) (hfd : ∀ ζ ∈ cBall r, ‖fderiv ℂ g ζ‖ ≤ B)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ cBall r) :
    cNorm (g ζ) ≤ 2 * B * cNorm ζ := by
  have hζ_lt : cNorm ζ < r := (mem_cBall_iff hr).mp hζ
  let ray : ℝ → ℂ × ℂ := fun s => ((s : ℂ) * ζ.1, (s : ℂ) * ζ.2)
  have hray_mem : ∀ s ∈ Icc (0 : ℝ) 1, ray s ∈ cBall r := fun s hs => by
    rw [mem_cBall_iff hr]; change cNorm ((s : ℂ) • ζ) < r
    rw [cNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (cNorm_nonneg ζ) hs.2).trans_lt hζ_lt
  have hray_d : ∀ s : ℝ, HasDerivAt ray ζ s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ.1) ζ.1 s := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ζ.1
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ.2) ζ.2 s := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ζ.2
    exact h1.prodMk h2
  have hgd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => g (ray t)) (fderiv ℂ g (ray s) ζ) (Icc 0 1) s := fun s hs =>
    (((hdiff.differentiableAt ((isOpen_cBall r).mem_nhds (hray_mem s hs))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
      (hray_d s)).hasDerivWithinAt
  have hgn : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℂ g (ray s) ζ‖ ≤ B * cNorm ζ := fun s hs =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hfd _ (hray_mem s hs)) (norm_le_cNorm ζ) (norm_nonneg _) hB)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgn
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hr0 : ray 0 = (0, 0) := by ext <;> simp [ray]
  have hr1 : ray 1 = ζ := by ext <;> simp [ray]
  rw [hr0, hr1, h0, sub_zero, norm_one, mul_one] at hmvt
  have hgmvt : ‖g ζ‖ ≤ B * cNorm ζ := by
    simpa only [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, sub_zero] using hmvt
  have h2 : cNorm (g ζ) ≤ 2 * ‖g ζ‖ := (cNorm_le_sqrt_two_mul_norm _).trans
    (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (norm_nonneg _))
  linarith

/-- Holomorphic continuation `(Ψ, DΨ)` along a bounded terminal segment `[a, b]` anchored at `s₀`
(`a ≤ s₀ ≤ b`) on the uniform small disk `cBall ((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ (b - a))`,
with exact `sectionLiftStep` steps, `det (DΨ i ζ) = 1`, and uniform entry bounds. -/
theorem terminal_holo_continuation {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {orb : ℤ → Torus} {a b_end s₀ : ℤ} (h₁ : a ≤ s₀) (h₂ : s₀ ≤ b_end)
    (hdense : ∀ i : ℤ, a ≤ i → i ≤ b_end → orb i ∈ denseGoodCarrier SD)
    {B_term : ℝ} (hB2 : 2 ≤ B_term)
    (hstep_le : ∀ i : ℤ, a ≤ i → i ≤ b_end → (F.sec k_s).stepBound (orb i) ≤ B_term) :
    let L_len : ℕ := (b_end - a).toNat
    let r_term : ℝ := (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_len
    ∃ (Ψ : ℤ → ℂ × ℂ → ℂ × ℂ) (DΨ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ζ ∈ cBall r_term, Ψ s₀ ζ = ζ) ∧
      (∀ i ∈ Finset.Icc a b_end,
        Ψ i (0, 0) = (0, 0) ∧
        DifferentiableOn ℂ (Ψ i) (cBall r_term) ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall r_term → (Ψ i (u, v)).1.im = 0 ∧ (Ψ i (u, v)).2.im = 0) ∧
        (∀ ζ ∈ cBall r_term, cNorm (Ψ i ζ) ≤ (2 * B_term) ^ L_len * cNorm ζ) ∧
        (∀ ζ ∈ cBall r_term, ∀ w : ℂ × ℂ, fderiv ℂ (Ψ i) ζ w = cMatApp (DΨ i ζ) w) ∧
        (∀ ζ ∈ cBall r_term, (DΨ i ζ).det = 1) ∧
        (∀ ζ ∈ cBall r_term, ∀ p q : Fin 2, ‖DΨ i ζ p q‖ ≤ (2 * B_term) ^ L_len)) ∧
      (∀ i : ℤ, a ≤ i → i < b_end → ∀ ζ ∈ cBall r_term,
        ‖(Ψ i ζ).1‖ ^ 2 + ‖(Ψ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (orb i))⁻¹ ^ 2 ∧
        let x₀ : ℂ := (F.phaseLift k_s (orb i) : ℂ)
        let w₀ : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
        let sh₀ : Bool := (F.sec k_s).sheet (orb i)
        let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Ψ i ζ).1, w₀ + (Ψ i ζ).2)
        Ψ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2)) := by
  intro L_len r_term
  have hB_pos : 0 < B_term := by linarith
  have h2B_ge1 : (1 : ℝ) ≤ 2 * B_term := by linarith
  have hr_pos : 0 < r_term := by dsimp only [r_term]; positivity
  -- Choose germs `(germFwd i, germInv i)` for each `i ∈ [a, b_end]`
  have hchoice : ∀ i : ℤ, a ≤ i → i ≤ b_end →
      ∃ (gF gI : ℂ × ℂ → ℂ × ℂ),
        DifferentiableOn ℂ gF (cBall ((F.sec k_s).stepBound (orb i))⁻¹) ∧
        DifferentiableOn ℂ gI (cBall ((F.sec k_s).stepBound (orb i))⁻¹) ∧
        (∀ ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹,
          let x₀ : ℂ := (F.phaseLift k_s (orb i) : ℂ)
          let w₀ : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
          let sh₀ : Bool := (F.sec k_s).sheet (orb i)
          let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
          let shifted := F.sectionLiftStep k_s sh₀ (x₀ + ζ.1, w₀ + ζ.2)
          gF ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
        gF (0, 0) = (0, 0) ∧ gI (0, 0) = (0, 0) ∧
        (∀ ζ ∈ cBall (2 * (F.sec k_s).stepBound (orb i) ^ 2)⁻¹,
          gF ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ ∧ gI (gF ζ) = ζ ∧
          gI ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ ∧ gF (gI ζ) = ζ) ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ →
          (gF (u, v)).1.im = 0 ∧ (gF (u, v)).2.im = 0 ∧ (gI (u, v)).1.im = 0 ∧ (gI (u, v)).2.im = 0) ∧
        (∀ ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹, ‖fderiv ℂ gF ζ‖ ≤ B_term ∧ ‖fderiv ℂ gI ζ‖ ≤ B_term) := by
    intro i hi1 hi2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, gF, gI, h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ :=
      SD.good_germs (orb i) (hdense i hi1 hi2).1
    exact ⟨gF, gI, h1, h2, h3, h4, h5, h6, h7, fun ζ hζ =>
      ⟨(h8 ζ hζ).1.trans (hstep_le i hi1 hi2), (h8 ζ hζ).2.trans (hstep_le i hi1 hi2)⟩⟩
  classical
  let gF (i : ℤ) : ℂ × ℂ → ℂ × ℂ :=
    if h : a ≤ i ∧ i ≤ b_end then (hchoice i h.1 h.2).choose else id
  let gI (i : ℤ) : ℂ × ℂ → ℂ × ℂ :=
    if h : a ≤ i ∧ i ≤ b_end then (hchoice i h.1 h.2).choose_spec.choose else id
  have hg_spec : ∀ i : ℤ, a ≤ i → i ≤ b_end →
      DifferentiableOn ℂ (gF i) (cBall ((F.sec k_s).stepBound (orb i))⁻¹) ∧
      DifferentiableOn ℂ (gI i) (cBall ((F.sec k_s).stepBound (orb i))⁻¹) ∧
      (∀ ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹,
        let x₀ : ℂ := (F.phaseLift k_s (orb i) : ℂ)
        let w₀ : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
        let sh₀ : Bool := (F.sec k_s).sheet (orb i)
        let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀ + ζ.1, w₀ + ζ.2)
        gF i ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
      gF i (0, 0) = (0, 0) ∧ gI i (0, 0) = (0, 0) ∧
      (∀ ζ ∈ cBall (2 * (F.sec k_s).stepBound (orb i) ^ 2)⁻¹,
        gF i ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ ∧ gI i (gF i ζ) = ζ ∧
        gI i ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ ∧ gF i (gI i ζ) = ζ) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ →
        (gF i (u, v)).1.im = 0 ∧ (gF i (u, v)).2.im = 0 ∧ (gI i (u, v)).1.im = 0 ∧ (gI i (u, v)).2.im = 0) ∧
      (∀ ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹, ‖fderiv ℂ (gF i) ζ‖ ≤ B_term ∧ ‖fderiv ℂ (gI i) ζ‖ ≤ B_term) :=
    fun i hi1 hi2 => by
      simp only [gF, gI, hi1, hi2, and_self, ↓reduceDIte]
      exact (hchoice i hi1 hi2).choose_spec.choose_spec
  -- Recursive forward and backward compositions from `s₀`
  let fwd : ℕ → ℂ × ℂ → ℂ × ℂ := Nat.rec id (fun m prev ζ => gF (s₀ + (m : ℤ)) (prev ζ))
  let bwd : ℕ → ℂ × ℂ → ℂ × ℂ := Nat.rec id (fun m prev ζ => gI (s₀ - ((m + 1 : ℕ) : ℤ)) (prev ζ))
  let Ψ (i : ℤ) : ℂ × ℂ → ℂ × ℂ := if s₀ ≤ i then fwd (i - s₀).toNat else bwd (s₀ - i).toNat
  let DΨ (i : ℤ) (ζ : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := cLinMat (fderiv ℂ (Ψ i) ζ)
  have hball_sub : ∀ (i : ℤ) (n : ℕ), a ≤ i → i ≤ b_end → n ≤ L_len →
      ∀ ζ ∈ cBall r_term, cNorm ζ * (2 * B_term) ^ n < (2 * (F.sec k_s).stepBound (orb i) ^ 2)⁻¹ := fun i n hi1 hi2 hn ζ hζ => by
    have hBz2 : 2 ≤ (F.sec k_s).stepBound (orb i) := (SD.good_germs (orb i) (hdense i hi1 hi2).1).2.2.2.2.2.2.1
    have hBz_le : (F.sec k_s).stepBound (orb i) ≤ B_term := hstep_le i hi1 hi2
    have hζ_lt : cNorm ζ < r_term := (mem_cBall_iff hr_pos).mp hζ
    have hpow_le : (2 * B_term) ^ n ≤ (2 * B_term) ^ L_len := pow_le_pow_right₀ h2B_ge1 hn
    have hmul_lt : cNorm ζ * (2 * B_term) ^ n < (2 * B_term ^ 2)⁻¹ := by
      calc cNorm ζ * (2 * B_term) ^ n ≤ cNorm ζ * (2 * B_term) ^ L_len :=
            mul_le_mul_of_nonneg_left hpow_le (cNorm_nonneg _)
        _ < r_term * (2 * B_term) ^ L_len := mul_lt_mul_of_pos_right hζ_lt (by positivity)
        _ = (2 * B_term ^ 2)⁻¹ := by
            dsimp only [r_term]; rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith), one_pow, mul_one]
    exact hmul_lt.trans_le (inv_anti₀ (by positivity) (by nlinarith))
  have hr2_lt_r : ∀ i : ℤ, a ≤ i → i ≤ b_end →
      (2 * (F.sec k_s).stepBound (orb i) ^ 2)⁻¹ < ((F.sec k_s).stepBound (orb i))⁻¹ := fun i hi1 hi2 => by
    have hBz2 : 2 ≤ (F.sec k_s).stepBound (orb i) := (SD.good_germs (orb i) (hdense i hi1 hi2).1).2.2.2.2.2.2.1
    exact inv_strictAnti₀ (by linarith) (by nlinarith)
  -- Induction on forward steps `n` (`s₀ + n ≤ b_end`)
  have hfwd_prop : ∀ n : ℕ, s₀ + (n : ℤ) ≤ b_end →
      fwd n (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (fwd n) (cBall r_term) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall r_term → (fwd n (u, v)).1.im = 0 ∧ (fwd n (u, v)).2.im = 0) ∧
      (∀ ζ ∈ cBall r_term, cNorm (fwd n ζ) ≤ (2 * B_term) ^ n * cNorm ζ) ∧
      (∀ ζ ∈ cBall r_term, ‖fderiv ℂ (fwd n) ζ‖ ≤ B_term ^ n) := fun n => by
    induction n with
    | zero =>
      intro _; refine ⟨rfl, differentiableOn_id, fun _ _ _ => ⟨rfl, rfl⟩, fun ζ _ => by simp [fwd], fun ζ _ => ?_⟩
      change ‖fderiv ℂ id ζ‖ ≤ B_term ^ 0
      rw [fderiv_id, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ m ih =>
      intro hm
      obtain ⟨h0m, hdm, hrm, hcm, hfm⟩ := ih (by omega)
      have hsp := hg_spec (s₀ + (m : ℤ)) (by omega) (by omega)
      have hBr_pos : 0 < ((F.sec k_s).stepBound (orb (s₀ + (m : ℤ))))⁻¹ := by
        have := (SD.good_germs (orb (s₀ + (m : ℤ))) (hdense _ (by omega) (by omega)).1).2.2.2.2.2.2.1
        exact inv_pos.mpr (by linarith)
      have hmem : ∀ ζ ∈ cBall r_term, fwd m ζ ∈ cBall ((F.sec k_s).stepBound (orb (s₀ + (m : ℤ))))⁻¹ := fun ζ hζ => by
        rw [mem_cBall_iff hBr_pos]
        have hlt1 := hball_sub (s₀ + (m : ℤ)) m (by omega) (by omega) (by omega) ζ hζ
        rw [mul_comm] at hlt1
        exact (hcm ζ hζ).trans_lt (hlt1.trans (hr2_lt_r _ (by omega) (by omega)))
      refine ⟨by change gF (s₀ + (m : ℤ)) (fwd m (0, 0)) = (0, 0); rw [h0m, hsp.2.2.2.1],
        hsp.1.comp hdm hmem, fun u v huv => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
      · have hre : fwd m ((u : ℂ), (v : ℂ)) = (((fwd m (u, v)).1.re : ℂ), ((fwd m (u, v)).2.re : ℂ)) :=
          Prod.ext (Complex.ext rfl ((hrm u v huv).1.trans (Complex.ofReal_im _).symm))
            (Complex.ext rfl ((hrm u v huv).2.trans (Complex.ofReal_im _).symm))
        change (gF (s₀ + (m : ℤ)) (fwd m (u, v))).1.im = 0 ∧ (gF (s₀ + (m : ℤ)) (fwd m (u, v))).2.im = 0
        have hm' := hmem _ huv; rw [hre] at hm' ⊢
        exact ⟨(hsp.2.2.2.2.2.2.1 _ _ hm').1, (hsp.2.2.2.2.2.2.1 _ _ hm').2.1⟩
      · change cNorm (gF (s₀ + (m : ℤ)) (fwd m ζ)) ≤ (2 * B_term) ^ (m + 1) * cNorm ζ
        have h1 := cNorm_le_two_mul_fderiv_of_zero hBr_pos hB_pos.le hsp.2.2.2.1 hsp.1
          (fun w hw => (hsp.2.2.2.2.2.2.2 w hw).1) (hmem ζ hζ)
        calc cNorm (gF (s₀ + (m : ℤ)) (fwd m ζ)) ≤ 2 * B_term * cNorm (fwd m ζ) := h1
          _ ≤ 2 * B_term * ((2 * B_term) ^ m * cNorm ζ) := mul_le_mul_of_nonneg_left (hcm ζ hζ) (by positivity)
          _ = (2 * B_term) ^ (m + 1) * cNorm ζ := by rw [pow_succ']; ring
      · have hda := hdm.differentiableAt ((isOpen_cBall r_term).mem_nhds hζ)
        have hdg := hsp.1.differentiableAt ((isOpen_cBall _).mem_nhds (hmem ζ hζ))
        have hfc : fderiv ℂ (fwd (m + 1)) ζ = (fderiv ℂ (gF (s₀ + (m : ℤ))) (fwd m ζ)).comp (fderiv ℂ (fwd m) ζ) :=
          (hdg.hasFDerivAt.comp ζ hda.hasFDerivAt).fderiv
        rw [hfc]
        calc ‖(fderiv ℂ (gF (s₀ + (m : ℤ))) (fwd m ζ)).comp (fderiv ℂ (fwd m) ζ)‖
            ≤ ‖fderiv ℂ (gF (s₀ + (m : ℤ))) (fwd m ζ)‖ * ‖fderiv ℂ (fwd m) ζ‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ B_term * B_term ^ m := mul_le_mul (hsp.2.2.2.2.2.2.2 _ (hmem ζ hζ)).1 (hfm ζ hζ) (norm_nonneg _) hB_pos.le
          _ = B_term ^ (m + 1) := by rw [pow_succ']
  -- Induction on backward steps `n` (`a ≤ s₀ - n`)
  have hbwd_prop : ∀ n : ℕ, a ≤ s₀ - (n : ℤ) →
      bwd n (0, 0) = (0, 0) ∧ DifferentiableOn ℂ (bwd n) (cBall r_term) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall r_term → (bwd n (u, v)).1.im = 0 ∧ (bwd n (u, v)).2.im = 0) ∧
      (∀ ζ ∈ cBall r_term, cNorm (bwd n ζ) ≤ (2 * B_term) ^ n * cNorm ζ) ∧
      (∀ ζ ∈ cBall r_term, ‖fderiv ℂ (bwd n) ζ‖ ≤ B_term ^ n) := fun n => by
    induction n with
    | zero =>
      intro _; refine ⟨rfl, differentiableOn_id, fun _ _ _ => ⟨rfl, rfl⟩, fun ζ _ => by simp [bwd], fun ζ _ => ?_⟩
      change ‖fderiv ℂ id ζ‖ ≤ B_term ^ 0
      rw [fderiv_id, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ m ih =>
      intro hm
      obtain ⟨h0m, hdm, hrm, hcm, hfm⟩ := ih (by omega)
      let idx := s₀ - ((m + 1 : ℕ) : ℤ)
      have hsp := hg_spec idx (by omega) (by omega)
      have hBr_pos : 0 < ((F.sec k_s).stepBound (orb idx))⁻¹ := by
        have := (SD.good_germs (orb idx) (hdense idx (by omega) (by omega)).1).2.2.2.2.2.2.1
        exact inv_pos.mpr (by linarith)
      have hmem : ∀ ζ ∈ cBall r_term, bwd m ζ ∈ cBall ((F.sec k_s).stepBound (orb idx))⁻¹ := fun ζ hζ => by
        rw [mem_cBall_iff hBr_pos]
        have hlt1 := hball_sub idx m (by omega) (by omega) (by omega) ζ hζ
        rw [mul_comm] at hlt1
        exact (hcm ζ hζ).trans_lt (hlt1.trans (hr2_lt_r idx (by omega) (by omega)))
      refine ⟨by change gI idx (bwd m (0, 0)) = (0, 0); rw [h0m, hsp.2.2.2.2.1],
        hsp.2.1.comp hdm hmem, fun u v huv => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
      · have hre : bwd m ((u : ℂ), (v : ℂ)) = (((bwd m (u, v)).1.re : ℂ), ((bwd m (u, v)).2.re : ℂ)) :=
          Prod.ext (Complex.ext rfl ((hrm u v huv).1.trans (Complex.ofReal_im _).symm))
            (Complex.ext rfl ((hrm u v huv).2.trans (Complex.ofReal_im _).symm))
        change (gI idx (bwd m (u, v))).1.im = 0 ∧ (gI idx (bwd m (u, v))).2.im = 0
        have hm' := hmem _ huv; rw [hre] at hm' ⊢
        exact ⟨(hsp.2.2.2.2.2.2.1 _ _ hm').2.2.1, (hsp.2.2.2.2.2.2.1 _ _ hm').2.2.2⟩
      · change cNorm (gI idx (bwd m ζ)) ≤ (2 * B_term) ^ (m + 1) * cNorm ζ
        have h1 := cNorm_le_two_mul_fderiv_of_zero hBr_pos hB_pos.le hsp.2.2.2.2.1 hsp.2.1
          (fun w hw => (hsp.2.2.2.2.2.2.2 w hw).2) (hmem ζ hζ)
        calc cNorm (gI idx (bwd m ζ)) ≤ 2 * B_term * cNorm (bwd m ζ) := h1
          _ ≤ 2 * B_term * ((2 * B_term) ^ m * cNorm ζ) := mul_le_mul_of_nonneg_left (hcm ζ hζ) (by positivity)
          _ = (2 * B_term) ^ (m + 1) * cNorm ζ := by rw [pow_succ']; ring
      · have hda := hdm.differentiableAt ((isOpen_cBall r_term).mem_nhds hζ)
        have hdg := hsp.2.1.differentiableAt ((isOpen_cBall _).mem_nhds (hmem ζ hζ))
        have hfc : fderiv ℂ (bwd (m + 1)) ζ = (fderiv ℂ (gI idx) (bwd m ζ)).comp (fderiv ℂ (bwd m) ζ) :=
          (hdg.hasFDerivAt.comp ζ hda.hasFDerivAt).fderiv
        rw [hfc]
        calc ‖(fderiv ℂ (gI idx) (bwd m ζ)).comp (fderiv ℂ (bwd m) ζ)‖
            ≤ ‖fderiv ℂ (gI idx) (bwd m ζ)‖ * ‖fderiv ℂ (bwd m) ζ‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ B_term * B_term ^ m := mul_le_mul (hsp.2.2.2.2.2.2.2 _ (hmem ζ hζ)).2 (hfm ζ hζ) (norm_nonneg _) hB_pos.le
          _ = B_term ^ (m + 1) := by rw [pow_succ']
  -- Verify `hstep` across all `i ∈ [a, b_end)`
  have hΨ_step : ∀ i : ℤ, a ≤ i → i < b_end → ∀ ζ ∈ cBall r_term,
      ‖(Ψ i ζ).1‖ ^ 2 + ‖(Ψ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (orb i))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k_s (orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Ψ i ζ).1, w₀ + (Ψ i ζ).2)
      Ψ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2) := by
    intro i hi1 hi2 ζ hζ
    have hsp := hg_spec i hi1 hi2.le
    have hBr_pos : 0 < ((F.sec k_s).stepBound (orb i))⁻¹ := by
      have := (SD.good_germs (orb i) (hdense i hi1 hi2.le).1).2.2.2.2.2.2.1; exact inv_pos.mpr (by linarith)
    by_cases hsi : s₀ ≤ i
    · have hsi1 : s₀ ≤ i + 1 := by omega
      have hmem : Ψ i ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ := by
        rw [mem_cBall_iff hBr_pos]; simp only [Ψ, hsi, ↓reduceIte]
        have hlt1 := hball_sub i (i - s₀).toNat hi1 hi2.le (by omega) ζ hζ
        rw [mul_comm] at hlt1
        exact ((hfwd_prop (i - s₀).toNat (by omega)).2.2.2.1 ζ hζ).trans_lt (hlt1.trans (hr2_lt_r i hi1 hi2.le))
      refine ⟨hmem, ?_⟩
      have hsucc_nat : (i + 1 - s₀).toNat = (i - s₀).toNat + 1 := by omega
      have hidx_eq : s₀ + ((i - s₀).toNat : ℤ) = i := by omega
      simp only [Ψ, hsi, hsi1, ↓reduceIte, hsucc_nat]
      change gF (s₀ + ((i - s₀).toNat : ℤ)) (fwd (i - s₀).toNat ζ) = _
      rw [hidx_eq]
      exact hsp.2.2.1 _ (by simpa only [Ψ, hsi, ↓reduceIte] using hmem)
    · have hlt : i < s₀ := not_le.mp hsi
      have hr2_pos : 0 < (2 * (F.sec k_s).stepBound (orb i) ^ 2)⁻¹ := by
        have := (SD.good_germs (orb i) (hdense i hi1 hi2.le).1).2.2.2.2.2.2.1; positivity
      have hprev_r2 : bwd (s₀ - (i + 1)).toNat ζ ∈ cBall (2 * (F.sec k_s).stepBound (orb i) ^ 2)⁻¹ := by
        rw [mem_cBall_iff hr2_pos]
        exact ((hbwd_prop (s₀ - (i + 1)).toNat (by omega)).2.2.2.1 ζ hζ).trans_lt
          (by rw [mul_comm]; exact hball_sub i (s₀ - (i + 1)).toNat hi1 hi2.le (by omega) ζ hζ)
      have hinv_eq := hsp.2.2.2.2.2.1 _ hprev_r2
      have hsucc_nat : (s₀ - i).toNat = (s₀ - (i + 1)).toNat + 1 := by omega
      have hidx_eq : s₀ - (((s₀ - (i + 1)).toNat + 1 : ℕ) : ℤ) = i := by omega
      have hΨi : Ψ i ζ = gI i (bwd (s₀ - (i + 1)).toNat ζ) := by
        simp only [Ψ, hsi, ↓reduceIte, hsucc_nat]; change gI _ _ = _; rw [hidx_eq]
      have hΨi1 : Ψ (i + 1) ζ = bwd (s₀ - (i + 1)).toNat ζ := by
        by_cases h1 : s₀ ≤ i + 1
        · have heq : i + 1 = s₀ := by omega
          simp only [Ψ, heq, le_rfl, ↓reduceIte, sub_self, Int.toNat_zero]; rfl
        · simp only [Ψ, h1, ↓reduceIte]
      have hmem : Ψ i ζ ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ := by rw [hΨi]; exact hinv_eq.2.2.1
      refine ⟨hmem, ?_⟩
      rw [hΨi1, ← hinv_eq.2.2.2, ← hΨi]
      exact hsp.2.2.1 _ hmem
  have hΨ_diff : ∀ i ∈ Finset.Icc a b_end, DifferentiableOn ℂ (Ψ i) (cBall r_term) := fun i hi => by
    rw [Finset.mem_Icc] at hi; by_cases hsi : s₀ ≤ i
    · simpa only [Ψ, hsi, ↓reduceIte] using (hfwd_prop (i - s₀).toNat (by omega)).2.1
    · simpa only [Ψ, hsi, ↓reduceIte] using (hbwd_prop (s₀ - i).toNat (by omega)).2.1
  have hΨ_jac : ∀ i ∈ Finset.Icc a b_end, ∀ ζ ∈ cBall r_term, ∀ w : ℂ × ℂ,
      fderiv ℂ (Ψ i) ζ w = cMatApp (DΨ i ζ) w := fun i _ ζ _ w => cLinMat_apply (fderiv ℂ (Ψ i) ζ) w
  have hΨa : ∀ ζ ∈ cBall r_term, Ψ s₀ ζ = ζ := fun ζ _ => by simp [Ψ, fwd]
  have hDΨ_det : ∀ i ∈ Finset.Icc a b_end, ∀ ζ ∈ cBall r_term, (DΨ i ζ).det = 1 :=
    hasScaleTransferDisks_DΦ_det_one SD h₁ h₂ hdense hr_pos hΨa hΨ_diff hΨ_jac hΨ_step
  refine ⟨Ψ, DΨ, hΨa, fun i hi => ?_, hΨ_step⟩
  rw [Finset.mem_Icc] at hi
  have hbound_n : ∀ (m : ℕ), m ≤ L_len → (2 * B_term) ^ m ≤ (2 * B_term) ^ L_len ∧ B_term ^ m ≤ (2 * B_term) ^ L_len := fun m hm =>
    ⟨pow_le_pow_right₀ h2B_ge1 hm, (pow_le_pow_left₀ hB_pos.le (by linarith) m).trans (pow_le_pow_right₀ h2B_ge1 hm)⟩
  have hD_ent : ∀ ζ ∈ cBall r_term, ‖fderiv ℂ (Ψ i) ζ‖ ≤ (2 * B_term) ^ L_len →
      ∀ p q : Fin 2, ‖DΨ i ζ p q‖ ≤ (2 * B_term) ^ L_len := fun ζ _ hfn p q => by
    have h1 : ∀ w : ℂ × ℂ, ‖w‖ ≤ 1 → ‖(fderiv ℂ (Ψ i) ζ w).1‖ ≤ (2 * B_term) ^ L_len ∧
        ‖(fderiv ℂ (Ψ i) ζ w).2‖ ≤ (2 * B_term) ^ L_len := fun w hw => by
      have hle := (ContinuousLinearMap.le_opNorm (fderiv ℂ (Ψ i) ζ) w).trans
        (mul_le_of_le_one_right (norm_nonneg _) hw |>.trans hfn)
      exact max_le_iff.mp (by rwa [Prod.norm_def] at hle)
    have h10 := h1 (1, 0) (by simp [Prod.norm_def])
    have h01 := h1 (0, 1) (by simp [Prod.norm_def])
    fin_cases p <;> fin_cases q <;> dsimp [DΨ, cLinMat]
    · exact h10.1
    · exact h01.1
    · exact h10.2
    · exact h01.2
  by_cases hsi : s₀ ≤ i
  · have hp := hfwd_prop (i - s₀).toNat (by omega)
    have hb := hbound_n (i - s₀).toNat (by omega)
    refine ⟨by simpa only [Ψ, hsi, ↓reduceIte] using hp.1, hΨ_diff i (Finset.mem_Icc.mpr hi),
      fun u v huv => by simpa only [Ψ, hsi, ↓reduceIte] using hp.2.2.1 u v huv,
      fun ζ hζ => by
        have hc : cNorm (Ψ i ζ) ≤ (2 * B_term) ^ (i - s₀).toNat * cNorm ζ := by
          simpa only [Ψ, hsi, ↓reduceIte] using hp.2.2.2.1 ζ hζ
        exact hc.trans (mul_le_mul_of_nonneg_right hb.1 (cNorm_nonneg _)),
      hΨ_jac i (Finset.mem_Icc.mpr hi), hDΨ_det i (Finset.mem_Icc.mpr hi),
      fun ζ hζ => hD_ent ζ hζ (by
        have hf : ‖fderiv ℂ (Ψ i) ζ‖ ≤ B_term ^ (i - s₀).toNat := by
          simpa only [Ψ, hsi, ↓reduceIte] using hp.2.2.2.2 ζ hζ
        exact hf.trans hb.2)⟩
  · have hp := hbwd_prop (s₀ - i).toNat (by omega)
    have hb := hbound_n (s₀ - i).toNat (by omega)
    refine ⟨by simpa only [Ψ, hsi, ↓reduceIte] using hp.1, hΨ_diff i (Finset.mem_Icc.mpr hi),
      fun u v huv => by simpa only [Ψ, hsi, ↓reduceIte] using hp.2.2.1 u v huv,
      fun ζ hζ => by
        have hc : cNorm (Ψ i ζ) ≤ (2 * B_term) ^ (s₀ - i).toNat * cNorm ζ := by
          simpa only [Ψ, hsi, ↓reduceIte] using hp.2.2.2.1 ζ hζ
        exact hc.trans (mul_le_mul_of_nonneg_right hb.1 (cNorm_nonneg _)),
      hΨ_jac i (Finset.mem_Icc.mpr hi), hDΨ_det i (Finset.mem_Icc.mpr hi),
      fun ζ hζ => hD_ent ζ hζ (by
        have hf : ‖fderiv ℂ (Ψ i) ζ‖ ≤ B_term ^ (s₀ - i).toNat := by
          simpa only [Ψ, hsi, ↓reduceIte] using hp.2.2.2.2 ζ hζ
        exact hf.trans hb.2)⟩

/-! ## 4. Finite-Window Real/Complex Step Convergence Along Converging Orbits -/

/-- Along a converging sequence `zs n → x₀ = (s₀, i₀, q₀, p₀)` (`s₀ ≠ 0`, `|s₀| ≤ C`), if
complex displacements `ζ n → ζ₀`, then the centered lifted step converges to
`limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ ζ₀`. -/
lemma centered_step_tendsto_of_tendsto {d_plus d_minus h_mult b : ℝ → ℝ}
    {C D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {zs : ℕ → Torus} {s₀ q₀ p₀ : ℝ} {i₀ : Bool} (hs₀ : s₀ ≠ 0) (hs₀_le : |s₀| ≤ C)
    (hfast : Tendsto (fun n => fastLiftOf h_mult F (ks n) (zs n)) atTop
      (𝓝 (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle))))
    {ζ : ℕ → ℂ × ℂ} {ζ₀ : ℂ × ℂ} (hζ : Tendsto ζ atTop (𝓝 ζ₀)) :
    Tendsto (fun n =>
      let k := ks n
      let x₀ : ℂ := (F.phaseLift k (zs n) : ℂ)
      let w₀ : ℂ := ((F.sec k).energy (zs n) : ℂ)
      let sh₀ : Bool := (F.sec k).sheet (zs n)
      let base := F.sectionLiftStep k sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k sh₀ (x₀ + (ζ n).1, w₀ + (ζ n).2)
      (shifted.1 - base.1, shifted.2 - base.2))
      atTop (𝓝 (limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ ζ₀)) := by
  have hsh_ev : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (zs n) = i₀ :=
    (((continuous_fst.comp continuous_snd).tendsto _).comp hfast).eventually
      (show ∀ᶠ y : Bool in 𝓝 i₀, y = i₀ by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hsh_ev
  let R : ℝ := ‖ζ₀‖ + 2
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hp_sh : Tendsto (fun m =>
      let s := (F.sec (ks (m + N₀))).action (h_mult (ks (m + N₀))) (zs (m + N₀))
      let q_r := 2 * Real.pi * (F.phaseLift (ks (m + N₀)) (zs (m + N₀)) + if s < 0 then 1 / 2 else 0)
      ((q_r - 2 * Real.pi * F.delay (ks (m + N₀)) i₀ ((F.sec (ks (m + N₀))).energy (zs (m + N₀))) : ℝ) : RadianCircle))
      atTop (𝓝 (p₀ : RadianCircle)) :=
    ((((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hfast).comp
      (tendsto_add_atTop_nat N₀)).congr fun m => by
        dsimp only [Function.comp_apply, fastLiftOf]; rw [hN₀ (m + N₀) (Nat.le_add_left N₀ m)]
  have hU := (F.centered_germ_limit (fun m => ks (m + N₀)) D_plus D_minus
    (fun m => hks_pos _) (hks_lim.comp (tendsto_add_atTop_nat N₀))
    (hDp.comp (tendsto_add_atTop_nat N₀)) (hDm.comp (tendsto_add_atTop_nat N₀))
    (fun m => zs (m + N₀)) s₀ q₀ p₀ i₀ hs₀ hs₀_le (fun m => hN₀ _ (Nat.le_add_left N₀ m))
    (((continuous_fst.tendsto _).comp hfast).comp (tendsto_add_atTop_nat N₀))
    ((((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hfast).comp (tendsto_add_atTop_nat N₀))
    hp_sh).1 R hR_pos
  have hζ_sh : Tendsto (fun m => ζ (m + N₀)) atTop (𝓝 ζ₀) := hζ.comp (tendsto_add_atTop_nat N₀)
  have hζ_in : ∀ᶠ m in atTop, ζ (m + N₀) ∈ closedBall (0 : ℂ × ℂ) R :=
    (hζ_sh.eventually (Metric.ball_mem_nhds ζ₀ zero_lt_one)).mono fun m hm => by
      rw [mem_closedBall, dist_zero_right]; rw [dist_eq_norm] at hm
      calc ‖ζ (m + N₀)‖ = ‖(ζ (m + N₀) - ζ₀) + ζ₀‖ := by abel_nf
        _ ≤ ‖ζ (m + N₀) - ζ₀‖ + ‖ζ₀‖ := norm_add_le _ _
        _ ≤ R := by dsimp only [R]; linarith
  have hlim_sh : Tendsto (fun m =>
      let k := ks (m + N₀)
      let x₀ : ℂ := (F.phaseLift k (zs (m + N₀)) : ℂ)
      let w₀ : ℂ := ((F.sec k).energy (zs (m + N₀)) : ℂ)
      let base := F.sectionLiftStep k i₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k i₀ (x₀ + (ζ (m + N₀)).1, w₀ + (ζ (m + N₀)).2)
      (shifted.1 - base.1, shifted.2 - base.2))
      atTop (𝓝 (limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ ζ₀)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hu_ev := (Metric.tendstoUniformlyOn_iff.mp hU) (ε / 2) (half_pos hε)
    have hc_ev := (Metric.tendsto_atTop.mp
      ((continuous_limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀).continuousAt.tendsto.comp hζ_sh))
      (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hu_ev.and hζ_in)
    obtain ⟨N₂, hN₂⟩ := hc_ev
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have ⟨hu_m, hin_m⟩ := hN₁ m (le_of_max_le_left hm)
    have h1 := hu_m (ζ (m + N₀)) hin_m
    have h2 := hN₂ m (le_of_max_le_right hm)
    calc dist _ (limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ ζ₀)
        ≤ dist _ (limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ (ζ (m + N₀))) +
          dist (limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ (ζ (m + N₀)))
            (limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ ζ₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact h1) h2
      _ = ε := add_halves ε
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine hlim_sh.congr fun m => ?_
  dsimp only; rw [hN₀ (m + N₀) (Nat.le_add_left N₀ m)]

end

end SmallParameterStandardMap.TwoPeak.R18
