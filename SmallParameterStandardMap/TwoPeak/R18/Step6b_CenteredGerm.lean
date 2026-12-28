module

public import SmallParameterStandardMap.Excursions.R06
public import SmallParameterStandardMap.TwoPeak.R18.Step6a_FastConvergence
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# `R18` Step 6b: Centered Holomorphic Step & Two-Sided Consistent Orbit Convergence (`R18` L58–66)

Proves `centered_step_and_deriv_tendsto` (one-step fast-coordinate, `stepBound`, and `returnDeriv`
convergence from `ReturnGeomFamily.centered_germ_limit`) and `consistent_orbit_twoSided_tendsto`
(two-sided `t ∈ ℤ` propagation of `IsConsistentSectionOrbit` to `(limPhysVec, limPhysH)`).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. 1D Ray Derivative of `limitingCenteredPhysicalStep` & One-Step Convergence -/

private lemma sl2DetInv_det_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det = 1) :
    (sl2DetInv A).det = 1 := by
  dsimp only [sl2DetInv]; rw [hA, one_smul, Matrix.det_fin_two]
  rw [Matrix.det_fin_two] at hA; dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

private lemma hasDerivAt_limitingCenteredPhysicalStep_ray (D_plus D_minus : ℝ)
    {s₀ : ℝ} (hs₀ : s₀ ≠ 0) (i₀ : Bool) (q₀ p₀ u v : ℝ) :
    let x₀ : LimitingState := (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle))
    let out := matApp (limitingPhysDeriv D_plus D_minus x₀) (u, v)
    Differentiable ℂ (fun w : ℂ =>
      limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ (w * (u : ℂ), w * (v : ℂ))) ∧
    HasDerivAt (fun w : ℂ =>
      limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ (w * (u : ℂ), w * (v : ℂ)))
      ((out.1 : ℂ), (out.2 : ℂ)) 0 := by
  let B := actionFrame s₀
  let dq_dp := matApp B⁻¹ (u, v)
  let K : ℝ := 2 * Real.pi * (sheetD D_plus D_minus i₀ / |s₀|)
  let f₁ (w : ℂ) : ℂ := 2 * (w * (dq_dp.1 : ℂ)) - w * (dq_dp.2 : ℂ) +
    (K : ℂ) * (Complex.sin ((q₀ : ℂ) + w * (dq_dp.1 : ℂ)) - Complex.sin (q₀ : ℂ))
  let f₂ (w : ℂ) : ℂ := w * (dq_dp.1 : ℂ)
  have hrew : (fun w : ℂ =>
      limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ (w * (u : ℂ), w * (v : ℂ))) =
      fun w => ((B 0 0 : ℂ) * f₁ w + (B 0 1 : ℂ) * f₂ w,
        (B 1 0 : ℂ) * f₁ w + (B 1 1 : ℂ) * f₂ w) := by
    funext w
    dsimp only [limitingCenteredPhysicalStep, limitingComplexStep, matAppComplex, B, dq_dp,
      matApp, f₁, f₂, K]
    have harg : ∀ a b : ℂ, (q₀ : ℂ) + (a * (w * (u : ℂ)) + b * (w * (v : ℂ))) =
        (q₀ : ℂ) + w * (a * (u : ℂ) + b * (v : ℂ)) := fun _ _ => by ring
    push_cast; rw [harg]; refine Prod.ext ?_ ?_ <;> ring
  rw [hrew]
  have hdf₁_diff : Differentiable ℂ f₁ := by dsimp only [f₁]; fun_prop
  have hdf₂_diff : Differentiable ℂ f₂ := by dsimp only [f₂]; fun_prop
  refine ⟨by fun_prop, ?_⟩
  have hlin0 : HasDerivAt (fun w : ℂ => w * (dq_dp.1 : ℂ)) (dq_dp.1 : ℂ) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const (dq_dp.1 : ℂ)
  have hlin2 : HasDerivAt (fun w : ℂ => w * (dq_dp.2 : ℂ)) (dq_dp.2 : ℂ) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const (dq_dp.2 : ℂ)
  have hsin : HasDerivAt (fun w : ℂ =>
      Complex.sin ((q₀ : ℂ) + w * (dq_dp.1 : ℂ)) - Complex.sin (q₀ : ℂ))
      ((dq_dp.1 : ℂ) * Complex.cos (q₀ : ℂ)) 0 := by
    have h1 := ((hlin0.const_add (q₀ : ℂ)).csin).sub_const (Complex.sin (q₀ : ℂ))
    simpa only [ zero_mul, add_zero, mul_comm (Complex.cos _)] using h1
  have hdf₁ : HasDerivAt f₁
      (((2 * dq_dp.1 - dq_dp.2 + K * Real.cos q₀ * dq_dp.1 : ℝ) : ℂ)) 0 := by
    convert ((hlin0.const_mul 2).sub hlin2).add (hsin.const_mul (K : ℂ)) using 1
    rw [← Complex.ofReal_cos]; push_cast; ring
  have hdf₂ : HasDerivAt f₂ (dq_dp.1 : ℂ) 0 := hlin0
  convert ((hdf₁.const_mul (B 0 0 : ℂ)).add (hdf₂.const_mul (B 0 1 : ℂ))).prodMk
    ((hdf₁.const_mul (B 1 0 : ℂ)).add (hdf₂.const_mul (B 1 1 : ℂ))) using 1
  dsimp only [limitingPhysDeriv]
  rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hs₀]
  have hmat : matApp (B * limitingAngleDeriv D_plus D_minus
      (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)) * B⁻¹) (u, v) =
      matApp B (matApp (limitingAngleDeriv D_plus D_minus
        (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle))) dq_dp) := by
    change sl2MatApp _ _ = _; rw [Matrix.mul_assoc, sl2MatApp_mul, sl2MatApp_mul]; rfl
  rw [hmat]; dsimp only [limitingAngleDeriv]
  rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hs₀, cosRad_coe]
  simp only [matApp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, K, B, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact Prod.ext (congrArg Complex.ofReal (by ring)) (congrArg Complex.ofReal (by ring))

/-- One-step fast-coordinate, `stepBound`, and `returnDeriv` convergence along any good-carrier
record sequence `zs n` with `fastLiftOf h_mult F (ks n) (zs n) → x₀` (`x₀.1 ≠ 0`, `|x₀.1| ≤ C`). -/
theorem centered_step_and_deriv_tendsto {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {zs : ℕ → Torus} (hzs : ∀ n, zs n ∈ F.goodCarrier (ks n))
    {x₀ : LimitingState} (hs₀ : x₀.1 ≠ 0) (hs₀_le : |x₀.1| ≤ C)
    (hfast : Tendsto (fun n => fastLiftOf h_mult F (ks n) (zs n)) atTop (𝓝 x₀)) :
    Tendsto (fun n => fastLiftOf h_mult F (ks n) ((F.sec (ks n)).returnMap (zs n)))
      atTop (𝓝 (limitingMap D_plus D_minus x₀)) ∧
    Tendsto (fun n => fastLiftOf h_mult F (ks n) (F.returnInv (ks n) (zs n)))
      atTop (𝓝 (limitingInvMap D_plus D_minus x₀)) ∧
    Tendsto (fun n => (F.sec (ks n)).stepBound (zs n))
      atTop (𝓝 (C₁ * (1 + 2 * |x₀.1|⁻¹))) ∧
    Tendsto (fun n => (F.sec (ks n)).returnDeriv (zs n))
      atTop (𝓝 (limitingPhysDeriv D_plus D_minus x₀)) := by
  rcases x₀ with ⟨s₀, i₀, q_rad, p_rad⟩; dsimp only at hs₀ hs₀_le
  obtain ⟨q₀, rfl⟩ := QuotientAddGroup.mk_surjective q_rad
  obtain ⟨p₀, rfl⟩ := QuotientAddGroup.mk_surjective p_rad
  have hs_lim : Tendsto (fun n => (F.sec (ks n)).action (h_mult (ks n)) (zs n)) atTop (𝓝 s₀) :=
    continuous_fst.continuousAt.tendsto.comp hfast
  have hi_lim : Tendsto (fun n => (F.sec (ks n)).sheet (zs n)) atTop (𝓝 i₀) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hfast
  have hq_lim : Tendsto (fun n => (fastLiftOf h_mult F (ks n) (zs n)).2.2.1)
      atTop (𝓝 (q₀ : RadianCircle)) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hfast
  have hp_lim : Tendsto (fun n => (fastLiftOf h_mult F (ks n) (zs n)).2.2.2)
      atTop (𝓝 (p₀ : RadianCircle)) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hfast
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hi_lim.eventually ((isOpen_discrete ({i₀} : Set Bool)).mem_nhds rfl))
  let ks' (m : ℕ) : ℝ := ks (m + N₀)
  let zs' (m : ℕ) : Torus := zs (m + N₀)
  have hsheet' : ∀ m, (F.sec (ks' m)).sheet (zs' m) = i₀ := fun m => hN₀ (m + N₀) (by omega)
  have hp_lim' : Tendsto (fun m =>
      let s := (F.sec (ks' m)).action (h_mult (ks' m)) (zs' m)
      let q_r := 2 * Real.pi * (F.phaseLift (ks' m) (zs' m) + if s < 0 then (1 / 2 : ℝ) else 0)
      ((q_r - 2 * Real.pi * F.delay (ks' m) i₀ ((F.sec (ks' m)).energy (zs' m)) : ℝ) :
        RadianCircle)) atTop (𝓝 (p₀ : RadianCircle)) :=
    (hp_lim.comp (tendsto_add_atTop_nat N₀)).congr fun m => by
      dsimp only [Function.comp_apply, fastLiftOf, ks', zs']; rw [hsheet' m]
  obtain ⟨hunif, hprop⟩ := F.centered_germ_limit ks' D_plus D_minus
    (fun m => hks_pos (m + N₀)) (hks_lim.comp (tendsto_add_atTop_nat N₀))
    (hDp.comp (tendsto_add_atTop_nat N₀)) (hDm.comp (tendsto_add_atTop_nat N₀))
    zs' s₀ q₀ p₀ i₀ hs₀ hs₀_le hsheet' (hs_lim.comp (tendsto_add_atTop_nat N₀))
    (hq_lim.comp (tendsto_add_atTop_nat N₀)) hp_lim'
  obtain ⟨hsh_f, hs_f, hq_f, hp_f, hsh_b, hs_b, hq_b, hp_b⟩ := hprop fun m => hzs (m + N₀)
  have hfwd_lim' : Tendsto (fun m =>
      fastLiftOf h_mult F (ks (m + N₀)) ((F.sec (ks (m + N₀))).returnMap (zs (m + N₀))))
      atTop (𝓝 (limitingMap D_plus D_minus (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)))) := by
    have hmap_eq : limitingMap D_plus D_minus (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)) =
        (s₀, if 0 < s₀ then i₀ else !i₀,
          ((2 * q₀ - p₀ + 2 * Real.pi * (sheetD D_plus D_minus i₀ / |s₀|) * Real.sin q₀ : ℝ) :
            RadianCircle), (q₀ : RadianCircle)) := by
      dsimp only [limitingMap]; rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hs₀, sineRad_coe]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
      exact congrArg (fun r : ℝ => (r : RadianCircle)) (by ring)
    rw [hmap_eq]
    exact hs_f.prodMk_nhds ((tendsto_nhds_of_eventually_eq hsh_f).prodMk_nhds (hq_f.prodMk_nhds hp_f))
  have hbwd_lim' : Tendsto (fun m =>
      fastLiftOf h_mult F (ks (m + N₀)) (F.returnInv (ks (m + N₀)) (zs (m + N₀))))
      atTop (𝓝 (limitingInvMap D_plus D_minus
        (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)))) := by
    have hinv_eq : limitingInvMap D_plus D_minus
        (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)) =
        (s₀, if 0 < s₀ then i₀ else !i₀, (p₀ : RadianCircle),
          ((2 * p₀ - q₀ + 2 * Real.pi *
            (sheetD D_plus D_minus (if 0 < s₀ then i₀ else !i₀) / |s₀|) * Real.sin p₀ : ℝ) :
            RadianCircle)) := by
      dsimp only [limitingInvMap]; rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hs₀, sineRad_coe]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
      exact congrArg (fun r : ℝ => (r : RadianCircle)) (by ring)
    rw [hinv_eq]
    exact hs_b.prodMk_nhds ((tendsto_nhds_of_eventually_eq hsh_b).prodMk_nhds (hq_b.prodMk_nhds hp_b))
  have hs_next : Tendsto
      (fun n => (F.sec (ks n)).action (h_mult (ks n)) ((F.sec (ks n)).returnMap (zs n)))
      atTop (𝓝 s₀) :=
    (tendsto_add_atTop_iff_nat
      (f := fun n => (F.sec (ks n)).action (h_mult (ks n)) ((F.sec (ks n)).returnMap (zs n)))
      N₀).mp hs_f
  have hB_lim : Tendsto (fun n => (F.sec (ks n)).stepBound (zs n))
      atTop (𝓝 (C₁ * (1 + 2 * |s₀|⁻¹))) := by
    have h1 : Tendsto (fun n =>
        C₁ * (1 + |(F.sec (ks n)).action (h_mult (ks n)) (zs n)|⁻¹ +
          |(F.sec (ks n)).action (h_mult (ks n)) ((F.sec (ks n)).returnMap (zs n))|⁻¹))
        atTop (𝓝 (C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add (hs_lim.abs.inv₀ (abs_ne_zero.mpr hs₀))).add
        (hs_next.abs.inv₀ (abs_ne_zero.mpr hs₀)))
    rw [show C₁ * (1 + |s₀|⁻¹ + |s₀|⁻¹) = C₁ * (1 + 2 * |s₀|⁻¹) by ring] at h1
    exact h1.congr fun n => ((SD n).stepBound_good (zs n) (hzs n)).2.2.symm
  let B_lim : ℝ := C₁ * (1 + 2 * |s₀|⁻¹)
  have hC₁_ge : 2 ≤ C₁ := (SD 0).hC₁_ge
  have hBlim_pos : 0 < B_lim := by dsimp [B_lim]; positivity
  let R : ℝ := (2 * B_lim)⁻¹
  have hR_pos : 0 < R := inv_pos.mpr (by positivity)
  have hB_ev : ∀ᶠ m in atTop, (F.sec (ks' m)).stepBound (zs' m) < 2 * B_lim :=
    (hB_lim.comp (tendsto_add_atTop_nat N₀)).eventually (gt_mem_nhds (by linarith))
  have hcol_lim : ∀ (u v : ℝ), u ^ 2 + v ^ 2 = 1 →
      Tendsto (fun m => matApp ((F.sec (ks' m)).returnDeriv (zs' m)) (u, v)) atTop
        (𝓝 (matApp (limitingPhysDeriv D_plus D_minus
          (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle))) (u, v))) := by
    intro u v huv
    obtain ⟨hdiff_lim, hderiv_lim⟩ :=
      hasDerivAt_limitingCenteredPhysicalStep_ray D_plus D_minus hs₀ i₀ q₀ p₀ u v
    let out_lim := matApp (limitingPhysDeriv D_plus D_minus
      (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle))) (u, v)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp (hunif R hR_pos) (ε * R / 4) (by positivity)).and hB_ev)
    refine ⟨M₁, fun m hm => ?_⟩
    obtain ⟨herr_m, hBm⟩ := hM₁ m hm
    obtain ⟨_, _, _, _, _, _, hB2, _, _, _, germFwd, _, hdiff_g, _, hform_g, hg0, _, _, _, _,
      hfderiv_eq, _⟩ := (SD (m + N₀)).good_germs (zs' m) (hzs (m + N₀))
    set Bm := (F.sec (ks' m)).stepBound (zs' m)
    have hR_lt_inv : R < Bm⁻¹ := inv_strictAnti₀ (by linarith) hBm
    have hray_in_Ur : ∀ w : ℂ, ‖w‖ < Bm⁻¹ →
        (w * (u : ℂ), w * (v : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bm⁻¹) ^ 2 } := by
      intro w hw
      simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      calc ‖w‖ ^ 2 * u ^ 2 + ‖w‖ ^ 2 * v ^ 2 = ‖w‖ ^ 2 * (u ^ 2 + v ^ 2) := by ring
        _ = ‖w‖ ^ 2 := by rw [huv, mul_one]
        _ < (Bm⁻¹) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w, inv_pos.mpr (by linarith : 0 < Bm)]) hw
    let g_m (w : ℂ) : ℂ × ℂ := germFwd (w * (u : ℂ), w * (v : ℂ)) -
      limitingCenteredPhysicalStep D_plus D_minus s₀ i₀ q₀ p₀ (w * (u : ℂ), w * (v : ℂ))
    have hg_diff_cb : DifferentiableOn ℂ g_m (closedBall 0 R) := by
      have hray_diff : Differentiable ℂ (fun w : ℂ => (w * (u : ℂ), w * (v : ℂ))) := by fun_prop
      refine (hdiff_g.comp hray_diff.differentiableOn fun w hw => ?_).sub hdiff_lim.differentiableOn
      rw [mem_closedBall, dist_zero_right] at hw; exact hray_in_Ur w (lt_of_le_of_lt hw hR_lt_inv)
    have hg0_m : g_m 0 = 0 := by
      dsimp only [g_m, zero_mul, limitingCenteredPhysicalStep, matAppComplex]; simp [hg0]
    have hg_bound : ∀ w ∈ closedBall (0 : ℂ) R, ‖g_m w‖ ≤ ε * R / 4 := fun w hw => by
      rw [mem_closedBall, dist_zero_right] at hw
      have hmem_Ur := hray_in_Ur w (lt_of_le_of_lt hw hR_lt_inv)
      have hmem_cb2 : (w * (u : ℂ), w * (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R := by
        rw [mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have hu1 : |u| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by nlinarith)
        have hv1 : |v| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by nlinarith)
        exact max_le ((mul_le_of_le_one_right (norm_nonneg w) hu1).trans hw)
          ((mul_le_of_le_one_right (norm_nonneg w) hv1).trans hw)
      dsimp only [g_m]; rw [hform_g _ hmem_Ur, hsheet' m]
      have hd := herr_m _ hmem_cb2; rw [dist_comm, dist_eq_norm] at hd; exact hd.le
    have hderiv_le := (holomorphic_closedBall_linear_bound hR_pos hg_diff_cb hg0_m hg_bound).1
      0 (mem_closedBall_self (half_pos hR_pos).le)
    rw [show 2 * (ε * R / 4) / R = ε / 2 by field_simp [hR_pos.ne']; ring] at hderiv_le
    have hUr_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bm⁻¹) ^ 2 } :=
      isOpen_lt (by fun_prop) continuous_const
    have h0_Ur : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bm⁻¹) ^ 2 } := by
      simpa only [zero_mul] using
        hray_in_Ur 0 (by rw [norm_zero]; exact inv_pos.mpr (lt_of_lt_of_le two_pos hB2))
    have hdiffAt_g : DifferentiableAt ℂ germFwd ((0 : ℂ) * (u : ℂ), (0 : ℂ) * (v : ℂ)) := by
      simpa only [zero_mul] using hdiff_g.differentiableAt (hUr_open.mem_nhds h0_Ur)
    have hray_hasDeriv : HasDerivAt (fun w : ℂ => (w * (u : ℂ), w * (v : ℂ)))
        ((u : ℂ), (v : ℂ)) 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const (u : ℂ)).prodMk
        ((hasDerivAt_id' (0 : ℂ)).mul_const (v : ℂ))
    have hgm_hasDeriv : HasDerivAt g_m
        ((((matApp ((F.sec (ks' m)).returnDeriv (zs' m)) (u, v)).1 : ℂ),
          ((matApp ((F.sec (ks' m)).returnDeriv (zs' m)) (u, v)).2 : ℂ)) -
         ((out_lim.1 : ℂ), (out_lim.2 : ℂ))) 0 := by
      have h1 := hdiffAt_g.hasFDerivAt.comp_hasDerivAt 0 hray_hasDeriv
      simp only [zero_mul] at h1; rw [hfderiv_eq u v] at h1; exact h1.sub hderiv_lim
    rw [hgm_hasDeriv.deriv] at hderiv_le
    have hdist_eq : dist (matApp ((F.sec (ks' m)).returnDeriv (zs' m)) (u, v)) out_lim =
        ‖(((matApp ((F.sec (ks' m)).returnDeriv (zs' m)) (u, v)).1 : ℂ),
          ((matApp ((F.sec (ks' m)).returnDeriv (zs' m)) (u, v)).2 : ℂ)) -
         ((out_lim.1 : ℂ), (out_lim.2 : ℂ))‖ := by
      rw [Prod.dist_eq, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.dist_eq, Real.dist_eq,
        Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hdist_eq]; exact lt_of_le_of_lt hderiv_le (half_lt_self hε)
  have hc10 := hcol_lim 1 0 (by norm_num); have hc01 := hcol_lim 0 1 (by norm_num)
  have hmat_lim' : Tendsto (fun m => (F.sec (ks (m + N₀))).returnDeriv (zs (m + N₀))) atTop
      (𝓝 (limitingPhysDeriv D_plus D_minus
        (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)))) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    fin_cases a <;> fin_cases b
    · simpa [Function.comp_def, matApp, ks', zs'] using continuous_fst.continuousAt.tendsto.comp hc10
    · simpa [Function.comp_def, matApp, ks', zs'] using continuous_fst.continuousAt.tendsto.comp hc01
    · simpa [Function.comp_def, matApp, ks', zs'] using continuous_snd.continuousAt.tendsto.comp hc10
    · simpa [Function.comp_def, matApp, ks', zs'] using continuous_snd.continuousAt.tendsto.comp hc01
  exact ⟨(tendsto_add_atTop_iff_nat (f := fun n => fastLiftOf h_mult F (ks n)
      ((F.sec (ks n)).returnMap (zs n))) N₀).mp hfwd_lim',
    (tendsto_add_atTop_iff_nat (f := fun n => fastLiftOf h_mult F (ks n)
      (F.returnInv (ks n) (zs n))) N₀).mp hbwd_lim', hB_lim,
    (tendsto_add_atTop_iff_nat (f := fun n => (F.sec (ks n)).returnDeriv (zs n)) N₀).mp hmat_lim'⟩

/-! ## 2. Two-Sided Limiting Physical Chain & `IsConsistentSectionOrbit` Propagation -/

noncomputable def limPhysVecFwd (D_plus D_minus : ℝ) (x₀ : LimitingState) (e₀ : ℝ × ℝ) :
    ℕ → ℝ × ℝ
  | 0 => e₀
  | n + 1 => sl2UnitStep (limitingPhysDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[n] x₀))
      (limPhysVecFwd D_plus D_minus x₀ e₀ n)

noncomputable def limPhysVecBwd (D_plus D_minus : ℝ) (x₀ : LimitingState) (e₀ : ℝ × ℝ) :
    ℕ → ℝ × ℝ
  | 0 => e₀
  | n + 1 => sl2UnitStep (sl2DetInv (limitingPhysDeriv D_plus D_minus
      ((limitingInvMap D_plus D_minus)^[n + 1] x₀)))
      (limPhysVecBwd D_plus D_minus x₀ e₀ n)

noncomputable def limPhysVec (D_plus D_minus : ℝ) (x₀ : LimitingState) (e₀ : ℝ × ℝ) :
    ℤ → ℝ × ℝ
  | Int.ofNat n => limPhysVecFwd D_plus D_minus x₀ e₀ n
  | Int.negSucc n => limPhysVecBwd D_plus D_minus x₀ e₀ (n + 1)

noncomputable def limPhysHFwd (D_plus D_minus : ℝ) (x₀ : LimitingState) (e₀ : ℝ × ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => limPhysHFwd D_plus D_minus x₀ e₀ n +
      Real.log (sl2Norm2 (sl2MatApp
        (limitingPhysDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[n] x₀))
        (limPhysVecFwd D_plus D_minus x₀ e₀ n)))

noncomputable def limPhysHBwd (D_plus D_minus : ℝ) (x₀ : LimitingState) (e₀ : ℝ × ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => limPhysHBwd D_plus D_minus x₀ e₀ n -
      Real.log (sl2Norm2 (sl2MatApp
        (limitingPhysDeriv D_plus D_minus ((limitingInvMap D_plus D_minus)^[n + 1] x₀))
        (limPhysVecBwd D_plus D_minus x₀ e₀ (n + 1))))

noncomputable def limPhysH (D_plus D_minus : ℝ) (x₀ : LimitingState) (e₀ : ℝ × ℝ) : ℤ → ℝ
  | Int.ofNat n => limPhysHFwd D_plus D_minus x₀ e₀ n
  | Int.negSucc n => limPhysHBwd D_plus D_minus x₀ e₀ (n + 1)

private lemma limPhysVec_neg_nat (D_plus D_minus : ℝ) (x₀ : LimitingState) (e₀ : ℝ × ℝ) (m : ℕ) :
    limPhysVec D_plus D_minus x₀ e₀ (-(m : ℤ)) = limPhysVecBwd D_plus D_minus x₀ e₀ m := by
  cases m <;> rfl
private lemma limPhysH_neg_nat (D_plus D_minus : ℝ) (x₀ : LimitingState) (e₀ : ℝ × ℝ) (m : ℕ) :
    limPhysH D_plus D_minus x₀ e₀ (-(m : ℤ)) = limPhysHBwd D_plus D_minus x₀ e₀ m := by
  cases m <;> rfl

/-- Along any sequence of `IsConsistentSectionOrbit`s whose root `(fastLiftOf (orb n 0), e n 0)`
converges to `(x₀, e₀)` (`0 < C`, `x₀.1 ≠ 0`, `|x₀.1| ≤ C`), every integer date `t : ℤ` converges
in fast coordinates, `stepBound`, `returnDeriv`, unit vector, and height to `(limPhysVec, limPhysH)`. -/
theorem consistent_orbit_twoSided_tendsto {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {orb : ℕ → ℤ → Torus} {h : ℕ → ℤ → ℝ} {e : ℕ → ℤ → ℝ × ℝ}
    (hcons : ∀ n, IsConsistentSectionOrbit F (ks n) (orb n) (h n) (e n))
    {x₀ : LimitingState} {e₀ : ℝ × ℝ} (hs₀ : x₀.1 ≠ 0) (hs₀_le : |x₀.1| ≤ C)
    (hfast₀ : Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb n 0)) atTop (𝓝 x₀))
    (he₀ : Tendsto (fun n => e n 0) atTop (𝓝 e₀)) :
    let S := limSys D_plus D_minus hC
    let e_lim := limPhysVec D_plus D_minus x₀ e₀
    let H_lim := limPhysH D_plus D_minus x₀ e₀
    H_lim 0 = 0 ∧
    (∀ t : ℤ, sl2NormSq2 (e_lim t) = 1) ∧
    (∀ t : ℤ, sl2MatApp (limitingPhysDeriv D_plus D_minus (S.orb x₀ t)) (e_lim t) =
      Real.exp (H_lim (t + 1) - H_lim t) • e_lim (t + 1)) ∧
    ∀ t : ℤ,
      Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb n t)) atTop (𝓝 (S.orb x₀ t)) ∧
      Tendsto (fun n => (F.sec (ks n)).stepBound (orb n t))
        atTop (𝓝 (C₁ * (1 + 2 * |x₀.1|⁻¹))) ∧
      Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb n t))
        atTop (𝓝 (limitingPhysDeriv D_plus D_minus (S.orb x₀ t))) ∧
      Tendsto (fun n => e n t) atTop (𝓝 (e_lim t)) ∧
      Tendsto (fun n => h n t) atTop (𝓝 (H_lim t)) := by
  let S := limSys D_plus D_minus hC
  let e_lim := limPhysVec D_plus D_minus x₀ e₀
  let H_lim := limPhysH D_plus D_minus x₀ e₀
  have he₀_unit : sl2NormSq2 e₀ = 1 := by
    have hc : Continuous sl2NormSq2 := by unfold sl2NormSq2; fun_prop
    have h1 : ∀ n, sl2NormSq2 (e n 0) = 1 := fun n => by
      have hn := ((hcons n).2 0).2.2.2.2.1
      have hnn : 0 ≤ normSq2 (e n 0) := by unfold normSq2; positivity
      have hsq := congrArg (· ^ 2) hn; dsimp only [norm2] at hsq
      rwa [Real.sq_sqrt hnn, one_pow] at hsq
    exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp he₀)
      (tendsto_const_nhds.congr fun n => (h1 n).symm)
  have horb_s : ∀ t : ℤ, (S.orb x₀ t).1 = x₀.1 := fun t => by
    have hf : ∀ m : ℕ, (((limitingMap D_plus D_minus)^[m] x₀)).1 = x₀.1 := fun m => by
      induction m with | zero => rfl | succ m ih =>
        rw [Function.iterate_succ_apply']; dsimp only [limitingMap]; split_ifs <;> exact ih
    have hb : ∀ m : ℕ, (((limitingInvMap D_plus D_minus)^[m] x₀)).1 = x₀.1 := fun m => by
      induction m with | zero => rfl | succ m ih =>
        rw [Function.iterate_succ_apply']; dsimp only [limitingInvMap]; split_ifs <;> exact ih
    cases t with | ofNat m => exact hf m | negSucc m => exact hb (m + 1)
  have he_fwd : ∀ m : ℕ, sl2NormSq2 (limPhysVecFwd D_plus D_minus x₀ e₀ m) = 1 := fun m => by
    induction m with | zero => exact he₀_unit | succ m ih =>
      exact sl2NormSq2_unitStep (by rw [limitingPhysDeriv_det_one, one_pow]) ih
  have he_bwd : ∀ m : ℕ, sl2NormSq2 (limPhysVecBwd D_plus D_minus x₀ e₀ m) = 1 := fun m => by
    induction m with | zero => exact he₀_unit | succ m ih =>
      exact sl2NormSq2_unitStep
        (by rw [sl2DetInv_det_one (limitingPhysDeriv_det_one _ _ _), one_pow]) ih
  have he_unit : ∀ t : ℤ, sl2NormSq2 (e_lim t) = 1 := fun t => by
    cases t with | ofNat m => exact he_fwd m | negSucc m => exact he_bwd (m + 1)
  have hchain_step : ∀ t : ℤ,
      sl2MatApp (limitingPhysDeriv D_plus D_minus (S.orb x₀ t)) (e_lim t) =
        Real.exp (H_lim (t + 1) - H_lim t) • e_lim (t + 1) := fun t => by
    cases t with
    | ofNat m =>
      change sl2MatApp (limitingPhysDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[m] x₀))
          (limPhysVecFwd D_plus D_minus x₀ e₀ m) =
        Real.exp (limPhysHFwd D_plus D_minus x₀ e₀ (m + 1) -
          limPhysHFwd D_plus D_minus x₀ e₀ m) • limPhysVecFwd D_plus D_minus x₀ e₀ (m + 1)
      have hd1 : (limitingPhysDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[m] x₀)).det ^ 2 = 1 := by
        rw [limitingPhysDeriv_det_one, one_pow]
      have hpos := lt_of_lt_of_le
        (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hd1)))
        (sl2Norm2_matApp_ge_inv_of_unit hd1 (he_fwd m))
      dsimp only [limPhysHFwd, limPhysVecFwd]; rw [add_sub_cancel_left, Real.exp_log hpos]
      exact sl2MatApp_eq_norm_smul_unitStep hd1 (he_fwd m)
    | negSucc m =>
      rw [show Int.negSucc m + 1 = -(m : ℤ) by omega]
      dsimp only [e_lim, H_lim]
      rw [limPhysVec_neg_nat, limPhysH_neg_nat]
      change sl2MatApp (limitingPhysDeriv D_plus D_minus
          ((limitingInvMap D_plus D_minus)^[m + 1] x₀))
          (limPhysVecBwd D_plus D_minus x₀ e₀ (m + 1)) =
        Real.exp (limPhysHBwd D_plus D_minus x₀ e₀ m -
          limPhysHBwd D_plus D_minus x₀ e₀ (m + 1)) • limPhysVecBwd D_plus D_minus x₀ e₀ m
      have hd1 : (limitingPhysDeriv D_plus D_minus
          ((limitingInvMap D_plus D_minus)^[m + 1] x₀)).det ^ 2 = 1 := by
        rw [limitingPhysDeriv_det_one, one_pow]
      have hvec_eq : limPhysVecBwd D_plus D_minus x₀ e₀ m =
          sl2UnitStep (limitingPhysDeriv D_plus D_minus
            ((limitingInvMap D_plus D_minus)^[m + 1] x₀))
            (limPhysVecBwd D_plus D_minus x₀ e₀ (m + 1)) :=
        (sl2UnitStep_detInv_cancel hd1 (he_bwd m)).symm
      have hpos := lt_of_lt_of_le
        (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hd1)))
        (sl2Norm2_matApp_ge_inv_of_unit hd1 (he_bwd (m + 1)))
      have hsub : limPhysHBwd D_plus D_minus x₀ e₀ m - limPhysHBwd D_plus D_minus x₀ e₀ (m + 1) =
          Real.log (sl2Norm2 (sl2MatApp (limitingPhysDeriv D_plus D_minus
            ((limitingInvMap D_plus D_minus)^[m + 1] x₀))
            (limPhysVecBwd D_plus D_minus x₀ e₀ (m + 1)))) := by
        dsimp only [limPhysHBwd]; ring
      rw [hsub, Real.exp_log hpos, hvec_eq]
      exact sl2MatApp_eq_norm_smul_unitStep hd1 (he_bwd (m + 1))
  have horb_succ : ∀ t : ℤ, S.orb x₀ (t + 1) = limitingMap D_plus D_minus (S.orb x₀ t) := fun t => by
    cases t with
    | ofNat m => exact Function.iterate_succ_apply' _ m x₀
    | negSucc m =>
      cases m with
      | zero => exact (limitingInvMap_right_inv D_plus D_minus x₀).symm
      | succ m =>
        rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
        dsimp only [InvertibleSL2System.orb, S, limSys]
        rw [Function.iterate_succ_apply' (limitingInvMap D_plus D_minus) (m + 1) x₀,
          limitingInvMap_right_inv]
  have horb_pred : ∀ t : ℤ, S.orb x₀ (t - 1) = limitingInvMap D_plus D_minus (S.orb x₀ t) := fun t => by
    have h := congrArg (limitingInvMap D_plus D_minus) (horb_succ (t - 1))
    rw [sub_add_cancel, limitingInvMap_left_inv] at h; exact h.symm
  have hcont_app : Continuous fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => sl2MatApp p.1 p.2 := by
    unfold sl2MatApp; fun_prop
  have hcont_norm : Continuous sl2Norm2 := by unfold sl2Norm2 sl2NormSq2; fun_prop
  have hcont_detInv : Continuous sl2DetInv := by
    refine continuous_matrix fun a b => ?_
    fin_cases a <;> fin_cases b <;>
      dsimp only [sl2DetInv, Matrix.smul_apply, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] <;>
      fun_prop
  let Pt (t : ℤ) : Prop :=
    Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb n t)) atTop (𝓝 (S.orb x₀ t)) ∧
    Tendsto (fun n => (F.sec (ks n)).stepBound (orb n t)) atTop (𝓝 (C₁ * (1 + 2 * |x₀.1|⁻¹))) ∧
    Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb n t))
      atTop (𝓝 (limitingPhysDeriv D_plus D_minus (S.orb x₀ t))) ∧
    Tendsto (fun n => e n t) atTop (𝓝 (e_lim t)) ∧
    Tendsto (fun n => h n t) atTop (𝓝 (H_lim t))
  have hall : ∀ t : ℤ, Pt t := by
    have hstep_fwd : ∀ t : ℤ, Pt t → Pt (t + 1) := by
      intro t ⟨hft, _, hDt, het, hht⟩
      have hst : (S.orb x₀ t).1 ≠ 0 := by rw [horb_s t]; exact hs₀
      have hsle_t : |(S.orb x₀ t).1| ≤ C := by rw [horb_s t]; exact hs₀_le
      obtain ⟨hft1, _, _, _⟩ := centered_step_and_deriv_tendsto hks_pos hks_lim hDp hDm SD
        (fun n => ((hcons n).2 t).1) hst hsle_t hft
      have hft1' : Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb n (t + 1)))
          atTop (𝓝 (S.orb x₀ (t + 1))) := by
        rw [horb_succ t]; exact hft1.congr fun n => by rw [((hcons n).2 t).2.2.1]
      have hst1 : (S.orb x₀ (t + 1)).1 ≠ 0 := by rw [horb_s (t + 1)]; exact hs₀
      have hsle_t1 : |(S.orb x₀ (t + 1)).1| ≤ C := by rw [horb_s (t + 1)]; exact hs₀_le
      obtain ⟨_, _, hBt1, hDt1⟩ := centered_step_and_deriv_tendsto hks_pos hks_lim hDp hDm SD
        (fun n => ((hcons n).2 (t + 1)).1) hst1 hsle_t1 hft1'
      rw [horb_s (t + 1)] at hBt1
      let w_lim := sl2MatApp (limitingPhysDeriv D_plus D_minus (S.orb x₀ t)) (e_lim t)
      have hw_lim : Tendsto (fun n => sl2MatApp ((F.sec (ks n)).returnDeriv (orb n t)) (e n t))
          atTop (𝓝 w_lim) := hcont_app.continuousAt.tendsto.comp (hDt.prodMk_nhds het)
      have hwnorm_lim : Tendsto (fun n =>
          sl2Norm2 (sl2MatApp ((F.sec (ks n)).returnDeriv (orb n t)) (e n t)))
          atTop (𝓝 (sl2Norm2 w_lim)) := hcont_norm.continuousAt.tendsto.comp hw_lim
      have hnorm_lim_eq : sl2Norm2 w_lim = Real.exp (H_lim (t + 1) - H_lim t) := by
        dsimp only [w_lim]; rw [hchain_step t, sl2Norm2_smul, abs_of_pos (Real.exp_pos _),
          show sl2Norm2 (e_lim (t + 1)) = 1 by simp [sl2Norm2, he_unit], mul_one]
      have hw_pos : 0 < sl2Norm2 w_lim := by rw [hnorm_lim_eq]; exact Real.exp_pos _
      have hnorm_eq : ∀ n, sl2Norm2 (sl2MatApp ((F.sec (ks n)).returnDeriv (orb n t)) (e n t)) =
          Real.exp (h n (t + 1) - h n t) := fun n => by
        have hcoc_n : sl2MatApp ((F.sec (ks n)).returnDeriv (orb n t)) (e n t) =
            Real.exp (h n (t + 1) - h n t) • e n (t + 1) := ((hcons n).2 t).2.2.2.2.2.1
        have hu_n : sl2Norm2 (e n (t + 1)) = 1 := ((hcons n).2 (t + 1)).2.2.2.2.1
        rw [hcoc_n, sl2Norm2_smul, abs_of_pos (Real.exp_pos _), hu_n, mul_one]
      have hinc_lim : Tendsto (fun n => h n (t + 1) - h n t) atTop
          (𝓝 (H_lim (t + 1) - H_lim t)) := by
        have hlog := (Real.continuousAt_log hw_pos.ne').tendsto.comp hwnorm_lim
        rw [hnorm_lim_eq, Real.log_exp] at hlog
        exact hlog.congr fun n => by dsimp only [Function.comp_apply]; rw [hnorm_eq n, Real.log_exp]
      have hht1 : Tendsto (fun n => h n (t + 1)) atTop (𝓝 (H_lim (t + 1))) := by
        simpa only [add_sub_cancel] using (hht.add hinc_lim).congr fun n => by ring
      have het1 : Tendsto (fun n => e n (t + 1)) atTop (𝓝 (e_lim (t + 1))) := by
        have hsmul := (hwnorm_lim.inv₀ hw_pos.ne').smul hw_lim
        have hlim_e : (sl2Norm2 w_lim)⁻¹ • w_lim = e_lim (t + 1) := by
          dsimp only [w_lim]; rw [hnorm_lim_eq, hchain_step t, smul_smul,
            inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
        rw [hlim_e] at hsmul
        refine hsmul.congr fun n => ?_
        have hcoc_n : sl2MatApp ((F.sec (ks n)).returnDeriv (orb n t)) (e n t) =
            Real.exp (h n (t + 1) - h n t) • e n (t + 1) := ((hcons n).2 t).2.2.2.2.2.1
        rw [hnorm_eq n, hcoc_n, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
      exact ⟨hft1', hBt1, hDt1, het1, hht1⟩
    have hstep_bwd : ∀ t : ℤ, Pt t → Pt (t - 1) := by
      intro t ⟨hft, _, _, het, hht⟩
      have hst : (S.orb x₀ t).1 ≠ 0 := by rw [horb_s t]; exact hs₀
      have hsle_t : |(S.orb x₀ t).1| ≤ C := by rw [horb_s t]; exact hs₀_le
      obtain ⟨_, hfp, _, _⟩ := centered_step_and_deriv_tendsto hks_pos hks_lim hDp hDm SD
        (fun n => ((hcons n).2 t).1) hst hsle_t hft
      have horb_inv_n : ∀ n, F.returnInv (ks n) (orb n t) = orb n (t - 1) := fun n => by
        have h1 := ((hcons n).2 (t - 1)).2.2.1; rw [sub_add_cancel] at h1
        rw [h1, ((SD n).good_germs (orb n (t - 1)) (((hcons n).2 (t - 1)).1)).2.2.1]
      have hfp' : Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb n (t - 1)))
          atTop (𝓝 (S.orb x₀ (t - 1))) := by
        rw [horb_pred t]; exact hfp.congr fun n => by rw [horb_inv_n n]
      have hsp : (S.orb x₀ (t - 1)).1 ≠ 0 := by rw [horb_s (t - 1)]; exact hs₀
      have hsle_p : |(S.orb x₀ (t - 1)).1| ≤ C := by rw [horb_s (t - 1)]; exact hs₀_le
      obtain ⟨_, _, hBp, hDp_mat⟩ := centered_step_and_deriv_tendsto hks_pos hks_lim hDp hDm SD
        (fun n => ((hcons n).2 (t - 1)).1) hsp hsle_p hfp'
      rw [horb_s (t - 1)] at hBp
      let M_inv_lim := sl2DetInv (limitingPhysDeriv D_plus D_minus (S.orb x₀ (t - 1)))
      let w_lim := sl2MatApp M_inv_lim (e_lim t)
      have hw_lim : Tendsto (fun n =>
          sl2MatApp (sl2DetInv ((F.sec (ks n)).returnDeriv (orb n (t - 1)))) (e n t))
          atTop (𝓝 w_lim) :=
        hcont_app.continuousAt.tendsto.comp
          ((hcont_detInv.continuousAt.tendsto.comp hDp_mat).prodMk_nhds het)
      have hwnorm_lim : Tendsto (fun n =>
          sl2Norm2 (sl2MatApp (sl2DetInv ((F.sec (ks n)).returnDeriv (orb n (t - 1)))) (e n t)))
          atTop (𝓝 (sl2Norm2 w_lim)) := hcont_norm.continuousAt.tendsto.comp hw_lim
      have hchain_p : w_lim = Real.exp (H_lim (t - 1) - H_lim t) • e_lim (t - 1) := by
        have hst_p := hchain_step (t - 1); rw [sub_add_cancel] at hst_p
        have hd_p : (limitingPhysDeriv D_plus D_minus (S.orb x₀ (t - 1))).det ^ 2 = 1 := by
          rw [limitingPhysDeriv_det_one, one_pow]
        have h1 := congrArg (sl2MatApp M_inv_lim) hst_p
        rw [sl2MatApp_detInv_cancel hd_p, sl2MatApp_smul] at h1
        have h2 := congrArg (fun z => Real.exp (H_lim (t - 1) - H_lim t) • z) h1
        rw [smul_smul, ← Real.exp_add,
          show (H_lim (t - 1) - H_lim t) + (H_lim t - H_lim (t - 1)) = 0 by ring,
          Real.exp_zero, one_smul] at h2
        exact h2.symm
      have hnorm_lim_eq : sl2Norm2 w_lim = Real.exp (H_lim (t - 1) - H_lim t) := by
        rw [hchain_p, sl2Norm2_smul, abs_of_pos (Real.exp_pos _),
          show sl2Norm2 (e_lim (t - 1)) = 1 by simp [sl2Norm2, he_unit], mul_one]
      have hw_pos : 0 < sl2Norm2 w_lim := by rw [hnorm_lim_eq]; exact Real.exp_pos _
      have hinv_n : ∀ n, sl2MatApp (sl2DetInv ((F.sec (ks n)).returnDeriv (orb n (t - 1)))) (e n t) =
          Real.exp (h n (t - 1) - h n t) • e n (t - 1) := fun n => by
        have hcoc_n : sl2MatApp ((F.sec (ks n)).returnDeriv (orb n (t - 1))) (e n (t - 1)) =
            Real.exp (h n ((t - 1) + 1) - h n (t - 1)) • e n ((t - 1) + 1) :=
          ((hcons n).2 (t - 1)).2.2.2.2.2.1
        rw [sub_add_cancel] at hcoc_n
        have hd_n : ((F.sec (ks n)).returnDeriv (orb n (t - 1))).det ^ 2 = 1 := by
          rw [((hcons n).2 (t - 1)).2.2.2.1, one_pow]
        have h1 := congrArg (sl2MatApp (sl2DetInv ((F.sec (ks n)).returnDeriv (orb n (t - 1))))) hcoc_n
        rw [sl2MatApp_detInv_cancel hd_n, sl2MatApp_smul] at h1
        have h2 := congrArg (fun z => Real.exp (h n (t - 1) - h n t) • z) h1
        rw [smul_smul, ← Real.exp_add,
          show (h n (t - 1) - h n t) + (h n t - h n (t - 1)) = 0 by ring,
          Real.exp_zero, one_smul] at h2
        exact h2.symm
      have hnorm_eq : ∀ n,
          sl2Norm2 (sl2MatApp (sl2DetInv ((F.sec (ks n)).returnDeriv (orb n (t - 1)))) (e n t)) =
            Real.exp (h n (t - 1) - h n t) := fun n => by
        have hu_n : sl2Norm2 (e n (t - 1)) = 1 := ((hcons n).2 (t - 1)).2.2.2.2.1
        rw [hinv_n n, sl2Norm2_smul, abs_of_pos (Real.exp_pos _), hu_n, mul_one]
      have hinc_lim : Tendsto (fun n => h n (t - 1) - h n t) atTop
          (𝓝 (H_lim (t - 1) - H_lim t)) := by
        have hlog := (Real.continuousAt_log hw_pos.ne').tendsto.comp hwnorm_lim
        rw [hnorm_lim_eq, Real.log_exp] at hlog
        exact hlog.congr fun n => by dsimp only [Function.comp_apply]; rw [hnorm_eq n, Real.log_exp]
      have hhp : Tendsto (fun n => h n (t - 1)) atTop (𝓝 (H_lim (t - 1))) := by
        simpa only [add_sub_cancel] using (hht.add hinc_lim).congr fun n => by ring
      have hep : Tendsto (fun n => e n (t - 1)) atTop (𝓝 (e_lim (t - 1))) := by
        have hsmul := (hwnorm_lim.inv₀ hw_pos.ne').smul hw_lim
        have hlim_e : (sl2Norm2 w_lim)⁻¹ • w_lim = e_lim (t - 1) := by
          rw [hnorm_lim_eq, hchain_p, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
        rw [hlim_e] at hsmul
        refine hsmul.congr fun n => ?_
        rw [hnorm_eq n, hinv_n n, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
      exact ⟨hfp', hBp, hDp_mat, hep, hhp⟩
    intro t
    induction t using Int.induction_on with
    | zero =>
      obtain ⟨_, _, hB0, hD0⟩ := centered_step_and_deriv_tendsto hks_pos hks_lim hDp hDm SD
        (fun n => ((hcons n).2 0).1) hs₀ hs₀_le hfast₀
      exact ⟨hfast₀, hB0, hD0, he₀, tendsto_const_nhds.congr fun n => ((hcons n).1).symm⟩
    | succ m ih => exact hstep_fwd (m : ℤ) ih
    | pred m ih => exact hstep_bwd (-(m : ℤ)) ih
  exact ⟨rfl, he_unit, hchain_step, hall⟩

end SmallParameterStandardMap.TwoPeak.R18
