module

public import SmallParameterStandardMap.Convergence.R27.Step8a1b1a_ChartBoxHelpers

@[expose] public section

/-!
# R27 Step 8a1b1b: Single-Curve Complex-Box Holomorphy, Reality, & Uniform Bound

Proves `chartBin_single_curve_box`: for any regular state in `chartBin idx` with `norm2 z_lift ≤ 10`,
the 5-component map `curvePhiC (B_fam A) D` is holomorphic on `openComplexBox R (chartBoxRad ... k)`,
real on the real slice `Ioo (-R - r_k) (R + r_k)`, agrees with `(C.Γ 0, curveCompSeq, curveShearSeries)`
and its first/second derivatives on `[-R, R]`, has summable `shearSeriesComplex` on `openComplexBox R r_k`,
and is uniformly bounded by `chartBoxLip ... k`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory Filter Set Metric Topology
open scoped BigOperators
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve SmallParameterStandardMap.Rigidity.R23 SmallParameterStandardMap.R27.Step4

/-- Opaque-parameter core of `chartBin_single_curve_box` (prevents `whnf` unfolding of `binKBOf`). -/
private theorem single_curve_box_core {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B : Matrix (Fin 2) (Fin 2) ℝ} {A K_B K_f A_hi d_max χ₀ C_q η_Q : ℝ} {i_ref : ℕ}
    {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq_eq : C_q = binCQuad K_B K_f A_hi d_max χ₀) (hη : 0 < η_Q)
    (hi_ref_eq : i_ref = binCutoffShear K_B K_f A_hi d_max χ₀ R C_q)
    (hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max)
    (hA : 0 < A) (hA_hi : A ≤ A_hi) (hz_bd : norm2 z_lift ≤ 10)
    (hB_det : B.det ≠ 0) (hBdet_hi : |B.det| ≤ K_B)
    (hB_hi : ∀ v : ℂ × ℂ, ‖matAppC B v‖ ≤ K_B * ‖v‖)
    (hBi_hi : ∀ v : ℂ × ℂ, ‖matAppC B⁻¹ v‖ ≤ K_B * ‖v‖)
    (hB_lo : ∀ y : ℝ × ℝ, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp B y))
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det)
    (D : RegularOrbitData)
    (hD : D = SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hreal_Q : ∀ j ≤ i_ref, ∀ s ∈ Icc (-R) R, η_Q ≤ normSq2 (matApp B (deriv (D.Γ (j : ℤ)) s))) :
    let K_max := A_hi * d_max
    let M_pull := pullbackLipConst K_max i_ref
    let M_im := pullbackImBound K_max i_ref
    let r_h := headRadius K_B K_max i_ref η_Q
    let M_c := compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_Q)
    let M_U_hd := K_B * (2 * M_c * ((3 + K_max * Real.exp M_im) * M_c))
    let η_0 := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
    let M_c0 := compBoundConst K_B (K_f + 90 * C_q) η_0
    let M_U_tl := K_B * (2 * M_c0 * ((3 + K_max * Real.exp 1) * M_c0))
    let C_single : ℝ := (10 + M_pull) + M_c +
      (i_ref : ℝ) * (1 + ∑ k ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ k) * M_U_hd +
      (5000 * M_U_tl * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹
    let Φ := curvePhiC B D
    DifferentiableOn ℂ Φ (openComplexBox R (r_h / 2)) ∧
    (∀ x ∈ Ioo (-R - r_h / 2) (R + r_h / 2), ∀ m : Fin 5, (Φ (x : ℂ) m).im = 0) ∧
    (∀ w ∈ openComplexBox R (r_h / 2), ‖Φ w‖ ≤ C_single) ∧
    (∀ w ∈ openComplexBox R (r_h / 2), Summable (fun i : ℕ =>
      shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) w -
      tay4C (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))) w)) ∧
    (∀ x ∈ Icc (-R) R,
      ((Φ (x : ℂ) 0).re, (Φ (x : ℂ) 1).re) = C.Γ 0 x ∧
      ((deriv Φ (x : ℂ) 0).re, (deriv Φ (x : ℂ) 1).re) = deriv (C.Γ 0) x ∧
      ((Φ (x : ℂ) 2).re, (Φ (x : ℂ) 3).re) = curveCompSeq B C 0 x ∧
      (Φ (x : ℂ) 4).re = curveShearSeries B C x) ∧
    ((deriv (deriv Φ) 0 0).re, (deriv (deriv Φ) 0 1).re) =
      (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) := by
  subst hD
  intro K_max M_pull M_im r_h M_c M_U_hd η_0 M_c0 M_U_tl C_single Φ
  set D := SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr
  have hCq : 0 ≤ C_q := hCq_eq ▸ binCQuad_nonneg hχ₀ hKB hKf hAhi hd1
  have hKm_nn : 0 ≤ K_max := by dsimp [K_max]; positivity
  obtain ⟨hrh_pos, hrh_half⟩ := headRadius_pos hKB hKm_nn i_ref hη
  have hMp_ge1 := pullbackLipConst_ge_one hKm_nn i_ref
  have hMc_nn := compBoundConst_nonneg (K_B := K_B) (M_v := 10 * M_pull) (η_Q := (1 / 4 : ℝ) * η_Q)
    (by linarith) (by positivity) (by positivity)
  have hη0_pos : 0 < η_0 := by dsimp [η_0]; positivity
  have hMc0_nn := compBoundConst_nonneg (K_B := K_B) (M_v := K_f + 90 * C_q) (η_Q := η_0)
    (by linarith) (by positivity) hη0_pos
  have hMU_hd_nn : 0 ≤ M_U_hd := by dsimp [M_U_hd]; positivity
  have hMU_tl_nn : 0 ≤ M_U_tl := by dsimp [M_U_tl]; positivity
  have hχ_lo : (999 / 1000) * χ₀ ≤ χ := regular_exponent_ge_of_decay hKf rfl hreg hY
  have hiref_cut : binCutoff K_B K_f A_hi d_max χ₀ R ≤ i_ref := by
    rw [hi_ref_eq]; exact (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.1
  have hR3 : R + 3 ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) :=
    (binCutoff_spec hχ₀ hKB hKf hAhi hd1 hR hiref_cut).1
  obtain ⟨hZ_ub, _⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift))
    hA hA_hi hB_det hBdet_hi hχ₀ hχ_lo hKB hKf hAhi hd1 hR (fun n => hd_bd _) rfl hreg hbr hE hY
  have hZ_1 : ∀ j ≥ binCutoff K_B K_f A_hi d_max χ₀ R,
      ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
        ‖D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq z_lift j)‖ ≤ 1 ∧
        ‖(D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq z_lift j)) -
            w • toC2 (matApp (sineDerivProd D.K_seq z_lift j) Y)‖ ≤
          C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ)) := fun j hj w hw =>
    ⟨(hZ_ub j hj j le_rfl w hw).1, hCq_eq ▸ (hZ_ub j hj j le_rfl w hw).2.2.1⟩
  let c_seq : ℤ → ℝ := fun m => d.entry ((i₀.val : ℤ) + m).natAbs
  have hK_eq : D.K_seq = fun m : ℤ => A * c_seq m := rfl
  have hquad : ∀ j ≤ i_ref, ∀ s ∈ Icc (-R) R, ∀ {w : ℂ}, w ∈ closedBall (s : ℂ) r_h →
      |(D.Γ_C (j : ℤ) w).1.im| ≤ M_im ∧
      ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤ 10 * M_pull ∧
      (1 / 4 : ℝ) * η_Q ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ ∧
      qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 := fun j hj s hs w hw =>
    single_curve_head_quad_lower D (c_seq := c_seq) hKB hAhi hd1 hR hη (fun n => hd_bd _) hA.le hA_hi hK_eq
      hR3 (fun ζ hζ => (hZ_1 i_ref hiref_cut ζ hζ).1) hB_hi (hreal_Q j hj) hj hs hw
  have hΓ0_pull : ∀ w ∈ ball (0 : ℂ) (R + 3), ‖D.Γ_C 0 w - D.Γ_C 0 0‖ ≤ M_pull := by
    intro w hw
    have hw4 : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right] at hw ⊢; linarith
    have h0_eq : D.Γ_C (i_ref : ℤ) 0 = toC2 (sineOrbit D.K_seq D.z₀ i_ref) := (D.Γ_C_zero_at_nat i_ref).1
    have hu0_im : |(D.Γ_C (i_ref : ℤ) 0).1.im| ≤ 1 ∧ |(D.Γ_C (i_ref : ℤ) 0).2.im| ≤ 1 := by
      rw [h0_eq]; simp [toC2]
    have huw_bd : ‖D.Γ_C (i_ref : ℤ) w - D.Γ_C (i_ref : ℤ) 0‖ ≤ 1 := by
      rw [h0_eq]; exact (hZ_1 i_ref hiref_cut w hw4).1
    have huw_im : |(D.Γ_C (i_ref : ℤ) w).1.im| ≤ 1 ∧ |(D.Γ_C (i_ref : ℤ) w).2.im| ≤ 1 := by
      have h1 : (D.Γ_C (i_ref : ℤ) w).1.im = (D.Γ_C (i_ref : ℤ) w - D.Γ_C (i_ref : ℤ) 0).1.im := by
        rw [h0_eq]; simp [toC2]
      have h2 : (D.Γ_C (i_ref : ℤ) w).2.im = (D.Γ_C (i_ref : ℤ) w - D.Γ_C (i_ref : ℤ) 0).2.im := by
        rw [h0_eq]; simp [toC2]
      rw [h1, h2]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans huw_bd,
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans huw_bd⟩
    have hp0 : pullbackInvC (fun m => A * c_seq m) 0 i_ref (D.Γ_C (i_ref : ℤ) 0) = D.Γ_C 0 0 := by
      rw [← hK_eq]; simpa using pullbackInvC_Γ_C D 0 i_ref 0
    have hpw : pullbackInvC (fun m => A * c_seq m) 0 i_ref (D.Γ_C (i_ref : ℤ) w) = D.Γ_C 0 w := by
      rw [← hK_eq]; simpa using pullbackInvC_Γ_C D 0 i_ref w
    have hpl := (pullbackInvC_strip_lip hd1 hAhi (c_seq := c_seq) (fun n => hd_bd _) hA.le hA_hi hA.le hA_hi
      0 i_ref hu0_im huw_im).2.2
    rw [hpw, hp0, sub_self, abs_zero, mul_zero, zero_add] at hpl
    exact hpl.trans ((mul_le_mul_of_nonneg_left huw_bd (le_trans zero_le_one hMp_ge1)).trans_eq (mul_one _))
  let U_C : ℕ → ℂ → ℂ := fun i w =>
    shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) w
  have hhead_hol_bd : ∀ i < i_ref,
      DifferentiableOn ℂ (fun w => U_C i w - tay4C (U_C i) w) (openComplexBox R (r_h / 2)) ∧
      ∀ w ∈ openComplexBox R (r_h / 2),
        ‖U_C i w - tay4C (U_C i) w‖ ≤
          (1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * M_U_hd := by
    intro i hi
    have hcast1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
    have hKi : |D.K_seq (i : ℤ)| ≤ K_max := by
      change |A * c_seq (i : ℤ)| ≤ A_hi * d_max
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul hA_hi (hd_bd _) (abs_nonneg _) (by linarith)
    have hU_on_ball : ∀ s ∈ Icc (-R) R, ∀ w ∈ closedBall (s : ℂ) r_h, ‖U_C i w‖ ≤ M_U_hd := by
      intro s hs w hw
      have hqi := hquad i hi.le s hs hw
      have hqi1 := hquad (i + 1) hi s hs hw; rw [hcast1] at hqi1
      exact norm_shearStepComplex_le (by linarith) hKm_nn hMc_nn (Real.exp_nonneg _)
        hBdet_hi hKi (norm_complex_cos_le_exp_strip hqi.1)
        (norm_vecCompC_le (by linarith) (by positivity) (by positivity) hqi.2.1 hB_hi hBi_hi hqi.2.2.1)
        (norm_vecCompC_le (by linarith) (by positivity) (by positivity) hqi1.2.1 hB_hi hBi_hi hqi1.2.2.1)
    have hhol_box : DifferentiableOn ℂ (U_C i) (openComplexBox R (r_h / 2)) := by
      refine (shearStepComplex_holo B D.K_seq (i : ℤ)
        (D.differentiable_Γ_C _) (D.differentiable_Γ_C _) (fun w hw => ?_) (fun w hw => ?_)).2.2
      · obtain ⟨⟨s, hs, hwb⟩, _⟩ := openComplexBox_mem_closedBall_Icc hR hrh_pos hrh_half hw
        exact (hquad i hi.le s hs hwb).2.2.2
      · obtain ⟨⟨s, hs, hwb⟩, _⟩ := openComplexBox_mem_closedBall_Icc hR hrh_pos hrh_half hw
        have := (hquad (i + 1) hi s hs hwb).2.2.2; rwa [hcast1] at this
    have h0_Icc : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
    have hhol_0 : DifferentiableOn ℂ (U_C i) (ball (0 : ℂ) r_h) :=
      (shearStepComplex_holo B D.K_seq (i : ℤ) (D.differentiable_Γ_C _) (D.differentiable_Γ_C _)
        (fun w hw => (hquad i hi.le 0 h0_Icc (ball_subset_closedBall hw)).2.2.2)
        (fun w hw => by rw [← hcast1]; exact (hquad (i + 1) hi 0 h0_Icc (ball_subset_closedBall hw)).2.2.2)).2.2
    have htay_diff : DifferentiableOn ℂ (tay4C (U_C i)) (openComplexBox R (r_h / 2)) :=
      (Differentiable.fun_sum fun m _ =>
        (differentiable_const _).mul (differentiable_id.pow m)).differentiableOn
    refine ⟨hhol_box.sub htay_diff, fun w hw => ?_⟩
    obtain ⟨⟨s, hs, hwb⟩, hw_norm⟩ := openComplexBox_mem_closedBall_Icc hR hrh_pos hrh_half hw
    have htay_bd := norm_tay4C_le_of_ball hrh_pos hMU_hd_nn (by linarith : 0 ≤ R + 1) hhol_0
      (fun ζ hζ => hU_on_ball 0 h0_Icc ζ (ball_subset_closedBall hζ)) hw_norm
    calc ‖U_C i w - tay4C (U_C i) w‖
        ≤ ‖U_C i w‖ + ‖tay4C (U_C i) w‖ := norm_sub_le _ _
      _ ≤ M_U_hd + (∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * M_U_hd :=
          add_le_add (hU_on_ball s hs w hwb) htay_bd
      _ = _ := by ring
  have htail_hol_bd : ∀ i ≥ i_ref,
      DifferentiableOn ℂ (fun w => U_C i w - tay4C (U_C i) w) (ball (0 : ℂ) (R + 2)) ∧
      ∀ w ∈ ball (0 : ℂ) (R + 2), ‖w‖ ≤ R + 1 →
        ‖U_C i w - tay4C (U_C i) w‖ ≤
          (5000 * M_U_tl * ((R + 1) / 2) ^ 5) * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ)) := fun i hi =>
    single_curve_shear_tail_box D hχ₀ hKB hKf hAhi hd1 hR hCq (hi_ref_eq ▸ hi)
      hBdet_hi rfl hB_hi hBi_hi hB_lo
      (by change |A * c_seq (i : ℤ)| ≤ A_hi * d_max
          rw [abs_mul, abs_of_pos hA]; exact mul_le_mul hA_hi (hd_bd _) (abs_nonneg _) (by linarith))
      hE hY hZ_1
  have hrat_tl : Real.exp (-(1994 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom_tl : Summable (fun m : ℕ => (5000 * M_U_tl * ((R + 1) / 2) ^ 5) *
      (Real.exp (-(1994 / 1000) * χ₀)) ^ m) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat_tl).mul_left _
  have htail_norm : ∀ m : ℕ, ∀ w ∈ ball (0 : ℂ) (R + 1),
      ‖U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w‖ ≤
        (5000 * M_U_tl * ((R + 1) / 2) ^ 5) * (Real.exp (-(1994 / 1000) * χ₀)) ^ m := fun m w hw => by
    have h1 := (htail_hol_bd (m + i_ref) (Nat.le_add_left i_ref m)).2 w
      (ball_subset_ball (by linarith) hw) (mem_ball_zero_iff.mp hw).le
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr; push_cast
    have : 0 ≤ χ₀ * (i_ref : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg _); linarith
  have hbox_sub_ball : openComplexBox R (r_h / 2) ⊆ ball (0 : ℂ) (R + 1) := fun w hw => by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    rw [mem_ball_zero_iff]; linarith [hw.1, hw.2]
  have hshear_summ : ∀ w ∈ openComplexBox R (r_h / 2), Summable (fun i : ℕ => U_C i w - tay4C (U_C i) w) :=
    fun w hw => (summable_nat_add_iff i_ref).mp
      (Summable.of_norm_bounded hgeom_tl fun m => htail_norm m w (hbox_sub_ball hw))
  have htail_diff : DifferentiableOn ℂ (fun w => ∑' m : ℕ, (U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w))
      (ball (0 : ℂ) (R + 1)) :=
    differentiableOn_ball_tsum_C (by linarith)
      (fun m => (htail_hol_bd (m + i_ref) (Nat.le_add_left i_ref m)).1.mono (ball_subset_ball (by linarith)))
      hgeom_tl htail_norm
  have hshear_split : ∀ w ∈ openComplexBox R (r_h / 2),
      shearSeriesComplex B D w =
        (∑ i ∈ Finset.range i_ref, (U_C i w - tay4C (U_C i) w)) +
        (∑' m : ℕ, (U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w)) := fun w hw =>
    (sum_range_add_tsum_nat_add (hshear_summ w hw) i_ref).symm
  have hshear_diff : DifferentiableOn ℂ (shearSeriesComplex B D) (openComplexBox R (r_h / 2)) := by
    have hhd : DifferentiableOn ℂ (fun w => ∑ i ∈ Finset.range i_ref, (U_C i w - tay4C (U_C i) w))
        (openComplexBox R (r_h / 2)) := fun w hw =>
      DifferentiableWithinAt.fun_sum fun i hi => (hhead_hol_bd i (Finset.mem_range.mp hi)).1 w hw
    exact (hhd.add (htail_diff.mono hbox_sub_ball)).congr hshear_split
  have hcomp_diff : DifferentiableOn ℂ (compComplex B (D.Γ_C 0)) (openComplexBox R (r_h / 2)) := by
    have hdΓ := differentiableOn_univ.mp ((D.differentiable_Γ_C 0).differentiableOn.deriv isOpen_univ)
    have hu := (matAppCLM B).differentiable.comp hdΓ
    have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp hu).differentiableOn (s := openComplexBox R (r_h / 2))
    have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp hu).differentiableOn (s := openComplexBox R (r_h / 2))
    have hQne : ∀ w ∈ openComplexBox R (r_h / 2), qComplex B (D.Γ_C 0) w ≠ 0 := fun w hw => by
      obtain ⟨⟨s, hs, hwb⟩, _⟩ := openComplexBox_mem_closedBall_Icc hR hrh_pos hrh_half hw
      exact (hquad 0 (Nat.zero_le _) s hs hwb).2.2.2
    exact (matAppCLM B⁻¹).differentiable.comp_differentiableOn
      ((h2.div ((h1.pow 2).add (h2.pow 2)) hQne).prodMk (h1.neg.div ((h1.pow 2).add (h2.pow 2)) hQne))
  have hΦ_diff : DifferentiableOn ℂ Φ (openComplexBox R (r_h / 2)) := by
    intro w hw; rw [differentiableWithinAt_pi]; intro m; fin_cases m
    · exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp (D.differentiable_Γ_C 0)).differentiableOn w hw
    · exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp (D.differentiable_Γ_C 0)).differentiableOn w hw
    · exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hcomp_diff) w hw
    · exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hcomp_diff) w hw
    · exact hshear_diff w hw
  have hreal_all := shearStepComplex_real_and_tay4 hA hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr C
  have hC_eq : ∀ (j : ℤ) (s : ℝ), C.Γ j s = D.Γ j s :=
    canonicalCurve_unique hA hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr C
      (mkCanonicalCurve hA hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr)
  have hshear_real : ∀ x : ℝ, shearSeriesComplex B D (x : ℂ) = (curveShearSeries B C x : ℂ) := fun x => by
    dsimp [shearSeriesComplex, curveShearSeries]
    have hterm : ∀ i : ℕ, U_C i (x : ℂ) - tay4C (U_C i) (x : ℂ) =
        ((curveShearStep B C i x - tay4 (curveShearStep B C i) x : ℝ) : ℂ) := fun i => by
      dsimp [U_C]; rw [(hreal_all.2 i x).1, (hreal_all.2 i x).2]; push_cast; rfl
    change ∑' i : ℕ, (U_C i (x : ℂ) - tay4C (U_C i) (x : ℂ)) = _
    simp_rw [hterm]; rw [Complex.ofReal_tsum]
  refine ⟨hΦ_diff, fun x _ m => ?_, fun w hw => ?_, hshear_summ, fun x hx => ?_, ?_⟩
  · fin_cases m
    · change (D.Γ_C 0 (x : ℂ)).1.im = 0; rw [← D.toC2_Γ 0 x]; rfl
    · change (D.Γ_C 0 (x : ℂ)).2.im = 0; rw [← D.toC2_Γ 0 x]; rfl
    · change (compComplex B (D.Γ_C 0) (x : ℂ)).1.im = 0; rw [(hreal_all.1 0 x).2.2]; rfl
    · change (compComplex B (D.Γ_C 0) (x : ℂ)).2.im = 0; rw [(hreal_all.1 0 x).2.2]; rfl
    · change (shearSeriesComplex B D (x : ℂ)).im = 0; rw [hshear_real x]; rfl
  · obtain ⟨⟨s, hs, hwb⟩, _⟩ := openComplexBox_mem_closedBall_Icc hR hrh_pos hrh_half hw
    have hw_R3 : w ∈ ball (0 : ℂ) (R + 3) := ball_subset_ball (by linarith) (hbox_sub_ball hw)
    have hΓ_bd : ‖D.Γ_C 0 w‖ ≤ 10 + M_pull := by
      have h0 : ‖D.Γ_C 0 0‖ ≤ 10 := by
        rw [show D.Γ_C 0 0 = toC2 z_lift from by rw [← Complex.ofReal_zero, ← D.toC2_Γ 0 0, D.Γ_zero_zero]; rfl]
        exact (norm_toC2_le_eucNorm2 z_lift).trans hz_bd
      calc ‖D.Γ_C 0 w‖ = ‖D.Γ_C 0 0 + (D.Γ_C 0 w - D.Γ_C 0 0)‖ := by ring_nf
        _ ≤ ‖D.Γ_C 0 0‖ + ‖D.Γ_C 0 w - D.Γ_C 0 0‖ := norm_add_le _ _
        _ ≤ 10 + M_pull := add_le_add h0 (hΓ0_pull w hw_R3)
    have hq0 := hquad 0 (Nat.zero_le _) s hs hwb
    have hcomp_bd : ‖compComplex B (D.Γ_C 0) w‖ ≤ M_c :=
      norm_vecCompC_le (by linarith) (by positivity) (by positivity) hq0.2.1 hB_hi hBi_hi hq0.2.2.1
    have hsh_bd : ‖shearSeriesComplex B D w‖ ≤
        (i_ref : ℝ) * (1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * M_U_hd +
        (5000 * M_U_tl * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ := by
      rw [hshear_split w hw]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range i_ref, ‖U_C i w - tay4C (U_C i) w‖
            ≤ ∑ _i ∈ Finset.range i_ref, ((1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * M_U_hd) :=
              Finset.sum_le_sum fun i hi => (hhead_hol_bd i (Finset.mem_range.mp hi)).2 w hw
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      · have habs : Summable (fun m : ℕ => ‖U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => htail_norm m w (hbox_sub_ball hw)) hgeom_tl
        calc ‖∑' m : ℕ, (U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w)‖
            ≤ ∑' m : ℕ, ‖U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w‖ := norm_tsum_le_tsum_norm habs
          _ ≤ ∑' m : ℕ, (5000 * M_U_tl * ((R + 1) / 2) ^ 5) * (Real.exp (-(1994 / 1000) * χ₀)) ^ m :=
              Summable.tsum_le_tsum (fun m => htail_norm m w (hbox_sub_ball hw)) habs hgeom_tl
          _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat_tl]
    have hsub_pos : 0 < 1 - Real.exp (-(1994 / 1000) * χ₀) := sub_pos.mpr hrat_tl
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (by positivity) _
    have htail_nn : 0 ≤ (i_ref : ℝ) * (1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * M_U_hd +
        (5000 * M_U_tl * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ :=
      add_nonneg (mul_nonneg (by positivity) hMU_hd_nn) (mul_nonneg (by positivity) (inv_pos.mpr hsub_pos).le)
    rw [pi_norm_le_iff_of_nonneg (by dsimp [C_single]; linarith)]
    intro m; fin_cases m
    · exact ((le_max_left _ _).trans hΓ_bd).trans (by dsimp [C_single]; linarith)
    · exact ((le_max_right _ _).trans hΓ_bd).trans (by dsimp [C_single]; linarith)
    · exact ((le_max_left _ _).trans hcomp_bd).trans (by dsimp [C_single]; linarith)
    · exact ((le_max_right _ _).trans hcomp_bd).trans (by dsimp [C_single]; linarith)
    · exact hsh_bd.trans (by dsimp [C_single]; linarith)
  · have hdΦ_01 : (deriv Φ (x : ℂ) 0, deriv Φ (x : ℂ) 1) = deriv (D.Γ_C 0) (x : ℂ) := by
      have hdt : DifferentiableAt ℂ Φ (x : ℂ) :=
        hΦ_diff.differentiableAt ((isOpen_openComplexBox R (r_h / 2)).mem_nhds
          (ofReal_mem_openComplexBox (half_pos hrh_pos) ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      have hd0 : deriv Φ (x : ℂ) 0 = deriv (fun w => (D.Γ_C 0 w).1) (x : ℂ) :=
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 5)).hasFDerivAt.comp_hasDerivAt (x : ℂ) hdt.hasDerivAt).deriv.symm
      have hd1 : deriv Φ (x : ℂ) 1 = deriv (fun w => (D.Γ_C 0 w).2) (x : ℂ) :=
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 5)).hasFDerivAt.comp_hasDerivAt (x : ℂ) hdt.hasDerivAt).deriv.symm
      rw [hd0, hd1]
      have hΓd := (D.differentiable_Γ_C 0 (x : ℂ)).hasDerivAt
      exact Prod.ext ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (x : ℂ) hΓd).deriv
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (x : ℂ) hΓd).deriv
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((D.Γ_C 0 (x : ℂ)).1.re, (D.Γ_C 0 (x : ℂ)).2.re) = C.Γ 0 x
      rw [hC_eq 0 x, ← D.toC2_Γ 0 x]; rfl
    · rw [show C.Γ 0 = D.Γ 0 from funext (hC_eq 0), D.deriv_Γ_eq_re2 0 x]
      exact Prod.ext (congrArg (fun p : ℂ × ℂ => p.1.re) hdΦ_01) (congrArg (fun p : ℂ × ℂ => p.2.re) hdΦ_01)
    · change ((compComplex B (D.Γ_C 0) (x : ℂ)).1.re, (compComplex B (D.Γ_C 0) (x : ℂ)).2.re) = _
      rw [(hreal_all.1 0 x).2.2]; rfl
    · change (shearSeriesComplex B D (x : ℂ)).re = _; rw [hshear_real x]; rfl
  · have h0_mem : (0 : ℂ) ∈ openComplexBox R (r_h / 2) := zero_mem_openComplexBox hR (half_pos hrh_pos)
    have hΦ_d2 : ∀ (m : Fin 5), deriv (deriv Φ) 0 m = deriv (deriv (fun w => Φ w m)) 0 := by
      intro m
      have hd1 : DifferentiableOn ℂ (deriv Φ) (openComplexBox R (r_h / 2)) :=
        hΦ_diff.deriv (isOpen_openComplexBox R (r_h / 2))
      have h1 : deriv (deriv Φ) 0 m = deriv (fun w => deriv Φ w m) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) m).hasFDerivAt.comp_hasDerivAt 0
          (hd1.differentiableAt ((isOpen_openComplexBox R (r_h / 2)).mem_nhds h0_mem)).hasDerivAt).deriv.symm
      rw [h1]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(isOpen_openComplexBox R (r_h / 2)).mem_nhds h0_mem] with w hw
      exact ((ContinuousLinearMap.proj (R := ℂ) m).hasFDerivAt.comp_hasDerivAt w
        (hΦ_diff.differentiableAt ((isOpen_openComplexBox R (r_h / 2)).mem_nhds hw)).hasDerivAt).deriv.symm
    have hΓ_it : ∀ (proj : ℂ × ℂ →L[ℂ] ℂ) (projR : ℝ × ℝ → ℝ),
        (∀ s : ℝ, proj (D.Γ_C 0 (s : ℂ)) = (projR (C.Γ 0 s) : ℂ)) →
        (deriv (deriv (fun w => proj (D.Γ_C 0 w))) 0).re = iteratedDeriv 2 (fun s => projR (C.Γ 0 s)) 0 := by
      intro proj projR hpr
      have hhol : DifferentiableOn ℂ (fun w => proj (D.Γ_C 0 w)) (ball (0 : ℂ) 1) :=
        (proj.differentiable.comp (D.differentiable_Γ_C 0)).differentiableOn
      have hiter := iteratedDeriv_real_of_holo (f := fun s => projR (C.Γ 0 s)) zero_lt_one hhol
        (fun s _ => by rw [hpr s]; simp) (fun s _ => by rw [hpr s]; simp)
      have h0_in : (0 : ℝ) ∈ Ioo ((0 : ℝ) - 1) (0 + 1) := ⟨by norm_num, by norm_num⟩
      simpa [iteratedDeriv_succ, iteratedDeriv_zero] using ((hiter 2).2.2 0 h0_in).symm
    rw [hΦ_d2 0, hΦ_d2 1]
    exact Prod.ext
      (hΓ_it (ContinuousLinearMap.fst ℂ ℂ ℂ) Prod.fst fun s => by rw [hC_eq 0 s, ← D.toC2_Γ 0 s]; rfl)
      (hΓ_it (ContinuousLinearMap.snd ℂ ℂ ℂ) Prod.snd fun s => by rw [hC_eq 0 s, ← D.toC2_Γ 0 s]; rfl)

/-- **Single-Curve Complex-Box Theorem**:
For any regular state in `chartBin idx` (`norm2 z_lift ≤ 10`), `curvePhiC (B_fam A) D` is
holomorphic on `openComplexBox R r_k`, real on the real slice, agrees with `(C.Γ 0, curveCompSeq,
curveShearSeries)` on `[-R, R]`, has summable `shearSeriesComplex` on `openComplexBox R r_k`, and
is uniformly bounded by `chartBoxLip`. -/
theorem chartBin_single_curve_box {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {k : ℕ} {A : ℝ} {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hA : 0 < A) (hz_bd : norm2 z_lift ≤ 10)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : (B_fam A).det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    (hidx : chartIdxOf d R hB_ana hB_det (A, i₀, z_lift, E, Y) = k) :
    let D := SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA (hB_det A hA)
      (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr
    let Φ := curvePhiC (B_fam A) D
    let r_k := chartBoxRad d R hB_ana hB_det k
    DifferentiableOn ℂ Φ (openComplexBox R r_k) ∧
    (∀ x ∈ Ioo (-R - r_k) (R + r_k), ∀ m : Fin 5, (Φ (x : ℂ) m).im = 0) ∧
    (∀ w ∈ openComplexBox R r_k, ‖Φ w‖ ≤ chartBoxLip d R hB_ana hB_det k) ∧
    (∀ w ∈ openComplexBox R r_k, Summable (fun i : ℕ =>
      shearStepComplex (B_fam A) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) w -
      tay4C (shearStepComplex (B_fam A) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))) w)) ∧
    (∀ x ∈ Icc (-R) R,
      ((Φ (x : ℂ) 0).re, (Φ (x : ℂ) 1).re) = C.Γ 0 x ∧
      ((deriv Φ (x : ℂ) 0).re, (deriv Φ (x : ℂ) 1).re) = deriv (C.Γ 0) x ∧
      ((Φ (x : ℂ) 2).re, (Φ (x : ℂ) 3).re) = curveCompSeq (B_fam A) C 0 x ∧
      (Φ (x : ℂ) 4).re = curveShearSeries (B_fam A) C x) ∧
    ((deriv (deriv Φ) 0 0).re, (deriv (deriv Φ) 0 1).re) =
      (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0) := by
  intro D Φ r_k
  obtain ⟨idx, rfl, hbin⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA hreg hbr hidx
  have hreal_Q := real_Q_of_chartBin hR hB_ana hB_det hA hreg hbr hbin
  dsimp only [chartBin] at hbin
  rcases hbin with ⟨hχ₀, hA_mem, hEY, _⟩
  dsimp only at hA_mem hEY
  set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
  obtain ⟨hKB, hKB_pt, _⟩ := binKBOf_spec hB_ana hB_det code.1
  have hB_pt := hKB_pt A hA_mem
  have hKf : 1 ≤ (code.2.2.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) code.2.2.1]
  have hAhi := one_le_scaleHi code.1
  have hd1 := one_le_schedEntryMax d
  have hη : (0 : ℝ) < ((2 : ℝ) ^ code.2.2.2)⁻¹ := by positivity
  have hcore := single_curve_box_core hR hχ₀ hKB hKf hAhi hd1 rfl hη rfl
    (abs_entry_le_schedEntryMax d) hA hA_mem.2 hz_bd (hB_det A hA)
    hB_pt.2.1 hB_pt.2.2.1 hB_pt.2.2.2.1 hB_pt.2.2.2.2 hreg hbr C D rfl
    (fun n => (hEY n).1) (fun n => (hEY n).2) hreal_Q
  have hrk : r_k = headRadius (binKBOf hB_ana hB_det code.1) (scaleHi code.1 * schedEntryMax d)
      (binCutoffShear (binKBOf hB_ana hB_det code.1) (code.2.2.1 + 1) (scaleHi code.1) (schedEntryMax d)
        code.2.1 R (binCQuad (binKBOf hB_ana hB_det code.1) (code.2.2.1 + 1) (scaleHi code.1)
          (schedEntryMax d) code.2.1)) ((2 : ℝ) ^ code.2.2.2)⁻¹ / 2 := by
    dsimp [r_k, chartBoxRad]; split_ifs with h
    · rfl
    · exact (h hχ₀).elim
  rw [hrk]
  refine ⟨hcore.1, hcore.2.1, fun w hw => (hcore.2.2.1 w hw).trans ?_, hcore.2.2.2.1, hcore.2.2.2.2⟩
  dsimp [chartBoxLip]; split_ifs with h
  · exact le_max_left _ _
  · exact (h hχ₀).elim

end SmallParameterStandardMap.R27.Step8
