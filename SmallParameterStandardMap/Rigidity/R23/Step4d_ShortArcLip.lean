module

public import SmallParameterStandardMap.Rigidity.R23.Step4c_ProjectiveCutoff

@[expose] public section

/-! # Track 5 (`R23` Part 4, Stage 4d, `≤ 600` lines): Projective Borel curves & pullback helpers. -/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix
namespace SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 4D.1. Borel measurable projectively normalized curve family `borelProjGamma` -/

noncomputable def borelProjGamma (A : ℝ) (d : SineSchedule) (m : ℕ)
    (z : Fin d.period × RadianTorus) (u : ℝ) : ℝ × ℝ :=
  borelPosChart d 10 constOneBFam_ana constOneBFam_det ((decodePiece m).1 + 1)
    (projChartState (decodeIdx m) A d z,
      projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u)

lemma measurable_borelProjGamma (A : ℝ) (d : SineSchedule) (m : ℕ) :
    Measurable (fun p : (Fin d.period × RadianTorus) × ℝ => borelProjGamma A d m p.1 p.2) := by
  have hp1 : Measurable (Prod.fst : (Fin d.period × RadianTorus) × ℝ → _) := measurable_fst
  have hp2 : Measurable (Prod.snd : (Fin d.period × RadianTorus) × ℝ → _) := measurable_snd
  have hst := (measurable_projChartState (decodeIdx m) A d).comp hp1
  have hb := (measurable_borelProjB (decodeIdx m) A d (decodePiece m).1).comp hp1
  exact (measurable_borelPosVelChart d 10 constOneBFam_ana constOneBFam_det
    ((decodePiece m).1 + 1)).1.comp (hst.prodMk (hp2.div (measurable_const.sub (hb.mul hp2))))

lemma ten_pos_4d : (0 : ℝ) < 10 := by norm_num

private lemma abs_coordProj_le_norm2 (idx : Bool) (v : ℝ × ℝ) : |coordProj idx v| ≤ norm2 v := by
  cases idx <;> { dsimp [coordProj, norm2, normSq2]; rw [← Real.sqrt_sq_eq_abs]
                  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]) }

lemma borelProjGamma_eq_of_mem_projPiece {A : ℝ} (hA : 0 < A) {d : SineSchedule} {m : ℕ}
    {z : Fin d.period × RadianTorus} (hz : z ∈ projPiece A d m)
    (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) 1)
    {u : ℝ} (hu : projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u ∈
      Icc (-10 : ℝ) 10) :
    borelProjGamma A d m z u =
      C.Γ 0 (projParamR (borelProjB (decodeIdx m) A d (decodePiece m).1 z) u) := by
  rcases hz with ⟨hz_reg, _, hcoord, _, hchart⟩
  obtain ⟨_, hbr, _⟩ := normYE_spec_of_regSet hz_reg hcoord
  have hz_eq : (z.1, radianLiftProj (torusCanonLift z.2)) = z :=
    Prod.ext rfl (radianLiftProj_torusCanonLift z.2)
  have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) (scheduleChiSel A d z) := by
    rwa [hz_eq]
  have hdet1 : (constOneBFam A).det = 1 := Matrix.det_one
  have hbr_B : (constOneBFam A).det *
      det2 (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) = 1 := by rwa [hdet1]
  let C_B : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
      (normE (decodeIdx m) A d z) (normY (decodeIdx m) A d z) (constOneBFam A).det :=
    { Γ := C.Γ, analytic := C.analytic, base := C.base, vel0 := C.vel0,
      transport := C.transport, decay := C.decay,
      normalization := fun t => by rw [hdet1]; exact C.normalization t }
  exact (borelPosVelChart_eq_of_regular ten_pos_4d constOneBFam_ana constOneBFam_det
    hA hreg_l hbr_B C_B hchart hu).1

/-! ### 4D.2. Complex Cauchy mean-value & projective pullback helpers -/

lemma differentiableOn_projParam {b r₀ : ℝ} (hr : |b| * r₀ ≤ 1 / 2) :
    DifferentiableOn ℂ (projParam b) (ball (0 : ℂ) r₀) := by
  refine differentiableOn_id.div
    ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (b : ℂ))) fun ζ hζ => ?_
  by_cases hr0 : r₀ ≤ 0
  · rw [ball_eq_empty.mpr hr0] at hζ; exact False.elim hζ
  · have hlt : ‖ζ‖ < r₀ := by simpa [mem_ball, dist_zero_right] using hζ
    exact (projParam_disk_bounds
      ((mul_le_mul_of_nonneg_left hlt.le (abs_nonneg b)).trans hr)).2.1

lemma holo_lip_at_zero_of_ball_bound {F : ℂ → ℂ × ℂ} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hF0 : F 0 = 0)
    (hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) r₀))
    (hF_bd : ∀ ζ ∈ ball (0 : ℂ) r₀, ‖F ζ‖ ≤ M) {u : ℝ} (hu : |u| ≤ r₀ / 2) :
    ‖F (u : ℂ)‖ ≤ (20 / r₀) * M * |u| := by
  have hr2 : 0 < r₀ / 2 := half_pos hr₀
  have hadd : r₀ / 2 + r₀ / 2 = r₀ := add_halves r₀
  have hcb_sub : closedBall (0 : ℂ) (r₀ / 2) ⊆ ball (0 : ℂ) r₀ :=
    closedBall_subset_ball (half_lt_self hr₀)
  have hder_bd : ∀ ζ ∈ closedBall (0 : ℂ) (r₀ / 2), ‖deriv F ζ‖ ≤ (20 / r₀) * M := fun ζ hζ =>
    ((cauchy_deriv_shifted_le hr2.le hr2 hM (by rwa [hadd])
      (fun ξ hξ => hF_bd ξ (by rwa [hadd] at hξ)) hζ).1).trans_eq (by field_simp [hr₀.ne']; ring)
  have hmv := (convex_closedBall (0 : ℂ) (r₀ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ζ hζ =>
      (hF_diff.differentiableAt (isOpen_ball.mem_nhds (hcb_sub hζ))).hasDerivAt.hasDerivWithinAt)
    hder_bd (mem_closedBall_self hr2.le)
    (by rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hu)
  simpa only [hF0, sub_zero, Complex.norm_real, Real.norm_eq_abs] using hmv

lemma single_curve_Gamma0_ball_bound (D : RegularOrbitData)
    {c_seq : ℤ → ℝ} {A A_hi d_max χ₀ : ℝ} {i_ref : ℕ}
    (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max)
    (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi) (hK_eq : D.K_seq = fun m => A * c_seq m)
    (hR_ref : 1 ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 3) :
    ‖D.Γ_C 0 w - toC2 D.z₀‖ ≤ pullbackLipConst (A_hi * d_max) i_ref := by
  have hw4 : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
    rw [mem_ball, dist_zero_right] at hw ⊢; linarith only [hw, hR_ref]
  set u0 := toC2 (sineOrbit D.K_seq D.z₀ i_ref); set uw := D.Γ_C (i_ref : ℤ) w
  have hu0_im : |u0.1.im| ≤ 1 ∧ |u0.2.im| ≤ 1 := by simp [u0, toC2]
  have huw_bd : ‖uw - u0‖ ≤ 1 := hZ_ref w hw4
  have huw_im : |uw.1.im| ≤ 1 ∧ |uw.2.im| ≤ 1 := by
    rw [show uw.1.im = (uw - u0).1.im by simp [u0, toC2],
      show uw.2.im = (uw - u0).2.im by simp [u0, toC2]]
    exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans huw_bd,
      ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans huw_bd⟩
  have hp0 : pullbackInvC (fun m => A * c_seq m) 0 i_ref u0 = toC2 D.z₀ := by
    dsimp only [u0]; rw [← hK_eq, ← (D.Γ_C_zero_at_nat i_ref).1]
    have h := pullbackInvC_Γ_C D 0 i_ref 0
    rw [zero_add] at h; rw [h, (D.Γ_C_zero_at_nat 0).1]; rfl
  have hpw : pullbackInvC (fun m => A * c_seq m) 0 i_ref uw = D.Γ_C 0 w := by
    rw [← hK_eq]; have h := pullbackInvC_Γ_C D 0 i_ref w; rwa [zero_add] at h
  have hpl := (pullbackInvC_strip_lip hd1 hAhi hc_bd hA0 hA_hi hA0 hA_hi 0 i_ref hu0_im huw_im).2.2
  rw [hpw, hp0, sub_self, abs_zero, mul_zero, zero_add] at hpl
  exact (hpl.trans (mul_le_mul_of_nonneg_left huw_bd
    (le_trans zero_le_one (pullbackLipConst_ge_one (by positivity) i_ref)))).trans_eq (mul_one _)

lemma single_curve_reparam_Gamma0_lip (D : RegularOrbitData)
    {c_seq : ℤ → ℝ} {A A_hi d_max χ₀ r_0 b u : ℝ} {i_ref : ℕ}
    (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max)
    (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi) (hK_eq : D.K_seq = fun m => A * c_seq m)
    (hr0_pos : 0 < r_0) (hr0_le1 : r_0 ≤ 1) (hbr : |b| * r_0 ≤ 1 / 2) (hu_r0 : |u| ≤ r_0 / 2)
    (hR13 : (13 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1) :
    norm2 (D.Γ 0 (projParamR b u) - D.z₀) ≤
      2 * ((20 / r_0) * pullbackLipConst (A_hi * d_max) i_ref * |u|) := by
  let F : ℂ → ℂ × ℂ := fun ζ => D.Γ_C 0 (projParam b ζ) - toC2 D.z₀
  have hF0 : F 0 = 0 := by
    dsimp [F]; rw [show projParam b 0 = 0 by simp [projParam]]
    change D.Γ_C ((0 : ℕ) : ℤ) 0 - toC2 D.z₀ = 0
    rw [(D.Γ_C_zero_at_nat 0).1]; simp [sineOrbit]
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) r_0) :=
    ((D.differentiable_Γ_C 0).comp_differentiableOn
      (differentiableOn_projParam hbr)).sub (differentiableOn_const _)
  have hMp_nn : 0 ≤ pullbackLipConst (A_hi * d_max) i_ref :=
    le_trans zero_le_one (pullbackLipConst_ge_one (by positivity) i_ref)
  have hF_bd : ∀ ζ ∈ ball (0 : ℂ) r_0, ‖F ζ‖ ≤ pullbackLipConst (A_hi * d_max) i_ref :=
    fun ζ hζ => by
      have hζ_lt : ‖ζ‖ < r_0 := by simpa [mem_ball, dist_zero_right] using hζ
      have hp := projParam_disk_bounds
        ((mul_le_mul_of_nonneg_left hζ_lt.le (abs_nonneg b)).trans hbr)
      exact single_curve_Gamma0_ball_bound D hAhi hd1 hc_bd hA0 hA_hi hK_eq
        (by linarith only [hR13]) hZ_ref
        (by rw [mem_ball, dist_zero_right]; linarith only [hp.2.2.1, hζ_lt, hr0_le1])
  have hFu := holo_lip_at_zero_of_ball_bound hr0_pos hMp_nn hF0 hF_diff hF_bd hu_r0
  have hto : toC2 (D.Γ 0 (projParamR b u) - D.z₀) = F (u : ℂ) := by
    dsimp [F]; rw [projParam_ofReal, ← D.toC2_Γ 0]; ext <;> simp [toC2]
  exact ((by rw [← hto]; exact eucNorm2_le_two_mul_norm_toC2 _) :
    norm2 (D.Γ 0 (projParamR b u) - D.z₀) ≤ 2 * ‖F (u : ℂ)‖).trans
    (mul_le_mul_of_nonneg_left hFu zero_le_two)

lemma pullback_reparam_Gamma0_diff (D D' : RegularOrbitData)
    {c_seq : ℤ → ℝ} {A A_hi d_max χ₀ C_ref r_0 b_z b_z' u : ℝ} {i_ref : ℕ}
    (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max) (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max)
    (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi) (hCref_nn : 0 ≤ C_ref)
    (hDK : D.K_seq = fun m => A * c_seq m) (hD'K : D'.K_seq = fun m => A * c_seq m)
    (hr0_pos : 0 < r_0) (hr0_le1 : r_0 ≤ 1)
    (hbr_z : |b_z| * r_0 ≤ 1 / 2) (hbr_z' : |b_z'| * r_0 ≤ 1 / 2)
    (hh_sixth : |b_z' - b_z| ≤ 1 / 6) (hu_r0 : |u| ≤ r_0 / 2)
    (hR13 : (13 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_1 : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit (fun m => A * c_seq m) D.z₀ i_ref)‖ ≤ 1)
    (hZ'_1 : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D'.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit (fun m => A * c_seq m) D'.z₀ i_ref)‖ ≤ 1)
    (hZ_diff : ∀ w ∈ ball (0 : ℂ) 3,
      ‖(D'.Γ_C (i_ref : ℤ) (projParam (b_z' - b_z) w) -
          toC2 (sineOrbit (fun m => A * c_seq m) D'.z₀ i_ref)) -
        (D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit (fun m => A * c_seq m) D.z₀ i_ref))‖ ≤
      C_ref * norm2 (D'.z₀ - D.z₀)) :
    let C_0 := pullbackLipConst (A_hi * d_max) i_ref *
      (2 * (5 + A_hi * d_max) ^ i_ref * (d_max + 1) + C_ref) + 1
    norm2 ((D'.Γ 0 (projParamR b_z' u) - D'.z₀) - (D.Γ 0 (projParamR b_z u) - D.z₀)) ≤
      (2 * ((20 / r_0) * C_0)) * |u| * norm2 (D'.z₀ - D.z₀) := by
  intro C_0
  let K_s : ℤ → ℝ := fun m => A * c_seq m
  set d_z := norm2 (D'.z₀ - D.z₀); set h := b_z' - b_z
  have hdz_nn : 0 ≤ d_z := Real.sqrt_nonneg _
  have hKm_nn : 0 ≤ A_hi * d_max := mul_nonneg (by linarith only [hAhi]) (by linarith only [hd1])
  have hMp_ge1 := pullbackLipConst_ge_one hKm_nn i_ref
  have hC0_nn : 0 ≤ C_0 := add_nonneg (mul_nonneg (le_trans zero_le_one hMp_ge1)
    (add_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (pow_nonneg (by linarith only [hKm_nn]) i_ref)) (by linarith only [hd1])) hCref_nn))
    zero_le_one
  let G : ℂ → ℂ × ℂ := fun ζ =>
    (D'.Γ_C 0 (projParam b_z' ζ) - toC2 D'.z₀) - (D.Γ_C 0 (projParam b_z ζ) - toC2 D.z₀)
  have hG0 : G 0 = 0 := by
    dsimp [G]
    rw [show projParam b_z' 0 = 0 by simp [projParam], show projParam b_z 0 = 0 by simp [projParam]]
    change (D'.Γ_C ((0 : ℕ) : ℤ) 0 - toC2 D'.z₀) - (D.Γ_C ((0 : ℕ) : ℤ) 0 - toC2 D.z₀) = 0
    rw [(D'.Γ_C_zero_at_nat 0).1, (D.Γ_C_zero_at_nat 0).1]; simp [sineOrbit]
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) r_0) :=
    (((D'.differentiable_Γ_C 0).comp_differentiableOn
      (differentiableOn_projParam hbr_z')).sub (differentiableOn_const _)).sub
    (((D.differentiable_Γ_C 0).comp_differentiableOn
      (differentiableOn_projParam hbr_z)).sub (differentiableOn_const _))
  have hG_bd : ∀ ζ ∈ ball (0 : ℂ) r_0, ‖G ζ‖ ≤ C_0 * d_z := fun ζ hζ => by
    have hζ_lt : ‖ζ‖ < r_0 := by simpa [mem_ball, dist_zero_right] using hζ
    have hpz := projParam_disk_bounds
      ((mul_le_mul_of_nonneg_left hζ_lt.le (abs_nonneg b_z)).trans hbr_z)
    set w := projParam b_z ζ
    have hw_lt2 : ‖w‖ < 2 := lt_of_le_of_lt hpz.2.2.1 (by linarith only [hζ_lt, hr0_le1])
    have hw_3 : w ∈ ball (0 : ℂ) 3 := by rw [mem_ball, dist_zero_right]; linarith only [hw_lt2]
    have hcomp : projParam b_z' ζ = projParam h w := by
      rw [projParam_comp hpz.2.1]; congr 1; dsimp [h]; ring
    have hpw' := projParam_disk_bounds
      ((mul_le_mul hh_sixth hw_lt2.le (norm_nonneg w) (by norm_num)).trans (by norm_num))
    have hw_4R : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right]; linarith only [hw_lt2, hR13]
    have hw'_4R : projParam h w ∈
        ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right]; linarith only [hpw'.2.2.1, hw_lt2, hR13]
    set u_c := D.Γ_C (i_ref : ℤ) w; set u_c' := D'.Γ_C (i_ref : ℤ) (projParam h w)
    have hu_1 := hZ_1 w hw_4R; have hu'_1 := hZ'_1 (projParam h w) hw'_4R
    have hu_im : |u_c.1.im| ≤ 1 ∧ |u_c.2.im| ≤ 1 := by
      rw [show u_c.1.im = (u_c - toC2 (sineOrbit K_s D.z₀ i_ref)).1.im by simp [toC2],
        show u_c.2.im = (u_c - toC2 (sineOrbit K_s D.z₀ i_ref)).2.im by simp [toC2]]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans hu_1,
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans hu_1⟩
    have hu'_im : |u_c'.1.im| ≤ 1 ∧ |u_c'.2.im| ≤ 1 := by
      rw [show u_c'.1.im = (u_c' - toC2 (sineOrbit K_s D'.z₀ i_ref)).1.im by simp [toC2],
        show u_c'.2.im = (u_c' - toC2 (sineOrbit K_s D'.z₀ i_ref)).2.im by simp [toC2]]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans hu'_1,
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans hu'_1⟩
    have hp0 : pullbackInvC K_s 0 i_ref u_c = D.Γ_C 0 w := by
      rw [show K_s = D.K_seq from hDK.symm]; have hh := pullbackInvC_Γ_C D 0 i_ref w
      rwa [zero_add] at hh
    have hp0' : pullbackInvC K_s 0 i_ref u_c' = D'.Γ_C 0 (projParam h w) := by
      rw [show K_s = D'.K_seq from hD'K.symm]
      have hh := pullbackInvC_Γ_C D' 0 i_ref (projParam h w); rwa [zero_add] at hh
    have hpl := (pullbackInvC_strip_lip hd1 hAhi hc_bd hA0 hA_hi hA0 hA_hi 0 i_ref hu_im hu'_im).2.2
    rw [hp0', hp0, sub_self, abs_zero, mul_zero, zero_add] at hpl
    have horb : ‖toC2 (sineOrbit K_s D'.z₀ i_ref) - toC2 (sineOrbit K_s D.z₀ i_ref)‖ ≤
        (2 * (5 + A_hi * d_max) ^ i_ref * (d_max + 1)) * d_z := by
      rw [show toC2 (sineOrbit K_s D'.z₀ i_ref) - toC2 (sineOrbit K_s D.z₀ i_ref) =
          toC2 (sineOrbit K_s D'.z₀ i_ref - sineOrbit K_s D.z₀ i_ref) by ext <;> simp [toC2]]
      refine (norm_toC2_le_eucNorm2 _).trans ?_
      have hg := sineOrbit_global_lip (A' := A) hd1 hAhi hc_bd hA0 hA_hi D.z₀ D'.z₀ i_ref
      rw [sub_self, abs_zero, mul_zero, zero_add] at hg
      have hc_ge1 : (5 + A_hi * d_max) ^ i_ref ≤ 2 * (5 + A_hi * d_max) ^ i_ref * (d_max + 1) := by
        have hp_nn : 0 ≤ (5 + A_hi * d_max) ^ i_ref := pow_nonneg (by linarith only [hKm_nn]) i_ref
        nlinarith only [hp_nn, hd1]
      exact hg.trans (mul_le_mul_of_nonneg_right hc_ge1 hdz_nn)
    have hu_diff : ‖u_c' - u_c‖ ≤
        (2 * (5 + A_hi * d_max) ^ i_ref * (d_max + 1) + C_ref) * d_z := by
      rw [show u_c' - u_c = (toC2 (sineOrbit K_s D'.z₀ i_ref) - toC2 (sineOrbit K_s D.z₀ i_ref)) +
          ((u_c' - toC2 (sineOrbit K_s D'.z₀ i_ref)) - (u_c - toC2 (sineOrbit K_s D.z₀ i_ref))) by
          abel_nf]
      exact ((norm_add_le _ _).trans (add_le_add horb (hZ_diff w hw_3))).trans_eq (by ring)
    have hΓ0_diff : ‖D'.Γ_C 0 (projParam b_z' ζ) - D.Γ_C 0 (projParam b_z ζ)‖ ≤
        pullbackLipConst (A_hi * d_max) i_ref *
          ((2 * (5 + A_hi * d_max) ^ i_ref * (d_max + 1) + C_ref) * d_z) := by
      rw [hcomp]; exact hpl.trans (mul_le_mul_of_nonneg_left hu_diff (le_trans zero_le_one hMp_ge1))
    have hzl_c : ‖toC2 D'.z₀ - toC2 D.z₀‖ ≤ d_z := by
      rw [show toC2 D'.z₀ - toC2 D.z₀ = toC2 (D'.z₀ - D.z₀) by ext <;> simp [toC2]]
      exact norm_toC2_le_eucNorm2 _
    dsimp only [G]
    rw [show (D'.Γ_C 0 (projParam b_z' ζ) - toC2 D'.z₀) -
        (D.Γ_C 0 (projParam b_z ζ) - toC2 D.z₀) =
        (D'.Γ_C 0 (projParam b_z' ζ) - D.Γ_C 0 (projParam b_z ζ)) -
        (toC2 D'.z₀ - toC2 D.z₀) by abel_nf]
    exact ((norm_sub_le _ _).trans (add_le_add hΓ0_diff hzl_c)).trans_eq (by dsimp [C_0]; ring)
  have hGu := holo_lip_at_zero_of_ball_bound hr0_pos (mul_nonneg hC0_nn hdz_nn)
    hG0 hG_diff hG_bd hu_r0
  have hto_u : toC2 ((D'.Γ 0 (projParamR b_z' u) - D'.z₀) -
      (D.Γ 0 (projParamR b_z u) - D.z₀)) = G (u : ℂ) := by
    dsimp [G]; rw [projParam_ofReal, projParam_ofReal, ← D'.toC2_Γ 0, ← D.toC2_Γ 0]
    ext <;> simp [toC2]
  exact ((by rw [← hto_u]; exact eucNorm2_le_two_mul_norm_toC2 _) :
    norm2 ((D'.Γ 0 (projParamR b_z' u) - D'.z₀) - (D.Γ 0 (projParamR b_z u) - D.z₀)) ≤
      2 * ‖G (u : ℂ)‖).trans
    ((mul_le_mul_of_nonneg_left hGu zero_le_two).trans_eq (by ring))

/-! ### 4D.3. Opaque piece unpacking helpers (zero `Denumerable.eqv` in `whnf`) -/

lemma norm2_sub_le_one_of_unit_box {a_box b_box : ℕ} {z_l z_l' : ℝ × ℝ}
    (hz : z_l ∈ Icc ((a_box : ℝ) / 2) ((a_box : ℝ) / 2 + 1 / 2) ×ˢ
      Icc ((b_box : ℝ) / 2) ((b_box : ℝ) / 2 + 1 / 2))
    (hz' : z_l' ∈ Icc ((a_box : ℝ) / 2) ((a_box : ℝ) / 2 + 1 / 2) ×ˢ
      Icc ((b_box : ℝ) / 2) ((b_box : ℝ) / 2 + 1 / 2)) :
    norm2 (z_l' - z_l) ≤ 1 := by
  have h1 : |z_l'.1 - z_l.1| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [hz'.1.1, hz.1.2], by linarith [hz'.1.2, hz.1.1]⟩
  have h2 : |z_l'.2 - z_l.2| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [hz'.2.1, hz.2.2], by linarith [hz'.2.2, hz.2.1]⟩
  rw [norm2, ← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_; dsimp [normSq2]
  have hs1 : (z_l'.1 - z_l.1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (z_l'.1 - z_l.1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : (z_l'.2 - z_l.2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (z_l'.2 - z_l.2)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith only [hs1, hs2]

lemma single_point_code_pack {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {idx : Bool} {k_bin i_sh : ℕ} {χ₀ K_f A_hi d_max C_q : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hA_hi : A ≤ A_hi) (hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max)
    (hCq_eq : C_q = binCQuad 1 K_f A_hi d_max χ₀)
    {z : Fin d.period × RadianTorus} (hsh : z.1.val = i_sh)
    (hb_eq0 : ∀ (C : CanonicalStableCurve A d z.1.val (torusCanonLift z.2)
        (normE idx A d z) (normY idx A d z) 1),
      borelProjB idx A d k_bin z = -(1 / 2 : ℝ) * coordProj idx
        (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0))
    (hbr : (1 : ℝ) * det2 (normE idx A d z) (normY idx A d z) = 1)
    (hreg_l : IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
      (normE idx A d z) (normY idx A d z) (scheduleChiSel A d z))
    (hEY_s : ∀ l : ℕ,
      norm2 (matApp (sineDerivProd (fun k => A * d.entry (i_sh + k).natAbs)
          (torusCanonLift z.2) l) (normE idx A d z)) ≤
        K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd (fun k => A * d.entry (i_sh + k).natAbs)
          (torusCanonLift z.2) l) (normY idx A d z)) ≤
        K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) :
    let i_cut := binCutoff 1 K_f A_hi d_max χ₀ 10
    let C_w2 := binCw2All (max (A_hi * d_max) K_f) K_f C_q χ₀ i_cut
    let D := mkRegularOrbitData hA one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
      rfl hreg_l hbr
    let w2 : ℕ → ℝ × ℝ := fun l =>
      ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D.Γ (l : ℤ) s).1) 0,
       (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D.Γ (l : ℤ) s).2) 0)
    let K_s : ℤ → ℝ := fun k => A * d.entry (i_sh + k).natAbs
    D.K_seq = K_s ∧ borelProjB idx A d k_bin z = -coordProj idx (w2 0) ∧
    |borelProjB idx A d k_bin z| ≤ C_w2 ∧
    (∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat K_s (l : ℤ) (sineOrbit K_s (torusCanonLift z.2) l)) (w2 l) +
      (-(1 / 2 : ℝ) * (A * d.entry (i_sh + (l : ℤ)).natAbs) *
        Real.sin (sineOrbit K_s (torusCanonLift z.2) l).1 *
        ((matApp (sineDerivProd K_s (torusCanonLift z.2) l) (normY idx A d z)).1) ^ 2, 0)) ∧
    (∀ l ≥ i_cut, norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) ∧
    (∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) ∧
    (∀ i ≥ i_cut, ∀ l ≥ i, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
      let Z_l := D.Γ_C (l : ℤ) w - toC2 (sineOrbit K_s (torusCanonLift z.2) l)
      ‖Z_l‖ ≤ 1 ∧ ‖Z_l‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
      ‖Z_l - w • toC2 (matApp (sineDerivProd K_s (torusCanonLift z.2) l) (normY idx A d z))‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) := by
  intro i_cut C_w2 D w2 K_s
  have hCq : 0 ≤ C_q := hCq_eq ▸ binCQuad_nonneg hχ₀ le_rfl hKf hAhi hd1
  have hK_eq : scheduleKickSeq A d z.1.val = K_s := by
    funext j; dsimp [scheduleKickSeq, K_s]; rw [hsh]
  have hEY : ∀ n : ℕ,
      norm2 (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) (torusCanonLift z.2) n)
          (normE idx A d z)) ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)) ∧
      norm2 (matApp (sineDerivProd (scheduleKickSeq A d z.1.val) (torusCanonLift z.2) n)
          (normY idx A d z)) ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) :=
    fun n => by rw [hK_eq]; exact hEY_s n
  have hχ_lo : (999 / 1000) * χ₀ ≤ scheduleChiSel A d z :=
    regular_exponent_ge_of_decay hKf rfl hreg_l (fun n => (hEY n).2)
  obtain ⟨hZ_ub, _⟩ := uniform_bin_single_curve (z := (z.1, radianLiftProj (torusCanonLift z.2)))
    hA hA_hi one_ne_zero (by rw [abs_one]) hχ₀ hχ_lo le_rfl hKf hAhi hd1 ten_pos_4d
    (fun _ => hd_bd _) rfl hreg_l hbr (fun n => (hEY n).1) (fun n => (hEY n).2)
  have hDK : D.K_seq = K_s := hK_eq
  let Z_c : ℕ → ℂ → ℂ × ℂ := fun l w => D.Γ_C (l : ℤ) w - toC2 (sineOrbit K_s (torusCanonLift z.2) l)
  have hKm1 : 1 ≤ max (A_hi * d_max) K_f := le_trans hKf (le_max_right _ _)
  have hK_bd : ∀ l : ℕ, |K_s (l : ℤ)| ≤ max (A_hi * d_max) K_f := fun l =>
    le_trans (by dsimp [K_s]; rw [abs_mul, abs_of_pos hA]
                 exact mul_le_mul hA_hi (hd_bd _) (abs_nonneg _) (by linarith only [hAhi]))
      (le_max_left _ _)
  have hR_ge1 : ∀ l : ℕ, 1 ≤ Real.exp ((800 / 1000) * χ₀ * (l : ℝ)) := fun l =>
    Real.one_le_exp (mul_nonneg (by positivity) (Nat.cast_nonneg l))
  have hw2_p := second_jet_step_and_bound (K_seq := K_s) (z₀ := torusCanonLift z.2)
    (Y := normY idx A d z) (Γ_r := fun l => D.Γ (l : ℤ)) (Z_c := Z_c) (i_cut := i_cut)
    hχ₀ hKm1 hCq hK_bd
    (fun l => (hEY_s l).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
    (fun l => ((D.differentiable_Γ_C (l : ℤ)).sub (differentiable_const _)).differentiableOn)
    (fun l s _ => by dsimp [Z_c]; rw [← D.toC2_Γ]; abel_nf)
    (fun l => by change re2 (D.Γ_C (l : ℤ) 0) = _; rw [(D.Γ_C_zero_at_nat l).1, re2_toC2, hDK]; rfl)
    (fun l => by
      rw [D.deriv_Γ_eq_re2 (l : ℤ) 0, Complex.ofReal_zero, (D.Γ_C_zero_at_nat l).2, re2_toC2]
      dsimp only [RegularOrbitData.Y_seq, D, mkRegularOrbitData]; rw [hK_eq]; rfl)
    (fun l s => by
      rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega, ← hDK]; exact D.Γ_transport (l : ℤ) s)
    (fun l hl w hw => by
      have hw4 : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (l : ℝ))) := by
        rw [mem_ball, dist_zero_right] at hw ⊢; linarith [hR_ge1 l]
      have hq : ‖D.Γ_C (l : ℤ) w - toC2 (sineOrbit D.K_seq (torusCanonLift z.2) l) -
          w • toC2 (matApp (sineDerivProd D.K_seq (torusCanonLift z.2) l) (normY idx A d z))‖ ≤
          C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) :=
        hCq_eq ▸ (hZ_ub l hl l le_rfl w hw4).2.2.1
      rw [hDK] at hq
      have hw1 : ‖w‖ ≤ 1 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
      have hw2_1 : ‖w‖ ^ 2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg w) hw1 2).trans_eq (one_pow 2)
      exact (hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2_1 hCq)
        (Real.exp_nonneg _))).trans_eq (by ring))
  have hw2_all := w2_all_bound hχ₀ hKm1 hKf hCq hK_bd (fun l => (hEY_s l).2) hw2_p.1 hw2_p.2.1
  let C_can := mkCanonicalCurve hA one_ne_zero (z := (z.1, radianLiftProj (torusCanonLift z.2)))
    rfl hreg_l hbr
  have hb_eq : borelProjB idx A d k_bin z = -coordProj idx (w2 0) := by
    rw [hb_eq0 C_can, show C_can.Γ 0 = D.Γ ((0 : ℕ) : ℤ) from rfl]
    cases idx <;> { dsimp [coordProj, w2]; ring }
  have hb_bd : |borelProjB idx A d k_bin z| ≤ C_w2 := by
    rw [hb_eq, abs_neg]
    exact (abs_coordProj_le_norm2 idx (w2 0)).trans
      ((hw2_all 0).trans_eq (by rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]))
  refine ⟨hDK, hb_eq, hb_bd, hw2_p.1, hw2_p.2.1, hw2_all, fun i hi l hl w hw => ?_⟩
  obtain ⟨h1, h2, h3, _⟩ := hZ_ub i hi l hl w hw
  change ‖D.Γ_C (l : ℤ) w - toC2 (sineOrbit D.K_seq (torusCanonLift z.2) l)‖ ≤ 1 at h1
  change ‖D.Γ_C (l : ℤ) w - toC2 (sineOrbit D.K_seq (torusCanonLift z.2) l)‖ ≤ _ at h2
  change ‖(D.Γ_C (l : ℤ) w - toC2 (sineOrbit D.K_seq (torusCanonLift z.2) l)) -
    w • toC2 (matApp (sineDerivProd D.K_seq (torusCanonLift z.2) l) (normY idx A d z))‖ ≤ _ at h3
  rw [hDK] at h1 h2 h3; rw [← hCq_eq] at h3; exact ⟨h1, h2, h3⟩

lemma unpack_projPiece_code {A : ℝ} (hA : 0 < A) {d : SineSchedule} {m : ℕ}
    {idx : Bool} (hidx : decodeIdx m = idx)
    {k_bin i_sh idx_n a_box b_box : ℕ} (hdec : decodePiece m = (k_bin, i_sh, idx_n, a_box, b_box))
    {a m_f m_Q : ℕ} {q_χ : ℚ}
    (hcode : (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm k_bin = (a, q_χ, m_f, m_Q))
    {z : Fin d.period × RadianTorus} (hz : z ∈ projPiece A d m) :
    (0 : ℝ) < (q_χ : ℝ) ∧ A ≤ scaleHi a ∧ z.1.val = i_sh ∧
    coordProj idx (normY idx A d z) = 1 ∧
    (1 : ℝ) * det2 (normE idx A d z) (normY idx A d z) = 1 ∧
    torusCanonLift z.2 ∈ Icc ((a_box : ℝ) / 2) ((a_box : ℝ) / 2 + 1 / 2) ×ˢ
      Icc ((b_box : ℝ) / 2) ((b_box : ℝ) / 2 + 1 / 2) ∧
    IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
      (normE idx A d z) (normY idx A d z) (scheduleChiSel A d z) ∧
    (∀ l : ℕ,
      norm2 (matApp (sineDerivProd (fun k => A * d.entry (i_sh + k).natAbs)
          (torusCanonLift z.2) l) (normE idx A d z)) ≤
        (m_f + 1 : ℝ) * Real.exp ((1001 / 1000) * (q_χ : ℝ) * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd (fun k => A * d.entry (i_sh + k).natAbs)
          (torusCanonLift z.2) l) (normY idx A d z)) ≤
        (m_f + 1 : ℝ) * Real.exp (-(999 / 1000) * (q_χ : ℝ) * (l : ℝ))) := by
  have hz_raw := hz; dsimp only [projPiece] at hz_raw; rw [hdec, hidx] at hz_raw
  rcases hz_raw with ⟨hz_reg, hsh, hcoord, hbox, hchart⟩
  dsimp only at hsh hbox hchart
  obtain ⟨hunit, hbr, _⟩ := normYE_spec_of_regSet hz_reg hcoord
  have hz_eq : (z.1, radianLiftProj (torusCanonLift z.2)) = z :=
    Prod.ext rfl (radianLiftProj_torusCanonLift z.2)
  have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj (torusCanonLift z.2))
      (normE idx A d z) (normY idx A d z) (scheduleChiSel A d z) := by rwa [hz_eq]
  have hbr_B : (constOneBFam A).det * det2 (normE idx A d z) (normY idx A d z) = 1 := by
    rwa [show (constOneBFam A).det = 1 from Matrix.det_one]
  obtain ⟨idx_b, hk_eq, hmem_b⟩ := mem_chartBin_of_chartIdx_eq ten_pos_4d
    constOneBFam_ana constOneBFam_det hA hreg_l hbr_B hchart
  rw [← Nat.succ.inj hk_eq] at hmem_b
  dsimp only [chartBin, projChartState] at hmem_b; rw [hcode] at hmem_b
  have hK_eq : scheduleKickSeq A d z.1.val = fun k : ℤ => A * d.entry ((i_sh : ℤ) + k).natAbs := by
    funext k; dsimp [scheduleKickSeq]; rw [hsh]
  refine ⟨hmem_b.1, hmem_b.2.1.2, hsh, hunit, hbr, hbox, hreg_l, fun l => ?_⟩
  have hl := hmem_b.2.2.1 l; rwa [hK_eq] at hl

end SmallParameterStandardMap.Rigidity.R23
