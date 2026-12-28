module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c1b1_SaddleHolomorphy
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# `R02` Stage 2c1b2: Saddle Linearization and Reverser-Symmetric Symplectic Eigenbasis

1. Computes the Jacobian `slowStep3Jac K` of `slowStep3 K` at `(0, 0)`: real entries, `det = 1`,
   `trace = e^h + e^{-h}` (via conjugacy with `saddleMat3 K`), `m₀₀ = m₁₁` (from `slowRev`),
   and `m₀₁, m₁₀ = 3 a + O(K a)` (from Cauchy derivative of `slowStep3_asymp`).
2. Constructs the closed-form reverser-symmetric unit-determinant eigenbasis `(eigMat K, eigMatInv K)`
   diagonalizing `slowStep3Jac K` to `diag(e^h, e^{-h})` with `saddleScale K = 1 + O(K)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Jacobian structure of `slowStep3 K` at `(0, 0)` -/

/-- Real `2 × 2` Jacobian of `slowStep3 K` at `(0, 0)`. -/
noncomputable def slowStep3Jac (K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (jacMat (slowStep3 K) (0, 0)).map Complex.re

theorem slowStep3_jac_structure :
    ∃ K₀ C_lin : ℝ, 0 < K₀ ∧ 0 < C_lin ∧ K₀ ≤ kMaxInv 5 ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        let M := jacMat (slowStep3 K) (0, 0)
        (∀ i j, (M i j).im = 0) ∧
        M.det = 1 ∧
        M.trace = ((Real.exp (Splitting.R01.hSaddle K) + Real.exp (-Splitting.R01.hSaddle K) : ℝ) : ℂ) ∧
        M 0 0 = M 1 1 ∧
        ‖M 0 1 - (3 * aOfK K : ℂ)‖ ≤ C_lin * K * aOfK K ∧
        ‖M 1 0 - (3 * aOfK K : ℂ)‖ ≤ C_lin * K * aOfK K := by
  obtain ⟨K₁, hK₁, hK₁_inv5, hholo⟩ := slowStep3_holo_det_rev
  obtain ⟨K₃, C₃, hK₃, hC₃, hstep3⟩ := slowStep3_asymp (ρ := 1) (R := 1) (by norm_num) (by norm_num)
  obtain ⟨K_h, hKh_pos, hKh⟩ :=
    Metric.mem_nhdsWithin_iff.mp Splitting.R01.hSaddle_pos_and_exp_eq_trace
  let K₀ : ℝ := min (min K₁ K₃) (min (K_h / 2) (1 / 4))
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hK₀_inv5 : K₀ ≤ kMaxInv 5 := ((min_le_left _ _).trans (min_le_left _ _)).trans hK₁_inv5
  refine ⟨K₀, 4 * C₃ + 2, hK₀_pos, by positivity, hK₀_inv5, ?_⟩
  intro K hK0 hKK₀
  have hKK₁ : K ≤ K₁ := hKK₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKK₃ : K ≤ K₃ := hKK₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hK_lt_Kh : K < K_h := by
    have : K ≤ K_h / 2 := hKK₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hK_lt_1 : K < 1 := by
    have : K ≤ 1 / 4 := hKK₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK₀.trans hK₀_inv5
  have hKinv3 : |K| ≤ kMaxInv 3 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKinv1 : |K| ≤ kMaxInv 1 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKslow0 : K ≤ kMaxSlow 0 := by
    have hKs7 : |K| ≤ kMaxSlow (5 + 2) := hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))
    have hKs0 : |K| ≤ kMaxSlow 0 := hKs7.trans (by unfold kMaxSlow; gcongr; norm_num)
    rwa [abs_of_pos hK0] at hKs0
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  obtain ⟨hdiff3, hdet3, hconj3, hrev3, hreal3⟩ := hholo hK0 hKK₁
  have hd0 : DifferentiableAt ℂ (slowStep3 K) ((0 : ℂ), (0 : ℂ)) :=
    hdiff3.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
  have hM_det : (jacMat (slowStep3 K) (0, 0)).det = 1 :=
    hdet3 (0, 0) (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have h0_fix : slowStep3 K (0, 0) = (0, 0) :=
    (slowStep_zero_cycle hK0 (by have := hKinv1; rwa [abs_of_pos hK0] at this)).2.2.2
  have hM_real : ∀ i j, (jacMat (slowStep3 K) (0, 0) i j).im = 0 := by
    have hcomp1 : HasDerivAt (fun u : ℂ => slowStep3 K (u, 0)) (fderiv ℂ (slowStep3 K) (0, 0) (1, 0)) 0 := by
      have hg : HasDerivAt (fun u : ℂ => (u, (0 : ℂ))) ((1 : ℂ), (0 : ℂ)) 0 :=
        (hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))
      exact hd0.hasFDerivAt.comp_hasDerivAt (f := fun u : ℂ => (u, (0 : ℂ))) 0 hg
    have hcomp2 : HasDerivAt (fun v : ℂ => slowStep3 K (0, v)) (fderiv ℂ (slowStep3 K) (0, 0) (0, 1)) 0 := by
      have hg : HasDerivAt (fun v : ℂ => ((0 : ℂ), v)) ((0 : ℂ), (1 : ℂ)) 0 :=
        (hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id' (0 : ℂ))
      exact hd0.hasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((0 : ℂ), v)) 0 hg
    have hcol1 : (fderiv ℂ (slowStep3 K) (0, 0) (1, 0)).1 = deriv (fun u => (slowStep3 K (u, 0)).1) 0 ∧
        (fderiv ℂ (slowStep3 K) (0, 0) (1, 0)).2 = deriv (fun u => (slowStep3 K (u, 0)).2) 0 :=
      ⟨((hasFDerivAt_fst (𝕜 := ℂ) (p := slowStep3 K (0, 0))).comp_hasDerivAt 0 hcomp1).deriv.symm,
       ((hasFDerivAt_snd (𝕜 := ℂ) (p := slowStep3 K (0, 0))).comp_hasDerivAt 0 hcomp1).deriv.symm⟩
    have hcol2 : (fderiv ℂ (slowStep3 K) (0, 0) (0, 1)).1 = deriv (fun v => (slowStep3 K (0, v)).1) 0 ∧
        (fderiv ℂ (slowStep3 K) (0, 0) (0, 1)).2 = deriv (fun v => (slowStep3 K (0, v)).2) 0 :=
      ⟨((hasFDerivAt_fst (𝕜 := ℂ) (p := slowStep3 K (0, 0))).comp_hasDerivAt 0 hcomp2).deriv.symm,
       ((hasFDerivAt_snd (𝕜 := ℂ) (p := slowStep3 K (0, 0))).comp_hasDerivAt 0 hcomp2).deriv.symm⟩
    have hdu1 : DifferentiableOn ℂ (fun u => (slowStep3 K (u, 0)).1) (ball 0 (1 / 2)) :=
      (differentiable_fst.comp_differentiableOn hdiff3).comp (differentiableOn_id.prodMk (differentiableOn_const 0))
        (fun u hu => by rw [mem_ball, dist_zero_right] at hu ⊢; simpa [Prod.norm_def] using hu)
    have hdu2 : DifferentiableOn ℂ (fun u => (slowStep3 K (u, 0)).2) (ball 0 (1 / 2)) :=
      (differentiable_snd.comp_differentiableOn hdiff3).comp (differentiableOn_id.prodMk (differentiableOn_const 0))
        (fun u hu => by rw [mem_ball, dist_zero_right] at hu ⊢; simpa [Prod.norm_def] using hu)
    have hdv1 : DifferentiableOn ℂ (fun v => (slowStep3 K (0, v)).1) (ball 0 (1 / 2)) :=
      (differentiable_fst.comp_differentiableOn hdiff3).comp ((differentiableOn_const 0).prodMk differentiableOn_id)
        (fun v hv => by rw [mem_ball, dist_zero_right] at hv ⊢; simpa [Prod.norm_def] using hv)
    have hdv2 : DifferentiableOn ℂ (fun v => (slowStep3 K (0, v)).2) (ball 0 (1 / 2)) :=
      (differentiable_snd.comp_differentiableOn hdiff3).comp ((differentiableOn_const 0).prodMk differentiableOn_id)
        (fun v hv => by rw [mem_ball, dist_zero_right] at hv ⊢; simpa [Prod.norm_def] using hv)
    intro i j; unfold jacMat; fin_cases i <;> fin_cases j <;> dsimp
    · rw [hcol1.1]; exact deriv_real_im_on_ball hdu1 (fun x hx => (hreal3 x 0 hx (by norm_num)).1) 0 (by norm_num)
    · rw [hcol2.1]; exact deriv_real_im_on_ball hdv1 (fun y hy => (hreal3 0 y (by norm_num) hy).1) 0 (by norm_num)
    · rw [hcol1.2]; exact deriv_real_im_on_ball hdu2 (fun x hx => (hreal3 x 0 hx (by norm_num)).2) 0 (by norm_num)
    · rw [hcol2.2]; exact deriv_real_im_on_ball hdv2 (fun y hy => (hreal3 0 y (by norm_num) hy).2) 0 (by norm_num)
  have hM_trace : (jacMat (slowStep3 K) (0, 0)).trace =
      ((Real.exp (Splitting.R01.hSaddle K) + Real.exp (-Splitting.R01.hSaddle K) : ℝ) : ℂ) := by
    have hconj_nhds : slowToRad K ∘ slowStep3 K =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))]
        (fun w : ℂ × ℂ => (w.1 - 2 * (Real.pi : ℂ), w.2)) ∘
          (radianStepC K ∘ (radianStepC K ∘ (radianStepC K ∘ slowToRad K))) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
      exact hconj3 z hz
    have hto0 := slowToRad_differentiableAt_and_det (ρ := 2) (z := (0, 0)) (by norm_num) (by rw [mem_strip]; simp; norm_num) (by norm_num; exact hKinv3)
    have hrad0 : slowToRad K (0, 0) = (0, (Splitting.R01.pSaddle K : ℂ)) := slowToRad_zero hK0 hKslow0
    have hcyc := Splitting.R01.radianStep_pSaddle_cycle hK0 hK_lt_1
    have hstep_c : ∀ x y : ℝ, radianStepC K ((x : ℂ), (y : ℂ)) =
        (((Splitting.R01.radianStep K (x, y)).1 : ℂ), ((Splitting.R01.radianStep K (x, y)).2 : ℂ)) := fun x y => by
      unfold radianStepC Splitting.R01.radianStep; dsimp only; exact Prod.ext (by simp [← Complex.ofReal_sin]) (by simp [← Complex.ofReal_sin])
    set p := Splitting.R01.pSaddle K
    have hr1 : radianStepC K (0, (p : ℂ)) = ((p : ℂ), (p : ℂ)) := by simpa [hcyc.1] using hstep_c 0 p
    have hr2 : radianStepC K ((p : ℂ), (p : ℂ)) = (((2 * Real.pi - p : ℝ) : ℂ), ((2 * Real.pi - 2 * p : ℝ) : ℂ)) := by
      simpa [hcyc.2.1] using hstep_c p p
    have hsh : HasFDerivAt (fun w : ℂ × ℂ => (w.1 - 2 * (Real.pi : ℂ), w.2)) (ContinuousLinearMap.id ℂ (ℂ × ℂ))
        (radianStepC K (radianStepC K (radianStepC K (slowToRad K (0, 0))))) := by
      have hf := (hasFDerivAt_fst (𝕜 := ℂ) (p := radianStepC K (radianStepC K (radianStepC K (slowToRad K (0, 0)))))).sub
        (hasFDerivAt_const (2 * (Real.pi : ℂ)) (radianStepC K (radianStepC K (radianStepC K (slowToRad K (0, 0))))))
      have hs := hasFDerivAt_snd (𝕜 := ℂ) (p := radianStepC K (radianStepC K (radianStepC K (slowToRad K (0, 0)))))
      have hpr := hf.prodMk hs
      have hid : ((ContinuousLinearMap.fst ℂ ℂ ℂ - 0).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) =
          ContinuousLinearMap.id ℂ (ℂ × ℂ) := ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp
      rwa [hid] at hpr
    have hjac_sh : jacMat (fun w : ℂ × ℂ => (w.1 - 2 * (Real.pi : ℂ), w.2)) _ = 1 :=
      jacMat_eq_of_hasFDerivAt hsh (by simp) (by simp)
    have hjac_eq := jacMat_congr_nhds hconj_nhds
    have hrd1 := radianStepC_hasFDerivAt K (slowToRad K (0, 0))
    have hrd2 := radianStepC_hasFDerivAt K (radianStepC K (slowToRad K (0, 0)))
    have hrd3 := radianStepC_hasFDerivAt K (radianStepC K (radianStepC K (slowToRad K (0, 0))))
    have hto0_at : DifferentiableAt ℂ (slowToRad K) (slowStep3 K (0, 0)) := by rw [h0_fix]; exact hto0.1
    have hcr1 : DifferentiableAt ℂ (radianStepC K ∘ slowToRad K) (0, 0) :=
      DifferentiableAt.comp (g := radianStepC K) (f := slowToRad K) (0, 0) hrd1.1 hto0.1
    have hcr2 : DifferentiableAt ℂ (radianStepC K ∘ (radianStepC K ∘ slowToRad K)) (0, 0) :=
      DifferentiableAt.comp (g := radianStepC K) (f := radianStepC K ∘ slowToRad K) (0, 0) hrd2.1 hcr1
    have hcr3 : DifferentiableAt ℂ (radianStepC K ∘ (radianStepC K ∘ (radianStepC K ∘ slowToRad K))) (0, 0) :=
      DifferentiableAt.comp (g := radianStepC K) (f := radianStepC K ∘ (radianStepC K ∘ slowToRad K)) (0, 0) hrd3.1 hcr2
    rw [jacMat_comp (g := slowToRad K) (f := slowStep3 K) hto0_at hd0, h0_fix,
      jacMat_comp (g := fun w : ℂ × ℂ => (w.1 - 2 * (Real.pi : ℂ), w.2))
        (f := radianStepC K ∘ (radianStepC K ∘ (radianStepC K ∘ slowToRad K))) hsh.differentiableAt hcr3,
      jacMat_comp (g := radianStepC K) (f := radianStepC K ∘ (radianStepC K ∘ slowToRad K)) hrd3.1 hcr2,
      jacMat_comp (g := radianStepC K) (f := radianStepC K ∘ slowToRad K) hrd2.1 hcr1,
      jacMat_comp (g := radianStepC K) (f := slowToRad K) hrd1.1 hto0.1] at hjac_eq
    dsimp only [Function.comp_apply] at hjac_eq
    rw [hjac_sh, one_mul] at hjac_eq
    have hS3 : jacMat (radianStepC K) (radianStepC K (radianStepC K (slowToRad K (0, 0)))) *
        (jacMat (radianStepC K) (radianStepC K (slowToRad K (0, 0))) *
        jacMat (radianStepC K) (slowToRad K (0, 0))) = (Splitting.R01.saddleMat3 K).map Complex.ofReal := by
      rw [hrd3.2, hrd2.2, hrd1.2, hrad0, hr1, hr2]
      have hcos2 : Complex.cos ((2 * Real.pi - p : ℝ) : ℂ) = (Real.cos p : ℂ) := by
        rw [← Complex.ofReal_cos, Real.cos_two_pi_sub]
      rw [hcos2, Complex.cos_zero, mul_one, ← Complex.ofReal_cos]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Splitting.R01.saddleMat3, Splitting.R01.stepMat, Matrix.mul_apply, Fin.sum_univ_two, p]
    rw [← Matrix.mul_assoc (jacMat (radianStepC K) (radianStepC K (slowToRad K (0, 0)))),
      ← Matrix.mul_assoc, hS3] at hjac_eq
    have hdetA_ne : (jacMat (slowToRad K) (0, 0)).det ≠ 0 := by
      rw [hto0.2]; exact Complex.ofReal_ne_zero.mpr ha0.ne'
    have hA_inv := Matrix.mul_nonsing_inv (jacMat (slowToRad K) (0, 0)) (isUnit_iff_ne_zero.mpr hdetA_ne)
    have hA_inv_l := Matrix.nonsing_inv_mul (jacMat (slowToRad K) (0, 0)) (isUnit_iff_ne_zero.mpr hdetA_ne)
    have hM_sim : jacMat (slowStep3 K) (0, 0) =
        (jacMat (slowToRad K) (0, 0))⁻¹ * ((Splitting.R01.saddleMat3 K).map Complex.ofReal * jacMat (slowToRad K) (0, 0)) := by
      rw [← hjac_eq, ← Matrix.mul_assoc, hA_inv_l, one_mul]
    rw [hM_sim, Matrix.trace_mul_comm, Matrix.mul_assoc, hA_inv, mul_one]
    have htr_real := (hKh ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt_Kh, hK0⟩).2
    simp only [Matrix.trace_fin_two, Matrix.map_apply] at htr_real ⊢
    rw [← Complex.ofReal_add, ← htr_real]
  have hM_diag : jacMat (slowStep3 K) (0, 0) 0 0 = jacMat (slowStep3 K) (0, 0) 1 1 := by
    have hrev_nhds : (slowRev ∘ slowStep3 K ∘ slowRev ∘ slowStep3 K) =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with z hz
      exact hrev3 z hz
    have hr0 : DifferentiableAt ℂ slowRev (0, 0) := (differentiableAt_fst.neg).prodMk differentiableAt_snd
    have hjac := jacMat_congr_nhds hrev_nhds
    have hsr0 : slowRev (0, 0) = (0, 0) := by simp [slowRev]
    have hr_at : DifferentiableAt ℂ slowRev (slowStep3 K (0, 0)) := by rwa [h0_fix]
    have hd_at : DifferentiableAt ℂ (slowStep3 K) (slowRev (slowStep3 K (0, 0))) := by rwa [h0_fix, hsr0]
    have hr_at2 : DifferentiableAt ℂ slowRev (slowStep3 K (slowRev (slowStep3 K (0, 0)))) := by rwa [h0_fix, hsr0, h0_fix]
    have hc1 : DifferentiableAt ℂ (slowRev ∘ slowStep3 K) (0, 0) :=
      DifferentiableAt.comp (g := slowRev) (f := slowStep3 K) (0, 0) hr_at hd0
    have hc2 : DifferentiableAt ℂ (slowStep3 K ∘ (slowRev ∘ slowStep3 K)) (0, 0) :=
      DifferentiableAt.comp (g := slowStep3 K) (f := slowRev ∘ slowStep3 K) (0, 0) hd_at hc1
    rw [jacMat_id, jacMat_comp (g := slowRev) (f := slowStep3 K ∘ (slowRev ∘ slowStep3 K)) hr_at2 hc2,
      jacMat_comp (g := slowStep3 K) (f := slowRev ∘ slowStep3 K) hd_at hc1,
      jacMat_comp (g := slowRev) (f := slowStep3 K) hr_at hd0] at hjac
    dsimp only [Function.comp_apply] at hjac
    rw [h0_fix, hsr0, h0_fix, jacMat_slowRev] at hjac
    set M := jacMat (slowStep3 K) (0, 0)
    have hMinv : M * !![M 1 1, -M 0 1; -M 1 0, M 0 0] = 1 := by
      have hd := hM_det; rw [Matrix.det_fin_two] at hd
      ext i j; fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hd
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hd
    have hRMRM : !![(-1 : ℂ), 0; 0, 1] * M * !![(-1 : ℂ), 0; 0, 1] * M = 1 := by
      simpa only [Matrix.mul_assoc] using hjac
    have hRMR_eq : !![(-1 : ℂ), 0; 0, 1] * M * !![(-1 : ℂ), 0; 0, 1] = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
      calc !![(-1 : ℂ), 0; 0, 1] * M * !![(-1 : ℂ), 0; 0, 1]
          = (!![(-1 : ℂ), 0; 0, 1] * M * !![(-1 : ℂ), 0; 0, 1]) * (M * !![M 1 1, -M 0 1; -M 1 0, M 0 0]) := by
            rw [hMinv, mul_one]
        _ = (!![(-1 : ℂ), 0; 0, 1] * M * !![(-1 : ℂ), 0; 0, 1] * M) * !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
            simp only [Matrix.mul_assoc]
        _ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by rw [hRMRM, one_mul]
    have h00' := congrFun (congrFun hRMR_eq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00'
    linear_combination h00'
  have hM_asymp : ‖jacMat (slowStep3 K) (0, 0) 0 1 - (3 * aOfK K : ℂ)‖ ≤ (4 * C₃ + 2) * K * aOfK K ∧
      ‖jacMat (slowStep3 K) (0, 0) 1 0 - (3 * aOfK K : ℂ)‖ ≤ (4 * C₃ + 2) * K * aOfK K := by
    have hcb : closedBall (0 : ℂ) (1 / 4) ⊆ ball (0 : ℂ) (1 / 2) := closedBall_subset_ball (by norm_num)
    have h01 : ‖jacMat (slowStep3 K) (0, 0) 0 1 - (3 * aOfK K : ℂ)‖ ≤ 4 * C₃ * K * aOfK K := by
      let g : ℂ → ℂ := fun v => (slowStep3 K (0, v)).1 - 3 * (aOfK K : ℂ) * v
      have hg_diff : DifferentiableOn ℂ g (ball 0 (1 / 2)) :=
        ((differentiable_fst.comp_differentiableOn hdiff3).comp
          ((differentiableOn_const 0).prodMk differentiableOn_id)
          (fun v hv => by rw [mem_ball, dist_zero_right] at hv ⊢; simpa [Prod.norm_def] using hv)).sub
          (differentiableOn_id.const_mul _)
      have hg_deriv : deriv g 0 = jacMat (slowStep3 K) (0, 0) 0 1 - (3 * aOfK K : ℂ) := by
        have hgv : HasDerivAt (fun v : ℂ => ((0 : ℂ), v)) ((0 : ℂ), (1 : ℂ)) 0 :=
          (hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id' (0 : ℂ))
        have hf1 := (hasFDerivAt_fst (𝕜 := ℂ) (p := slowStep3 K (0, 0))).comp_hasDerivAt 0
          (hd0.hasFDerivAt.comp_hasDerivAt (f := fun v : ℂ => ((0 : ℂ), v)) 0 hgv)
        have hf2 : HasDerivAt (fun v : ℂ => 3 * (aOfK K : ℂ) * v) (3 * (aOfK K : ℂ)) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (3 * (aOfK K : ℂ))
        exact (hf1.sub hf2).deriv
      rw [← hg_deriv]
      have hcb_bd := norm_deriv_le_of_closedBall hg_diff (by norm_num : (0 : ℝ) < 1 / 4) hcb (fun v hv => by
        rw [mem_closedBall, dist_zero_right] at hv
        simpa [g] using (hstep3 hK0 hKK₃ (q := 0) (Y := v) (by simp) (by linarith)).1)
      linarith
    have h10 : ‖jacMat (slowStep3 K) (0, 0) 1 0 - (3 * aOfK K : ℂ)‖ ≤ 4 * C₃ * K * aOfK K := by
      let g : ℂ → ℂ := fun u => (slowStep3 K (u, 0)).2 - (aOfK K : ℂ) * Complex.sin (3 * u)
      have hg_diff : DifferentiableOn ℂ g (ball 0 (1 / 2)) :=
        ((differentiable_snd.comp_differentiableOn hdiff3).comp
          (differentiableOn_id.prodMk (differentiableOn_const 0))
          (fun u hu => by rw [mem_ball, dist_zero_right] at hu ⊢; simpa [Prod.norm_def] using hu)).sub
          ((Complex.differentiable_sin.comp (differentiable_id.const_mul 3)).const_mul _).differentiableOn
      have hg_deriv : deriv g 0 = jacMat (slowStep3 K) (0, 0) 1 0 - (3 * aOfK K : ℂ) := by
        have hgu : HasDerivAt (fun u : ℂ => (u, (0 : ℂ))) ((1 : ℂ), (0 : ℂ)) 0 :=
          (hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))
        have hf1 := (hasFDerivAt_snd (𝕜 := ℂ) (p := slowStep3 K (0, 0))).comp_hasDerivAt 0
          (hd0.hasFDerivAt.comp_hasDerivAt (f := fun u : ℂ => (u, (0 : ℂ))) 0 hgu)
        have hf2 : HasDerivAt (fun u : ℂ => (aOfK K : ℂ) * Complex.sin (3 * u)) (3 * (aOfK K : ℂ)) 0 := by
          have h3 : HasDerivAt (fun u : ℂ => 3 * u) 3 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (3 : ℂ)
          have h4 := ((Complex.hasDerivAt_sin (3 * (0 : ℂ))).comp 0 h3).const_mul (aOfK K : ℂ)
          rw [mul_zero, Complex.cos_zero, one_mul, mul_comm (aOfK K : ℂ) 3] at h4
          exact h4
        exact (hf1.sub hf2).deriv
      rw [← hg_deriv]
      have hcb_bd := norm_deriv_le_of_closedBall hg_diff (by norm_num : (0 : ℝ) < 1 / 4) hcb (fun u hu => by
        rw [mem_closedBall, dist_zero_right] at hu
        have him : |u.im| ≤ 1 := (Complex.abs_im_le_norm u).trans (by linarith)
        simpa [g] using (hstep3 hK0 hKK₃ (q := u) (Y := 0) him (by simp)).2)
      linarith
    exact ⟨h01.trans (by nlinarith [mul_nonneg hK0.le ha0.le]), h10.trans (by nlinarith [mul_nonneg hK0.le ha0.le])⟩
  exact ⟨hM_real, hM_det, hM_trace, hM_diag, hM_asymp.1, hM_asymp.2⟩

/-! ## 2. Closed-form reverser-symmetric symplectic eigenbasis `(e_u, e_v)` -/

/-- Scaling ratio `s_K = (M₀₁ / M₁₀)^{1/4}` (`→ 1` as `K → 0⁺`). -/
noncomputable def saddleScale (K : ℝ) : ℝ :=
  ((slowStep3Jac K 0 1) / (slowStep3Jac K 1 0)) ^ ((1 : ℝ) / 4)

/-- Reverser-symmetric unit-determinant eigenbasis matrix `E_K` with columns
`e_u = (s_K / √2, 1 / (s_K √2))` and `e_v = (-s_K / √2, 1 / (s_K √2))`. -/
noncomputable def eigMat (K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := saddleScale K
  !![s / Real.sqrt 2, -s / Real.sqrt 2; 1 / (s * Real.sqrt 2), 1 / (s * Real.sqrt 2)]

/-- Inverse eigenbasis matrix `E_K⁻¹`. -/
noncomputable def eigMatInv (K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := saddleScale K
  !![1 / (s * Real.sqrt 2), s / Real.sqrt 2; -1 / (s * Real.sqrt 2), s / Real.sqrt 2]

/-- Complex linear change of coordinates `(u, v) ↦ E_K (u, v)`. -/
noncomputable def eigLin (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((eigMat K 0 0 : ℂ) * z.1 + (eigMat K 0 1 : ℂ) * z.2,
   (eigMat K 1 0 : ℂ) * z.1 + (eigMat K 1 1 : ℂ) * z.2)

/-- Inverse complex linear change of coordinates `(q, Y) ↦ E_K⁻¹ (q, Y)`. -/
noncomputable def eigLinInv (K : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((eigMatInv K 0 0 : ℂ) * z.1 + (eigMatInv K 0 1 : ℂ) * z.2,
   (eigMatInv K 1 0 : ℂ) * z.1 + (eigMatInv K 1 1 : ℂ) * z.2)

lemma eigMat_props_of_pos {K : ℝ} (hs : 0 < saddleScale K) :
    (eigMat K).det = 1 ∧
    eigMat K * eigMatInv K = 1 ∧
    eigMatInv K * eigMat K = 1 ∧
    (∀ z : ℂ × ℂ, eigLinInv K (eigLin K z) = z) ∧
    (∀ z : ℂ × ℂ, eigLin K (eigLinInv K z) = z) ∧
    (∀ z : ℂ × ℂ, eigLin K (z.2, z.1) = slowRev (eigLin K z)) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_ne : saddleScale K ≠ 0 := hs.ne'
  have hdet : (eigMat K).det = 1 := by
    simp only [eigMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hs_ne, hsq2_ne]; linarith [hsq2]
  have hmul1 : eigMat K * eigMatInv K = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [eigMat, eigMatInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (field_simp [hs_ne, hsq2_ne]; try linarith [hsq2])
  have hmul2 : eigMatInv K * eigMat K = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [eigMat, eigMatInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (field_simp [hs_ne, hsq2_ne]; try linarith [hsq2])
  refine ⟨hdet, hmul1, hmul2, ?_, ?_, ?_⟩
  · intro ⟨u, v⟩; unfold eigLinInv eigLin; dsimp only
    have h00 := congrFun (congrFun hmul2 0) 0; have h01 := congrFun (congrFun hmul2 0) 1
    have h10 := congrFun (congrFun hmul2 1) 0; have h11 := congrFun (congrFun hmul2 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    apply Prod.ext
    · calc _ = ((eigMatInv K 0 0 * eigMat K 0 0 + eigMatInv K 0 1 * eigMat K 1 0 : ℝ) : ℂ) * u +
          ((eigMatInv K 0 0 * eigMat K 0 1 + eigMatInv K 0 1 * eigMat K 1 1 : ℝ) : ℂ) * v := by push_cast; ring
        _ = u := by rw [h00, h01]; simp
    · calc _ = ((eigMatInv K 1 0 * eigMat K 0 0 + eigMatInv K 1 1 * eigMat K 1 0 : ℝ) : ℂ) * u +
          ((eigMatInv K 1 0 * eigMat K 0 1 + eigMatInv K 1 1 * eigMat K 1 1 : ℝ) : ℂ) * v := by push_cast; ring
        _ = v := by rw [h10, h11]; simp
  · intro ⟨q, Y⟩; unfold eigLin eigLinInv; dsimp only
    have h00 := congrFun (congrFun hmul1 0) 0; have h01 := congrFun (congrFun hmul1 0) 1
    have h10 := congrFun (congrFun hmul1 1) 0; have h11 := congrFun (congrFun hmul1 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    apply Prod.ext
    · calc _ = ((eigMat K 0 0 * eigMatInv K 0 0 + eigMat K 0 1 * eigMatInv K 1 0 : ℝ) : ℂ) * q +
          ((eigMat K 0 0 * eigMatInv K 0 1 + eigMat K 0 1 * eigMatInv K 1 1 : ℝ) : ℂ) * Y := by push_cast; ring
        _ = q := by rw [h00, h01]; simp
    · calc _ = ((eigMat K 1 0 * eigMatInv K 0 0 + eigMat K 1 1 * eigMatInv K 1 0 : ℝ) : ℂ) * q +
          ((eigMat K 1 0 * eigMatInv K 0 1 + eigMat K 1 1 * eigMatInv K 1 1 : ℝ) : ℂ) * Y := by push_cast; ring
        _ = Y := by rw [h10, h11]; simp
  · intro ⟨u, v⟩; unfold eigLin slowRev eigMat; dsimp only; exact Prod.ext (by simp; ring) (by simp; ring)

private lemma eigMat_diag_alg {c b d s sh eh emh sq2 : ℝ}
    (hs : s ≠ 0) (hsq2_ne : sq2 ≠ 0) (hsq2 : sq2 ^ 2 = 2)
    (hb : b = sh * s ^ 2) (hd : d * s ^ 2 = sh) (hadd : c + sh = eh) (hsub : c - sh = emh) :
    !![1 / (s * sq2), s / sq2; -1 / (s * sq2), s / sq2] * !![c, b; d, c] *
      !![s / sq2, -s / sq2; 1 / (s * sq2), 1 / (s * sq2)] = !![eh, 0; 0, emh] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
  · field_simp [hs, hsq2_ne]; linear_combination hd + 2 * hadd - eh * hsq2
  · field_simp [hs, hsq2_ne]; linear_combination -hd
  · field_simp [hs, hsq2_ne]; linear_combination hd
  · field_simp [hs, hsq2_ne]; linear_combination -hd + 2 * hsub - emh * hsq2

/-- Exact diagonalization `E_K⁻¹ M_K E_K = diag(e^h, e^{-h})` and `s_K = 1 + O(K)`. -/
theorem saddle_eigenbasis_spec :
    ∃ K₀ C_s : ℝ, 0 < K₀ ∧ 0 < C_s ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        let h := Splitting.R01.hSaddle K
        0 < h ∧ h ≤ 1 / 2 ∧
        0 < saddleScale K ∧ |saddleScale K - 1| ≤ C_s * K ∧
        eigMatInv K * slowStep3Jac K * eigMat K = !![Real.exp h, 0; 0, Real.exp (-h)] := by
  obtain ⟨K₁, C_lin, hK₁, hC_lin, _, hjac⟩ := slowStep3_jac_structure
  obtain ⟨K_h, hKh_pos, hKh⟩ :=
    Metric.mem_nhdsWithin_iff.mp Splitting.R01.hSaddle_pos_and_exp_eq_trace
  obtain ⟨K_h2, hKh2_pos, hKh2⟩ :=
    Metric.mem_nhdsWithin_iff.mp
      (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let K₀ : ℝ := min (min K₁ (min (K_h / 2) (K_h2 / 2))) (1 / (4 * (C_lin + 1)))
  refine ⟨K₀, 2 * C_lin + 2, by dsimp [K₀]; positivity, by positivity, ?_⟩
  intro K hK0 hKK₀
  have hKK₁ : K ≤ K₁ := hKK₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hK_lt_Kh : K < K_h := by
    have : K ≤ K_h / 2 := hKK₀.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    linarith
  have hK_lt_Kh2 : K < K_h2 := by
    have : K ≤ K_h2 / 2 := hKK₀.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    linarith
  have hK_small : K ≤ 1 / (4 * (C_lin + 1)) := hKK₀.trans (min_le_right _ _)
  obtain ⟨hM_im, hM_det, hM_tr, hM_diag, hM01, hM10⟩ := hjac hK0 hKK₁
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (hKh ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt_Kh, hK0⟩).1
  have hh1 : h ≤ 1 / 2 := le_of_lt (hKh2 ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hK_lt_Kh2, hK0⟩)
  have hM_eq : jacMat (slowStep3 K) (0, 0) = (slowStep3Jac K).map Complex.ofReal := by
    ext i j; simp [slowStep3Jac, Complex.ext_iff, hM_im i j]
  set c := slowStep3Jac K 0 0; set b := slowStep3Jac K 0 1; set d := slowStep3Jac K 1 0
  have hdiag : slowStep3Jac K 1 1 = c := by
    have := congrArg Complex.re hM_diag; simpa [slowStep3Jac, c] using this.symm
  have htr : 2 * c = Real.exp h + Real.exp (-h) := by
    have := congrArg Complex.re hM_tr
    rw [hM_eq, Matrix.trace_fin_two, Complex.ofReal_re] at this
    simp only [Matrix.map_apply, Complex.add_re, Complex.ofReal_re, hdiag] at this
    dsimp only [c]; linarith
  have hdet : c ^ 2 - b * d = 1 := by
    have := congrArg Complex.re hM_det
    rw [hM_eq, Matrix.det_fin_two] at this; simp [hdiag, c] at this; linarith
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have hb_err : |b - 3 * aOfK K| ≤ C_lin * K * aOfK K := by
    have := (Complex.abs_re_le_norm _).trans hM01; simpa [slowStep3Jac, b] using this
  have hd_err : |d - 3 * aOfK K| ≤ C_lin * K * aOfK K := by
    have := (Complex.abs_re_le_norm _).trans hM10; simpa [slowStep3Jac, d] using this
  have hCK : C_lin * K ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * (C_lin + 1))).mp hK_small; nlinarith
  have hb_pos : 0 < b := by rw [abs_le] at hb_err; nlinarith
  have hd_pos : 0 < d := by rw [abs_le] at hd_err; nlinarith
  set s := saddleScale K
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hb_pos hd_pos) _
  have hs4 : s ^ 4 = b / d := by
    dsimp [s, saddleScale]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb_pos hd_pos).le]; norm_num
  have hs_err : |s - 1| ≤ (2 * C_lin + 2) * K := by
    have hfac : s ^ 4 - 1 = (s - 1) * (s ^ 3 + s ^ 2 + s + 1) := by ring
    have hge1 : 1 ≤ s ^ 3 + s ^ 2 + s + 1 := by nlinarith [pow_pos hs_pos 3, sq_nonneg s]
    have h1 : |s - 1| ≤ |b / d - 1| := by
      rw [← hs4, hfac, abs_mul, abs_of_pos (by linarith : 0 < s ^ 3 + s ^ 2 + s + 1)]
      nlinarith [abs_nonneg (s - 1)]
    have h2 : |b / d - 1| = |b - d| / d := by
      rw [show b / d - 1 = (b - d) / d by field_simp [hd_pos.ne'], abs_div, abs_of_pos hd_pos]
    have hbd_diff : |b - d| ≤ 2 * C_lin * K * aOfK K := by
      have h := abs_sub (b - 3 * aOfK K) (d - 3 * aOfK K)
      rw [show (b - 3 * aOfK K) - (d - 3 * aOfK K) = b - d by ring] at h; linarith
    have hd_ge : 2 * aOfK K ≤ d := by rw [abs_le] at hd_err; nlinarith
    calc |s - 1| ≤ |b - d| / d := by rw [← h2]; exact h1
      _ ≤ (2 * C_lin * K * aOfK K) / (2 * aOfK K) :=
          div_le_div₀ (by positivity) hbd_diff (by positivity) hd_ge
      _ = C_lin * K := by field_simp [ha0.ne']
      _ ≤ (2 * C_lin + 2) * K := by nlinarith
  set sh : ℝ := (Real.exp h - Real.exp (-h)) / 2
  have hsh_pos : 0 < sh := by dsimp [sh]; linarith [Real.exp_lt_exp.mpr (by linarith : -h < h)]
  have hbd_sh : b * d = sh ^ 2 := by
    have hprod : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hc2 : c ^ 2 - sh ^ 2 = 1 := by
      dsimp [sh]; linear_combination (2 * c + Real.exp h + Real.exp (-h)) / 4 * htr + hprod
    linarith
  have hs2_eq : s ^ 2 = b / sh := by
    have hsq : (s ^ 2) ^ 2 = (b / sh) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 4 by norm_num, hs4, div_pow, ← hbd_sh]
      field_simp [hb_pos.ne', hd_pos.ne']
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
  have hs2_d : d * s ^ 2 = sh := by rw [hs2_eq]; field_simp [hsh_pos.ne']; linarith [hbd_sh]
  have hb_s2 : b = sh * s ^ 2 := by rw [hs2_eq]; field_simp [hsh_pos.ne']
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc_add : c + sh = Real.exp h := by dsimp [sh]; linarith
  have hc_sub : c - sh = Real.exp (-h) := by dsimp [sh]; linarith
  refine ⟨hh0, hh1, hs_pos, hs_err, ?_⟩
  have hM_mat : slowStep3Jac K = !![c, b; d, c] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c, b, d, hdiag]
  rw [hM_mat]
  exact eigMat_diag_alg hs_pos.ne' hsq2_ne hsq2 hb_s2 hs2_d hc_add hc_sub

end SmallParameterStandardMap.ReturnGeom.R02
