module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1b3a2_ProjMiddleDiff

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1b3b): Unified Projective Holomorphic & Shear Lipschitz Theorem

Exports:
- `proj_head_curve_and_shear_diff`: finite-head (`0 ≤ i < i_ref`) curve and projective shear
  term difference bounds on `ball (0 : ℂ) r_0`.
- `proj_curve_and_shear_holo_lip`: unified bin theorem for any multiplier `a ≠ 0`, producing
  `(r_0, M_γ, M_G, L_γ, L_G)` with single-curve holomorphicity/bounds/real-axis agreement and
  two-curve `O(Δ_scale)` holomorphic Lipschitz bounds for BOTH `γ(ζ)` and `projShearSeriesC(ζ)`
  on `ball (0 : ℂ) r_0` for ALL `Δ_scale > 0`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R23

/-- Finite-head (`j ≤ i_ref`, `i < i_ref`) two-curve displacement and projective shear term
difference bounds on `ball (0 : ℂ) r_0`. -/
lemma proj_head_curve_and_shear_diff (D D' : RegularOrbitData)
    {c_seq : ℤ → ℝ} {a A A_hi d_max K_f χ₀ C_DZ Δ_scale r_0 b b' : ℝ} {i_ref : ℕ}
    (ha : a ≠ 0) (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCDZ : 0 ≤ C_DZ) (hΔ : 0 ≤ Δ_scale)
    (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max) (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi)
    (hK_eq : D.K_seq = fun m => A * c_seq m) (hK'_eq : D'.K_seq = fun m => A * c_seq m)
    (hd₀_eq : D.d₀ = (B_orth a).det) (hd₀'_eq : D'.d₀ = (B_orth a).det)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hE' : ∀ n : ℕ, norm2 (matApp (sineDerivProd D'.K_seq D'.z₀ n) D'.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hR3 : (3 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1)
    (hZ'_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D'.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)‖ ≤ 1)
    (hz_lip : norm2 (D'.z₀ - D.z₀) ≤ Δ_scale)
    (hZ_rep_ref : ∀ w ∈ ball (0 : ℂ) 3,
      ‖(D'.Γ_C (i_ref : ℤ) (projParam (b' - b) w) - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)) -
        (D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref))‖ ≤
        C_DZ * Δ_scale * Real.exp ((830 / 1000) * χ₀ * (i_ref : ℝ)))
    (_hr0_pos : 0 < r_0) (hr0_half : r_0 ≤ 1 / 2)
    (hr0_head : 8 * r_0 ≤ headRadius (B_orth_K a) (A_hi * d_max) i_ref
      (((2 * (B_orth_K a) ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (i_ref : ℝ))) ^ 2))
    (hbr0 : |b| * r_0 ≤ 1 / 2) (hh_18 : |b' - b| * 3 ≤ 1 / 6) :
    let K_B := B_orth_K a
    let K_max := A_hi * d_max
    let M_pull := pullbackLipConst K_max i_ref
    let M_im := pullbackImBound K_max i_ref
    let η_h := ((2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (i_ref : ℝ))) ^ 2
    let r_h := headRadius K_B K_max i_ref η_h
    let C_dΓ := M_pull * (2 * (5 + K_max) ^ i_ref * (d_max + 1) +
      C_DZ * Real.exp ((830 / 1000) * χ₀ * (i_ref : ℝ)))
    let M_ch := compBoundConst K_B (20 * M_pull) ((1 / 8 : ℝ) * η_h)
    let L_ch := compLipConst K_B (20 * M_pull) (10 * C_dΓ) ((1 / 8 : ℝ) * η_h)
    let C_Uh := shearBilinLipConst K_B K_max d_max M_ch L_ch
      (Real.exp M_im) (Real.exp M_im * C_dΓ)
    let C_head := 16 * (1 + ∑ k ∈ Finset.range 5, (10 * (r_h / 4) / (r_h / 2)) ^ k) * C_Uh
    (∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖D'.Γ_C 0 (projParam b' ζ) - D.Γ_C 0 (projParam b ζ)‖ ≤ C_dΓ * Δ_scale) ∧
    (∀ i < i_ref, ∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ‖ ≤
        C_head * Δ_scale) := by
  intro K_B K_max M_pull M_im η_h r_h C_dΓ M_ch L_ch C_Uh C_head
  obtain ⟨hKB, hBdet, hB_hi, hBi_hi, hB_lo⟩ := B_orth_bounds ha
  change 1 ≤ K_B at hKB; change |(B_orth a).det| ≤ K_B at hBdet
  let h : ℝ := b' - b
  have hKm_nn : 0 ≤ K_max := by dsimp [K_max]; positivity
  have hMp_ge1 : 1 ≤ M_pull := pullbackLipConst_ge_one hKm_nn i_ref
  have hηh_pos : 0 < η_h := by dsimp [η_h]; positivity
  obtain ⟨hrh_pos, hrh_half⟩ := headRadius_pos hKB hKm_nn i_ref hηh_pos
  have hCdΓ_nn : 0 ≤ C_dΓ := by dsimp [C_dΓ]; positivity
  have hMch_nn : 0 ≤ M_ch := compBoundConst_nonneg (by linarith only [hKB]) (by positivity) (by positivity)
  have hLch_nn : 0 ≤ L_ch := compLipConst_nonneg (by linarith only [hKB]) (by positivity) (by positivity) (by positivity)
  have hCUh_nn : 0 ≤ C_Uh := shearBilinLipConst_nonneg (by linarith only [hKB]) hKm_nn
    (by linarith only [hd1]) hMch_nn hLch_nn (Real.exp_nonneg _) (by positivity)
  have hKK_eq : D'.K_seq = D.K_seq := by rw [hK'_eq, hK_eq]
  have hK_bd : ∀ n : ℕ, |D.K_seq (n : ℤ)| ≤ K_max := fun n => by
    rw [hK_eq]; dsimp only [K_max]; rw [abs_mul, abs_of_nonneg hA0]
    exact mul_le_mul hA_hi (hc_bd n) (abs_nonneg _) (by linarith only [hAhi])
  let Γ_tilde : ℕ → ℂ → ℂ × ℂ := fun j w => D'.Γ_C (j : ℤ) (projParam h w)
  have hhw16_3 : ∀ w ∈ ball (0 : ℂ) 3, |h| * ‖w‖ ≤ 1 / 6 := fun w hw =>
    (mul_le_mul_of_nonneg_left (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < 3).le
      (abs_nonneg h)).trans hh_18
  have h1hw_ne3 : ∀ w ∈ ball (0 : ℂ) 3, 1 - (h : ℂ) * w ≠ 0 := fun w hw =>
    (projParam_disk_bounds ((hhw16_3 w hw).trans (by norm_num))).2.1
  have hproj_h_diff3 : DifferentiableOn ℂ (projParam h) (ball (0 : ℂ) 3) :=
    differentiableOn_id.div
      ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (h : ℂ))) h1hw_ne3
  -- Pullback difference for every `j ≤ i_ref` on `ball 0 3` and derivative difference on `closedBall 0 (r_h / 2)`
  have hpull_diff : ∀ j ≤ i_ref, ∀ w ∈ ball (0 : ℂ) 3,
      ‖Γ_tilde j w - D.Γ_C (j : ℤ) w‖ ≤ C_dΓ * Δ_scale := fun j hj w hw => by
    have hw_lt3 : ‖w‖ < 3 := by simpa [mem_ball, dist_zero_right] using hw
    have hw4 : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right]; linarith only [hw_lt3, hR3]
    have hw'4 : projParam h w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right]
      have h65 := norm_projParam_le_six_fifths (hhw16_3 w hw)
      linarith only [h65, hw_lt3, hR3]
    let u := D.Γ_C (i_ref : ℤ) w
    let u' := Γ_tilde i_ref w
    have hu_im : |u.1.im| ≤ 1 ∧ |u.2.im| ≤ 1 := by
      rw [show u.1.im = (u - toC2 (sineOrbit D.K_seq D.z₀ i_ref)).1.im by simp [toC2],
        show u.2.im = (u - toC2 (sineOrbit D.K_seq D.z₀ i_ref)).2.im by simp [toC2]]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans (hZ_ref w hw4),
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans (hZ_ref w hw4)⟩
    have hu'_im : |u'.1.im| ≤ 1 ∧ |u'.2.im| ≤ 1 := by
      rw [show u'.1.im = (u' - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)).1.im by simp [toC2],
        show u'.2.im = (u' - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)).2.im by simp [toC2]]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans (hZ'_ref _ hw'4),
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans (hZ'_ref _ hw'4)⟩
    have horb : ‖toC2 (sineOrbit D'.K_seq D'.z₀ i_ref) - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤
        (2 * (5 + K_max) ^ i_ref * (d_max + 1)) * Δ_scale := by
      rw [show toC2 (sineOrbit D'.K_seq D'.z₀ i_ref) - toC2 (sineOrbit D.K_seq D.z₀ i_ref) =
          toC2 (sineOrbit D'.K_seq D'.z₀ i_ref - sineOrbit D.K_seq D.z₀ i_ref) by ext <;> simp [toC2]]
      refine (norm_toC2_le_eucNorm2 _).trans ?_
      rw [hK'_eq, hK_eq]
      have hg := sineOrbit_global_lip (A' := A) hd1 hAhi hc_bd hA0 hA_hi D.z₀ D'.z₀ i_ref
      rw [sub_self, abs_zero, mul_zero, zero_add] at hg
      have h1 : (5 + K_max) ^ i_ref ≤ 2 * (5 + K_max) ^ i_ref * (d_max + 1) := by
        have hp : 0 ≤ (5 + K_max) ^ i_ref := pow_nonneg (by linarith only [hKm_nn]) i_ref
        nlinarith only [hp, hd1]
      exact hg.trans (mul_le_mul h1 hz_lip (Real.sqrt_nonneg _) (by positivity))
    have hu_diff : ‖u' - u‖ ≤
        (2 * (5 + K_max) ^ i_ref * (d_max + 1) +
          C_DZ * Real.exp ((830 / 1000) * χ₀ * (i_ref : ℝ))) * Δ_scale := by
      rw [show u' - u =
          (toC2 (sineOrbit D'.K_seq D'.z₀ i_ref) - toC2 (sineOrbit D.K_seq D.z₀ i_ref)) +
          ((u' - toC2 (sineOrbit D'.K_seq D'.z₀ i_ref)) -
            (u - toC2 (sineOrbit D.K_seq D.z₀ i_ref))) by abel_nf]
      exact ((norm_add_le _ _).trans (add_le_add horb (hZ_rep_ref w hw))).trans_eq (by ring)
    have hadd : j + (i_ref - j) = i_ref := Nat.add_sub_of_le hj
    have hp : pullbackInvC (fun m => A * c_seq m) j (i_ref - j) u = D.Γ_C (j : ℤ) w := by
      rw [← hK_eq]; have hh := pullbackInvC_Γ_C D j (i_ref - j) w; rwa [hadd] at hh
    have hp' : pullbackInvC (fun m => A * c_seq m) j (i_ref - j) u' = Γ_tilde j w := by
      rw [← hK'_eq]; have hh := pullbackInvC_Γ_C D' j (i_ref - j) (projParam h w); rwa [hadd] at hh
    have hpl := (pullbackInvC_strip_lip hd1 hAhi hc_bd hA0 hA_hi hA0 hA_hi j (i_ref - j) hu_im hu'_im).2.2
    rw [hp', hp, sub_self, abs_zero, mul_zero, zero_add] at hpl
    exact (hpl.trans (mul_le_mul (pullbackLipConst_mono hKm_nn (Nat.sub_le i_ref j)) hu_diff
      (norm_nonneg _) (by linarith only [hMp_ge1]))).trans_eq (by dsimp [C_dΓ]; ring)
  have hderiv_diff : ∀ j ≤ i_ref, ∀ w ∈ closedBall (0 : ℂ) (r_h / 2),
      ‖deriv (Γ_tilde j) w - deriv (D.Γ_C (j : ℤ)) w‖ ≤ (10 * C_dΓ) * Δ_scale := fun j hj w hw => by
    have hdiff_d : DifferentiableOn ℂ (fun ξ => Γ_tilde j ξ - D.Γ_C (j : ℤ) ξ)
        (ball (0 : ℂ) (r_h / 2 + 1)) :=
      (((D'.differentiable_Γ_C (j : ℤ)).comp_differentiableOn hproj_h_diff3).sub
        (D.differentiable_Γ_C (j : ℤ)).differentiableOn).mono
        (ball_subset_ball (by linarith only [hrh_half]))
    have hcau := (cauchy_deriv_shifted_le (by positivity : (0 : ℝ) ≤ r_h / 2) one_pos
      (by positivity) hdiff_d
      (fun ξ hξ => hpull_diff j hj ξ (ball_subset_ball (by linarith only [hrh_half]) hξ)) hw).1
    have hw3 : w ∈ ball (0 : ℂ) 3 := by
      have : ‖w‖ ≤ r_h / 2 := by simpa [mem_closedBall, dist_zero_right] using hw
      rw [mem_ball, dist_zero_right]; linarith only [this, hrh_half]
    have hd_eq : deriv (fun ξ => Γ_tilde j ξ - D.Γ_C (j : ℤ) ξ) w =
        deriv (Γ_tilde j) w - deriv (D.Γ_C (j : ℤ)) w := by
      have hd1 := (((D'.differentiable_Γ_C (j : ℤ)).comp_differentiableOn hproj_h_diff3).differentiableAt
        (isOpen_ball.mem_nhds hw3)).hasDerivAt
      have hd2 := (D.differentiable_Γ_C (j : ℤ) w).hasDerivAt
      exact (hd1.sub hd2).deriv
    rw [hd_eq] at hcau; exact hcau.trans_eq (by ring)
  -- Part 1: `γ' - γ` on `ball 0 r_0`
  have hγ_diff : ∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖D'.Γ_C 0 (projParam b' ζ) - D.Γ_C 0 (projParam b ζ)‖ ≤ C_dΓ * Δ_scale := fun ζ hζ => by
    have hζ_lt : ‖ζ‖ < r_0 := by simpa [mem_ball, dist_zero_right] using hζ
    have hpb := projParam_disk_bounds ((mul_le_mul_of_nonneg_left hζ_lt.le (abs_nonneg b)).trans hbr0)
    have hcomp : projParam b' ζ = projParam h (projParam b ζ) := by
      rw [projParam_comp hpb.2.1]; congr 1; dsimp [h]; ring
    have hw3 : projParam b ζ ∈ ball (0 : ℂ) 3 := by
      rw [mem_ball, dist_zero_right]; linarith only [hpb.2.2.1, hζ_lt, hr0_half]
    rw [hcomp]; exact hpull_diff 0 (Nat.zero_le i_ref) (projParam b ζ) hw3
  -- Part 2: head shear term differences (`i < i_ref`)
  refine ⟨hγ_diff, fun i hi ζ hζ => ?_⟩
  let U_i := shearStepComplex (B_orth a) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))
  let U'_i := shearStepComplex (B_orth a) D'.K_seq (i : ℤ) (D'.Γ_C (i : ℤ)) (D'.Γ_C ((i : ℤ) + 1))
  let U_tilde_i : ℂ → ℂ := fun w => ((1 - (h : ℂ) * w) ^ 4) * U'_i (projParam h w)
  let V_i : ℂ → ℂ := fun w => U_tilde_i w - U_i w
  have hq_D : ∀ j ≤ i_ref, ∀ w ∈ closedBall (0 : ℂ) r_h,
      |(D.Γ_C (j : ℤ) w).1.im| ≤ M_im ∧ ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤ 10 * M_pull ∧
      (1 / 4 : ℝ) * η_h ≤ ‖qComplex (B_orth a) (D.Γ_C (j : ℤ)) w‖ ∧
      qComplex (B_orth a) (D.Γ_C (j : ℤ)) w ≠ 0 ∧
      ‖Complex.cos (D.Γ_C (j : ℤ) w).1‖ ≤ Real.exp M_im := fun j hj =>
    single_curve_head_quad_at_zero D hχ₀ hKB hKf hAhi hd1 hc_bd hA0 hA_hi hK_eq
      (by rw [hd₀_eq]; exact hBdet) hB_hi hB_lo hE hR3 hZ_ref hj
  have hq_D' : ∀ j ≤ i_ref, ∀ w ∈ closedBall (0 : ℂ) r_h,
      |(D'.Γ_C (j : ℤ) w).1.im| ≤ M_im ∧ ‖deriv (D'.Γ_C (j : ℤ)) w‖ ≤ 10 * M_pull ∧
      (1 / 4 : ℝ) * η_h ≤ ‖qComplex (B_orth a) (D'.Γ_C (j : ℤ)) w‖ ∧
      qComplex (B_orth a) (D'.Γ_C (j : ℤ)) w ≠ 0 ∧
      ‖Complex.cos (D'.Γ_C (j : ℤ) w).1‖ ≤ Real.exp M_im := fun j hj =>
    single_curve_head_quad_at_zero D' hχ₀ hKB hKf hAhi hd1 hc_bd hA0 hA_hi hK'_eq
      (by rw [hd₀'_eq]; exact hBdet) hB_hi hB_lo hE' hR3 hZ'_ref hj
  have hUi_d : DifferentiableOn ℂ U_i (ball (0 : ℂ) (r_h / 2)) :=
    (shearStepComplex_holo (B_orth a) D.K_seq (i : ℤ)
      (D.differentiable_Γ_C (i : ℤ)) (D.differentiable_Γ_C ((i : ℤ) + 1))
      (fun u hu => (hq_D i (Nat.le_of_lt hi) u
        (ball_subset_closedBall (ball_subset_ball (by linarith only [hrh_pos]) hu))).2.2.2.1)
      (fun u hu => by
        have hh := (hq_D (i + 1) (Nat.succ_le_of_lt hi) u
          (ball_subset_closedBall (ball_subset_ball (by linarith only [hrh_pos]) hu))).2.2.2.1
        rwa [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at hh)).2.2
  have hU'_d_rh : DifferentiableOn ℂ U'_i (ball (0 : ℂ) r_h) :=
    (shearStepComplex_holo (B_orth a) D'.K_seq (i : ℤ)
      (D'.differentiable_Γ_C (i : ℤ)) (D'.differentiable_Γ_C ((i : ℤ) + 1))
      (fun u hu => (hq_D' i (Nat.le_of_lt hi) u (ball_subset_closedBall hu)).2.2.2.1)
      (fun u hu => by
        have hh := (hq_D' (i + 1) (Nat.succ_le_of_lt hi) u (ball_subset_closedBall hu)).2.2.2.1
        rwa [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at hh)).2.2
  have hmap_h : MapsTo (projParam h) (ball (0 : ℂ) (r_h / 2)) (ball (0 : ℂ) r_h) := fun u hu => by
    have hu_lt : ‖u‖ < r_h / 2 := by simpa [mem_ball, dist_zero_right] using hu
    have hu3 : u ∈ ball (0 : ℂ) 3 := by rw [mem_ball, dist_zero_right]; linarith only [hu_lt, hrh_half]
    rw [mem_ball, dist_zero_right]
    have h65 := norm_projParam_le_six_fifths (hhw16_3 u hu3)
    linarith only [h65, hu_lt, hrh_pos]
  have hU_tilde_d : DifferentiableOn ℂ U_tilde_i (ball (0 : ℂ) (r_h / 2)) :=
    (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (h : ℂ))).pow 4).mul
      (hU'_d_rh.comp (hproj_h_diff3.mono (ball_subset_ball (by linarith only [hrh_half]))) hmap_h)
  have hVi_d : DifferentiableOn ℂ V_i (ball (0 : ℂ) (r_h / 2)) := hU_tilde_d.sub hUi_d
  have hVi_bd : ∀ u ∈ ball (0 : ℂ) (r_h / 2), ‖V_i u‖ ≤ C_Uh * Δ_scale := fun u hu => by
    have hu_cb : u ∈ closedBall (0 : ℂ) (r_h / 2) := ball_subset_closedBall hu
    have hu_rh : u ∈ closedBall (0 : ℂ) r_h :=
      closedBall_subset_closedBall (by linarith only [hrh_pos]) hu_cb
    have hu'_rh : projParam h u ∈ closedBall (0 : ℂ) r_h := ball_subset_closedBall (hmap_h hu)
    have hu3 : u ∈ ball (0 : ℂ) 3 := ball_subset_ball (by linarith only [hrh_half]) hu
    have hhw16 := hhw16_3 u hu3
    have hne_u := h1hw_ne3 u hu3
    have hden_lo : (5 / 6 : ℝ) ≤ ‖1 - (h : ℂ) * u‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((h : ℂ) * u)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri; linarith only [htri, hhw16]
    have hden_hi : ‖1 - (h : ℂ) * u‖ ≤ 7 / 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]; linarith only [hhw16]
    have hinv2 : (‖1 - (h : ℂ) * u‖ ^ 2)⁻¹ ≤ 2 := by
      have hsq : (25 / 36 : ℝ) ≤ ‖1 - (h : ℂ) * u‖ ^ 2 :=
        (by norm_num : (25 / 36 : ℝ) = (5 / 6) ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hden_lo 2)
      exact (inv_anti₀ (by norm_num) hsq).trans (by norm_num)
    have hinv4 : (1 / 2 : ℝ) ≤ (‖1 - (h : ℂ) * u‖ ^ 4)⁻¹ := by
      have h4 : ‖1 - (h : ℂ) * u‖ ^ 4 ≤ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hden_hi 4).trans (by norm_num)
      exact (by norm_num : (1 / 2 : ℝ) = (2 : ℝ)⁻¹).trans_le
        (inv_anti₀ (pow_pos (by linarith only [hden_lo]) 4) h4)
    have hcomp_j : ∀ j ≤ i_ref,
        ‖compComplex (B_orth a) (D.Γ_C (j : ℤ)) u‖ ≤ M_ch ∧
        ‖compComplex (B_orth a) (Γ_tilde j) u‖ ≤ M_ch ∧
        ‖compComplex (B_orth a) (Γ_tilde j) u - compComplex (B_orth a) (D.Γ_C (j : ℤ)) u‖ ≤
          L_ch * Δ_scale := fun j hj => by
      have h1 := hq_D j hj u hu_rh
      have h2 := hq_D' j hj (projParam h u) hu'_rh
      have hps := shearStepComplex_projParam_eq (B_orth a) D'.K_seq (j : ℤ)
        (D'.differentiable_Γ_C (j : ℤ)) (D'.differentiable_Γ_C ((j : ℤ) + 1)) h hne_u
      have hv1 : ‖deriv (D.Γ_C (j : ℤ)) u‖ ≤ 20 * M_pull := by linarith only [h1.2.1, hMp_ge1]
      have hv2 : ‖deriv (Γ_tilde j) u‖ ≤ 20 * M_pull := by
        change ‖deriv (fun ξ => D'.Γ_C (j : ℤ) (projParam h ξ)) u‖ ≤ _
        rw [hps.1, norm_smul, norm_inv, norm_pow]
        exact (mul_le_mul hinv2 h2.2.1 (norm_nonneg _) zero_le_two).trans_eq (by ring)
      have hq1 : (1 / 8 : ℝ) * η_h ≤ ‖qComplex (B_orth a) (D.Γ_C (j : ℤ)) u‖ := by
        linarith only [h1.2.2.1, hηh_pos]
      have hq2 : (1 / 8 : ℝ) * η_h ≤ ‖qComplex (B_orth a) (Γ_tilde j) u‖ := by
        change _ ≤ ‖qComplex (B_orth a) (fun ξ => D'.Γ_C (j : ℤ) (projParam h ξ)) u‖
        rw [hps.2.1, norm_mul, norm_inv, norm_pow]
        exact (by ring : (1 / 8 : ℝ) * η_h = (1 / 2) * ((1 / 4) * η_h)).trans_le
          (mul_le_mul hinv4 h2.2.2.1 (by positivity) (by positivity))
      have hB_self : ∀ z : ℂ × ℂ, ‖matAppC (B_orth a) z - matAppC (B_orth a) z‖ ≤ K_B * Δ_scale * ‖z‖ :=
        fun z => by rw [sub_self, norm_zero]; positivity
      have hBi_self : ∀ z : ℂ × ℂ, ‖matAppC (B_orth a)⁻¹ z - matAppC (B_orth a)⁻¹ z‖ ≤ K_B * Δ_scale * ‖z‖ :=
        fun z => by rw [sub_self, norm_zero]; positivity
      exact ⟨norm_vecCompC_le (by linarith only [hKB]) (by positivity) (by positivity) hv1 hB_hi hBi_hi hq1,
        norm_vecCompC_le (by linarith only [hKB]) (by positivity) (by positivity) hv2 hB_hi hBi_hi hq2,
        norm_vecCompC_sub_le hKB (by positivity) (by positivity) (by positivity) hΔ
          hv1 hv2 (hderiv_diff j hj u hu_cb) hB_hi hB_hi hBi_hi hB_self hBi_self hq1 hq2⟩
    have hc_i := hcomp_j i (Nat.le_of_lt hi)
    have hc_i1 := hcomp_j (i + 1) (Nat.succ_le_of_lt hi)
    have hps_i := shearStepComplex_projParam_eq (B_orth a) D'.K_seq (i : ℤ)
      (D'.differentiable_Γ_C (i : ℤ)) (D'.differentiable_Γ_C ((i : ℤ) + 1)) h hne_u
    have hU_tilde_eq : U_tilde_i u =
        shearStepComplex (B_orth a) D.K_seq (i : ℤ) (Γ_tilde i) (Γ_tilde (i + 1)) u := by
      have hΓ1 : (fun ξ => D'.Γ_C ((i : ℤ) + 1) (projParam h ξ)) = Γ_tilde (i + 1) := by
        funext ξ; dsimp [Γ_tilde]
      dsimp only [U_tilde_i, U'_i]; rw [← hps_i.2.2.2, hΓ1, hKK_eq]
    have hdcos : ‖Complex.cos (Γ_tilde i u).1 - Complex.cos (D.Γ_C (i : ℤ) u).1‖ ≤
        (Real.exp M_im * C_dΓ) * Δ_scale := by
      have him1 := (hq_D i (Nat.le_of_lt hi) u hu_rh).1
      have him2 := (hq_D' i (Nat.le_of_lt hi) (projParam h u) hu'_rh).1
      have hsub : ‖(Γ_tilde i u).1 - (D.Γ_C (i : ℤ) u).1‖ ≤ C_dΓ * Δ_scale :=
        (le_max_left _ _).trans (hpull_diff i (Nat.le_of_lt hi) u hu3)
      exact ((norm_complex_cos_sub_le_strip him2 him1).trans
        (mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _))).trans_eq (by ring)
    dsimp only [V_i, U_i]; rw [hU_tilde_eq]
    have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
    rw [← hcast]
    exact norm_shear_bilinear_sub_le (by linarith only [hKB]) hKm_nn (by linarith only [hd1])
      hMch_nn hLch_nn (Real.exp_nonneg _) (by positivity) hΔ
      hBdet (by rw [sub_self, abs_zero]; positivity) (hK_bd i) (hK_bd i)
      (by rw [sub_self, abs_zero]; positivity)
      (hq_D i (Nat.le_of_lt hi) u hu_rh).2.2.2.2 (hq_D' i (Nat.le_of_lt hi) (projParam h u) hu'_rh).2.2.2.2
      hdcos hc_i.1 hc_i.2.1 hc_i.2.2 hc_i1.1 hc_i1.2.1 hc_i1.2.2
  have hζ_lt : ‖ζ‖ < r_0 := by simpa [mem_ball, dist_zero_right] using hζ
  have hbz_half : |b| * ‖ζ‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hζ_lt.le (abs_nonneg b)).trans hbr0
  have hpb := projParam_disk_bounds hbz_half
  let w := projParam b ζ
  have hw_le_rh4 : ‖w‖ ≤ r_h / 4 := by
    have h2 : ‖w‖ ≤ 2 * ‖ζ‖ := hpb.2.2.1; linarith only [h2, hζ_lt, hr0_head]
  have hw_ball : w ∈ ball (0 : ℂ) (r_h / 2) := by
    rw [mem_ball, dist_zero_right]; linarith only [hw_le_rh4, hrh_pos]
  have h1sub4 : ‖(1 - (b : ℂ) * ζ) ^ 4‖ ≤ 16 := by
    have h1 : ‖1 - (b : ℂ) * ζ‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]; linarith only [hbz_half]
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans_eq (by norm_num)
  have hhr14 : |h| * (r_h / 2) ≤ 1 / 4 :=
    ((mul_le_mul_of_nonneg_left (by linarith only [hrh_half] : r_h / 2 ≤ 3) (abs_nonneg h)).trans hh_18).trans
      (by norm_num)
  have htay_eq := tay4C_projParam_mul_pow4 (F := U'_i) (b := h)
    (half_pos hrh_pos) (by linarith only [hrh_pos]) hhr14 hU'_d_rh hw_ball
  have hcomp_b' : projParam b' ζ = projParam h w := by
    rw [projParam_comp hpb.2.1]; congr 1; dsimp [h]; ring
  have hfac4 : (1 - (b' : ℂ) * ζ) ^ 4 = (1 - (b : ℂ) * ζ) ^ 4 * (1 - (h : ℂ) * w) ^ 4 := by
    rw [one_sub_mul_projParam_factor b b' hpb.2.1, mul_pow]
  have hdiff_eq : projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ =
      (1 - (b : ℂ) * ζ) ^ 4 * (V_i w - tay4C V_i w) := by
    have htay_sub := tay4C_sub_on_ball (half_pos hrh_pos) hU_tilde_d hUi_d w
    dsimp only [projShearTerm]; rw [hcomp_b', hfac4, mul_assoc, ← htay_eq, show tay4C V_i w = _ from htay_sub]
    dsimp only [V_i]; ring
  rw [hdiff_eq, norm_mul]
  have htay_bd := norm_tay4C_le_of_ball (half_pos hrh_pos) (mul_nonneg hCUh_nn hΔ)
    (by positivity : 0 ≤ r_h / 4) hVi_d hVi_bd hw_le_rh4
  have hsub_bd : ‖V_i w - tay4C V_i w‖ ≤
      (1 + ∑ k ∈ Finset.range 5, (10 * (r_h / 4) / (r_h / 2)) ^ k) * C_Uh * Δ_scale :=
    ((norm_sub_le _ _).trans (add_le_add (hVi_bd w hw_ball) htay_bd)).trans_eq (by ring)
  exact (mul_le_mul h1sub4 hsub_bd (norm_nonneg _) (by norm_num)).trans_eq (by dsimp [C_head]; ring)

/-- Unified projective complex-disk holomorphicity and two-curve Lipschitz theorem for ANY
fixed multiplier `a ≠ 0` and bin parameters `(A, A_hi, d, i₀, χ₀, K_f, B_max, C_Y, C_w0)`. -/
theorem proj_curve_and_shear_holo_lip
    {A A_hi a χ₀ K_f B_max C_Y C_w0 : ℝ} {d : SineSchedule} (i₀ : Fin d.period)
    (hA : 0 < A) (hA_hi : A ≤ A_hi) (hAhi : 1 ≤ A_hi) (ha : a ≠ 0)
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hBmax : 0 ≤ B_max) (hCY : 0 ≤ C_Y) (hCw0 : 0 ≤ C_w0) :
    ∃ r_0 M_γ M_G L_γ L_G : ℝ,
      0 < r_0 ∧ r_0 ≤ 1 / 2 ∧ 4 * (B_max + 1) * r_0 ≤ 1 ∧
      0 ≤ M_γ ∧ 0 ≤ M_G ∧ 0 ≤ L_γ ∧ 0 ≤ L_G ∧
      (∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ)
        (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
        (hbr : (B_orth a).det * det2 E Y = 1)
        (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_orth a).det)
        (hEY : ∀ l : ℕ,
          norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift l) E) ≤
            K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
          norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift l) Y) ≤
            K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
        (b : ℝ) (hb : |b| ≤ B_max),
        let D := mkRegularOrbitData hA (by rw [det_B_orth]; exact ha) rfl hreg hbr
        DifferentiableOn ℂ (fun ζ => D.Γ_C 0 (projParam b ζ)) (ball (0 : ℂ) r_0) ∧
        DifferentiableOn ℂ (projShearSeriesC (B_orth a) D b) (ball (0 : ℂ) r_0) ∧
        (∀ ζ ∈ ball (0 : ℂ) r_0,
          ‖D.Γ_C 0 (projParam b ζ) - toC2 z_lift‖ ≤ M_γ ∧
          ‖projShearSeriesC (B_orth a) D b ζ‖ ≤ M_G) ∧
        (∀ s ∈ Ioo (-r_0) r_0,
          D.Γ_C 0 (projParam b (s : ℂ)) = toC2 (C.Γ 0 (projParamR b s)) ∧
          projShearSeriesC (B_orth a) D b (s : ℂ) =
            (((1 - b * s) ^ 4 * curveShearSeries (B_orth a) C (projParamR b s) : ℝ) : ℂ))) ∧
      (∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ)
        (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
        (hbr : (B_orth a).det * det2 E Y = 1)
        (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_orth a).det)
        (hEY : ∀ l : ℕ,
          norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift l) E) ≤
            K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
          norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift l) Y) ≤
            K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
        (b : ℝ) (hb : |b| ≤ B_max)
        (z_lift' E' Y' : ℝ × ℝ) (χ' : ℝ)
        (hreg' : IsScheduleRegular A d (i₀, radianLiftProj z_lift') E' Y' χ')
        (hbr' : (B_orth a).det * det2 E' Y' = 1)
        (C' : CanonicalStableCurve A d i₀.val z_lift' E' Y' (B_orth a).det)
        (hEY' : ∀ l : ℕ,
          norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift' l) E') ≤
            K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
          norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift' l) Y') ≤
            K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
        (b' : ℝ) (hb' : |b'| ≤ B_max)
        (Δ_scale : ℝ) (hΔ_pos : 0 < Δ_scale)
        (hz_lip : norm2 (z_lift' - z_lift) ≤ Δ_scale)
        (hY_lip : norm2 (Y' - Y) ≤ C_Y * Δ_scale)
        (hw0_lip : norm2
          ((((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0,
              (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0) + (b' - b) • Y') -
           ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0,
              (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)) ≤ C_w0 * Δ_scale),
        let D := mkRegularOrbitData hA (by rw [det_B_orth]; exact ha) rfl hreg hbr
        let D' := mkRegularOrbitData hA (by rw [det_B_orth]; exact ha) rfl hreg' hbr'
        ∀ ζ ∈ ball (0 : ℂ) r_0,
          ‖D'.Γ_C 0 (projParam b' ζ) - D.Γ_C 0 (projParam b ζ)‖ ≤ L_γ * Δ_scale ∧
          ‖projShearSeriesC (B_orth a) D' b' ζ - projShearSeriesC (B_orth a) D b ζ‖ ≤
            L_G * Δ_scale) := by
  let K_B := B_orth_K a
  obtain ⟨hKB, hBdet, hB_hi, hBi_hi, hB_lo⟩ := B_orth_bounds ha
  change 1 ≤ K_B at hKB; change |(B_orth a).det| ≤ K_B at hBdet
  let d_max := schedEntryMax d
  have hd1 : 1 ≤ d_max := one_le_schedEntryMax d
  let c_seq : ℤ → ℝ := fun k => d.entry ((i₀.val : ℤ) + k).natAbs
  have hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max := fun n => abs_entry_le_schedEntryMax d _
  have hK_def : scheduleKickSeq A d i₀.val = fun k => A * c_seq k := rfl
  let K_f1 := max 1 |a| * K_f
  have hKf1 : 1 ≤ K_f1 := by
    have h1 : 1 ≤ max (1 : ℝ) |a| := le_max_left _ _
    dsimp only [K_f1]; nlinarith only [h1, hKf]
  have hKf_le1 : K_f ≤ K_f1 := by
    have h1 : 1 ≤ max (1 : ℝ) |a| := le_max_left _ _
    dsimp only [K_f1]; nlinarith only [h1, hKf]
  let C_q := binCQuad K_B K_f A_hi d_max χ₀
  have hCq : 0 ≤ C_q := binCQuad_nonneg hχ₀ hKB hKf hAhi hd1
  let i_cut := binCutoff K_B K_f A_hi d_max χ₀ 10
  let C_w2 := binCw2All (max (A_hi * d_max) K_f) K_f C_q χ₀ i_cut
  have hCw2 : 0 ≤ C_w2 := binCw2All_nonneg (by positivity) (by linarith only [hKf]) hCq χ₀ i_cut
  let K'_f := 2 * K_f1
  have hKf' : 1 ≤ K'_f := by dsimp only [K'_f]; linarith only [hKf1]
  let C_Dw2 := binCDw2 1 K'_f A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0)
  let C_h := K'_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)
  let C'_q := 4 * C_q + 2 * C_h * K_f1
  have hCDw2_nn : 0 ≤ C_Dw2 := mul_nonneg (binCDw2_pos hχ₀ le_rfl hKf' hAhi hd1 hCw2).le (by linarith only [hCY, hCw0])
  have hCh_nn : 0 ≤ C_h := mul_nonneg (by linarith only [hKf']) (by positivity)
  have hCq' : 0 ≤ C'_q := by dsimp only [C'_q]; positivity
  let B_hom := 2 * binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
    (1 - Real.exp (-(1088 / 1000) * χ₀))⁻¹
  let i_ref : ℕ := max (max i_cut (binCutoffShear K_B K_f A_hi d_max χ₀ 10 C_q))
    (max (⌈Real.log (max 1 B_hom) / ((197 / 1000) * χ₀)⌉₊ + 1)
      (⌈Real.log (max 1 (18 * C_h)) / ((197 / 1000) * χ₀)⌉₊ + 1))
  have hiref_cut : i_cut ≤ i_ref := le_trans (le_max_left _ _) (le_max_left _ _)
  have hiref_sh : binCutoffShear K_B K_f A_hi d_max χ₀ 10 C_q ≤ i_ref :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hR13 : (13 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) := by
    simpa only [show (10 : ℝ) + 3 = 13 by norm_num] using
      (binCutoff_spec hχ₀ hKB hKf hAhi hd1 (by norm_num : (0 : ℝ) < 10) hiref_cut).1
  have hR3 : (3 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) := by linarith only [hR13]
  have hhom_half : ∀ l ≥ i_ref, binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
      (1 - Real.exp (-(1088 / 1000) * χ₀))⁻¹ *
      Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) ≤ 1 / 2 := fun l hl => by
    have h1 : ⌈Real.log (max 1 B_hom) / ((197 / 1000) * χ₀)⌉₊ + 1 ≤ l :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl
    have hlog1 : Real.log (max 1 B_hom) / ((197 / 1000) * χ₀) ≤ (l : ℝ) :=
      (Nat.le_ceil _).trans ((by push_cast; linarith : (_ : ℝ) ≤ ((_ + 1 : ℕ) : ℝ)).trans (Nat.cast_le.mpr h1))
    rw [div_le_iff₀ (by linarith only [hχ₀])] at hlog1
    have hex_ge : B_hom ≤ Real.exp ((197 / 1000) * χ₀ * (l : ℝ)) :=
      (le_max_right 1 B_hom).trans (by
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B_hom))]
        exact Real.exp_le_exp.mpr (by linarith only [hlog1]))
    have hmul := mul_le_mul_of_nonneg_right hex_ge (Real.exp_nonneg (-(197 / 1000) * χ₀ * (l : ℝ)))
    rw [← Real.exp_add, show (197 / 1000) * χ₀ * (l : ℝ) + -(197 / 1000) * χ₀ * (l : ℝ) = 0 by ring,
      Real.exp_zero] at hmul
    dsimp only [B_hom] at hmul; linarith only [hmul]
  have hCh_exp : ∀ l ≥ i_ref, (18 * C_h) * Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) ≤ 1 := fun l hl => by
    have h1 : ⌈Real.log (max 1 (18 * C_h)) / ((197 / 1000) * χ₀)⌉₊ + 1 ≤ l :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hl
    have hlog1 : Real.log (max 1 (18 * C_h)) / ((197 / 1000) * χ₀) ≤ (l : ℝ) :=
      (Nat.le_ceil _).trans ((by push_cast; linarith : (_ : ℝ) ≤ ((_ + 1 : ℕ) : ℝ)).trans (Nat.cast_le.mpr h1))
    rw [div_le_iff₀ (by linarith only [hχ₀])] at hlog1
    have hex_ge : 18 * C_h ≤ Real.exp ((197 / 1000) * χ₀ * (l : ℝ)) :=
      (le_max_right 1 (18 * C_h)).trans (by
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 (18 * C_h)))]
        exact Real.exp_le_exp.mpr (by linarith only [hlog1]))
    have hmul := mul_le_mul_of_nonneg_right hex_ge (Real.exp_nonneg (-(197 / 1000) * χ₀ * (l : ℝ)))
    rw [← Real.exp_add, show (197 / 1000) * χ₀ * (l : ℝ) + -(197 / 1000) * χ₀ * (l : ℝ) = 0 by ring,
      Real.exp_zero] at hmul
    exact hmul
  let η_h := ((2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (i_ref : ℝ))) ^ 2
  let r_h := headRadius K_B (A_hi * d_max) i_ref η_h
  have hηh_pos : 0 < η_h := by dsimp [η_h]; positivity
  obtain ⟨hrh_pos, hrh_half⟩ := headRadius_pos (K_max := A_hi * d_max) hKB (by positivity) i_ref hηh_pos
  change 0 < r_h at hrh_pos; change r_h ≤ 1 / 2 at hrh_half
  let r_0 : ℝ := min (r_h / 8) (min (1 / 2) ((4 * (B_max + 1))⁻¹))
  have hr0_pos : 0 < r_0 := lt_min (by positivity) (lt_min (by norm_num) (inv_pos.mpr (by linarith only [hBmax])))
  have hr0_half : r_0 ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr0_head8 : 8 * r_0 ≤ r_h := by
    have h1 : r_0 ≤ r_h / 8 := min_le_left _ _; linarith only [h1]
  have hr0_head4 : 4 * r_0 ≤ r_h := by linarith only [hr0_head8, hr0_pos]
  have h4Br0 : 4 * (B_max + 1) * r_0 ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by linarith only [hBmax])).trans_eq
      (mul_inv_cancel₀ (by linarith only [hBmax]))
  let M_pull := pullbackLipConst (A_hi * d_max) i_ref
  let M_im := pullbackImBound (A_hi * d_max) i_ref
  let M_ch := compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_h)
  let M_Uh := K_B * (4 + A_hi * d_max * Real.exp M_im) * M_ch ^ 2
  let M_head := 16 * (1 + ∑ k ∈ Finset.range 5, (10 * r_h / r_h) ^ k) * M_Uh
  let η_t := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
  let M_ct := compBoundConst K_B (K_f + 90 * C_q) η_t
  let M_Ut := K_B * (4 + A_hi * d_max * Real.exp 1) * M_ct ^ 2
  let M_tail := 16 * (200 * M_Ut)
  let M_γ := M_pull
  let M_G := (i_ref : ℝ) * M_head + M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹
  have hMγ_nn : 0 ≤ M_γ := le_trans zero_le_one (pullbackLipConst_ge_one (by positivity) i_ref)
  have hMch_nn : 0 ≤ M_ch := compBoundConst_nonneg (by linarith only [hKB]) (by positivity) (by positivity)
  have hMhead_nn : 0 ≤ M_head := by
    have : 0 ≤ ∑ k ∈ Finset.range 5, (10 * r_h / r_h) ^ k := Finset.sum_nonneg fun k _ => pow_nonneg (by positivity) k
    dsimp [M_head, M_Uh]; positivity
  have hMct_nn : 0 ≤ M_ct := compBoundConst_nonneg (by linarith only [hKB]) (by positivity) (by dsimp [η_t]; positivity)
  have hMtail_nn : 0 ≤ M_tail := by dsimp [M_tail, M_Ut]; positivity
  have hq1994 : Real.exp (-(1994 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])
  have hq961 : Real.exp (-(961 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])
  have hMG_nn : 0 ≤ M_G := add_nonneg (by positivity) (mul_nonneg hMtail_nn (inv_pos.mpr (sub_pos.mpr hq1994)).le)
  -- Two-curve constants
  let L_cut : ℝ := max 1 (((i_ref + 2 : ℝ) * χ₀) / (93 / 100))
  let d_cut : ℝ := Real.exp (-L_cut)
  have hdcut_pos : 0 < d_cut := Real.exp_pos _
  have hdcut_le1 : d_cut ≤ 1 := by
    have hL1 : (1 : ℝ) ≤ L_cut := le_max_left _ _
    exact Real.exp_le_one_iff.mpr (by linarith only [hL1])
  let C_DZ := repDZConst K_f1 A_hi d_max χ₀ C_q C_w2 C_Y C_w0
  let C_trig_s := binCTrig 1 K'_f A_hi d_max χ₀ * (1 + C_Y + C_w0)
  have hCDZ_nn : 0 ≤ C_DZ := by
    have hCT := (by dsimp [binCT]; positivity : 0 ≤ binCT 1 K'_f)
    have hC3_1 := binC3_nonneg hχ₀ le_rfl hKf1 hAhi hd1 hCq
    have hC3_2 := binC3_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq'
    have hInh := binCDZ3Inhom_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq' hCw2
    have hCDY := (binCDY_pos hχ₀ le_rfl hKf' hAhi hd1).le
    have hq939 : Real.exp (-(939 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])
    have hinv := (inv_pos.mpr (sub_pos.mpr hq939)).le
    have h1 := (by linarith only [hCY, hCw0] : 0 ≤ 1 + C_Y + C_w0)
    have hCDw2_nn' := hCDw2_nn; have hCh_nn' := hCh_nn
    dsimp only [C_DZ, repDZConst]
    have hBt : 0 ≤ (2 * C_h ^ 2 * K_f1 + 6 * C_h * C_w2 + 8 * binC3 1 K_f1 A_hi d_max χ₀ C_q +
        binC3 1 K'_f A_hi d_max χ₀ C'_q) * Real.exp ((1100 / 1000) * χ₀) := by positivity
    have hBi : 0 ≤ binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 * (1 + C_Y + C_w0) *
        (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹ := by positivity
    nlinarith only [hCDY, h1, hCDw2_nn', hCT, hBt, hBi]
  have hCtrig_nn : 0 ≤ C_trig_s := mul_nonneg (binCTrig_pos hχ₀ le_rfl hKf' hAhi hd1).le (by linarith only [hCY, hCw0])
  let C_dΓ := M_pull * (2 * (5 + A_hi * d_max) ^ i_ref * (d_max + 1) +
    C_DZ * Real.exp ((830 / 1000) * χ₀ * (i_ref : ℝ)))
  let M_ch2 := compBoundConst K_B (20 * M_pull) ((1 / 8 : ℝ) * η_h)
  let L_ch2 := compLipConst K_B (20 * M_pull) (10 * C_dΓ) ((1 / 8 : ℝ) * η_h)
  let C_Uh := shearBilinLipConst K_B (A_hi * d_max) d_max M_ch2 L_ch2
    (Real.exp M_im) (Real.exp M_im * C_dΓ)
  let C_head := 16 * (1 + ∑ k ∈ Finset.range 5, (10 * (r_h / 4) / (r_h / 2)) ^ k) * C_Uh
  let M_v0 := 2 * (K_f + 90 * C_q)
  let C_dv0 := 10 * C_DZ * Real.exp ((830 / 1000) * χ₀)
  let η_0 := (1 / 8 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
  let M_c0 := compBoundConst K_B M_v0 η_0
  let L_c0 := compLipConst K_B M_v0 C_dv0 η_0
  let C_dcos0 := Real.exp 1 * (C_trig_s + 2 * C_DZ)
  let C_ΔU0 := shearBilinLipConst K_B (A_hi * d_max) d_max M_c0 L_c0 (Real.exp 1) C_dcos0
  let C_mid := 16 * (5000 * C_ΔU0 * (2 / 3 : ℝ) ^ 5)
  let C_far := 2 * M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ * Real.exp ((1100 / 1000) * χ₀)
  let L_γ := max C_dΓ (2 * M_γ / d_cut + 1)
  let L_G := max ((i_ref : ℝ) * C_head + C_mid * (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹ + C_far)
    (2 * M_G / d_cut)
  have hLγ_nn : 0 ≤ L_γ := le_trans (by positivity) (le_max_right _ _)
  have hLG_nn : 0 ≤ L_G := le_trans (by positivity) (le_max_right _ _)
  -- Helper unpacking single-curve uniform bin data (`Z_1`, `w2_step`, `w2_late`, `w2_all`)
  have hpack : ∀ (z_lift E Y : ℝ × ℝ) (χ : ℝ)
      (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
      (hbr : (B_orth a).det * det2 E Y = 1)
      (hEY : ∀ l : ℕ,
        norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift l) E) ≤
          K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
        norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift l) Y) ≤
          K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))),
      let D := mkRegularOrbitData hA (by rw [det_B_orth]; exact ha) rfl hreg hbr
      let w2 : ℕ → ℝ × ℝ := fun l =>
        ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D.Γ (l : ℤ) s).1) 0,
         (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D.Γ (l : ℤ) s).2) 0)
      (∀ l : ℕ, w2 (l + 1) =
        matApp (sineDerivMat (fun k => A * c_seq k) (l : ℤ) (sineOrbit (fun k => A * c_seq k) z_lift l)) (w2 l) +
        (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun k => A * c_seq k) z_lift l).1 *
          ((matApp (sineDerivProd (fun k => A * c_seq k) z_lift l) Y).1) ^ 2, 0)) ∧
      (∀ l ≥ i_cut, norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) ∧
      (∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) ∧
      (∀ i ≥ i_cut, ∀ l ≥ i, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
        let Z_l := D.Γ_C (l : ℤ) w - toC2 (sineOrbit (fun k => A * c_seq k) z_lift l)
        ‖Z_l‖ ≤ 1 ∧ ‖Z_l‖ ≤ 2 * K_f * ‖w‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
        ‖Z_l - w • toC2 (matApp (sineDerivProd (fun k => A * c_seq k) z_lift l) Y)‖ ≤
          C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ))) := by
    intro z_lift E Y χ hreg hbr hEY D w2
    have hχ_lo : (999 / 1000) * χ₀ ≤ χ :=
      regular_exponent_ge_of_decay hKf rfl hreg (fun n => (hEY n).2)
    obtain ⟨hZ_ub, _⟩ := uniform_bin_single_curve (z := (i₀, radianLiftProj z_lift))
      hA hA_hi (by rw [det_B_orth]; exact ha) hBdet hχ₀ hχ_lo hKB hKf hAhi hd1
      (by norm_num : (0 : ℝ) < 10) (fun _ => abs_entry_le_schedEntryMax d _) rfl hreg hbr
      (fun n => (hEY n).1) (fun n => (hEY n).2)
    let K_s : ℤ → ℝ := fun k => A * c_seq k
    have hKm1 : 1 ≤ max (A_hi * d_max) K_f := le_trans hKf (le_max_right _ _)
    have hK_bd : ∀ l : ℕ, |K_s (l : ℤ)| ≤ max (A_hi * d_max) K_f := fun l =>
      le_trans (by dsimp [K_s]; rw [abs_mul, abs_of_pos hA]
                   exact mul_le_mul hA_hi (hc_bd l) (abs_nonneg _) (by linarith only [hAhi]))
        (le_max_left _ _)
    have hR_ge1 : ∀ l : ℕ, 1 ≤ Real.exp ((800 / 1000) * χ₀ * (l : ℝ)) := fun l =>
      Real.one_le_exp (mul_nonneg (by positivity) (Nat.cast_nonneg l))
    let Z_c : ℕ → ℂ → ℂ × ℂ := fun l w => D.Γ_C (l : ℤ) w - toC2 (sineOrbit K_s z_lift l)
    have hw2_p := second_jet_step_and_bound (K_seq := K_s) (z₀ := z_lift)
      (Y := Y) (Γ_r := fun l => D.Γ (l : ℤ)) (Z_c := Z_c) (i_cut := i_cut)
      hχ₀ hKm1 hCq hK_bd
      (fun l => (hEY l).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
      (fun l => ((D.differentiable_Γ_C (l : ℤ)).sub (differentiable_const _)).differentiableOn)
      (fun l s _ => by dsimp [Z_c]; rw [← D.toC2_Γ]; abel_nf)
      (fun l => by change re2 (D.Γ_C (l : ℤ) 0) = _; rw [(D.Γ_C_zero_at_nat l).1, re2_toC2]; rfl)
      (fun l => by
        rw [D.deriv_Γ_eq_re2 (l : ℤ) 0, Complex.ofReal_zero, (D.Γ_C_zero_at_nat l).2, re2_toC2]; rfl)
      (fun l s => by rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega]; exact D.Γ_transport (l : ℤ) s)
      (fun l hl w hw => by
        have hw4 : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (l : ℝ))) := by
          rw [mem_ball, dist_zero_right] at hw ⊢; linarith [hR_ge1 l]
        have hq := (hZ_ub l hl l le_rfl w hw4).2.2.1
        have hw1 : ‖w‖ ≤ 1 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hw)
        have hw2_1 : ‖w‖ ^ 2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg w) hw1 2).trans_eq (one_pow 2)
        exact (hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2_1 hCq)
          (Real.exp_nonneg _))).trans_eq (by ring))
    have hw2_all := w2_all_bound hχ₀ hKm1 hKf hCq hK_bd (fun l => (hEY l).2) hw2_p.1 hw2_p.2.1
    exact ⟨hw2_p.1, hw2_p.2.1, hw2_all, fun i hi l hl w hw =>
      let ⟨h1, h2, h3, _⟩ := hZ_ub i hi l hl w hw; ⟨h1, h2, h3⟩⟩
  refine ⟨r_0, M_γ, M_G, L_γ, L_G, hr0_pos, hr0_half, h4Br0, hMγ_nn, hMG_nn, hLγ_nn, hLG_nn, ?_, ?_⟩
  -- 1. Single-curve conclusions
  · intro z_lift E Y χ hreg hbr C hEY b hb D
    have hbr0 : |b| * r_0 ≤ 1 / 2 := by
      have hb1 : |b| ≤ B_max + 1 := by linarith only [hb]
      have := mul_le_mul_of_nonneg_right hb1 hr0_pos.le
      linarith only [this, h4Br0]
    obtain ⟨_, _, _, hZ_ub⟩ := hpack z_lift E Y χ hreg hbr hEY
    have hs := proj_single_curve_holo_and_far_tail D ha hχ₀ hKf hAhi hd1 hCq hc_bd hA.le hA_hi
      rfl rfl (fun n => (hEY n).1) (fun n => (hEY n).2) hiref_cut hiref_sh hR3
      (fun j hj w hw => let h := hZ_ub j hj j le_rfl w hw; ⟨h.1, h.2.2⟩)
      hr0_pos hr0_half hr0_head4 hbr0
    refine ⟨hs.1, hs.2.2.2.2.1, fun ζ hζ => ⟨hs.2.1 ζ hζ, hs.2.2.2.2.2.1 ζ hζ⟩, fun s hs_ioo => ?_⟩
    have hC_eq : C.Γ 0 = D.Γ 0 := by
      funext t
      exact canonicalCurve_unique hA (by rw [det_B_orth]; exact ha)
        rfl hreg hbr C (mkCanonicalCurve hA (by rw [det_B_orth]; exact ha) rfl hreg hbr) 0 t
    refine ⟨?_, projShearSeriesC_real hA ha rfl hreg hbr C b s⟩
    rw [projParam_ofReal, ← D.toC2_Γ 0, hC_eq]
  -- 2. Two-curve conclusions
  · intro z_lift E Y χ hreg hbr C hEY b hb z_lift' E' Y' χ' hreg' hbr' C' hEY' b' hb'
      Δ_scale hΔ_pos hz_lip hY_lip hw0_lip D D' ζ hζ
    have hbr0 : |b| * r_0 ≤ 1 / 2 := by
      have hb1 : |b| ≤ B_max + 1 := by linarith only [hb]
      have := mul_le_mul_of_nonneg_right hb1 hr0_pos.le; linarith only [this, h4Br0]
    have hbr0' : |b'| * r_0 ≤ 1 / 2 := by
      have hb1 : |b'| ≤ B_max + 1 := by linarith only [hb']
      have := mul_le_mul_of_nonneg_right hb1 hr0_pos.le; linarith only [this, h4Br0]
    obtain ⟨hw2_step, hw2_late, hw2_all, hZ_ub⟩ := hpack z_lift E Y χ hreg hbr hEY
    obtain ⟨hw2'_step, hw2'_late, hw2'_all, hZ'_ub⟩ := hpack z_lift' E' Y' χ' hreg' hbr' hEY'
    have hs := proj_single_curve_holo_and_far_tail D ha hχ₀ hKf hAhi hd1 hCq hc_bd hA.le hA_hi
      rfl rfl (fun n => (hEY n).1) (fun n => (hEY n).2) hiref_cut hiref_sh hR3
      (fun j hj w hw => let h := hZ_ub j hj j le_rfl w hw; ⟨h.1, h.2.2⟩)
      hr0_pos hr0_half hr0_head4 hbr0
    have hs' := proj_single_curve_holo_and_far_tail D' ha hχ₀ hKf hAhi hd1 hCq hc_bd hA.le hA_hi
      rfl rfl (fun n => (hEY' n).1) (fun n => (hEY' n).2) hiref_cut hiref_sh hR3
      (fun j hj w hw => let h := hZ'_ub j hj j le_rfl w hw; ⟨h.1, h.2.2⟩)
      hr0_pos hr0_half hr0_head4 hbr0'
    by_cases hsmall : Δ_scale ≤ d_cut
    · -- Small scale `Δ_scale ≤ d_cut`: use `reparam_Z_diff_at_index_scale` + head/middle/far-tail split
      have hΔ_le1 : Δ_scale ≤ 1 := hsmall.trans hdcut_le1
      let E_1 : ℝ × ℝ := a • E
      let E'_1 : ℝ × ℝ := a • E'
      have hbr1 : (1 : ℝ) * det2 E_1 Y = 1 := by
        rw [one_mul]; dsimp [E_1, det2]; rw [det_B_orth] at hbr; dsimp [det2] at hbr; linarith only [hbr]
      have hbr1' : (1 : ℝ) * det2 E'_1 Y' = 1 := by
        rw [one_mul]; dsimp [E'_1, det2]; rw [det_B_orth] at hbr'; dsimp [det2] at hbr'; linarith only [hbr']
      have hEY1 : ∀ l : ℕ,
          norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_lift l) E_1) ≤
            K_f1 * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
          norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_lift l) Y) ≤
            K_f1 * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := fun l => by
        refine ⟨?_, (hEY l).2.trans (mul_le_mul_of_nonneg_right hKf_le1 (Real.exp_nonneg _))⟩
        have hsm : matApp (sineDerivProd (fun k => A * c_seq k) z_lift l) E_1 =
            a • matApp (sineDerivProd (fun k => A * c_seq k) z_lift l) E := by
          dsimp [E_1, matApp]; ext <;> ring
        rw [hsm, norm2_smul]
        exact (mul_le_mul (le_max_right 1 |a|) (hEY l).1 (Real.sqrt_nonneg _)
          (le_trans zero_le_one (le_max_left 1 |a|))).trans_eq (by dsimp [K_f1]; ring)
      have hEY1' : ∀ l : ℕ,
          norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_lift' l) E'_1) ≤
            K_f1 * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
          norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_lift' l) Y') ≤
            K_f1 * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) := fun l => by
        refine ⟨?_, (hEY' l).2.trans (mul_le_mul_of_nonneg_right hKf_le1 (Real.exp_nonneg _))⟩
        have hsm : matApp (sineDerivProd (fun k => A * c_seq k) z_lift' l) E'_1 =
            a • matApp (sineDerivProd (fun k => A * c_seq k) z_lift' l) E' := by
          dsimp [E'_1, matApp]; ext <;> ring
        rw [hsm, norm2_smul]
        exact (mul_le_mul (le_max_right 1 |a|) (hEY' l).1 (Real.sqrt_nonneg _)
          (le_trans zero_le_one (le_max_left 1 |a|))).trans_eq (by dsimp [K_f1]; ring)
      have hC_eq : C.Γ 0 = D.Γ 0 := by
        funext t
        exact canonicalCurve_unique hA (by rw [det_B_orth]; exact ha)
          rfl hreg hbr C (mkCanonicalCurve hA (by rw [det_B_orth]; exact ha) rfl hreg hbr) 0 t
      have hC'_eq : C'.Γ 0 = D'.Γ 0 := by
        funext t
        exact canonicalCurve_unique hA (by rw [det_B_orth]; exact ha)
          rfl hreg' hbr' C' (mkCanonicalCurve hA (by rw [det_B_orth]; exact ha) rfl hreg' hbr') 0 t
      have hw0_lip_D : norm2
          ((((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D'.Γ 0 s).1) 0,
              (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D'.Γ 0 s).2) 0) + (b' - b) • Y') -
           ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D.Γ 0 s).1) 0,
              (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (D.Γ 0 s).2) 0)) ≤ C_w0 * Δ_scale := by
        rwa [← hC_eq, ← hC'_eq]
      have hrel := (rel_proj_param_exp_bound_scale hχ₀ hKf' hAhi hd1 hCw2 hCY hCw0 hΔ_pos.le
        hc_bd hA hA_hi hbr1 hbr1'
        (fun l => (hEY1 l).1.trans (mul_le_mul_of_nonneg_right (by dsimp [K'_f]; linarith only [hKf1]) (Real.exp_nonneg _)))
        (fun l => (hEY1 l).2.trans (mul_le_mul_of_nonneg_right (by dsimp [K'_f]; linarith only [hKf1]) (Real.exp_nonneg _)))
        (fun l => (hEY1' l).1.trans (mul_le_mul_of_nonneg_right (by dsimp [K'_f]; linarith only [hKf1]) (Real.exp_nonneg _)))
        (fun l => (hEY1' l).2.trans (mul_le_mul_of_nonneg_right (by dsimp [K'_f]; linarith only [hKf1]) (Real.exp_nonneg _)))
        hw2_step hw2'_step hw2_all hw2'_all hz_lip hY_lip hw0_lip_D).2.2 hΔ_pos hΔ_le1
      let n : ℕ := ⌊(93 / 100 : ℝ) * Real.log (1 / Δ_scale) / χ₀⌋₊
      obtain ⟨hterm_n, hh_exp⟩ := hrel
      have hlog_ge : L_cut ≤ Real.log (1 / Δ_scale) := by
        have h1 : Real.exp L_cut ≤ 1 / Δ_scale := by
          rw [le_div_iff₀ hΔ_pos, mul_comm, ← le_div_iff₀ (Real.exp_pos L_cut), one_div, ← Real.exp_neg]
          exact hsmall
        exact (Real.log_exp L_cut).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
      have hiref_n : i_ref + 1 ≤ n := by
        have h1 : ((i_ref + 2 : ℝ) * χ₀) / (93 / 100) ≤ Real.log (1 / Δ_scale) :=
          (le_max_right _ _).trans hlog_ge
        rw [div_le_iff₀ (by norm_num)] at h1
        have h2 : (i_ref + 2 : ℝ) ≤ (93 / 100 : ℝ) * Real.log (1 / Δ_scale) / χ₀ := by
          rw [le_div_iff₀ hχ₀]; linarith only [h1]
        have h3 : (i_ref + 1 : ℕ) ≤ n := Nat.le_floor (by push_cast; linarith only [h2])
        exact h3
      have hiref_le_n : i_ref ≤ n := le_trans (Nat.le_succ i_ref) hiref_n
      have hh_disk_all : ∀ j, i_ref ≤ j → j ≤ n →
          |b' - b| * ((5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))) ≤ 1 / 6 := fun j hj1 hj2 => by
        have h1 := hh_exp j hj2
        have h2 := hCh_exp j hj1
        have hex : Real.exp (-(997 / 1000) * χ₀ * (j : ℝ)) *
            Real.exp ((800 / 1000) * χ₀ * (j : ℝ)) = Real.exp (-(197 / 1000) * χ₀ * (j : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc |b' - b| * ((5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (j : ℝ)))
            ≤ (C_h * Real.exp (-(997 / 1000) * χ₀ * (j : ℝ))) *
                ((5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (5 / 2 : ℝ) * C_h * Real.exp (-(197 / 1000) * χ₀ * (j : ℝ)) := by rw [← hex]; ring
          _ ≤ (1 / 6 : ℝ) * ((18 * C_h) * Real.exp (-(197 / 1000) * χ₀ * (j : ℝ))) := by
              have : 0 ≤ C_h * Real.exp (-(197 / 1000) * χ₀ * (j : ℝ)) := by positivity
              linarith only [this]
          _ ≤ 1 / 6 := by linarith only [h2]
      have hZ_rep_all : ∀ j, i_ref ≤ j → j ≤ n →
          ∀ w ∈ ball (0 : ℂ) ((5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
            ‖(D'.Γ_C (j : ℤ) (projParam (b' - b) w) - toC2 (sineOrbit D'.K_seq D'.z₀ j)) -
              (D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j))‖ ≤
            C_DZ * Δ_scale * Real.exp ((830 / 1000) * χ₀ * (j : ℝ)) := fun j hj1 hj2 =>
        reparam_Z_diff_at_index_scale D D' hχ₀ hKf1 hAhi hd1 hCq hCw2 hCY hCw0 hΔ_pos.le
          hc_bd hA hA_hi (le_trans hiref_cut hj1) hj2 rfl rfl hbr1 hbr1' hEY1 hEY1'
          hw2_step hw2'_step hw2_late hw2'_late hw2_all hw2'_all
          (fun i hi l hl u hu => let h := hZ_ub i hi l hl u hu
            ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by linarith only [hKf_le1]) (norm_nonneg u)) (Real.exp_nonneg _)), h.2.2⟩)
          (fun i hi l hl u hu => let h := hZ'_ub i hi l hl u hu
            ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by linarith only [hKf_le1]) (norm_nonneg u)) (Real.exp_nonneg _)), h.2.2⟩)
          hz_lip hY_lip hw0_lip_D (hh_disk_all j hj1 hj2) hterm_n hh_exp
          (fun l hl => hhom_half l (le_trans hj1 hl))
      have hh_18 : |b' - b| * 3 ≤ 1 / 6 := by
        have h1 := hh_disk_all i_ref le_rfl hiref_le_n
        have h2 : (3 : ℝ) ≤ (5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) := by
          linarith only [hR3]
        exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans h1
      have hhead_d := proj_head_curve_and_shear_diff D D' ha hχ₀ hKf hAhi hd1 hCDZ_nn hΔ_pos.le
        hc_bd hA.le hA_hi rfl rfl rfl rfl (fun l => (hEY l).1) (fun l => (hEY' l).1) hR3
        (fun w hw => (hZ_ub i_ref hiref_cut i_ref le_rfl w hw).1)
        (fun w hw => (hZ'_ub i_ref hiref_cut i_ref le_rfl w hw).1) hz_lip
        (fun w hw => hZ_rep_all i_ref le_rfl hiref_le_n w
          (ball_subset_ball (by linarith only [hR3]) hw))
        hr0_pos hr0_half hr0_head8 hbr0 hh_18
      -- Assemble `L_γ` and `L_G`
      refine ⟨(hhead_d.1 ζ hζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ_pos.le), ?_⟩
      -- Split `projShearSeriesC` at `n`: head `[0, i_ref)`, middle `[i_ref, n)`, far tail `[n, ∞)`
      have hsum_D : Summable (fun i : ℕ => projShearTerm (B_orth a) D b i ζ) := by
        have hq : Real.exp (-(1994 / 1000) * χ₀) < 1 := hq1994
        have hdom : Summable (fun i : ℕ => (if i < i_ref then M_head else 0) +
            M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))) :=
          (summable_of_ne_finset_zero (s := Finset.range i_ref) fun i hi =>
            ite_eq_right_iff.mpr fun h => False.elim (hi (Finset.mem_range.mpr h))).add
            (((summable_geometric_of_lt_one (Real.exp_nonneg _) hq).mul_left M_tail).congr fun i => by
              rw [← Real.exp_natCast_mul]; congr 2; ring)
        exact Summable.of_norm_bounded (g := fun i => (if i < i_ref then M_head else 0) +
            M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))) hdom fun i => by
          by_cases hi : i < i_ref
          · rw [ite_eq_left_iff.mpr fun h => False.elim (h hi)]
            linarith [(hs.2.2.1 i hi).2 ζ hζ, mul_nonneg hMtail_nn (Real.exp_nonneg (-(1994 / 1000) * χ₀ * (i : ℝ)))]
          · rw [ite_eq_right_iff.mpr fun h => False.elim (hi h), zero_add]
            exact (hs.2.2.2.1 i (not_lt.mp hi)).2 ζ hζ
      have hsum_D' : Summable (fun i : ℕ => projShearTerm (B_orth a) D' b' i ζ) := by
        have hq : Real.exp (-(1994 / 1000) * χ₀) < 1 := hq1994
        have hdom : Summable (fun i : ℕ => (if i < i_ref then M_head else 0) +
            M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))) :=
          (summable_of_ne_finset_zero (s := Finset.range i_ref) fun i hi =>
            ite_eq_right_iff.mpr fun h => False.elim (hi (Finset.mem_range.mpr h))).add
            (((summable_geometric_of_lt_one (Real.exp_nonneg _) hq).mul_left M_tail).congr fun i => by
              rw [← Real.exp_natCast_mul]; congr 2; ring)
        exact Summable.of_norm_bounded (g := fun i => (if i < i_ref then M_head else 0) +
            M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))) hdom fun i => by
          by_cases hi : i < i_ref
          · rw [ite_eq_left_iff.mpr fun h => False.elim (h hi)]
            linarith [(hs'.2.2.1 i hi).2 ζ hζ, mul_nonneg hMtail_nn (Real.exp_nonneg (-(1994 / 1000) * χ₀ * (i : ℝ)))]
          · rw [ite_eq_right_iff.mpr fun h => False.elim (hi h), zero_add]
            exact (hs'.2.2.2.1 i (not_lt.mp hi)).2 ζ hζ
      rw [projShearSeriesC_eq_tsum, projShearSeriesC_eq_tsum,
        ← hsum_D'.sum_add_tsum_nat_add n, ← hsum_D.sum_add_tsum_nat_add n,
        show (∑ i ∈ Finset.range n, projShearTerm (B_orth a) D' b' i ζ +
              ∑' k, projShearTerm (B_orth a) D' b' (k + n) ζ) -
            (∑ i ∈ Finset.range n, projShearTerm (B_orth a) D b i ζ +
              ∑' k, projShearTerm (B_orth a) D b (k + n) ζ) =
          (∑ i ∈ Finset.range i_ref, (projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ)) +
          (∑ i ∈ Finset.Ico i_ref n, (projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ)) +
          ((∑' k, projShearTerm (B_orth a) D' b' (n + k) ζ) -
            (∑' k, projShearTerm (B_orth a) D b (n + k) ζ)) by
          have h1 := (Finset.sum_range_add_sum_Ico
            (fun i => projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ) hiref_le_n).trans
            (Finset.sum_sub_distrib _ _)
          simp only [add_comm _ n]
          linear_combination -h1]
      have h1_head : ‖∑ i ∈ Finset.range i_ref,
          (projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ)‖ ≤
          ((i_ref : ℝ) * C_head) * Δ_scale := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi =>
          hhead_d.2 i (Finset.mem_range.mp hi) ζ hζ).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have h2_mid : ‖∑ i ∈ Finset.Ico i_ref n,
          (projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ)‖ ≤
          (C_mid * (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹) * Δ_scale := by
        have hΔ1_fwd : |A - A| + norm2 (z_lift' - z_lift) + norm2 (Y' - Y) ≤
            (1 + C_Y + C_w0) * Δ_scale := by
          rw [sub_self, abs_zero, zero_add]
          have hcw : 0 ≤ C_w0 * Δ_scale := mul_nonneg hCw0 hΔ_pos.le
          linarith only [hz_lip, hY_lip, hcw]
        have htrig_all := fun i => (two_curve_Y_diff_bound hχ₀ (K_B := 1) le_rfl hKf' hAhi hd1
          hc_bd hA hA_hi hA.le hA_hi one_ne_zero (by norm_num) hbr1
          (fun l => (hEY1 l).1.trans (mul_le_mul_of_nonneg_right (by dsimp [K'_f]; linarith only [hKf1]) (Real.exp_nonneg _)))
          (fun l => (hEY1 l).2.trans (mul_le_mul_of_nonneg_right (by dsimp [K'_f]; linarith only [hKf1]) (Real.exp_nonneg _)))
          (fun l => (hEY1' l).2.trans (mul_le_mul_of_nonneg_right (by dsimp [K'_f]; linarith only [hKf1]) (Real.exp_nonneg _)))
          hΔ1_fwd i).1
        have hterm_le : ∀ i ∈ Finset.Ico i_ref n,
            ‖projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ‖ ≤
              (C_mid * Δ_scale) * (Real.exp (-(961 / 1000) * χ₀)) ^ i := fun i hi => by
          obtain ⟨hi_ge, hi_lt⟩ := Finset.mem_Ico.mp hi
          have hmid := proj_middle_term_diff_bound D D' ha hχ₀ hKf hAhi hd1 hCq hCDZ_nn hCtrig_nn
            hΔ_pos.le hc_bd hA.le hA_hi rfl rfl rfl rfl
            (fun l => (hEY l).1) (fun l => (hEY l).2) (fun l => (hEY' l).1) (fun l => (hEY' l).2)
            hiref_cut hi_ge hiref_sh hR3
            (fun j hj w hw => let h := hZ_ub j hj j le_rfl w hw; ⟨h.1, h.2.2⟩)
            (fun j hj w hw => let h := hZ'_ub j hj j le_rfl w hw; ⟨h.1, h.2.2⟩)
            (fun j hj1 hj2 => hZ_rep_all j (le_trans hi_ge hj1) (by omega))
            (by exact (htrig_all i).trans_eq (by dsimp [C_trig_s]; ring))
            hr0_pos hr0_half hbr0 (hh_disk_all i hi_ge (le_of_lt hi_lt)) ζ hζ
          exact hmid.trans_eq (by rw [← Real.exp_natCast_mul]; congr 2; ring)
        have hgeom := Summable.sum_le_tsum (Finset.Ico i_ref n)
          (fun i _ => pow_nonneg (Real.exp_nonneg _) i)
          (summable_geometric_of_lt_one (Real.exp_nonneg _) hq961)
        rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) hq961] at hgeom
        have hCmid_nn : 0 ≤ C_mid := by
          have hMv0_nn : 0 ≤ M_v0 := by dsimp only [M_v0]; positivity
          have hη0_pos : 0 < η_0 := by dsimp only [η_0]; positivity
          have hCdv0_nn : 0 ≤ C_dv0 := by dsimp only [C_dv0]; positivity
          have hCdcos0_nn : 0 ≤ C_dcos0 := by dsimp only [C_dcos0]; positivity
          have hMc : 0 ≤ M_c0 := compBoundConst_nonneg (by linarith only [hKB]) hMv0_nn hη0_pos
          have hLc : 0 ≤ L_c0 := compLipConst_nonneg (by linarith only [hKB]) hMv0_nn hCdv0_nn hη0_pos
          have hsh : 0 ≤ C_ΔU0 := shearBilinLipConst_nonneg (by linarith only [hKB]) (by positivity)
            (by linarith only [hd1]) hMc hLc (Real.exp_nonneg 1) hCdcos0_nn
          dsimp only [C_mid]; positivity
        calc ‖∑ i ∈ Finset.Ico i_ref n, (projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ)‖
            ≤ ∑ i ∈ Finset.Ico i_ref n, (C_mid * Δ_scale) * (Real.exp (-(961 / 1000) * χ₀)) ^ i :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
          _ = (C_mid * Δ_scale) * ∑ i ∈ Finset.Ico i_ref n, (Real.exp (-(961 / 1000) * χ₀)) ^ i := by
              rw [Finset.mul_sum]
          _ ≤ (C_mid * Δ_scale) * (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹ :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = _ := by ring
      have h3_far : ‖(∑' k, projShearTerm (B_orth a) D' b' (n + k) ζ) -
          (∑' k, projShearTerm (B_orth a) D b (n + k) ζ)‖ ≤ C_far * Δ_scale := by
        have hf1 := hs.2.2.2.2.2.2 n hiref_le_n ζ hζ
        have hf2 := hs'.2.2.2.2.2.2 n hiref_le_n ζ hζ
        have hex_n : Real.exp (-(1994 / 1000) * χ₀ * (n : ℝ)) ≤
            Real.exp ((1100 / 1000) * χ₀) * Δ_scale :=
          (Real.exp_le_exp.mpr (by
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith only [hχ₀, hn_nn])).trans hterm_n
        refine (norm_sub_le _ _).trans ((add_le_add hf2 hf1).trans ?_)
        have hfac_nn : 0 ≤ 2 * M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ :=
          mul_nonneg (mul_nonneg zero_le_two hMtail_nn) (inv_pos.mpr (sub_pos.mpr hq1994)).le
        calc M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ * Real.exp (-(1994 / 1000) * χ₀ * (n : ℝ)) +
              M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ * Real.exp (-(1994 / 1000) * χ₀ * (n : ℝ))
            = (2 * M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹) *
                Real.exp (-(1994 / 1000) * χ₀ * (n : ℝ)) := by ring
          _ ≤ (2 * M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹) *
                (Real.exp ((1100 / 1000) * χ₀) * Δ_scale) := mul_le_mul_of_nonneg_left hex_n hfac_nn
          _ = C_far * Δ_scale := by dsimp [C_far]; ring
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h1_head h2_mid)) h3_far)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ_pos.le))
    · -- Large scale `d_cut < Δ_scale`: trivial single-curve triangle inequality
      have hd_gt : d_cut ≤ Δ_scale := le_of_lt (not_le.mp hsmall)
      have h1 : 1 ≤ Δ_scale / d_cut := (one_le_div hdcut_pos).mpr hd_gt
      constructor
      · have hsplit : D'.Γ_C 0 (projParam b' ζ) - D.Γ_C 0 (projParam b ζ) =
            (D'.Γ_C 0 (projParam b' ζ) - toC2 z_lift') - (D.Γ_C 0 (projParam b ζ) - toC2 z_lift) +
            (toC2 z_lift' - toC2 z_lift) := by abel
        rw [hsplit]
        have hz_c : ‖toC2 z_lift' - toC2 z_lift‖ ≤ Δ_scale := by
          rw [show toC2 z_lift' - toC2 z_lift = toC2 (z_lift' - z_lift) by
            ext <;> dsimp only [toC2, Prod.fst_sub, Prod.snd_sub] <;> push_cast <;> rfl]
          exact (norm_toC2_le_eucNorm2 _).trans hz_lip
        have htri : ‖(D'.Γ_C 0 (projParam b' ζ) - toC2 z_lift') -
              (D.Γ_C 0 (projParam b ζ) - toC2 z_lift)‖ ≤ (2 * M_γ / d_cut) * Δ_scale := by
          have h2M : ‖(D'.Γ_C 0 (projParam b' ζ) - toC2 z_lift') -
              (D.Γ_C 0 (projParam b ζ) - toC2 z_lift)‖ ≤ 2 * M_γ * 1 :=
            (norm_sub_le _ _).trans ((add_le_add (hs'.2.1 ζ hζ) (hs.2.1 ζ hζ)).trans_eq (by ring))
          exact h2M.trans ((mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hMγ_nn)).trans_eq
            (by ring))
        exact ((norm_add_le _ _).trans (add_le_add htri hz_c)).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ_pos.le))
      · have h2G : ‖projShearSeriesC (B_orth a) D' b' ζ - projShearSeriesC (B_orth a) D b ζ‖ ≤
            2 * M_G * 1 :=
          (norm_sub_le _ _).trans ((add_le_add (hs'.2.2.2.2.2.1 ζ hζ) (hs.2.2.2.2.2.1 ζ hζ)).trans_eq (by ring))
        exact (h2G.trans ((mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hMG_nn)).trans_eq
          (by ring))).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ_pos.le)

end SmallParameterStandardMap.Rigidity.R11
