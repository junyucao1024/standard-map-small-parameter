module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1b1_ProjShearIdentity
public import SmallParameterStandardMap.Rigidity.R11.Step2c1b2b_ScaleReparamDiff

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1b3a): Projective Single-Curve Holomorphic & Middle-Tail Shear Bounds

Exports:
- `projShearTerm`: `i`-th term of `projShearSeriesC B D b ζ`.
- `single_curve_head_quad_at_zero`: automatic finite-head (`j ≤ i_ref`) strip, velocity, and
  quadratic nonvanishing bounds on `closedBall (0 : ℂ) r_h` using only `frame_vel_lower_bound`.
- `norm_shearStepComplex_le_of_bounds`: pointwise bound for `shearStepComplex`.
- `proj_single_curve_holo_and_far_tail`: uniform `DifferentiableOn` and norm bounds on `ball 0 r_0`
  for `γ(ζ) = D.Γ_C 0 (projParam b ζ)` and `G(ζ) = projShearSeriesC (B_orth a) D b ζ`, plus
  exponential far-tail sum bound `∑' k, projShearTerm ... (m + k) ζ`.
- `proj_middle_term_diff_bound`: two-curve middle-term (`i_ref ≤ i < n`) difference bound
  `‖projShearTerm B D' b' i ζ - projShearTerm B D b i ζ‖ ≤ C_mid * Δ_scale * exp (-0.961 χ₀ i)`.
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

/-- The `i`-th summand of `projShearSeriesC B D b ζ`. -/
def projShearTerm (B : Matrix (Fin 2) (Fin 2) ℝ) (D : RegularOrbitData) (b : ℝ)
    (i : ℕ) (ζ : ℂ) : ℂ :=
  ((1 - (b : ℂ) * ζ) ^ 4) *
    (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) (projParam b ζ) -
      tay4C (shearStepComplex B D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)))
        (projParam b ζ))

lemma projShearSeriesC_eq_tsum (B : Matrix (Fin 2) (Fin 2) ℝ) (D : RegularOrbitData)
    (b : ℝ) (ζ : ℂ) :
    projShearSeriesC B D b ζ = ∑' i : ℕ, projShearTerm B D b i ζ := by
  dsimp only [projShearSeriesC, projShearTerm]
  exact tsum_mul_left.symm

/-- Elementary algebraic identity `1 - b' * ζ = (1 - b * ζ) * (1 - (b' - b) * projParam b ζ)`. -/
lemma one_sub_mul_projParam_factor (b b' : ℝ) {ζ : ℂ} (hne : 1 - (b : ℂ) * ζ ≠ 0) :
    1 - (b' : ℂ) * ζ = (1 - (b : ℂ) * ζ) * (1 - ((b' - b : ℝ) : ℂ) * projParam b ζ) := by
  dsimp only [projParam]
  rw [mul_sub, mul_one, mul_comm (1 - (b : ℂ) * ζ), mul_assoc, div_mul_cancel₀ _ hne]
  push_cast; ring

/-- Elementary pointwise norm bound for `shearStepComplex`. -/
lemma norm_shearStepComplex_le_of_bounds {B : Matrix (Fin 2) (Fin 2) ℝ} {K_seq : ℤ → ℝ}
    {i : ℤ} {Γ_i Γ_next : ℂ → ℂ × ℂ} {w : ℂ} {K_B K_max M_c M_cos : ℝ}
    (hKB : 0 ≤ K_B) (hKm : 0 ≤ K_max) (hMc : 0 ≤ M_c) (hMcos : 0 ≤ M_cos)
    (hdet : |B.det| ≤ K_B) (hKi : |K_seq i| ≤ K_max)
    (hcos : ‖Complex.cos (Γ_i w).1‖ ≤ M_cos)
    (hc0 : ‖compComplex B Γ_i w‖ ≤ M_c) (hc1 : ‖compComplex B Γ_next w‖ ≤ M_c) :
    ‖shearStepComplex B K_seq i Γ_i Γ_next w‖ ≤ K_B * (4 + K_max * M_cos) * M_c ^ 2 := by
  dsimp only [shearStepComplex]
  let c₀ := compComplex B Γ_i w
  let c₁ := compComplex B Γ_next w
  let α : ℂ := 2 + (K_seq i : ℂ) * Complex.cos (Γ_i w).1
  have hα : ‖α‖ ≤ 2 + K_max * M_cos := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul hKi hcos (norm_nonneg _) hKm]
  have hc01 : ‖c₀.1‖ ≤ M_c := (le_max_left _ _).trans hc0
  have hc02 : ‖c₀.2‖ ≤ M_c := (le_max_right _ _).trans hc0
  have hc11 : ‖c₁.1‖ ≤ M_c := (le_max_left _ _).trans hc1
  have hc12 : ‖c₁.2‖ ≤ M_c := (le_max_right _ _).trans hc1
  have hfst : ‖α * c₀.1 - c₀.2‖ ≤ (3 + K_max * M_cos) * M_c := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h1 : ‖α‖ * ‖c₀.1‖ ≤ (2 + K_max * M_cos) * M_c :=
      mul_le_mul hα hc01 (norm_nonneg _) (by positivity)
    linarith
  have hdetC : ‖det2C c₁ (α * c₀.1 - c₀.2, c₀.1)‖ ≤ (4 + K_max * M_cos) * M_c ^ 2 := by
    dsimp only [det2C]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖c₁.1‖ * ‖c₀.1‖ ≤ M_c ^ 2 := by
      rw [sq]; exact mul_le_mul hc11 hc01 (norm_nonneg _) hMc
    have h2 : ‖c₁.2‖ * ‖α * c₀.1 - c₀.2‖ ≤ (3 + K_max * M_cos) * M_c ^ 2 :=
      (mul_le_mul hc12 hfst (norm_nonneg _) hMc).trans_eq (by ring)
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul hdet hdetC (norm_nonneg _) hKB).trans_eq (by ring)

/-- Automatic finite-head (`j ≤ i_ref`) strip, velocity, quadratic nonvanishing, and complex
cosine bounds on `closedBall (0 : ℂ) r_h` using only `frame_vel_lower_bound` at `w = 0`. -/
lemma single_curve_head_quad_at_zero (D : RegularOrbitData)
    {c_seq : ℤ → ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    {A K_B K_f A_hi d_max χ₀ : ℝ} {i_ref j : ℕ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max) (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi)
    (hK_eq : D.K_seq = fun m => A * c_seq m)
    (hd₀_hi : |D.d₀| ≤ K_B)
    (hB_hi : ∀ v : ℂ × ℂ, ‖matAppC B v‖ ≤ K_B * ‖v‖)
    (hB_lo : ∀ y : ℝ × ℝ, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp B y))
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hR3 : (3 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_ref : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
      ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1)
    (hj : j ≤ i_ref) :
    let η_h := ((2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (i_ref : ℝ))) ^ 2
    let r_h := headRadius K_B (A_hi * d_max) i_ref η_h
    ∀ w ∈ closedBall (0 : ℂ) r_h,
      |(D.Γ_C (j : ℤ) w).1.im| ≤ pullbackImBound (A_hi * d_max) i_ref ∧
      ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤ 10 * pullbackLipConst (A_hi * d_max) i_ref ∧
      (1 / 4 : ℝ) * η_h ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ ∧
      qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 ∧
      ‖Complex.cos (D.Γ_C (j : ℤ) w).1‖ ≤ Real.exp (pullbackImBound (A_hi * d_max) i_ref) := by
  intro η_h r_h w hw
  let K_max := A_hi * d_max
  have hKm_nn : 0 ≤ K_max := by dsimp [K_max]; positivity
  let M_pull := pullbackLipConst K_max i_ref
  have hMp_ge1 : 1 ≤ M_pull := pullbackLipConst_ge_one hKm_nn i_ref
  have hη_pos : 0 < η_h := by dsimp [η_h]; positivity
  obtain ⟨hrh_pos, hrh_half⟩ := headRadius_pos hKB hKm_nn i_ref hη_pos
  have hw_le : ‖w‖ ≤ r_h := by simpa [mem_closedBall, dist_zero_right] using hw
  have hcb_sub : closedBall (0 : ℂ) r_h ⊆ closedBall (0 : ℂ) 2 :=
    closedBall_subset_closedBall (by linarith only [hrh_half])
  have hpull_ball : ∀ ζ ∈ ball (0 : ℂ) ((2 : ℝ) + 1),
      |(D.Γ_C (j : ℤ) ζ).1.im| ≤ pullbackImBound K_max i_ref ∧
      ‖D.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) 0‖ ≤ M_pull := fun ζ hζ => by
    have hζ4 : ζ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right] at hζ ⊢; linarith only [hζ, hR3]
    have h0_eq : D.Γ_C (i_ref : ℤ) 0 = toC2 (sineOrbit D.K_seq D.z₀ i_ref) :=
      (D.Γ_C_zero_at_nat i_ref).1
    set u0 := D.Γ_C (i_ref : ℤ) 0
    set uζ := D.Γ_C (i_ref : ℤ) ζ
    have hu0_im : |u0.1.im| ≤ 1 ∧ |u0.2.im| ≤ 1 := by
      rw [show u0 = toC2 (sineOrbit D.K_seq D.z₀ i_ref) from h0_eq]; simp [toC2]
    have huζ_bd : ‖uζ - u0‖ ≤ 1 := by rw [show u0 = _ from h0_eq]; exact hZ_ref ζ hζ4
    have huζ_im : |uζ.1.im| ≤ 1 ∧ |uζ.2.im| ≤ 1 := by
      have h1 : uζ.1.im = (uζ - u0).1.im := by rw [show u0 = _ from h0_eq]; simp [toC2]
      have h2 : uζ.2.im = (uζ - u0).2.im := by rw [show u0 = _ from h0_eq]; simp [toC2]
      rw [h1, h2]
      exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans huζ_bd,
        ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans huζ_bd⟩
    have hadd : j + (i_ref - j) = i_ref := Nat.add_sub_of_le hj
    have hp0 : pullbackInvC (fun m => A * c_seq m) j (i_ref - j) u0 = D.Γ_C (j : ℤ) 0 := by
      rw [← hK_eq]; have h := pullbackInvC_Γ_C D j (i_ref - j) 0; rwa [hadd] at h
    have hpζ : pullbackInvC (fun m => A * c_seq m) j (i_ref - j) uζ = D.Γ_C (j : ℤ) ζ := by
      rw [← hK_eq]; have h := pullbackInvC_Γ_C D j (i_ref - j) ζ; rwa [hadd] at h
    have hpl := pullbackInvC_strip_lip hd1 hAhi hc_bd hA0 hA_hi hA0 hA_hi j (i_ref - j) hu0_im huζ_im
    have him1 := hpl.2.1.1; rw [hpζ] at him1
    have hlip1 := hpl.2.2; rw [hpζ, hp0, sub_self, abs_zero, mul_zero, zero_add] at hlip1
    refine ⟨him1.trans (pullbackImBound_mono hKm_nn (Nat.sub_le i_ref j)), ?_⟩
    exact (hlip1.trans (mul_le_mul_of_nonneg_left huζ_bd
      (le_trans zero_le_one (pullbackLipConst_ge_one hKm_nn _)))).trans
      (by rw [mul_one]; exact pullbackLipConst_mono hKm_nn (Nat.sub_le i_ref j))
  let F0 : ℂ → ℂ × ℂ := fun ζ => D.Γ_C (j : ℤ) ζ - D.Γ_C (j : ℤ) 0
  have hcau_all : ∀ ζ ∈ closedBall (0 : ℂ) 2,
      ‖deriv (D.Γ_C (j : ℤ)) ζ‖ ≤ 10 * M_pull ∧
      ‖deriv (deriv (D.Γ_C (j : ℤ))) ζ‖ ≤ 100 * M_pull := fun ζ hζ => by
    have hc := cauchy_deriv_shifted_le (by norm_num : (0 : ℝ) ≤ 2) one_pos (by linarith only [hMp_ge1])
      ((D.differentiable_Γ_C (j : ℤ)).sub (differentiable_const _)).differentiableOn
      (fun ξ hξ => (hpull_ball ξ hξ).2) hζ
    have hd1_eq : deriv (D.Γ_C (j : ℤ) - fun _ => D.Γ_C (j : ℤ) 0) = deriv (D.Γ_C (j : ℤ)) := by
      funext ξ; exact ((D.differentiable_Γ_C (j : ℤ) ξ).hasDerivAt.sub_const _).deriv
    rw [hd1_eq] at hc
    exact ⟨hc.1.trans_eq (by ring), hc.2.trans_eq (by ring)⟩
  have hw_3 : w ∈ ball (0 : ℂ) ((2 : ℝ) + 1) := by
    rw [mem_ball, dist_zero_right]; linarith only [hw_le, hrh_half]
  have hdΓ_diff : Differentiable ℂ (deriv (D.Γ_C (j : ℤ))) :=
    differentiableOn_univ.mp ((D.differentiable_Γ_C (j : ℤ)).differentiableOn.deriv isOpen_univ)
  let Y_j := matApp (sineDerivProd D.K_seq D.z₀ j) D.Y
  have hBy_lo : Real.sqrt η_h ≤ norm2 (matApp B Y_j) := by
    have hfl := frame_vel_lower_bound hKB hKf hd₀_hi D.bracket_one hB_lo hE j
    have hsq_eq : Real.sqrt η_h =
        (2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (i_ref : ℝ)) :=
      Real.sqrt_sq (by positivity)
    rw [hsq_eq]
    have hex_le : Real.exp (-(1001 / 1000) * χ₀ * (i_ref : ℝ)) ≤
        Real.exp (-(1001 / 1000) * χ₀ * (j : ℝ)) := by
      have hji : (j : ℝ) ≤ (i_ref : ℝ) := Nat.cast_le.mpr hj
      exact Real.exp_le_exp.mpr (by nlinarith only [hχ₀, hji])
    exact (mul_le_mul_of_nonneg_left hex_le (by positivity)).trans hfl
  have herr_u : ‖uComplex B (D.Γ_C (j : ℤ)) w - toC2 (matApp B Y_j)‖ ≤
      (1 / 8 : ℝ) * norm2 (matApp B Y_j) := by
    have hu0 : uComplex B (D.Γ_C (j : ℤ)) 0 = toC2 (matApp B Y_j) := by
      dsimp [uComplex, Y_j]; rw [(D.Γ_C_zero_at_nat j).2, toC2_matApp]; rfl
    rw [← hu0]
    have hmv := (convex_closedBall (0 : ℂ) r_h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := uComplex B (D.Γ_C (j : ℤ)))
      (f' := fun ζ => matAppC B (deriv (deriv (D.Γ_C (j : ℤ))) ζ))
      (fun ζ _ => ((CanonicalCurve.matAppCLM B).hasFDerivAt.comp_hasDerivAt ζ
        (hdΓ_diff ζ).hasDerivAt).hasDerivWithinAt)
      (fun ζ hζ => (hB_hi _).trans
        (mul_le_mul_of_nonneg_left (hcau_all ζ (hcb_sub hζ)).2 (by linarith only [hKB])))
      (mem_closedBall_self hrh_pos.le) hw
    have hr_le : r_h ≤ Real.sqrt η_h / (800 * K_B * M_pull) := by
      dsimp only [r_h, M_pull, K_max]; unfold headRadius; exact min_le_right _ _
    have hKB_ne : K_B ≠ 0 := by linarith only [hKB]
    have hMp_ne : M_pull ≠ 0 := by linarith only [hMp_ge1]
    rw [sub_zero] at hmv
    calc ‖uComplex B (D.Γ_C (j : ℤ)) w - uComplex B (D.Γ_C (j : ℤ)) 0‖
        ≤ (K_B * (100 * M_pull)) * r_h :=
          hmv.trans (mul_le_mul_of_nonneg_left hw_le (by positivity))
      _ ≤ (K_B * (100 * M_pull)) * (Real.sqrt η_h / (800 * K_B * M_pull)) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = (1 / 8 : ℝ) * Real.sqrt η_h := by field_simp [hKB_ne, hMp_ne]; ring
      _ ≤ (1 / 8 : ℝ) * norm2 (matApp B Y_j) := mul_le_mul_of_nonneg_left hBy_lo (by norm_num)
  have hQ_close := norm_quad_ge_of_close herr_u
  change (1 / 4 : ℝ) * normSq2 (matApp B Y_j) ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ at hQ_close
  have hQ_lo : (1 / 4 : ℝ) * η_h ≤ ‖qComplex B (D.Γ_C (j : ℤ)) w‖ := by
    have hsq : η_h ≤ normSq2 (matApp B Y_j) := by
      rw [← Real.sq_sqrt hη_pos.le, ← sq_norm2]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hBy_lo 2
    linarith only [hQ_close, hsq]
  have hQ_ne : qComplex B (D.Γ_C (j : ℤ)) w ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hQ_lo; linarith only [hQ_lo, hη_pos]
  exact ⟨(hpull_ball w hw_3).1, (hcau_all w (hcb_sub hw)).1, hQ_lo, hQ_ne,
    norm_complex_cos_le_exp_strip (hpull_ball w hw_3).1⟩

/-- Uniform single-curve holomorphic and far-tail bounds for `D.Γ_C 0 ∘ projParam b` and
`projShearSeriesC (B_orth a) D b` on `ball (0 : ℂ) r_0`. -/
theorem proj_single_curve_holo_and_far_tail (D : RegularOrbitData)
    {c_seq : ℤ → ℝ} {a A A_hi d_max K_f χ₀ C_q r_0 b : ℝ} {i_cut i_ref : ℕ}
    (ha : a ≠ 0) (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max) (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi)
    (hK_eq : D.K_seq = fun m => A * c_seq m) (hd₀_eq : D.d₀ = (B_orth a).det)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hi_cut_ref : i_cut ≤ i_ref)
    (hi_sh : binCutoffShear (B_orth_K a) K_f A_hi d_max χ₀ 10 C_q ≤ i_ref)
    (hR3 : (3 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_1 : ∀ j ≥ i_cut, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
      ‖D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)‖ ≤ 1 ∧
      ‖(D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)) -
          w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ j) D.Y)‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ)))
    (hr0_pos : 0 < r_0) (hr0_half : r_0 ≤ 1 / 2)
    (hr0_head : 4 * r_0 ≤ headRadius (B_orth_K a) (A_hi * d_max) i_ref
      (((2 * (B_orth_K a) ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (i_ref : ℝ))) ^ 2))
    (hbr0 : |b| * r_0 ≤ 1 / 2) :
    let K_B := B_orth_K a
    let η_h := ((2 * K_B ^ 2 * K_f)⁻¹ * Real.exp (-(1001 / 1000) * χ₀ * (i_ref : ℝ))) ^ 2
    let r_h := headRadius K_B (A_hi * d_max) i_ref η_h
    let M_ch := compBoundConst K_B (10 * pullbackLipConst (A_hi * d_max) i_ref) ((1 / 4 : ℝ) * η_h)
    let M_Uh := K_B * (4 + A_hi * d_max * Real.exp (pullbackImBound (A_hi * d_max) i_ref)) * M_ch ^ 2
    let M_head := 16 * (1 + ∑ k ∈ Finset.range 5, (10 * r_h / r_h) ^ k) * M_Uh
    let η_t := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
    let M_ct := compBoundConst K_B (K_f + 90 * C_q) η_t
    let M_Ut := K_B * (4 + A_hi * d_max * Real.exp 1) * M_ct ^ 2
    let M_tail := 16 * (200 * M_Ut)
    DifferentiableOn ℂ (fun ζ => D.Γ_C 0 (projParam b ζ)) (ball (0 : ℂ) r_0) ∧
    (∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖D.Γ_C 0 (projParam b ζ) - toC2 D.z₀‖ ≤ pullbackLipConst (A_hi * d_max) i_ref) ∧
    (∀ i < i_ref, DifferentiableOn ℂ (projShearTerm (B_orth a) D b i) (ball (0 : ℂ) r_0) ∧
      ∀ ζ ∈ ball (0 : ℂ) r_0, ‖projShearTerm (B_orth a) D b i ζ‖ ≤ M_head) ∧
    (∀ i ≥ i_ref, DifferentiableOn ℂ (projShearTerm (B_orth a) D b i) (ball (0 : ℂ) r_0) ∧
      ∀ ζ ∈ ball (0 : ℂ) r_0, ‖projShearTerm (B_orth a) D b i ζ‖ ≤
        M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))) ∧
    DifferentiableOn ℂ (projShearSeriesC (B_orth a) D b) (ball (0 : ℂ) r_0) ∧
    (∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖projShearSeriesC (B_orth a) D b ζ‖ ≤
        (i_ref : ℝ) * M_head + M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹) ∧
    (∀ m ≥ i_ref, ∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖∑' k : ℕ, projShearTerm (B_orth a) D b (m + k) ζ‖ ≤
        M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ *
          Real.exp (-(1994 / 1000) * χ₀ * (m : ℝ))) := by
  intro K_B η_h r_h M_ch M_Uh M_head η_t M_ct M_Ut M_tail
  obtain ⟨hKB, hBdet, hB_hi, hBi_hi, hB_lo⟩ := B_orth_bounds ha
  change 1 ≤ K_B at hKB; change |(B_orth a).det| ≤ K_B at hBdet
  have hKm_nn : 0 ≤ A_hi * d_max := by positivity
  have hηh_pos : 0 < η_h := by dsimp [η_h]; positivity
  obtain ⟨hrh_pos, _⟩ := headRadius_pos hKB hKm_nn i_ref hηh_pos
  have hηt_pos : 0 < η_t := by dsimp [η_t]; positivity
  have hMch_nn : 0 ≤ M_ch := compBoundConst_nonneg (by linarith only [hKB])
    (by have := pullbackLipConst_ge_one hKm_nn i_ref; positivity) (by positivity)
  have hMUh_nn : 0 ≤ M_Uh := by dsimp [M_Uh]; positivity
  have hMhead_nn : 0 ≤ M_head := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range 5, (10 * r_h / r_h) ^ k :=
      Finset.sum_nonneg fun k _ => pow_nonneg (by positivity) k
    dsimp [M_head]; positivity
  have hMct_nn : 0 ≤ M_ct := compBoundConst_nonneg (by linarith only [hKB]) (by positivity) hηt_pos
  have hMUt_nn : 0 ≤ M_Ut := by dsimp [M_Ut]; positivity
  have hMtail_nn : 0 ≤ M_tail := by dsimp [M_tail]; positivity
  have hK_bd : ∀ n : ℕ, |D.K_seq (n : ℤ)| ≤ A_hi * d_max := fun n => by
    rw [hK_eq]; dsimp only; rw [abs_mul, abs_of_nonneg hA0]
    exact mul_le_mul hA_hi (hc_bd n) (abs_nonneg _) (by linarith only [hAhi])
  have hproj_diff : DifferentiableOn ℂ (projParam b) (ball (0 : ℂ) r_0) := by
    refine differentiableOn_id.div
      ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (b : ℂ))) fun ζ hζ => ?_
    have hlt : ‖ζ‖ < r_0 := by simpa [mem_ball, dist_zero_right] using hζ
    exact (projParam_disk_bounds ((mul_le_mul_of_nonneg_left hlt.le (abs_nonneg b)).trans hbr0)).2.1
  have h1sub4_le : ∀ ζ ∈ ball (0 : ℂ) r_0, ‖(1 - (b : ℂ) * ζ) ^ 4‖ ≤ 16 := fun ζ hζ => by
    have hlt : ‖ζ‖ < r_0 := by simpa [mem_ball, dist_zero_right] using hζ
    have h1 : ‖1 - (b : ℂ) * ζ‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith [(mul_le_mul_of_nonneg_left hlt.le (abs_nonneg b)).trans hbr0]
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans_eq (by norm_num)
  have hproj_norm : ∀ ζ ∈ ball (0 : ℂ) r_0, ‖projParam b ζ‖ < 2 * r_0 := fun ζ hζ => by
    have hlt : ‖ζ‖ < r_0 := by simpa [mem_ball, dist_zero_right] using hζ
    have hp := projParam_disk_bounds ((mul_le_mul_of_nonneg_left hlt.le (abs_nonneg b)).trans hbr0)
    have h2 : ‖projParam b ζ‖ ≤ 2 * ‖ζ‖ := hp.2.2.1
    linarith only [h2, hlt]
  -- 1. Single-curve `Γ_C 0 ∘ projParam b`
  have hγ_diff : DifferentiableOn ℂ (fun ζ => D.Γ_C 0 (projParam b ζ)) (ball (0 : ℂ) r_0) :=
    (D.differentiable_Γ_C 0).comp_differentiableOn hproj_diff
  have hγ_bd : ∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖D.Γ_C 0 (projParam b ζ) - toC2 D.z₀‖ ≤ pullbackLipConst (A_hi * d_max) i_ref := fun ζ hζ => by
    have hw : projParam b ζ ∈ ball (0 : ℂ) 3 := by
      rw [mem_ball, dist_zero_right]; linarith only [hproj_norm ζ hζ, hr0_half]
    have hw4 : ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))),
        ‖D.Γ_C (i_ref : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i_ref)‖ ≤ 1 :=
      fun w hw' => (hZ_1 i_ref hi_cut_ref w hw').1
    have hR1 : 1 ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) := by linarith only [hR3]
    have h1 := pullbackInvC_strip_lip hd1 hAhi hc_bd hA0 hA_hi hA0 hA_hi 0 i_ref
      (by simp [toC2] : |(toC2 (sineOrbit D.K_seq D.z₀ i_ref)).1.im| ≤ 1 ∧
          |(toC2 (sineOrbit D.K_seq D.z₀ i_ref)).2.im| ≤ 1)
      (by
        have h4' : projParam b ζ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
          rw [mem_ball, dist_zero_right] at hw ⊢; linarith only [hw, hR1]
        have hb := hw4 (projParam b ζ) h4'
        rw [show (D.Γ_C (i_ref : ℤ) (projParam b ζ)).1.im =
            (D.Γ_C (i_ref : ℤ) (projParam b ζ) - toC2 (sineOrbit D.K_seq D.z₀ i_ref)).1.im by simp [toC2],
          show (D.Γ_C (i_ref : ℤ) (projParam b ζ)).2.im =
            (D.Γ_C (i_ref : ℤ) (projParam b ζ) - toC2 (sineOrbit D.K_seq D.z₀ i_ref)).2.im by simp [toC2]]
        exact ⟨((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans hb,
          ((Complex.abs_im_le_norm _).trans (le_max_right _ _)).trans hb⟩)
    have hp0 : pullbackInvC (fun m => A * c_seq m) 0 i_ref (toC2 (sineOrbit D.K_seq D.z₀ i_ref)) =
        toC2 D.z₀ := by
      rw [← hK_eq, ← (D.Γ_C_zero_at_nat i_ref).1]
      have h := pullbackInvC_Γ_C D 0 i_ref 0; rw [zero_add] at h
      rw [h, (D.Γ_C_zero_at_nat 0).1]; rfl
    have hpw : pullbackInvC (fun m => A * c_seq m) 0 i_ref (D.Γ_C (i_ref : ℤ) (projParam b ζ)) =
        D.Γ_C 0 (projParam b ζ) := by
      rw [← hK_eq]; have h := pullbackInvC_Γ_C D 0 i_ref (projParam b ζ); rwa [zero_add] at h
    have hlip := h1.2.2; rw [hpw, hp0, sub_self, abs_zero, mul_zero, zero_add] at hlip
    have h4' : projParam b ζ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ))) := by
      rw [mem_ball, dist_zero_right] at hw ⊢; linarith only [hw, hR1]
    exact (hlip.trans (mul_le_mul_of_nonneg_left (hw4 _ h4')
      (le_trans zero_le_one (pullbackLipConst_ge_one hKm_nn i_ref)))).trans_eq (mul_one _)
  -- 2. Head terms (`i < i_ref`)
  have hhead : ∀ i < i_ref,
      DifferentiableOn ℂ (projShearTerm (B_orth a) D b i) (ball (0 : ℂ) r_0) ∧
      ∀ ζ ∈ ball (0 : ℂ) r_0, ‖projShearTerm (B_orth a) D b i ζ‖ ≤ M_head := by
    intro i hi
    let U_i := shearStepComplex (B_orth a) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))
    have hq_i := single_curve_head_quad_at_zero D hχ₀ hKB hKf hAhi hd1 hc_bd hA0 hA_hi hK_eq
      (by rw [hd₀_eq]; exact hBdet) hB_hi hB_lo hE hR3 (fun w hw => (hZ_1 i_ref hi_cut_ref w hw).1)
      (Nat.le_of_lt hi)
    have hq_i1 := single_curve_head_quad_at_zero D hχ₀ hKB hKf hAhi hd1 hc_bd hA0 hA_hi hK_eq
      (by rw [hd₀_eq]; exact hBdet) hB_hi hB_lo hE hR3 (fun w hw => (hZ_1 i_ref hi_cut_ref w hw).1)
      (Nat.succ_le_of_lt hi)
    have hUi_diff : DifferentiableOn ℂ U_i (ball (0 : ℂ) r_h) :=
      (shearStepComplex_holo (B_orth a) D.K_seq (i : ℤ)
        (D.differentiable_Γ_C (i : ℤ)) (D.differentiable_Γ_C ((i : ℤ) + 1))
        (fun w hw => (hq_i w (ball_subset_closedBall hw)).2.2.2.1)
        (fun w hw => by
          have h := (hq_i1 w (ball_subset_closedBall hw)).2.2.2.1
          rwa [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at h)).2.2
    have hUi_bd : ∀ w ∈ ball (0 : ℂ) r_h, ‖U_i w‖ ≤ M_Uh := fun w hw => by
      have hw_cb : w ∈ closedBall (0 : ℂ) r_h := ball_subset_closedBall hw
      have hi0 := hq_i w hw_cb
      have hi1 := hq_i1 w hw_cb
      have hc0 : ‖compComplex (B_orth a) (D.Γ_C (i : ℤ)) w‖ ≤ M_ch :=
        norm_vecCompC_le (by linarith only [hKB])
          (by have := pullbackLipConst_ge_one hKm_nn i_ref; positivity) (by positivity)
          hi0.2.1 hB_hi hBi_hi hi0.2.2.1
      have hc1 : ‖compComplex (B_orth a) (D.Γ_C ((i : ℤ) + 1)) w‖ ≤ M_ch := by
        rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]
        exact norm_vecCompC_le (by linarith only [hKB])
          (by have := pullbackLipConst_ge_one hKm_nn i_ref; positivity) (by positivity)
          hi1.2.1 hB_hi hBi_hi hi1.2.2.1
      exact norm_shearStepComplex_le_of_bounds (by linarith only [hKB]) hKm_nn hMch_nn
        (Real.exp_nonneg _) hBdet (hK_bd i) hi0.2.2.2.2 hc0 hc1
    have hmap : MapsTo (projParam b) (ball (0 : ℂ) r_0) (ball (0 : ℂ) r_h) := fun ζ hζ => by
      rw [mem_ball, dist_zero_right]; linarith only [hproj_norm ζ hζ, hr0_head, hr0_pos]
    have htay_diff : DifferentiableOn ℂ (tay4C U_i) (ball (0 : ℂ) r_h) := by
      unfold tay4C
      exact DifferentiableOn.fun_sum fun k _ =>
        ((differentiableOn_const _).mul (differentiableOn_id.pow k))
    have hterm_diff : DifferentiableOn ℂ (projShearTerm (B_orth a) D b i) (ball (0 : ℂ) r_0) :=
      (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (b : ℂ))).pow 4).mul
        ((hUi_diff.sub htay_diff).comp hproj_diff hmap)
    refine ⟨hterm_diff, fun ζ hζ => ?_⟩
    have hw_rh : projParam b ζ ∈ ball (0 : ℂ) r_h := hmap hζ
    have hw_le_rh : ‖projParam b ζ‖ ≤ r_h := (by simpa [mem_ball, dist_zero_right] using hw_rh : _ < _).le
    have htay_le := norm_tay4C_le_of_ball hrh_pos hMUh_nn hrh_pos.le hUi_diff hUi_bd hw_le_rh
    have hsub_le : ‖U_i (projParam b ζ) - tay4C U_i (projParam b ζ)‖ ≤
        (1 + ∑ k ∈ Finset.range 5, (10 * r_h / r_h) ^ k) * M_Uh :=
      ((norm_sub_le _ _).trans (add_le_add (hUi_bd _ hw_rh) htay_le)).trans_eq (by ring)
    dsimp only [projShearTerm]; rw [norm_mul]
    exact (mul_le_mul (h1sub4_le ζ hζ) hsub_le (norm_nonneg _) (by norm_num)).trans_eq
      (by dsimp [M_head]; ring)
  -- 3. Tail terms (`i ≥ i_ref`)
  have htail : ∀ i ≥ i_ref,
      DifferentiableOn ℂ (projShearTerm (B_orth a) D b i) (ball (0 : ℂ) r_0) ∧
      ∀ ζ ∈ ball (0 : ℂ) r_0, ‖projShearTerm (B_orth a) D b i ζ‖ ≤
        M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ)) := by
    intro i hi
    let R_i := Real.exp ((800 / 1000) * χ₀ * (i : ℝ))
    have hRi_pos : 0 < R_i := Real.exp_pos _
    have hRi_ge3 : (3 : ℝ) ≤ R_i := hR3.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by positivity)))
    let U_i := shearStepComplex (B_orth a) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))
    have hq_j : ∀ j, i ≤ j → j ≤ i + 1 → ∀ w ∈ closedBall (0 : ℂ) (2 * R_i),
        ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤ (K_f + 90 * C_q) * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) ∧
        η_t * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤ ‖qComplex (B_orth a) (D.Γ_C (j : ℤ)) w‖ ∧
        qComplex (B_orth a) (D.Γ_C (j : ℤ)) w ≠ 0 ∧
        ‖Complex.cos (D.Γ_C (j : ℤ) w).1‖ ≤ Real.exp 1 := fun j hij hj1 w hw => by
      have hRi_Rj : R_i ≤ Real.exp ((800 / 1000) * χ₀ * (j : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by positivity))
      have hsq := single_curve_tail_quad_lower D hχ₀ hKB hKf hAhi hd1 (by norm_num : (0 : ℝ) < 10)
        hCq (le_trans hi_sh (le_trans hi hij)) (by rw [hd₀_eq]; exact hBdet) hB_hi hB_lo hE hY
        (hZ_1 j (le_trans hi_cut_ref (le_trans hi hij)))
        (closedBall_subset_closedBall (by linarith only [hRi_Rj]) hw)
      have hij_ge : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      have hij_le : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hj1
      have hex_v : Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) ≤
          Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hχ₀, hij_ge])
      have hex_q : Real.exp (-(2002 / 1000) * χ₀) * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤
          Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hχ₀, hij_le])
      have hq_lo_j : η_t * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤
          ‖qComplex (B_orth a) (D.Γ_C (j : ℤ)) w‖ := by
        have h1 : η_t * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) =
            (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 *
              (Real.exp (-(2002 / 1000) * χ₀) * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) := by
          dsimp [η_t]; ring
        rw [h1]
        exact (mul_le_mul_of_nonneg_left hex_q (by positivity)).trans hsq.2.1
      refine ⟨hsq.1.trans (mul_le_mul_of_nonneg_left hex_v (by positivity)), hq_lo_j,
        hsq.2.2.1, hsq.2.2.2⟩
    have hUi_diff : DifferentiableOn ℂ U_i (ball (0 : ℂ) (2 * R_i)) :=
      (shearStepComplex_holo (B_orth a) D.K_seq (i : ℤ)
        (D.differentiable_Γ_C (i : ℤ)) (D.differentiable_Γ_C ((i : ℤ) + 1))
        (fun w hw => (hq_j i le_rfl (Nat.le_succ i) w (ball_subset_closedBall hw)).2.2.1)
        (fun w hw => by
          have h := (hq_j (i + 1) (Nat.le_succ i) le_rfl w (ball_subset_closedBall hw)).2.2.1
          rwa [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at h)).2.2
    have hUi_bd : ∀ w ∈ ball (0 : ℂ) (2 * R_i),
        ‖U_i w‖ ≤ M_Ut * Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) := fun w hw => by
      have hw_cb := ball_subset_closedBall hw
      have hi0 := hq_j i le_rfl (Nat.le_succ i) w hw_cb
      have hi1 := hq_j (i + 1) (Nat.le_succ i) le_rfl w hw_cb
      have hcs_eq : compBoundConst K_B ((K_f + 90 * C_q) * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)))
          (η_t * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) =
          M_ct * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) :=
        (comp_and_shear_exp_scale hKB hKm_nn (by linarith only [hd1]) (by positivity) le_rfl
          hηt_pos le_rfl hχ₀ i).2.2.1
      have hc0 : ‖compComplex (B_orth a) (D.Γ_C (i : ℤ)) w‖ ≤
          M_ct * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) :=
        (norm_vecCompC_le (by linarith only [hKB]) (by positivity) (by positivity)
          hi0.1 hB_hi hBi_hi hi0.2.1).trans_eq hcs_eq
      have hc1 : ‖compComplex (B_orth a) (D.Γ_C ((i : ℤ) + 1)) w‖ ≤
          M_ct * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ)) := by
        rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]
        exact (norm_vecCompC_le (by linarith only [hKB]) (by positivity) (by positivity)
          hi1.1 hB_hi hBi_hi hi1.2.1).trans_eq hcs_eq
      have hsq : (Real.exp ((1003 / 1000) * χ₀ * (i : ℝ))) ^ 2 =
          Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      exact (norm_shearStepComplex_le_of_bounds (by linarith only [hKB]) hKm_nn (by positivity)
        (Real.exp_nonneg 1) hBdet (hK_bd i) hi0.2.2.2 hc0 hc1).trans_eq
        (by rw [mul_pow, hsq]; dsimp [M_Ut]; ring)
    have hmap : MapsTo (projParam b) (ball (0 : ℂ) r_0) (ball (0 : ℂ) (2 * R_i)) := fun ζ hζ => by
      rw [mem_ball, dist_zero_right]; linarith only [hproj_norm ζ hζ, hr0_half, hRi_ge3]
    have htay_diff : DifferentiableOn ℂ (tay4C U_i) (ball (0 : ℂ) (2 * R_i)) := by
      unfold tay4C
      exact DifferentiableOn.fun_sum fun k _ =>
        ((differentiableOn_const _).mul (differentiableOn_id.pow k))
    have hterm_diff : DifferentiableOn ℂ (projShearTerm (B_orth a) D b i) (ball (0 : ℂ) r_0) :=
      (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (b : ℂ))).pow 4).mul
        ((hUi_diff.sub htay_diff).comp hproj_diff hmap)
    refine ⟨hterm_diff, fun ζ hζ => ?_⟩
    have hw_le1 : ‖projParam b ζ‖ ≤ 1 := by linarith only [hproj_norm ζ hζ, hr0_half]
    have hw_ballRi : projParam b ζ ∈ ball (0 : ℂ) ((2 * R_i) / 2) := by
      rw [mem_ball, dist_zero_right, mul_div_cancel_left₀ _ two_ne_zero]; linarith only [hw_le1, hRi_ge3]
    have hrem := norm_sub_tay4C_le (R := 2 * R_i)
      (M := M_Ut * Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)))
      (by positivity) (by positivity) hUi_diff hUi_bd hw_ballRi
    have hR5 : (R_i ^ 5)⁻¹ = Real.exp (-(4000 / 1000) * χ₀ * (i : ℝ)) := by
      dsimp [R_i]; rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have hrem_le : ‖U_i (projParam b ζ) - tay4C U_i (projParam b ζ)‖ ≤
        (200 * M_Ut) * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ)) := by
      have h5000 : (5000 : ℝ) * (1 / (2 * R_i)) ^ 5 ≤ 200 * (R_i ^ 5)⁻¹ := by
        rw [div_pow, one_pow, mul_pow, one_div, mul_inv]
        have hpos : 0 ≤ (R_i ^ 5)⁻¹ := by positivity
        nlinarith only [hpos]
      calc ‖U_i (projParam b ζ) - tay4C U_i (projParam b ζ)‖
          ≤ 5000 * (M_Ut * Real.exp ((2006 / 1000) * χ₀ * (i : ℝ))) * (1 / (2 * R_i)) ^ 5 :=
            hrem.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw_le1 (by positivity)) 5)
              (by positivity))
        _ = (M_Ut * Real.exp ((2006 / 1000) * χ₀ * (i : ℝ))) * (5000 * (1 / (2 * R_i)) ^ 5) := by ring
        _ ≤ (M_Ut * Real.exp ((2006 / 1000) * χ₀ * (i : ℝ))) * (200 * (R_i ^ 5)⁻¹) :=
            mul_le_mul_of_nonneg_left h5000 (by positivity)
        _ = (200 * M_Ut) * (Real.exp ((2006 / 1000) * χ₀ * (i : ℝ)) * (R_i ^ 5)⁻¹) := by ring
        _ = (200 * M_Ut) * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ)) := by
            rw [hR5, ← Real.exp_add]; congr 2; ring
    dsimp only [projShearTerm]; rw [norm_mul]
    exact (mul_le_mul (h1sub4_le ζ hζ) hrem_le (norm_nonneg _) (by norm_num)).trans_eq
      (by dsimp [M_tail]; ring)
  -- 4. Series holomorphicity, uniform bound, and far-tail sum bound
  let u_bd : ℕ → ℝ := fun i =>
    if i < i_ref then M_head else M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))
  have hq_lt1 : Real.exp (-(1994 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])
  have hgeom_sum : Summable (fun i : ℕ => M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))) := by
    have h1 := (summable_geometric_of_lt_one (Real.exp_nonneg _) hq_lt1).mul_left M_tail
    refine h1.congr fun i => ?_
    rw [← Real.exp_natCast_mul]; congr 2; ring
  have hu_summ : Summable u_bd := by
    refine Summable.of_nonneg_of_le (fun i => by dsimp [u_bd]; split_ifs <;> positivity)
      (fun i => ?_) (hgeom_sum.add (summable_of_ne_finset_zero (s := Finset.range i_ref)
        (f := fun i => if i < i_ref then M_head else 0)
        fun i hi => ite_eq_right_iff.mpr fun h => False.elim (hi (Finset.mem_range.mpr h))))
    dsimp [u_bd]; split_ifs with hi
    · linarith [mul_nonneg hMtail_nn (Real.exp_nonneg (-(1994 / 1000) * χ₀ * (i : ℝ)))]
    · linarith
  have hG_eq_tsum : projShearSeriesC (B_orth a) D b =
      fun ζ => ∑' i : ℕ, projShearTerm (B_orth a) D b i ζ := by
    funext ζ; exact projShearSeriesC_eq_tsum (B_orth a) D b ζ
  have hG_diff : DifferentiableOn ℂ (projShearSeriesC (B_orth a) D b) (ball (0 : ℂ) r_0) := by
    rw [hG_eq_tsum]
    refine differentiableOn_ball_tsum_C hr0_pos (u := u_bd) (fun i => ?_) hu_summ (fun i ζ hζ => ?_)
    · by_cases hi : i < i_ref
      · exact (hhead i hi).1
      · exact (htail i (not_lt.mp hi)).1
    · dsimp [u_bd]; split_ifs with hi
      · exact (hhead i hi).2 ζ hζ
      · exact (htail i (not_lt.mp hi)).2 ζ hζ
  have hG_bd : ∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖projShearSeriesC (B_orth a) D b ζ‖ ≤
        (i_ref : ℝ) * M_head + M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ := fun ζ hζ => by
    have hnorm_sum : Summable (fun i : ℕ => ‖projShearTerm (B_orth a) D b i ζ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
        dsimp [u_bd]; split_ifs with hi
        · exact (hhead i hi).2 ζ hζ
        · exact (htail i (not_lt.mp hi)).2 ζ hζ) hu_summ
    have hts1 : ‖projShearSeriesC (B_orth a) D b ζ‖ ≤ ∑' i : ℕ, u_bd i := by
      rw [projShearSeriesC_eq_tsum]
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun i => by
        dsimp [u_bd]; split_ifs with hi
        · exact (hhead i hi).2 ζ hζ
        · exact (htail i (not_lt.mp hi)).2 ζ hζ) hu_summ)
    have hts_geom : ∑' i : ℕ, M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ)) =
        M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ := by
      have hrew : (fun i : ℕ => M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))) =
          fun i : ℕ => M_tail * (Real.exp (-(1994 / 1000) * χ₀)) ^ i := by
        funext i; rw [← Real.exp_natCast_mul]; congr 2; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hq_lt1]
    have hts_head : ∑' i : ℕ, (if i < i_ref then M_head else 0) = (i_ref : ℝ) * M_head := by
      rw [tsum_eq_sum (s := Finset.range i_ref)
        (fun i hi => ite_eq_right_iff.mpr fun h => False.elim (hi (Finset.mem_range.mpr h)))]
      rw [Finset.sum_congr rfl (fun i hi => ite_eq_left_iff.mpr fun h =>
          False.elim (h (Finset.mem_range.mp hi))),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h_dom : Summable (fun i : ℕ => (if i < i_ref then M_head else 0) +
        M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))) :=
      (summable_of_ne_finset_zero (s := Finset.range i_ref) fun i hi =>
        ite_eq_right_iff.mpr fun h => False.elim (hi (Finset.mem_range.mpr h))).add hgeom_sum
    have hts_le : ∑' i : ℕ, u_bd i ≤ (i_ref : ℝ) * M_head + M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ := by
      calc ∑' i : ℕ, u_bd i
          ≤ ∑' i : ℕ, ((if i < i_ref then M_head else 0) +
              M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ))) :=
            hu_summ.tsum_le_tsum (fun i => by
              dsimp [u_bd]; split_ifs
              · linarith [mul_nonneg hMtail_nn (Real.exp_nonneg (-(1994 / 1000) * χ₀ * (i : ℝ)))]
              · linarith) h_dom
        _ = (∑' i : ℕ, if i < i_ref then M_head else 0) +
              ∑' i : ℕ, M_tail * Real.exp (-(1994 / 1000) * χ₀ * (i : ℝ)) :=
            Summable.tsum_add (summable_of_ne_finset_zero (s := Finset.range i_ref) fun i hi =>
              ite_eq_right_iff.mpr fun h => False.elim (hi (Finset.mem_range.mpr h))) hgeom_sum
        _ = _ := by rw [hts_head, hts_geom]
    exact hts1.trans hts_le
  have hfar : ∀ m ≥ i_ref, ∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖∑' k : ℕ, projShearTerm (B_orth a) D b (m + k) ζ‖ ≤
        M_tail * (1 - Real.exp (-(1994 / 1000) * χ₀))⁻¹ *
          Real.exp (-(1994 / 1000) * χ₀ * (m : ℝ)) := fun m hm ζ hζ => by
    have hdom_k : Summable (fun k : ℕ => M_tail * Real.exp (-(1994 / 1000) * χ₀ * (m : ℝ)) *
        (Real.exp (-(1994 / 1000) * χ₀)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hq_lt1).mul_left _
    have hterm_k : ∀ k : ℕ, ‖projShearTerm (B_orth a) D b (m + k) ζ‖ ≤
        M_tail * Real.exp (-(1994 / 1000) * χ₀ * (m : ℝ)) *
          (Real.exp (-(1994 / 1000) * χ₀)) ^ k := fun k => by
      refine ((htail (m + k) (le_trans hm (Nat.le_add_right m k))).2 ζ hζ).trans_eq ?_
      dsimp only [M_tail]
      rw [← Real.exp_natCast_mul, mul_assoc (16 * (200 * M_Ut)), ← Real.exp_add]
      congr 2; push_cast; ring
    have hnorm_k : Summable (fun k : ℕ => ‖projShearTerm (B_orth a) D b (m + k) ζ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_k hdom_k
    exact (norm_tsum_le_tsum_norm hnorm_k).trans ((hnorm_k.tsum_le_tsum hterm_k hdom_k).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hq_lt1]; ring))
  exact ⟨hγ_diff, hγ_bd, hhead, htail, hG_diff, hG_bd, hfar⟩


end SmallParameterStandardMap.Rigidity.R11
