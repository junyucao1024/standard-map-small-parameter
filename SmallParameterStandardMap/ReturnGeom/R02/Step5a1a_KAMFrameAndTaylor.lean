module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3a0_StripFourier
public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c1_HoloInvAndCanon

@[expose] public section

/-!
# `R02` Stage 5a1: Complex 2D Taylor Bound and Single KAM Newton Step

Builds on `Step3a0_StripFourier` (`cohomSolve_props`) and `Step2c2c1_HoloInvAndCanon` (`jacMat`,
`complex_mvt_line`) to prove the exact single-step KAM Newton contraction (`R02` Sec 6, L249–255):
1. `complex_taylor_quad_2d`: quadratic Taylor remainder bound `‖G(p + v) - G(p) - DG(p) v‖ ≤ (8 M₁ / ρ) ‖v‖²`
   via 1D slice differentiation and Cauchy's derivative estimate.
2. `matAppC`, `kamFrame`, `kamFrameInv`: the unit-determinant adapted frame `M = [K', (0, 1/K₁')]`
   and exact matrix identities.
3. `fourierCoeffStrip_real_im_zero` and `fourierCoeffStrip_deriv_eq_zero`: real mean and zero mean
   of periodic derivatives.
4. `kam_newton_step`: one quadratic Newton step shrinking the strip from `r` to `r - 4 δ` with
   `‖K_new - K‖ ≤ 1120 e / δ⁴`, `‖K_new' - K'‖ ≤ 1120 e / δ⁵`, and `‖E_new‖ ≤ C₃ e² / δ⁸`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Quadratic 2D Taylor remainder via 1D Cauchy derivative bound -/

lemma complex_taylor_quad_2d {G : ℂ × ℂ → ℂ × ℂ} {p v : ℂ × ℂ} {ρ M_1 : ℝ}
    (hρ : 0 < ρ) (hM1 : 0 ≤ M_1) (hv : ‖v‖ ≤ ρ / 4)
    (hdiff : DifferentiableOn ℂ G (ball p ρ))
    (hfd : ∀ q ∈ ball p ρ, ‖fderiv ℂ G q‖ ≤ M_1) :
    ‖G (p + v) - G p - fderiv ℂ G p v‖ ≤ (8 * M_1 / ρ) * ‖v‖ ^ 2 := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set R_s : ℝ := ρ / (2 * ‖v‖)
  have hRs_ge : 2 ≤ R_s := by
    dsimp [R_s]; rw [le_div_iff₀ (by positivity)]; linarith
  have hmem_ball : ∀ s ∈ ball (0 : ℂ) R_s, p + s • v ∈ ball p ρ := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have h1 : ‖s‖ * ‖v‖ < R_s * ‖v‖ := mul_lt_mul_of_pos_right hs hv_pos
    have h2 : R_s * ‖v‖ = ρ / 2 := by dsimp [R_s]; field_simp [hv_pos.ne']
    linarith
  have hcoord : ∀ (proj : ℂ × ℂ →L[ℂ] ℂ), (∀ w : ℂ × ℂ, ‖proj w‖ ≤ ‖w‖) →
      ‖proj (G (p + v) - G p - fderiv ℂ G p v)‖ ≤ (8 * M_1 / ρ) * ‖v‖ ^ 2 := by
    intro proj hproj
    let Φ : ℂ → ℂ := fun s => proj (G (p + s • v))
    have hΦ_hd : ∀ s ∈ ball (0 : ℂ) R_s, HasDerivAt Φ (proj (fderiv ℂ G (p + s • v) v)) s := fun s hs => by
      have hG_at : DifferentiableAt ℂ G (p + s • v) := hdiff.differentiableAt (isOpen_ball.mem_nhds (hmem_ball s hs))
      have hline : HasFDerivAt (fun z : ℂ => p + z • v)
          ((ContinuousLinearMap.id ℂ ℂ).smulRight v) s := by
        simpa using ((hasFDerivAt_id (𝕜 := ℂ) s).smul_const v).const_add p
      have hcomp := proj.hasFDerivAt.comp s (hG_at.hasFDerivAt.comp s hline)
      simpa [Φ, Function.comp_def] using hcomp.hasDerivAt
    have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) R_s) := fun s hs => (hΦ_hd s hs).differentiableAt.differentiableWithinAt
    have hΦ'_diff : DifferentiableOn ℂ (deriv Φ) (ball (0 : ℂ) R_s) := hΦ_diff.deriv isOpen_ball
    have hΦ'_bd : ∀ s ∈ ball (0 : ℂ) R_s, ‖deriv Φ s‖ ≤ M_1 * ‖v‖ := fun s hs => by
      rw [(hΦ_hd s hs).deriv]
      exact (hproj _).trans (((fderiv ℂ G (p + s • v)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hfd _ (hmem_ball s hs)) hv_pos.le))
    have hΦ''_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℂ (deriv Φ) (t : ℂ) ∧ ‖deriv (deriv Φ) (t : ℂ)‖ ≤ (8 * M_1 / ρ) * ‖v‖ ^ 2 := fun t ht => by
      have hcb_sub : closedBall (t : ℂ) (R_s / 4) ⊆ ball (0 : ℂ) R_s := fun s hs => by
        rw [mem_ball_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hs
        have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
        have htri := norm_add_le (s - (t : ℂ)) (t : ℂ); rw [sub_add_cancel] at htri
        linarith
      refine ⟨hΦ'_diff.differentiableAt (isOpen_ball.mem_nhds (hcb_sub (mem_closedBall_self (by positivity)))), ?_⟩
      have hc := norm_deriv_le_of_closedBall hΦ'_diff (by positivity : 0 < R_s / 4) hcb_sub (fun s hs => hΦ'_bd s (hcb_sub hs))
      have heq : (M_1 * ‖v‖) / (R_s / 4) = (8 * M_1 / ρ) * ‖v‖ ^ 2 := by
        dsimp [R_s]; field_simp [hv_pos.ne', hρ.ne']; ring
      linarith
    have hΦ'_inc : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv Φ (t : ℂ) - deriv Φ 0‖ ≤ (8 * M_1 / ρ) * ‖v‖ ^ 2 := fun t ht => by
      have hm := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => deriv Φ (s : ℂ))
        (f' := fun s : ℝ => deriv (deriv Φ) (s : ℂ))
        (C := (8 * M_1 / ρ) * ‖v‖ ^ 2)
        (fun s (hs : s ∈ Icc (0 : ℝ) t) => ((hΦ''_bd s ⟨hs.1, hs.2.trans ht.2⟩).1.hasDerivAt.comp_ofReal).hasDerivWithinAt)
        (fun s (hs : s ∈ Icc (0 : ℝ) t) => (hΦ''_bd s ⟨hs.1, hs.2.trans ht.2⟩).2)
        (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
      rw [Complex.ofReal_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hm
      exact hm.trans (mul_le_of_le_one_right (by positivity) ht.2)
    have hrem := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => Φ (s : ℂ) - Φ 0 - (s : ℂ) * deriv Φ 0)
      (f' := fun s : ℝ => deriv Φ (s : ℂ) - deriv Φ 0)
      (C := (8 * M_1 / ρ) * ‖v‖ ^ 2)
      (fun t ht => by
        have ht_b : (t : ℂ) ∈ ball (0 : ℂ) R_s := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]
        have h1 := ((hΦ_diff.differentiableAt (isOpen_ball.mem_nhds ht_b)).hasDerivAt.comp_ofReal.sub_const (Φ 0)).sub
          ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (deriv Φ 0))
        exact (h1.congr_deriv (by simp)).hasDerivWithinAt)
      (fun t ht => hΦ'_inc t ht)
      (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R_s := mem_ball_self (by positivity)
    have hval : Φ 1 - Φ 0 - 1 * deriv Φ 0 = proj (G (p + v) - G p - fderiv ℂ G p v) := by
      rw [one_mul, (hΦ_hd 0 h0_mem).deriv]
      simp only [Φ, one_smul, zero_smul, add_zero, map_sub]
    rw [← hval]
    simpa using hrem
  rw [Prod.norm_def]
  exact max_le
    (hcoord (ContinuousLinearMap.fst ℂ ℂ ℂ) (fun w => le_max_left _ _))
    (hcoord (ContinuousLinearMap.snd ℂ ℂ ℂ) (fun w => le_max_right _ _))

/-! ## 2. Complex `2 × 2` matrix application, adapted frame, and strip mean helpers -/

/-- Apply a `2 × 2` complex matrix to a vector in `ℂ × ℂ`. -/
def matAppC (A : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

lemma matAppC_one (v : ℂ × ℂ) : matAppC 1 v = v := by
  ext <;> simp [matAppC]

lemma matAppC_add (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) :
    matAppC (A + B) v = matAppC A v + matAppC B v := by
  ext <;> simp [matAppC] <;> ring

lemma matAppC_map_add (A : Matrix (Fin 2) (Fin 2) ℂ) (v w : ℂ × ℂ) :
    matAppC A (v + w) = matAppC A v + matAppC A w := by
  ext <;> simp [matAppC] <;> ring

lemma matAppC_map_sub (A : Matrix (Fin 2) (Fin 2) ℂ) (v w : ℂ × ℂ) :
    matAppC A (v - w) = matAppC A v - matAppC A w := by
  ext <;> simp [matAppC] <;> ring

lemma matAppC_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) :
    matAppC (A * B) v = matAppC A (matAppC B v) := by
  ext <;> simp [matAppC, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matAppC_jacMat {F : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ} (v : ℂ × ℂ) :
    matAppC (jacMat F p) v = fderiv ℂ F p v := by
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  ext <;> simp [matAppC, jacMat, mul_comm]

lemma norm_matAppC_le {A : Matrix (Fin 2) (Fin 2) ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ r c : Fin 2, ‖A r c‖ ≤ M) (v : ℂ × ℂ) :
    ‖matAppC A v‖ ≤ (2 * M) * ‖v‖ := by
  rw [Prod.norm_def]
  have hv1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hv2 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  refine max_le ?_ ?_
  · dsimp [matAppC]
    have h1 := norm_add_le (A 0 0 * v.1) (A 0 1 * v.2)
    rw [norm_mul, norm_mul] at h1
    have hm1 := mul_le_mul (hA 0 0) hv1 (norm_nonneg _) hM
    have hm2 := mul_le_mul (hA 0 1) hv2 (norm_nonneg _) hM
    linarith
  · dsimp [matAppC]
    have h1 := norm_add_le (A 1 0 * v.1) (A 1 1 * v.2)
    rw [norm_mul, norm_mul] at h1
    have hm1 := mul_le_mul (hA 1 0) hv1 (norm_nonneg _) hM
    have hm2 := mul_le_mul (hA 1 1) hv2 (norm_nonneg _) hM
    linarith

/-- Adapted `det = 1` KAM frame `M(t) = [[K₁'(t), 0], [K₂'(t), 1/K₁'(t)]]`. -/
noncomputable def kamFrame (k1' k2' : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![k1', 0; k2', k1'⁻¹]

/-- Inverse of `kamFrame`: `M(t)⁻¹ = [[1/K₁'(t), 0], [-K₂'(t), K₁'(t)]]`. -/
noncomputable def kamFrameInv (k1' k2' : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![k1'⁻¹, 0; -k2', k1']

lemma kamFrame_det {k1' k2' : ℂ} (hk1 : k1' ≠ 0) : (kamFrame k1' k2').det = 1 := by
  simp [kamFrame, Matrix.det_fin_two, mul_inv_cancel₀ hk1]

lemma kamFrameInv_det {k1' k2' : ℂ} (hk1 : k1' ≠ 0) : (kamFrameInv k1' k2').det = 1 := by
  simp [kamFrameInv, Matrix.det_fin_two, inv_mul_cancel₀ hk1]

lemma kamFrameInv_mul_kamFrame {k1' k2' : ℂ} (hk1 : k1' ≠ 0) :
    kamFrameInv k1' k2' * kamFrame k1' k2' = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [kamFrame, kamFrameInv, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hk1, mul_inv_cancel₀ hk1]
  ring

lemma kamFrame_mul_kamFrameInv {k1' k2' : ℂ} (hk1 : k1' ≠ 0) :
    kamFrame k1' k2' * kamFrameInv k1' k2' = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [kamFrame, kamFrameInv, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hk1, mul_inv_cancel₀ hk1]
  ring

lemma fourierCoeffStrip_real_im_zero {f : ℂ → ℂ} (hreal : IsRealOnReals f) :
    (fourierCoeffStrip f 0).im = 0 := by
  unfold fourierCoeffStrip
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  have heq : (fun x : ℝ => f (x : ℂ)) = fun x : ℝ => ((f (x : ℂ)).re : ℂ) := by
    funext x; exact Complex.ext rfl (by simpa using hreal x)
  rw [heq, intervalIntegral.integral_ofReal, Complex.ofReal_im]

lemma fourierCoeffStrip_deriv_eq_zero {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : StripHolomorphic f r) :
    fourierCoeffStrip (deriv f) 0 = 0 := by
  unfold fourierCoeffStrip
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  have hhd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f (t : ℂ)) (deriv f (x : ℂ)) x := fun x _ => by
    have hfc : DifferentiableAt ℂ f (x : ℂ) :=
      hf.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds (ofReal_mem_strip hr x))
    simpa using hfc.hasDerivAt.comp_ofReal
  have hcont : ContinuousOn (fun x : ℝ => deriv f (x : ℂ)) (Set.uIcc (0 : ℝ) 1) :=
    ((hf.differentiableOn.deriv (isOpen_strip r)).continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun x _ => ofReal_mem_strip hr x))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hcont.intervalIntegrable]
  have hper := hf.periodic 0 (ofReal_mem_strip hr 0)
  simpa using sub_eq_zero.mpr hper

lemma norm_fourierCoeffStrip_zero_le {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : StripHolomorphic f r) (hbd : ∀ z ∈ strip r, ‖f z‖ ≤ M) :
    ‖fourierCoeffStrip f 0‖ ≤ M := by
  simpa using norm_fourierCoeffStrip_le hr hf hbd 0

lemma stripHolomorphic_deriv {f : ℂ → ℂ} {r δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf : StripHolomorphic f r) (hbd : ∀ z ∈ strip r, ‖f z‖ ≤ M) :
    StripHolomorphic (deriv f) (r - δ) ∧ ∀ z ∈ strip (r - δ), ‖deriv f z‖ ≤ M / δ := by
  have hdiff : DifferentiableOn ℂ (deriv f) (strip (r - δ)) :=
    (hf.differentiableOn.deriv (isOpen_strip r)).mono (strip_mono (by linarith))
  have hper : StripPeriodic (deriv f) (r - δ) := fun z hz => by
    have hze : z ∈ strip r := strip_mono (by linarith) hz
    have hev : (fun w => f (w + 1)) =ᶠ[𝓝 z] f := by
      filter_upwards [(isOpen_strip r).mem_nhds hze] with w hw; exact hf.periodic w hw
    have h1 : HasDerivAt (fun w => f (w + 1)) (deriv f (z + 1)) z := by
      have hz1 : z + 1 ∈ strip r := by simpa using add_ofReal_mem_strip hze 1
      have hfd := (hf.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds hz1)).hasFDerivAt
      have hcomp := hfd.comp z ((hasFDerivAt_id (𝕜 := ℂ) z).add_const (1 : ℂ))
      simpa [Function.comp_def] using hcomp.hasDerivAt
    exact (h1.congr_of_eventuallyEq hev.symm).deriv.symm
  have hder_bd : ∀ z ∈ strip (r - δ), ‖deriv f z‖ ≤ M / δ := fun z hz => by
    have hsub : closedBall z δ ⊆ strip r := fun w hw => by
      rw [mem_strip]; rw [mem_strip] at hz; rw [mem_closedBall, dist_eq_norm] at hw
      have h1 : |w.im - z.im| ≤ δ := (Complex.abs_im_le_norm _).trans hw
      have := abs_add_le (w.im - z.im) z.im; rw [sub_add_cancel] at this; linarith
    exact norm_deriv_le_of_closedBall hf.differentiableOn hδ hsub (fun w hw => hbd w (hsub hw))
  exact ⟨⟨hdiff, hper, ⟨M / δ, by positivity, hder_bd⟩⟩, hder_bd⟩

lemma isRealOnReals_deriv {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : StripHolomorphic f r) (hreal : IsRealOnReals f) :
    IsRealOnReals (deriv f) := fun x => by
  have hfc := (hf.differentiableOn.differentiableAt ((isOpen_strip r).mem_nhds (ofReal_mem_strip hr x))).hasDerivAt
  have him : HasDerivAt (fun t : ℝ => (f (t : ℂ)).im) (deriv f (x : ℂ)).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hfc.comp_ofReal
  have hzero : HasDerivAt (fun t : ℝ => (f (t : ℂ)).im) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => hreal t)
  exact him.unique hzero

/-! ## 3. Single quadratic KAM Newton step (`R02` Sec 6, L249–255) -/

end SmallParameterStandardMap.ReturnGeom.R02
