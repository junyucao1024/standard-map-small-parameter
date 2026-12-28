module

public import SmallParameterStandardMap.ReturnGeom.R02.Step1b2_SlowStepAsymp
public import SmallParameterStandardMap.ReturnGeom.R02.Step2c1a_Taylor2

@[expose] public section

/-!
# `R02` Stage 2c1b1: Saddle Holomorphy, `det = 1`, Realness, and Reversibility (`R02` Sec 3)

Establishes local holomorphy, exact area preservation (`det = 1`), radian conjugacy, realness,
and exact reversibility (`slowRev ∘ slowStep3 K ∘ slowRev ∘ slowStep3 K = id`) of `slowStep3 K`
on `ball (0 : ℂ × ℂ) (1 / 2)` for sufficiently small `K > 0`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Reverser algebra and local derivatives of `slowToRad`, `radToSlow`, `radianStepC` -/

/-- Slow-coordinate reverser `(q, Y) ↦ (-q, Y)` (`R02` Sec 2). -/
def slowRev (z : ℂ × ℂ) : ℂ × ℂ := (-z.1, z.2)

lemma slowRev_invol (z : ℂ × ℂ) : slowRev (slowRev z) = z := by
  rcases z with ⟨q, Y⟩; simp [slowRev]

lemma jacMat_slowRev (z : ℂ × ℂ) : jacMat slowRev z = !![(-1 : ℂ), 0; 0, 1] := by
  let L : ℂ × ℂ →L[ℂ] ℂ × ℂ := (-(ContinuousLinearMap.fst ℂ ℂ ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hL : HasFDerivAt slowRev L z :=
    ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).neg).prodMk (hasFDerivAt_snd (𝕜 := ℂ) (p := z))
  exact jacMat_eq_of_hasFDerivAt hL (by simp [L]) (by simp [L])

lemma radianRevZeroC_invol (K : ℝ) (z : ℂ × ℂ) :
    radianRevZeroC K (radianRevZeroC K z) = z := by
  rcases z with ⟨X, p⟩; unfold radianRevZeroC; dsimp only; rw [Complex.sin_neg]; ext <;> ring

lemma radianRevZeroC_radianStepC_invol (K : ℝ) (z : ℂ × ℂ) :
    radianRevZeroC K (radianStepC K (radianRevZeroC K (radianStepC K z))) = z := by
  rcases z with ⟨X, p⟩; unfold radianRevZeroC radianStepC; dsimp only
  have h1 : -(X + p + (K : ℂ) * Complex.sin X) + (p + (K : ℂ) * Complex.sin X +
      (K : ℂ) * Complex.sin (X + p + (K : ℂ) * Complex.sin X)) +
      (K : ℂ) * Complex.sin (-(X + p + (K : ℂ) * Complex.sin X)) = -X := by
    rw [Complex.sin_neg]; ring
  have h2 : p + (K : ℂ) * Complex.sin X + (K : ℂ) * Complex.sin (X + p + (K : ℂ) * Complex.sin X) +
      (K : ℂ) * Complex.sin (-(X + p + (K : ℂ) * Complex.sin X)) = p + (K : ℂ) * Complex.sin X := by
    rw [Complex.sin_neg]; ring
  rw [h1, h2, Complex.sin_neg]; ext <;> ring

lemma radianStepC_add_two_pi (K : ℝ) (z : ℂ × ℂ) :
    radianStepC K (z.1 + 2 * (Real.pi : ℂ), z.2) =
      ((radianStepC K z).1 + 2 * (Real.pi : ℂ), (radianStepC K z).2) := by
  unfold radianStepC; dsimp only; rw [Complex.sin_add_two_pi]; ext <;> ring

lemma radianRevZeroC_sub_two_pi (K : ℝ) (z : ℂ × ℂ) :
    radianRevZeroC K (z.1 - 2 * (Real.pi : ℂ), z.2) =
      ((radianRevZeroC K z).1 + 2 * (Real.pi : ℂ), (radianRevZeroC K z).2) := by
  unfold radianRevZeroC; dsimp only
  have hsin : Complex.sin (z.1 - 2 * (Real.pi : ℂ)) = Complex.sin z.1 := by
    have := Complex.sin_add_two_pi (z.1 - 2 * (Real.pi : ℂ)); simpa using this.symm
  rw [hsin]; ext <;> ring

lemma radianRevZeroC_add_two_pi (K : ℝ) (z : ℂ × ℂ) :
    radianRevZeroC K (z.1 + 2 * (Real.pi : ℂ), z.2) =
      ((radianRevZeroC K z).1 - 2 * (Real.pi : ℂ), (radianRevZeroC K z).2) := by
  unfold radianRevZeroC; dsimp only; rw [Complex.sin_add_two_pi]; ext <;> ring

private lemma hasFDerivAt_comp_fst {g : ℂ → ℂ} {g' : ℂ} {z : ℂ × ℂ} (hg : HasDerivAt g g' z.1) :
    HasFDerivAt (fun w : ℂ × ℂ => g w.1) (g' • ContinuousLinearMap.fst ℂ ℂ ℂ) z := by
  have h1 := hg.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℂ) (p := z))
  have heq : ContinuousLinearMap.toSpanSingleton ℂ g' ∘SL ContinuousLinearMap.fst ℂ ℂ ℂ =
      g' • ContinuousLinearMap.fst ℂ ℂ ℂ :=
    ContinuousLinearMap.ext fun v => by simp [smul_eq_mul, mul_comm]
  rwa [heq] at h1

lemma radianStepC_hasFDerivAt (K : ℝ) (z : ℂ × ℂ) :
    DifferentiableAt ℂ (radianStepC K) z ∧
    jacMat (radianStepC K) z = !![1 + (K : ℂ) * Complex.cos z.1, 1; (K : ℂ) * Complex.cos z.1, 1] := by
  have hfst := hasFDerivAt_fst (𝕜 := ℂ) (p := z)
  have hsnd := hasFDerivAt_snd (𝕜 := ℂ) (p := z)
  have hsin : HasFDerivAt (fun w : ℂ × ℂ => (K : ℂ) * Complex.sin w.1)
      (((K : ℂ) * Complex.cos z.1) • ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
    hasFDerivAt_comp_fst ((Complex.hasDerivAt_sin z.1).const_mul (K : ℂ))
  have h := ((hfst.add hsnd).add hsin).prodMk (hsnd.add hsin)
  refine ⟨h.differentiableAt, jacMat_eq_of_hasFDerivAt h (by simp [add_comm]) (by simp)⟩

lemma slowToRad_differentiableAt_and_det {ρ K : ℝ} {z : ℂ × ℂ}
    (hρ : 0 ≤ ρ) (hz : z.1 ∈ strip (ρ + 1)) (hK : |K| ≤ kMaxInv (ρ + 1)) :
    DifferentiableAt ℂ (slowToRad K) z ∧ (jacMat (slowToRad K) z).det = (aOfK K : ℂ) := by
  have hKs : |K| ≤ kMaxSlow (ρ + 3) := by
    simpa [add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using hK.trans (kMaxInv_le_kMaxSlow (by linarith))
  have hKs1 : |K| ≤ kMaxSlow (ρ + 1) := hKs.trans (by unfold kMaxSlow; gcongr; linarith)
  have hopen := isOpen_strip (ρ + 1)
  have hφ_at : DifferentiableAt ℂ (φSlow K) z.1 :=
    (φSlow_differentiableOn hKs1).differentiableAt (hopen.mem_nhds hz)
  have hφ'_at : DifferentiableAt ℂ (deriv (φSlow K)) z.1 :=
    ((φSlow_differentiableOn hKs1).analyticOnNhd hopen).deriv.differentiableOn.differentiableAt (hopen.mem_nhds hz)
  have hL_at : DifferentiableAt ℂ (LSlow K) z.1 :=
    (LSlow_differentiableOn hKs1).differentiableAt (hopen.mem_nhds hz)
  have hφ'_ne : deriv (φSlow K) z.1 ≠ 0 := by
    have hz_le : |z.1.im| ≤ ρ + 1 := le_of_lt (mem_strip.mp hz)
    exact deriv_φSlow_ne_zero (ρ := ρ + 1) (by linarith) (by linarith) hK
  have hsnd := hasFDerivAt_snd (𝕜 := ℂ) (p := z)
  have h1 : HasFDerivAt (fun w : ℂ × ℂ => φSlow K w.1)
      (deriv (φSlow K) z.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasFDerivAt_comp_fst hφ_at.hasDerivAt
  have hL_f : HasFDerivAt (fun w : ℂ × ℂ => LSlow K w.1)
      (deriv (LSlow K) z.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasFDerivAt_comp_fst hL_at.hasDerivAt
  have hnum : HasFDerivAt (fun w : ℂ × ℂ => (aOfK K : ℂ) * w.2)
      ((aOfK K : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := hsnd.const_mul (aOfK K : ℂ)
  have hinv : HasFDerivAt (fun w : ℂ × ℂ => (deriv (φSlow K) w.1)⁻¹)
      ((-deriv (deriv (φSlow K)) z.1 / deriv (φSlow K) z.1 ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
    hasFDerivAt_comp_fst (hφ'_at.hasDerivAt.inv hφ'_ne)
  have hdiv : HasFDerivAt (fun w : ℂ × ℂ => (aOfK K : ℂ) * w.2 / deriv (φSlow K) w.1)
      (((aOfK K : ℂ) * z.2) • ((-deriv (deriv (φSlow K)) z.1 / deriv (φSlow K) z.1 ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
        (deriv (φSlow K) z.1)⁻¹ • ((aOfK K : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) z :=
    (hnum.mul hinv).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [div_eq_mul_inv])
  have hfull : HasFDerivAt (slowToRad K)
      ((deriv (φSlow K) z.1 • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (deriv (LSlow K) z.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
          (((aOfK K : ℂ) * z.2) • ((-deriv (deriv (φSlow K)) z.1 / deriv (φSlow K) z.1 ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
            (deriv (φSlow K) z.1)⁻¹ • ((aOfK K : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)))) z :=
    (h1.prodMk (hL_f.add hdiv)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hjac := jacMat_eq_of_hasFDerivAt (M := !![deriv (φSlow K) z.1, 0;
      deriv (LSlow K) z.1 - (aOfK K : ℂ) * z.2 * deriv (deriv (φSlow K)) z.1 / deriv (φSlow K) z.1 ^ 2,
      (aOfK K : ℂ) / deriv (φSlow K) z.1]) hfull
    (by simp [smul_eq_mul]; field_simp [hφ'_ne]; ring)
    (by simp [smul_eq_mul]; field_simp [hφ'_ne])
  refine ⟨hfull.differentiableAt, ?_⟩
  rw [hjac, Matrix.det_fin_two]; simp; field_simp [hφ'_ne]

lemma radToSlow_differentiableAt {ρ K : ℝ} {z : ℂ × ℂ}
    (hρ : 0 ≤ ρ) (hz : z.1 ∈ strip ρ) (hK : |K| ≤ kMaxInv ρ) :
    DifferentiableAt ℂ (radToSlow K) z := by
  have hKs : |K| ≤ kMaxSlow (ρ + 2) := hK.trans (kMaxInv_le_kMaxSlow hρ)
  have hinv_at : DifferentiableAt ℂ (φSlowInv K) z.1 :=
    (φSlowInv_differentiableOn hρ hK).differentiableAt ((isOpen_strip ρ).mem_nhds hz)
  have hq_mem := (φSlowInv_spec hρ (le_of_lt (mem_strip.mp hz)) hK).1
  rw [mem_closedBall, dist_eq_norm] at hq_mem
  have hq_strip : φSlowInv K z.1 ∈ strip (ρ + 2) := by
    rw [mem_strip] at hz ⊢
    have h1 : |(φSlowInv K z.1 - z.1).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hq_mem
    calc |(φSlowInv K z.1).im| = |(φSlowInv K z.1 - z.1).im + z.1.im| := by simp
      _ ≤ |(φSlowInv K z.1 - z.1).im| + |z.1.im| := abs_add_le _ _
      _ < ρ + 2 := by linarith
  have hopen2 := isOpen_strip (ρ + 2)
  have hφ'_at : DifferentiableAt ℂ (deriv (φSlow K)) (φSlowInv K z.1) :=
    ((φSlow_differentiableOn hKs).analyticOnNhd hopen2).deriv.differentiableOn.differentiableAt (hopen2.mem_nhds hq_strip)
  have hL_at : DifferentiableAt ℂ (LSlow K) (φSlowInv K z.1) :=
    (LSlow_differentiableOn hKs).differentiableAt (hopen2.mem_nhds hq_strip)
  have hq_f : DifferentiableAt ℂ (fun w : ℂ × ℂ => φSlowInv K w.1) z :=
    DifferentiableAt.comp (g := φSlowInv K) (f := Prod.fst) z hinv_at differentiableAt_fst
  have hφ'_f : DifferentiableAt ℂ (fun w : ℂ × ℂ => deriv (φSlow K) (φSlowInv K w.1)) z :=
    DifferentiableAt.comp (g := deriv (φSlow K)) (f := fun w : ℂ × ℂ => φSlowInv K w.1) z hφ'_at hq_f
  have hL_f : DifferentiableAt ℂ (fun w : ℂ × ℂ => LSlow K (φSlowInv K w.1)) z :=
    DifferentiableAt.comp (g := LSlow K) (f := fun w : ℂ × ℂ => φSlowInv K w.1) z hL_at hq_f
  have hsnd_f : DifferentiableAt ℂ (fun w : ℂ × ℂ => deriv (φSlow K) (φSlowInv K w.1) * (w.2 - LSlow K (φSlowInv K w.1)) / (aOfK K : ℂ)) z := by
    have hmul := (hφ'_f.mul (differentiableAt_snd.sub hL_f)).mul (differentiableAt_const ((aOfK K : ℂ)⁻¹))
    exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [div_eq_mul_inv])
  exact hq_f.prodMk hsnd_f

lemma slowToRad_zero {K : ℝ} (hK0 : 0 < K) (hK : K ≤ kMaxSlow 0) :
    slowToRad K (0, 0) = (0, (Splitting.R01.pSaddle K : ℂ)) := by
  have hKa : |K| ≤ kMaxSlow 0 := by rwa [abs_of_pos hK0]
  unfold slowToRad LSlow; dsimp only
  simp only [φSlow_zero hKa, NSlow_zero hKa, mul_zero, zero_div, add_zero, sub_zero, zero_sub]
  have hneg : -φSlow K (-(ω : ℂ)) = φSlow K (ω : ℂ) := by
    rw [φSlow_neg (ρ := 0) (by simp) hKa, neg_neg]
  rw [hneg]
  exact Prod.ext rfl (Complex.ext (φSlow_omega_re_eq_pSaddle hK0 hK) (φSlow_real_im hKa))

/-! ## 2. Realness, 1-step holomorphy & `det = 1`, and 3-step conjugacy / reversibility -/

lemma slowStep_real_im {K : ℝ} (hKinv : |K| ≤ kMaxInv 5) (x y : ℝ) :
    (slowStep K (x, y)).1.im = 0 ∧ (slowStep K (x, y)).2.im = 0 := by
  have hKs1 : |K| ≤ kMaxSlow 1 :=
    (hKinv.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hKs0 : |K| ≤ kMaxSlow 0 := hKs1.trans (by unfold kMaxSlow; gcongr; norm_num)
  have h1 := slowToRad_real_im (q := x) (Y := y) hKs1
  set X := (slowToRad K (x, y)).1.re
  set p := (slowToRad K (x, y)).2.re
  have hrad_re : slowToRad K (x, y) = ((X : ℂ), (p : ℂ)) :=
    Prod.ext (Complex.ext rfl h1.1) (Complex.ext rfl h1.2)
  have hstep_re : radianStepC K (slowToRad K (x, y)) =
      (((X + p + K * Real.sin X : ℝ) : ℂ), ((p + K * Real.sin X : ℝ) : ℂ)) := by
    rw [hrad_re]; unfold radianStepC; dsimp only; ext <;> simp [← Complex.ofReal_sin]
  unfold slowStep; rw [hstep_re]; unfold radToSlow; dsimp only
  have hq_im : (φSlowInv K ((X + p + K * Real.sin X : ℝ) : ℂ)).im = 0 :=
    φSlowInv_real_im (hKinv.trans (by unfold kMaxInv; gcongr; norm_num))
  set q' := (φSlowInv K ((X + p + K * Real.sin X : ℝ) : ℂ)).re
  have hq'_eq : φSlowInv K ((X + p + K * Real.sin X : ℝ) : ℂ) = (q' : ℂ) := Complex.ext rfl hq_im
  rw [hq'_eq]
  refine ⟨by simp, ?_⟩
  have hφ_shift : DifferentiableOn ℂ (fun w => φSlow K (w + (q' : ℂ))) (ball 0 1) :=
    (φSlow_differentiableOn hKs1).comp (differentiableOn_id.add (differentiableOn_const _))
      (fun w hw => by
        rw [mem_strip, Complex.add_im, Complex.ofReal_im, add_zero]
        exact (Complex.abs_im_le_norm _).trans_lt (mem_ball_zero_iff.mp hw))
  have h0 := deriv_real_im_on_ball hφ_shift
    (fun t _ => by
      rw [show (t : ℂ) + (q' : ℂ) = ((t + q' : ℝ) : ℂ) by push_cast; rfl]
      exact φSlow_real_im hKs0) 0 (by norm_num)
  simp only [Complex.ofReal_zero] at h0
  have hd_im : (deriv (φSlow K) (q' : ℂ)).im = 0 := by
    have hder_eq : deriv (fun w => φSlow K (w + (q' : ℂ))) 0 = deriv (φSlow K) (q' : ℂ) := by
      simpa using deriv_comp_add_const (φSlow K) (q' : ℂ) 0
    rwa [hder_eq] at h0
  have hL_im : (LSlow K (q' : ℂ)).im = 0 := LSlow_real_im hKs0
  have hφ'_re : deriv (φSlow K) (q' : ℂ) = ((deriv (φSlow K) (q' : ℂ)).re : ℂ) := Complex.ext rfl hd_im
  have hL_re : LSlow K (q' : ℂ) = ((LSlow K (q' : ℂ)).re : ℂ) := Complex.ext rfl hL_im
  rw [hφ'_re, hL_re, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div]; simp

private lemma radianStepC_slowToRad_im_lt {K : ℝ} (hK0 : 0 < K) (hKinv5 : |K| ≤ kMaxInv 5)
    (ha_sm : aOfK K ≤ 1 / 12) {z : ℂ × ℂ} (hq : |z.1.im| ≤ 2) (hY : ‖z.2‖ ≤ 3) :
    |(radianStepC K (slowToRad K z)).1.im| < 4 := by
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have hKslow5 : |K| ≤ kMaxSlow 5 :=
    (hKinv5.trans (by unfold kMaxInv; gcongr; norm_num : kMaxInv 5 ≤ kMaxInv 3)).trans
      (by simpa [show (3 : ℝ) + 2 = 5 by norm_num] using kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 3))
  have hKslow4 : |K| ≤ kMaxSlow 4 := hKslow5.trans (by unfold kMaxSlow; gcongr; norm_num)
  have hKslow2 : |K| ≤ kMaxSlow 2 := hKslow5.trans (by unfold kMaxSlow; gcongr; norm_num)
  rw [radianStepC_slowToRad_fst (ρ := 2) hq hKslow2]
  have hK_e15 : |K| ≤ (1 / 4 : ℝ) * Real.exp (-15) := by
    unfold kMaxInv at hKinv5; norm_num at hKinv5; exact hKinv5
  have hK_e7 : |K| ≤ (1 / 48 : ℝ) * Real.exp (-7) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he8 : (12 : ℝ) ≤ Real.exp 8 := by
      have hp : (2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
      rw [← Real.exp_natCast_mul] at hp; norm_num at hp; linarith
    have he_rel : Real.exp (-15) ≤ (1 / 12 : ℝ) * Real.exp (-7) := by
      have hmul : Real.exp (-15) * Real.exp 8 = Real.exp (-7) := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-15)]
    linarith
  have hξ_le : ‖ξSlow K (z.1 + (ω : ℂ))‖ ≤ 1 / 2 := by
    have hξ := norm_ξSlow_le (ρ := 2) (q := z.1 + (ω : ℂ)) (by simpa using hq) hKslow2
    have h3 : Real.exp (-7) * Real.exp 2 ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have h4 : |K| * Real.exp 2 ≤ 1 / 48 := by nlinarith [Real.exp_pos 2]
    linarith
  have hφ' : 1 / 2 ≤ ‖deriv (φSlow K) z.1‖ := by
    have hmem2 : z.1 ∈ strip ((4 : ℝ) - 1) := by rw [mem_strip]; linarith
    have hd := norm_deriv_ξSlow_le (ρ := 4) (δ := 1) (q := z.1) (by norm_num) hmem2 hKslow4
    have hφ_d : deriv (φSlow K) z.1 = 1 + deriv (ξSlow K) z.1 := by
      have hd_ξ := (ξSlow_differentiableOn hKslow4).differentiableAt
        ((isOpen_strip 4).mem_nhds (by rw [mem_strip]; linarith))
      have hfun : φSlow K = id + ξSlow K := rfl
      rw [hfun]
      exact ((hasDerivAt_id z.1).add hd_ξ.hasDerivAt).deriv
    have h3 : Real.exp (-7) * Real.exp 4 ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have h4 : |K| * Real.exp 4 ≤ 1 / 48 := by nlinarith [Real.exp_pos 4]
    rw [hφ_d]
    have htri := norm_sub_norm_le (1 : ℂ) (-deriv (ξSlow K) z.1)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
  have hN_le : ‖NSlow K z.1‖ ≤ 1 / 2 := by
    have hK_n : |K| ≤ (1 / 4 : ℝ) * Real.exp (-(2 * 2 + 1)) :=
      hK_e15.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num))
    have hN := norm_NSlow_sub_approx_le (ρ := 2) (q := z.1) (by norm_num) hq hK_n
    have hsin3 : ‖Complex.sin (3 * z.1)‖ ≤ Real.exp 6 := by
      refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have h3 : |(3 * z.1).im| = 3 * |z.1.im| := by simp [abs_mul]
      rw [h3]; linarith
    have htri := norm_add_le (NSlow K z.1 - (K : ℂ) ^ 3 / 24 * Complex.sin (3 * z.1))
      ((K : ℂ) ^ 3 / 24 * Complex.sin (3 * z.1))
    rw [sub_add_cancel] at htri
    have hterm2 : ‖(K : ℂ) ^ 3 / 24 * Complex.sin (3 * z.1)‖ ≤ |K| ^ 3 / 24 * Real.exp 6 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hsin3 (by positivity)
    have hKe6 : |K| * Real.exp 6 ≤ 1 / 48 := by
      have h5 : Real.exp (-7) * Real.exp 6 ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith [Real.exp_pos 6]
    have hKe11 : |K| ^ 2 * Real.exp 11 ≤ 1 / 100 := by
      have h5 : (Real.exp (-7)) ^ 2 * Real.exp 11 ≤ 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
      have h6 : |K| ^ 2 ≤ ((1 / 48 : ℝ) * Real.exp (-7)) ^ 2 := pow_le_pow_left₀ (abs_nonneg K) hK_e7 2
      nlinarith [Real.exp_pos 11]
    have hK1 : |K| ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-7 : ℝ) ≤ 0)]
    have hKsq : |K| ^ 2 ≤ 1 := by nlinarith [abs_nonneg K]
    have h1' : 40 * Real.exp (5 * 2 + 1) * |K| ^ 4 ≤ 40 * (1 / 100) * 1 := by
      rw [show (5 * 2 + 1 : ℝ) = 11 by norm_num]
      have ha : 40 * Real.exp 11 * |K| ^ 4 = 40 * (|K| ^ 2 * Real.exp 11) * |K| ^ 2 := by ring
      rw [ha]; nlinarith [sq_nonneg |K|]
    have h2' : |K| ^ 3 / 24 * Real.exp 6 ≤ (1 / 48) * 1 / 24 := by
      have hb : |K| ^ 3 / 24 * Real.exp 6 = (|K| * Real.exp 6) * |K| ^ 2 / 24 := by ring
      rw [hb]; nlinarith [sq_nonneg |K|]
    linarith
  have hdiv_le : ‖(aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, div_le_iff₀ (by linarith)]
    have : aOfK K * ‖z.2‖ ≤ 3 * aOfK K := (mul_le_mul_of_nonneg_left hY ha0.le).trans_eq (by ring)
    linarith
  change |(z.1 + (ω : ℂ) + ξSlow K (z.1 + (ω : ℂ)) + NSlow K z.1 / 2 +
      (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im| < 4
  have hrew : (z.1 + (ω : ℂ) + ξSlow K (z.1 + (ω : ℂ)) + NSlow K z.1 / 2 +
      (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im =
      z.1.im + (ξSlow K (z.1 + (ω : ℂ))).im + (NSlow K z.1).im / 2 +
      ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im := by simp
  rw [hrew]
  have t1 := abs_add_le (z.1.im + (ξSlow K (z.1 + (ω : ℂ))).im + (NSlow K z.1).im / 2)
    ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im
  have t2 := abs_add_le (z.1.im + (ξSlow K (z.1 + (ω : ℂ))).im) ((NSlow K z.1).im / 2)
  have t3 := abs_add_le z.1.im (ξSlow K (z.1 + (ω : ℂ))).im
  have i1 := Complex.abs_im_le_norm (ξSlow K (z.1 + (ω : ℂ)))
  have i2 : |(NSlow K z.1).im / 2| ≤ ‖NSlow K z.1‖ / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Complex.abs_im_le_norm (NSlow K z.1)]
  have i3 := Complex.abs_im_le_norm ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1)
  linarith

lemma slowStep_diff_and_det {K : ℝ} (hK0 : 0 < K) (hKinv5 : |K| ≤ kMaxInv 5)
    {z : ℂ × ℂ} (hq : |z.1.im| < 2) (hqd : ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4)
    (hrad_im : |(radianStepC K (slowToRad K z)).1.im| < 4) :
    DifferentiableAt ℂ (slowStep K) z ∧ (jacMat (slowStep K) z).det = 1 := by
  have hKinv4 : |K| ≤ kMaxInv 4 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKinv3 : |K| ≤ kMaxInv (2 + 1) := by
    have h : |K| ≤ kMaxInv 3 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
    norm_num; exact h
  have hKinv31 : |K| ≤ kMaxInv (3 + 1) := by norm_num; exact hKinv4
  have hto := slowToRad_differentiableAt_and_det (ρ := 2) (z := z) (by norm_num) (by rw [mem_strip]; linarith) hKinv3
  have hrad := radianStepC_hasFDerivAt K (slowToRad K z)
  have hback := radToSlow_differentiableAt (ρ := 4) (z := radianStepC K (slowToRad K z))
    (by norm_num) (by rw [mem_strip]; exact hrad_im) hKinv4
  have hcomp_d : DifferentiableAt ℂ (slowStep K) z := hback.comp z (hrad.1.comp z hto.1)
  set w := slowStep K z
  have hw_im : |w.1.im| < 3 := by
    have h1 : |(w.1 - (z.1 + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans hqd
    calc |w.1.im| = |(w.1 - (z.1 + (ω : ℂ))).im + z.1.im| := by simp
      _ ≤ |(w.1 - (z.1 + (ω : ℂ))).im| + |z.1.im| := abs_add_le _ _
      _ < 3 := by linarith
  have hto_w := slowToRad_differentiableAt_and_det (ρ := 3) (z := w) (by norm_num) (by rw [mem_strip]; linarith) hKinv31
  have hinv_nhds : radToSlow K ∘ slowToRad K =ᶠ[𝓝 w] id := by
    have hopen : IsOpen { u : ℂ × ℂ | |u.1.im| < 3 } :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const
    filter_upwards [hopen.mem_nhds hw_im] with u hu
    exact radToSlow_slowToRad (ρ := 3) (by norm_num) hK0 (le_of_lt hu) hKinv31
  have hback_w : slowToRad K w = radianStepC K (slowToRad K z) :=
    slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hrad_im.le hKinv4
  have hjac_id : jacMat (radToSlow K) (radianStepC K (slowToRad K z)) * jacMat (slowToRad K) w = 1 := by
    rw [← hback_w, ← jacMat_comp (by rwa [hback_w]) hto_w.1, jacMat_congr_nhds hinv_nhds, jacMat_id]
  have hdet_back : (jacMat (radToSlow K) (radianStepC K (slowToRad K z))).det * (aOfK K : ℂ) = 1 := by
    have h := congrArg Matrix.det hjac_id
    rw [Matrix.det_mul, hto_w.2, Matrix.det_one] at h; exact h
  have h_rs : DifferentiableAt ℂ (radianStepC K ∘ slowToRad K) z := hrad.1.comp z hto.1
  have hjac_step : jacMat (slowStep K) z =
      jacMat (radToSlow K) (radianStepC K (slowToRad K z)) *
      jacMat (radianStepC K) (slowToRad K z) * jacMat (slowToRad K) z := by
    change jacMat (radToSlow K ∘ (radianStepC K ∘ slowToRad K)) z = _
    rw [jacMat_comp (g := radToSlow K) (f := radianStepC K ∘ slowToRad K) hback h_rs,
      jacMat_comp (g := radianStepC K) (f := slowToRad K) hrad.1 hto.1, Matrix.mul_assoc]
    rfl
  have hdet_rad : (jacMat (radianStepC K) (slowToRad K z)).det = 1 := by
    rw [hrad.2, Matrix.det_fin_two]; simp
  refine ⟨hcomp_d, ?_⟩
  rw [hjac_step, Matrix.det_mul, Matrix.det_mul, hdet_rad, mul_one, hto.2]; exact hdet_back

private lemma slowStep3_rev_invol_of_conj {K : ℝ} (hK0 : 0 < K) (hKinv5 : |K| ≤ kMaxInv 5)
    (hconj : ∀ w ∈ ball (0 : ℂ × ℂ) (1 / 2),
      |(slowStep3 K w).1.im| < 7 / 4 ∧
      slowToRad K (slowStep3 K w) =
        ((radianStepC K (radianStepC K (radianStepC K (slowToRad K w)))).1 - 2 * (Real.pi : ℂ),
         (radianStepC K (radianStepC K (radianStepC K (slowToRad K w)))).2))
    {z : ℂ × ℂ} (hz12 : z ∈ ball (0 : ℂ × ℂ) (1 / 2))
    (hz_in : slowStep3 K z ∈ ball (0 : ℂ × ℂ) (1 / 2)) :
    slowRev (slowStep3 K (slowRev (slowStep3 K z))) = z := by
  have hKinv3 : |K| ≤ kMaxInv (2 + 1) := by
    have h : |K| ≤ kMaxInv 3 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
    norm_num; exact h
  have hKslow2 : |K| ≤ kMaxSlow 2 :=
    (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hrev_in : slowRev (slowStep3 K z) ∈ ball (0 : ℂ × ℂ) (1 / 2) := by
    rw [mem_ball, dist_zero_right] at hz_in ⊢; simpa [slowRev, Prod.norm_def] using hz_in
  have hrad1 := (hconj z hz12).2
  have hrad2 := (hconj (slowRev (slowStep3 K z)) hrev_in).2
  have him2 := (hconj (slowRev (slowStep3 K z)) hrev_in).1
  have hrev_rad1 : slowToRad K (slowRev (slowStep3 K z)) = radianRevZeroC K (slowToRad K (slowStep3 K z)) :=
    slowToRad_revZero (ρ := 2) (by
      rw [mem_strip]
      have h1 : |(slowStep3 K z).1.im| < 1 / 2 :=
        (Complex.abs_im_le_norm _).trans_lt ((le_max_left ‖(slowStep3 K z).1‖ ‖(slowStep3 K z).2‖).trans_lt (mem_ball_zero_iff.mp hz_in))
      linarith) hKslow2
  have hrad_inv : ∀ w : ℂ × ℂ,
      radianRevZeroC K (radianStepC K (radianStepC K (radianStepC K
        (radianRevZeroC K (radianStepC K (radianStepC K (radianStepC K w))))))) = w := fun w => by
    have h := radianRevZeroC_radianStepC_invol K
    have h2 : radianStepC K (radianRevZeroC K (radianStepC K (radianStepC K (radianStepC K w)))) =
        radianRevZeroC K (radianStepC K (radianStepC K w)) := by
      have := congrArg (radianRevZeroC K) (h (radianStepC K (radianStepC K w)))
      rwa [radianRevZeroC_invol] at this
    have h3 : radianStepC K (radianRevZeroC K (radianStepC K (radianStepC K w))) =
        radianRevZeroC K (radianStepC K w) := by
      have := congrArg (radianRevZeroC K) (h (radianStepC K w))
      rwa [radianRevZeroC_invol] at this
    rw [h2, h3]; exact h w
  have hfull_rad : slowToRad K (slowRev (slowStep3 K (slowRev (slowStep3 K z)))) = slowToRad K z := by
    have h1 : slowToRad K (slowRev (slowStep3 K (slowRev (slowStep3 K z)))) =
        radianRevZeroC K (slowToRad K (slowStep3 K (slowRev (slowStep3 K z)))) :=
      slowToRad_revZero (ρ := 2) (by rw [mem_strip]; linarith) hKslow2
    rw [h1, hrad2, hrev_rad1, hrad1, radianRevZeroC_sub_two_pi, radianRevZeroC_sub_two_pi,
      radianStepC_add_two_pi, radianStepC_add_two_pi, radianStepC_add_two_pi, radianRevZeroC_add_two_pi]
    have hsub : ∀ u : ℂ × ℂ, (u.1 - 2 * (Real.pi : ℂ) + 2 * (Real.pi : ℂ), u.2) = u := fun ⟨a, b⟩ => by simp
    rw [hsub]; exact hrad_inv (slowToRad K z)
  have hq_lhs : |(slowRev (slowStep3 K (slowRev (slowStep3 K z)))).1.im| ≤ 2 := by
    change |-(slowStep3 K (slowRev (slowStep3 K z))).1.im| ≤ 2
    rw [abs_neg]; linarith [him2]
  have hq_rhs : |z.1.im| ≤ 2 := by
    have h1 : |z.1.im| < 1 / 2 := (Complex.abs_im_le_norm z.1).trans_lt ((le_max_left ‖z.1‖ ‖z.2‖).trans_lt (mem_ball_zero_iff.mp hz12))
    linarith
  have happly := congrArg (radToSlow K) hfull_rad
  rwa [radToSlow_slowToRad (ρ := 2) (by norm_num) hK0 hq_lhs hKinv3,
    radToSlow_slowToRad (ρ := 2) (by norm_num) hK0 hq_rhs hKinv3] at happly

private lemma slowStep3_three_steps_and_conj {K : ℝ} (hK0 : 0 < K) (hKinv5 : |K| ≤ kMaxInv 5)
    (hstep_disp : ∀ z : ℂ × ℂ, |z.1.im| ≤ 2 → ‖z.2‖ ≤ 3 →
      ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 ∧ ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 ∧
      |(radianStepC K (slowToRad K z)).1.im| < 4)
    {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) (1 / 2)) :
    let z1 := slowStep K z; let z2 := slowStep K z1; let z3 := slowStep K z2
    |z.1.im| < 1 ∧ ‖z.2‖ < 1 ∧ |z1.1.im| < 5 / 4 ∧ ‖z1.2‖ < 5 / 4 ∧
    |z2.1.im| < 3 / 2 ∧ ‖z2.2‖ < 3 / 2 ∧ |z3.1.im| < 7 / 4 ∧ ‖z3.2‖ < 7 / 4 ∧
    slowToRad K (slowStep3 K z) =
      ((radianStepC K (radianStepC K (radianStepC K (slowToRad K z)))).1 - 2 * (Real.pi : ℂ),
       (radianStepC K (radianStepC K (radianStepC K (slowToRad K z)))).2) := by
  have hKinv4 : |K| ≤ kMaxInv 4 := hKinv5.trans (by unfold kMaxInv; gcongr; norm_num)
  have hKslow2 : |K| ≤ kMaxSlow 2 :=
    (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  rw [mem_ball, dist_zero_right] at hz
  have hq0 : |z.1.im| < 1 / 2 := (Complex.abs_im_le_norm z.1).trans_lt ((le_max_left _ _).trans_lt hz)
  have hY0 : ‖z.2‖ < 1 / 2 := (le_max_right _ _).trans_lt hz
  obtain ⟨hqd1, hYd1, hrim1⟩ := hstep_disp z (by linarith) (by linarith)
  set z1 := slowStep K z
  have hq1 : |z1.1.im| < 5 / 4 := by
    have h1 : |(z1.1 - (z.1 + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans hqd1
    calc |z1.1.im| = |(z1.1 - (z.1 + (ω : ℂ))).im + z.1.im| := by simp
      _ ≤ |(z1.1 - (z.1 + (ω : ℂ))).im| + |z.1.im| := abs_add_le _ _
      _ < 5 / 4 := by linarith
  have hY1 : ‖z1.2‖ < 5 / 4 := by have h := norm_add_le (z1.2 - z.2) z.2; rw [sub_add_cancel] at h; linarith
  obtain ⟨hqd2, hYd2, hrim2⟩ := hstep_disp z1 (by linarith) (by linarith)
  set z2 := slowStep K z1
  have hq2 : |z2.1.im| < 3 / 2 := by
    have h1 : |(z2.1 - (z1.1 + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans hqd2
    calc |z2.1.im| = |(z2.1 - (z1.1 + (ω : ℂ))).im + z1.1.im| := by simp
      _ ≤ |(z2.1 - (z1.1 + (ω : ℂ))).im| + |z1.1.im| := abs_add_le _ _
      _ < 3 / 2 := by linarith
  have hY2 : ‖z2.2‖ < 3 / 2 := by have h := norm_add_le (z2.2 - z1.2) z1.2; rw [sub_add_cancel] at h; linarith
  obtain ⟨hqd3, hYd3, hrim3⟩ := hstep_disp z2 (by linarith) (by linarith)
  set z3 := slowStep K z2
  have hq3 : |z3.1.im| < 7 / 4 := by
    have h1 : |(z3.1 - (z2.1 + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans hqd3
    calc |z3.1.im| = |(z3.1 - (z2.1 + (ω : ℂ))).im + z2.1.im| := by simp
      _ ≤ |(z3.1 - (z2.1 + (ω : ℂ))).im| + |z2.1.im| := abs_add_le _ _
      _ < 7 / 4 := by linarith
  have hY3 : ‖z3.2‖ < 7 / 4 := by have h := norm_add_le (z3.2 - z2.2) z2.2; rw [sub_add_cancel] at h; linarith
  have hr1 : slowToRad K z1 = radianStepC K (slowToRad K z) :=
    slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hrim1.le hKinv4
  have hr2 : slowToRad K z2 = radianStepC K (slowToRad K z1) :=
    slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hrim2.le hKinv4
  have hr3 : slowToRad K z3 = radianStepC K (slowToRad K z2) :=
    slowToRad_radToSlow (ρ := 4) (by norm_num) hK0 hrim3.le hKinv4
  have hsub2pi : slowToRad K (z3.1 - 2 * (Real.pi : ℂ), z3.2) =
      ((slowToRad K z3).1 - 2 * (Real.pi : ℂ), (slowToRad K z3).2) := by
    have hφ_sub : φSlow K (z3.1 - 2 * (Real.pi : ℂ)) = φSlow K z3.1 - 2 * (Real.pi : ℂ) := by
      have h := φSlow_add_two_pi (ρ := 2) (q := z3.1 - 2 * (Real.pi : ℂ)) (by simpa using hq3.le.trans (by norm_num)) hKslow2
      rw [sub_add_cancel] at h; linear_combination -h
    have hL_sub : LSlow K (z3.1 - 2 * (Real.pi : ℂ)) = LSlow K z3.1 := by
      have h := LSlow_add_two_pi (ρ := 2) (q := z3.1 - 2 * (Real.pi : ℂ)) (by simpa using hq3.le.trans (by norm_num)) hKslow2
      rw [sub_add_cancel] at h; exact h.symm
    have hd_sub : deriv (φSlow K) (z3.1 - 2 * (Real.pi : ℂ)) = deriv (φSlow K) z3.1 := by
      have hmem : z3.1 - 2 * (Real.pi : ℂ) ∈ strip 2 := by rw [mem_strip]; simpa using hq3.trans (by norm_num : (7 / 4 : ℝ) < 2)
      have h := deriv_φSlow_add_two_pi (ρ := 2) hmem hKslow2
      rw [sub_add_cancel] at h; exact h.symm
    unfold slowToRad; dsimp only; rw [hφ_sub, hL_sub, hd_sub]
  refine ⟨by linarith, by linarith, hq1, hY1, hq2, hY2, hq3, hY3, ?_⟩
  change slowToRad K (z3.1 - 2 * (Real.pi : ℂ), z3.2) = _
  rw [hsub2pi, hr3, hr2, hr1]

private lemma slowStep3_diff_det_at {K : ℝ} (hK0 : 0 < K) (hKinv5 : |K| ≤ kMaxInv 5)
    (hstep_disp : ∀ z : ℂ × ℂ, |z.1.im| ≤ 2 → ‖z.2‖ ≤ 3 →
      ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 ∧ ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 ∧
      |(radianStepC K (slowToRad K z)).1.im| < 4)
    {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) (1 / 2)) :
    DifferentiableAt ℂ (slowStep3 K) z ∧ (jacMat (slowStep3 K) z).det = 1 := by
  obtain ⟨hq0, hY0, hq1, hY1, hq2, hY2, _, _, _⟩ := slowStep3_three_steps_and_conj hK0 hKinv5 hstep_disp hz
  obtain ⟨d1q, _, rim1⟩ := hstep_disp z (by linarith) (by linarith)
  obtain ⟨d2q, _, rim2⟩ := hstep_disp (slowStep K z) (by linarith) (by linarith)
  obtain ⟨d3q, _, rim3⟩ := hstep_disp (slowStep K (slowStep K z)) (by linarith) (by linarith)
  have h1 := slowStep_diff_and_det hK0 hKinv5 (by linarith) d1q rim1
  have h2 := slowStep_diff_and_det hK0 hKinv5 (by linarith) d2q rim2
  have h3 := slowStep_diff_and_det hK0 hKinv5 (by linarith) d3q rim3
  let sh : ℂ × ℂ → ℂ × ℂ := fun w => (w.1 - 2 * (Real.pi : ℂ), w.2)
  have hsh : HasFDerivAt sh (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (slowStep K (slowStep K (slowStep K z))) := by
    have hf := (hasFDerivAt_fst (𝕜 := ℂ) (p := slowStep K (slowStep K (slowStep K z)))).sub
      (hasFDerivAt_const (2 * (Real.pi : ℂ)) (slowStep K (slowStep K (slowStep K z))))
    have hs := hasFDerivAt_snd (𝕜 := ℂ) (p := slowStep K (slowStep K (slowStep K z)))
    have hpr := hf.prodMk hs
    have hid : ((ContinuousLinearMap.fst ℂ ℂ ℂ - 0).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ) := ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp
    rwa [hid] at hpr
  have hjac_sh : jacMat sh (slowStep K (slowStep K (slowStep K z))) = 1 :=
    jacMat_eq_of_hasFDerivAt hsh (by simp) (by simp)
  have hrew : slowStep3 K = sh ∘ (slowStep K ∘ (slowStep K ∘ slowStep K)) := rfl
  have hc12 : DifferentiableAt ℂ (slowStep K ∘ slowStep K) z :=
    DifferentiableAt.comp (g := slowStep K) (f := slowStep K) z h2.1 h1.1
  have hc123 : DifferentiableAt ℂ (slowStep K ∘ (slowStep K ∘ slowStep K)) z :=
    DifferentiableAt.comp (g := slowStep K) (f := slowStep K ∘ slowStep K) z h3.1 hc12
  have hd_all : DifferentiableAt ℂ (sh ∘ (slowStep K ∘ (slowStep K ∘ slowStep K))) z :=
    DifferentiableAt.comp (g := sh) (f := slowStep K ∘ (slowStep K ∘ slowStep K)) z hsh.differentiableAt hc123
  refine ⟨by rw [hrew]; exact hd_all, ?_⟩
  rw [hrew, jacMat_comp (g := sh) (f := slowStep K ∘ (slowStep K ∘ slowStep K)) hsh.differentiableAt hc123,
    jacMat_comp (g := slowStep K) (f := slowStep K ∘ slowStep K) h3.1 hc12,
    jacMat_comp (g := slowStep K) (f := slowStep K) h2.1 h1.1]
  dsimp only [Function.comp_apply]
  rw [hjac_sh, one_mul, Matrix.det_mul, Matrix.det_mul, h3.2, h2.2, h1.2, mul_one, mul_one]

/-- Holomorphy, `det = 1`, radian conjugacy, realness, and reversibility of `slowStep3 K` on `ball 0 (1/2)`. -/
theorem slowStep3_holo_det_rev :
    ∃ K₀ : ℝ, 0 < K₀ ∧ K₀ ≤ kMaxInv 5 ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        DifferentiableOn ℂ (slowStep3 K) (ball (0 : ℂ × ℂ) (1 / 2)) ∧
        (∀ z ∈ ball (0 : ℂ × ℂ) (1 / 2), (jacMat (slowStep3 K) z).det = 1) ∧
        (∀ z ∈ ball (0 : ℂ × ℂ) (1 / 2),
          slowToRad K (slowStep3 K z) =
            ((radianStepC K (radianStepC K (radianStepC K (slowToRad K z)))).1 - 2 * (Real.pi : ℂ),
             (radianStepC K (radianStepC K (radianStepC K (slowToRad K z)))).2)) ∧
        (∀ z ∈ ball (0 : ℂ × ℂ) (1 / 4), slowRev (slowStep3 K (slowRev (slowStep3 K z))) = z) ∧
        (∀ x y : ℝ, |x| < 1 / 2 → |y| < 1 / 2 →
          (slowStep3 K (x, y)).1.im = 0 ∧ (slowStep3 K (x, y)).2.im = 0) := by
  obtain ⟨K₁, C₁, hK₁, hC₁, hstep1⟩ := slowStep_asymp (ρ := 2) (R := 3) (by norm_num) (by norm_num)
  obtain ⟨K₃, C₃, hK₃, hC₃, hstep3⟩ := slowStep3_asymp (ρ := 1) (R := 1) (by norm_num) (by norm_num)
  let K₀ : ℝ := min (min K₁ K₃) (min (kMaxInv 5) (min (1 / (2000 * (C₁ + C₃ + 10))) (1 / 4)))
  have hKinv5_pos : 0 < kMaxInv 5 := by unfold kMaxInv; positivity
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hK₀_inv5 : K₀ ≤ kMaxInv 5 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨K₀, hK₀_pos, hK₀_inv5, ?_⟩
  intro K hK0 hKK₀
  have hKK₁ : K ≤ K₁ := hKK₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKK₃ : K ≤ K₃ := hKK₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK₀.trans hK₀_inv5
  have hK_small : K ≤ 1 / (2000 * (C₁ + C₃ + 10)) :=
    hKK₀.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hK_le14 : K ≤ 1 / 4 :=
    hKK₀.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have ha_le_K : aOfK K ≤ K := by
    have hsq : aOfK K ^ 2 ≤ K ^ 2 := by rw [aOfK_sq hK0.le]; nlinarith [sq_nonneg K, hK_le14]
    nlinarith
  have hK_mul_le : 2000 * (C₁ + C₃ + 10) * K ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2000 * (C₁ + C₃ + 10))).mp hK_small; linarith
  have ha_sm : aOfK K ≤ 1 / 2000 := by nlinarith
  have hstep_disp : ∀ z : ℂ × ℂ, |z.1.im| ≤ 2 → ‖z.2‖ ≤ 3 →
      ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 ∧ ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 ∧
      |(radianStepC K (slowToRad K z)).1.im| < 4 := by
    intro z hq hY
    obtain ⟨h1, h2⟩ := hstep1 hK0 hKK₁ hq hY
    have hC1Ka : C₁ * K * aOfK K ≤ 1 / 10 := by
      have hC1K : C₁ * K ≤ 1 / 2000 := by nlinarith
      nlinarith
    have hq_d : ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 := by
      have htri := norm_add_le ((slowStep K z).1 - (z.1 + (ω : ℂ) + (aOfK K : ℂ) * z.2)) ((aOfK K : ℂ) * z.2)
      rw [show (slowStep K z).1 - (z.1 + (ω : ℂ) + (aOfK K : ℂ) * z.2) + (aOfK K : ℂ) * z.2 =
          (slowStep K z).1 - (z.1 + (ω : ℂ)) by ring] at htri
      have haY : ‖(aOfK K : ℂ) * z.2‖ ≤ 3 * aOfK K := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
        exact (mul_le_mul_of_nonneg_left hY ha0.le).trans_eq (by ring)
      linarith
    have hY_d : ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 := by
      have htri := norm_add_le ((slowStep K z).2 - (z.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)))
        (((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1))
      rw [show (slowStep K z).2 - (z.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)) +
          ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1) = (slowStep K z).2 - z.2 by ring] at htri
      have hsin3 : ‖Complex.sin (3 * z.1)‖ ≤ 500 := by
        have hle : ‖Complex.sin (3 * z.1)‖ ≤ Real.exp 6 := by
          refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
          have h3 : |(3 * z.1).im| = 3 * |z.1.im| := by simp [abs_mul]
          rw [h3]; linarith
        have h1' : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
        have he6 : Real.exp 6 ≤ 500 := by
          rw [h6]
          have hsq : Real.exp 1 ^ 2 < 7.4 := by nlinarith [Real.exp_pos 1]
          have h4 : Real.exp 1 ^ 4 < 55 := by nlinarith [sq_nonneg (Real.exp 1 ^ 2)]
          nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
        linarith
      have hsin_bd : ‖((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)‖ ≤ 1 / 10 := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, Complex.norm_ofNat]
        nlinarith
      linarith
    exact ⟨hq_d, hY_d, radianStepC_slowToRad_im_lt hK0 hKinv5 (by linarith) hq hY⟩
  refine ⟨fun z hz => (slowStep3_diff_det_at hK0 hKinv5 hstep_disp hz).1.differentiableWithinAt,
    fun z hz => (slowStep3_diff_det_at hK0 hKinv5 hstep_disp hz).2,
    fun z hz => (slowStep3_three_steps_and_conj hK0 hKinv5 hstep_disp hz).2.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro z hz
    have hz12 : z ∈ ball (0 : ℂ × ℂ) (1 / 2) := ball_subset_ball (by norm_num) hz
    have hz_in : slowStep3 K z ∈ ball (0 : ℂ × ℂ) (1 / 2) := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      have hz1 : ‖z.1‖ < 1 / 4 := (le_max_left ‖z.1‖ ‖z.2‖).trans_lt hz
      have hz2 : ‖z.2‖ < 1 / 4 := (le_max_right ‖z.1‖ ‖z.2‖).trans_lt hz
      have hq : |z.1.im| ≤ 1 := (Complex.abs_im_le_norm z.1).trans (by linarith)
      have hY : ‖z.2‖ ≤ 1 := by linarith
      obtain ⟨h1, h2⟩ := hstep3 hK0 hKK₃ hq hY
      have hC3Ka : C₃ * K * aOfK K ≤ 1 / 16 := by
        have hC3K : C₃ * K ≤ 1 / 2000 := by nlinarith
        nlinarith
      have hfst_lt : ‖(slowStep3 K z).1‖ < 1 / 2 := by
        have htri := norm_add_le ((slowStep3 K z).1 - (z.1 + 3 * (aOfK K : ℂ) * z.2)) (z.1 + 3 * (aOfK K : ℂ) * z.2)
        rw [sub_add_cancel] at htri
        have htri2 := norm_add_le z.1 (3 * (aOfK K : ℂ) * z.2)
        have h3a : ‖3 * (aOfK K : ℂ) * z.2‖ ≤ 3 * aOfK K := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; nlinarith
        linarith
      have hsnd_lt : ‖(slowStep3 K z).2‖ < 1 / 2 := by
        have htri := norm_add_le ((slowStep3 K z).2 - (z.2 + (aOfK K : ℂ) * Complex.sin (3 * z.1)))
          (z.2 + (aOfK K : ℂ) * Complex.sin (3 * z.1))
        rw [sub_add_cancel] at htri
        have htri2 := norm_add_le z.2 ((aOfK K : ℂ) * Complex.sin (3 * z.1))
        have hsin : ‖Complex.sin (3 * z.1)‖ ≤ 3 := by
          have h1' : ‖Complex.sin (3 * z.1)‖ ≤ Real.exp 1 := by
            refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
            have h3 : |(3 * z.1).im| = 3 * |z.1.im| := by simp [abs_mul]
            have hzim : |z.1.im| < 1 / 4 := (Complex.abs_im_le_norm z.1).trans_lt hz1
            rw [h3]; linarith
          linarith [Real.exp_one_lt_d9]
        have hasin : ‖(aOfK K : ℂ) * Complex.sin (3 * z.1)‖ ≤ 3 * aOfK K := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
          exact (mul_le_mul_of_nonneg_left hsin ha0.le).trans_eq (by ring)
        linarith
      exact max_lt hfst_lt hsnd_lt
    exact slowStep3_rev_invol_of_conj hK0 hKinv5 (fun w hw =>
      ⟨by
        have hq := (slowStep3_three_steps_and_conj hK0 hKinv5 hstep_disp hw).2.2.2.2.2.2.1
        change |((slowStep K (slowStep K (slowStep K w))).1 - 2 * (Real.pi : ℂ)).im| < 7 / 4
        simpa using hq, (slowStep3_three_steps_and_conj hK0 hKinv5 hstep_disp hw).2.2.2.2.2.2.2.2⟩) hz12 hz_in
  · intro x y _ _
    obtain ⟨h1a, h1b⟩ := slowStep_real_im hKinv5 x y
    set z1 := slowStep K (x, y)
    have hz1 : z1 = ((z1.1.re : ℂ), (z1.2.re : ℂ)) := Prod.ext (Complex.ext rfl h1a) (Complex.ext rfl h1b)
    obtain ⟨h2a, h2b⟩ := slowStep_real_im hKinv5 z1.1.re z1.2.re
    set z2 := slowStep K z1
    have hz2 : z2 = ((z2.1.re : ℂ), (z2.2.re : ℂ)) := by
      have h2a' : z2.1.im = 0 := by change (slowStep K z1).1.im = 0; rw [hz1]; exact h2a
      have h2b' : z2.2.im = 0 := by change (slowStep K z1).2.im = 0; rw [hz1]; exact h2b
      exact Prod.ext (Complex.ext rfl h2a') (Complex.ext rfl h2b')
    obtain ⟨h3a, h3b⟩ := slowStep_real_im hKinv5 z2.1.re z2.2.re
    change ((slowStep K z2).1 - 2 * (Real.pi : ℂ)).im = 0 ∧ (slowStep K z2).2.im = 0
    rw [hz2]; simp [h3a, h3b]

end SmallParameterStandardMap.ReturnGeom.R02
