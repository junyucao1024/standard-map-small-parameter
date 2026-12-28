module

public import SmallParameterStandardMap.Splitting.R01.Step5c_StripGreen
public import SmallParameterStandardMap.Splitting.R01.Step5d3c2_StripMeanCubic

@[expose] public section

/-!
# `R01` Stage 5d (Part 4a): Nonlinear Sine Remainder `sinRem`, Green Linearity, and Uniform-Limit Derivative

Preparation for the full strip fixed point (`Step5d4b_StripFullFixedPoint`):
1. `expRem2_bounds_and_lip`: quadratic value and Lipschitz bounds for `exp z - 1 - z` on `‖z‖ ≤ 3`.
2. `sinRem_bounds_and_symm`: `(a^2 / 3) (sin(3(f+u)) - sin(3f) - 3 cos(3f) u)` in `O^*_{14/3}`
   with quadratic value bound `C_sr * R_u^2`, Lipschitz variation `C_sr * R_u * M`, and odd/real
   symmetries.
3. `scalarGreenStrip_sub_eq`: exact linearity of `scalarGreenStrip` and `scalarGreenStripDeriv`.
4. `hasDerivAt_of_tendstoUniformlyOn`: uniform-limit complex derivative lemma on `openStripS a b`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology Interval

/-! ## 1. Quadratic sine remainder `sinRem` and `expRem2` bounds -/

noncomputable def expRem2 (z : ℂ) : ℂ := Complex.exp z - 1 - z

lemma expRem2_bounds_and_lip :
    (∀ {z : ℂ}, ‖z‖ ≤ 3 → ‖expRem2 z‖ ≤ 64 * ‖z‖ ^ 2) ∧
    (∀ {z₁ z₂ : ℂ}, ‖z₁‖ ≤ 3 → ‖z₂‖ ≤ 3 →
      ‖expRem2 z₁ - expRem2 z₂‖ ≤ 64 * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖) := by
  have he3 : Real.exp 3 ≤ 64 := by
    have he1 : Real.exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hp : Real.exp 1 * (Real.exp (-1 / 2)) ^ 2 = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, show (1 : ℝ) + (-1 / 2 + -1 / 2) = 0 by ring, Real.exp_zero]
      nlinarith [Real.exp_pos 1, show (1 / 4 : ℝ) ≤ (Real.exp (-1 / 2)) ^ 2 by nlinarith]
    calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ 4 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
      _ = 64 := by norm_num
  have hbe : ∀ {w : ℂ}, ‖w‖ ≤ 3 → ‖Complex.exp w‖ ≤ 64 := fun {w} hw => by
    rw [Complex.norm_exp]; exact (Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw)).trans he3
  have hd_e1 : ∀ w : ℂ, HasDerivAt (fun u => Complex.exp u - 1) (Complex.exp w) w :=
    fun w => (Complex.hasDerivAt_exp w).sub_const 1
  have hd_r2 : ∀ w : ℂ, HasDerivAt expRem2 (Complex.exp w - 1) w := fun w =>
    (((Complex.hasDerivAt_exp w).sub_const 1).sub (hasDerivAt_id w)).congr_deriv (by ring)
  have hsub : ∀ {w : ℂ} {t : ℝ}, ‖w‖ ≤ 3 → t ∈ Icc (0 : ℝ) 1 → ‖(t : ℂ) * w‖ ≤ 3 := fun {w t} hw ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hw (norm_nonneg _) zero_le_one).trans_eq (one_mul 3)
  have hb1 : ∀ {w : ℂ}, ‖w‖ ≤ 3 → ‖Complex.exp w - 1‖ ≤ 64 * ‖w‖ := fun {w} hw =>
    norm_apply_le_of_radial_deriv (by simp) (fun t _ => hd_e1 _) fun t ht => hbe (hsub hw ht)
  refine ⟨fun {z} hz => ?_, fun {z₁ z₂} h1 h2 => ?_⟩
  · have h := norm_apply_le_of_radial_deriv (g := expRem2) (g' := fun w => Complex.exp w - 1)
      (M := 64 * ‖z‖) (by simp [expRem2]) (fun t _ => hd_r2 _) fun t ht => by
      refine (hb1 (hsub hz ht)).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg z]
    exact h.trans_eq (by ring)
  · let γ : ℝ → ℂ := fun t => z₂ + (t : ℂ) * (z₁ - z₂)
    have hγ_b : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 3 ∧ ‖γ t‖ ≤ ‖z₁‖ + ‖z₂‖ := fun t ht => by
      have hid : γ t = ((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁ := by dsimp [γ]; push_cast; ring
      rw [hid]
      have htri : ‖((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁‖ ≤ (1 - t) * ‖z₂‖ + t * ‖z₁‖ := by
        calc _ ≤ ‖((1 - t : ℝ) : ℂ) * z₂‖ + ‖(t : ℂ) * z₁‖ := norm_add_le _ _
          _ = (1 - t) * ‖z₂‖ + t * ‖z₁‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
      exact ⟨htri.trans (by nlinarith [ht.1, ht.2, h1, h2]),
        htri.trans (by nlinarith [ht.1, ht.2, norm_nonneg z₁, norm_nonneg z₂])⟩
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => expRem2 (γ s))
        ((Complex.exp (γ t) - 1) * (z₁ - z₂)) (Icc (0 : ℝ) 1) t := fun t _ => by
      have hg : HasDerivAt γ (z₁ - z₂) t := by
        have hmul := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₁ - z₂)
        have hadd := hmul.const_add z₂
        simpa [γ] using hadd
      exact ((hd_r2 (γ t)).comp t hg).hasDerivWithinAt
    have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun t ht => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((hb1 (hγ_b t ht).1).trans (mul_le_mul_of_nonneg_left (hγ_b t ht).2 (by norm_num)))
          (norm_nonneg _))
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [γ, Real.norm_eq_abs] using hm

noncomputable def sinRem (a : ℝ) (U : UJet) (t : ℂ) : ℂ :=
  ((a ^ 2 / 3 : ℝ) : ℂ) * (Complex.sin (3 * (fStrip a t + U.1 t)) -
    Complex.sin (3 * fStrip a t) - 3 * Complex.cos (3 * fStrip a t) * U.1 t)

lemma sinRem_eq_expRem2 {a : ℝ} (ha : 0 < a) (U : UJet) (t : ℂ) :
    sinRem a U t = -(Complex.I / 6) *
      ((expSignF 1 a t) ^ 3 * expRem2 (3 * Complex.I * U.1 t) -
        (expSignF (-1) a t) ^ 3 * expRem2 (-3 * Complex.I * U.1 t)) := by
  have ha3 : (((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) ^ 3 = ((a ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (show (a ^ ((2 : ℝ) / 3)) ^ 3 = a ^ 2 by
      rw [← Real.rpow_natCast (a ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul ha.le]; norm_num)
  have hf1 : (expSignF 1 a t) ^ 3 = ((a ^ 2 : ℝ) : ℂ) * Complex.exp ((3 * fStrip a t) * Complex.I) := by
    unfold expSignF; rw [mul_pow, ha3, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
  have hf2 : (expSignF (-1) a t) ^ 3 = ((a ^ 2 : ℝ) : ℂ) * Complex.exp (-(3 * fStrip a t) * Complex.I) := by
    unfold expSignF; rw [mul_pow, ha3, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
  have hp : Complex.exp ((3 * (fStrip a t + U.1 t)) * Complex.I) =
      Complex.exp ((3 * fStrip a t) * Complex.I) * Complex.exp (3 * Complex.I * U.1 t) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hm : Complex.exp (-(3 * (fStrip a t + U.1 t)) * Complex.I) =
      Complex.exp (-(3 * fStrip a t) * Complex.I) * Complex.exp (-3 * Complex.I * U.1 t) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hf1, hf2]; unfold sinRem expRem2
  rw [Complex.sin, Complex.sin, Complex.cos, hp, hm]; push_cast
  linear_combination -((a : ℂ) ^ 2 / 2) *
    (Complex.exp (3 * fStrip a t * Complex.I) + Complex.exp (-(3 * fStrip a t) * Complex.I)) *
    U.1 t * Complex.I_sq

noncomputable def C_sr : ℝ := 576 * C_amp ^ 3

lemma sinRem_bounds_and_symm {a b R_u : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hRu : 0 ≤ R_u) (hsmall : R_u * b ^ (-(4 : ℝ) / 3) ≤ 1) :
    (∀ {U : UJet}, MemUBall a b R_u U →
      ContinuousOn (sinRem a U) (stripS a b) ∧
      DifferentiableOn ℂ (sinRem a U) (openStripS a b) ∧
      (∀ t ∈ stripS a b, ‖sinRem a U t‖ ≤ (C_sr * R_u ^ 2) * (rhoS a t) ^ (-(14 : ℝ) / 3) * tailL a t) ∧
      ((∀ z ∈ stripS a b, U.1 (-z) = -U.1 z) → ∀ t ∈ stripS a b, sinRem a U (-t) = -sinRem a U t) ∧
      ((∀ x : ℝ, (U.1 (x : ℂ)).im = 0) → ∀ x : ℝ, (sinRem a U (x : ℂ)).im = 0)) ∧
    (∀ {U₁ U₂ : UJet} {M : ℝ}, MemUBall a b R_u U₁ → MemUBall a b R_u U₂ → 0 ≤ M →
      HasDiffU a b M U₁ U₂ → ∀ t ∈ stripS a b,
        ‖sinRem a U₁ t - sinRem a U₂ t‖ ≤ (C_sr * R_u * M) * (rhoS a t) ^ (-(14 : ℝ) / 3) * tailL a t) := by
  have hCamp_nn : 0 ≤ C_amp := by unfold C_amp; positivity
  let U0 : UJet := (fun _ => 0, fun _ => 0, fun _ => 0)
  have hU0 : MemUBall a b 0 U0 := ⟨continuousOn_const, continuousOn_const, continuousOn_const,
    fun _ _ => ⟨hasDerivAt_const _ 0, hasDerivAt_const _ 0⟩, fun _ _ => by simp [U0]⟩
  have hAB0 := ampA_ampB_jet2 ha hb hab le_rfl (by simp)
  have hEF_b : ∀ t ∈ stripS a b,
      ‖(expSignF 1 a t) ^ 3‖ ≤ C_amp ^ 3 * (rhoS a t) ^ (-2 : ℝ) ∧
      ‖(expSignF (-1) a t) ^ 3‖ ≤ C_amp ^ 3 * (rhoS a t) ^ (-2 : ℝ) := fun t ht => by
    have hr_pos := rhoS_pos ha hb hab ht
    have h1 : ‖expSignF 1 a t‖ ≤ C_amp * (rhoS a t) ^ (-((2 : ℝ) / 3)) := by
      simpa [ampA, expSignU, U0] using (hAB0.1.val hU0 t ht).1
    have h2 : ‖expSignF (-1) a t‖ ≤ C_amp * (rhoS a t) ^ (-((2 : ℝ) / 3)) := by
      simpa [ampB, expSignU, U0] using (hAB0.2.val hU0 t ht).1
    have hp3 : ((rhoS a t) ^ (-((2 : ℝ) / 3))) ^ 3 = (rhoS a t) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr_pos.le]; norm_num
    exact ⟨by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h1 3).trans_eq (by rw [mul_pow, hp3]),
      by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h2 3).trans_eq (by rw [mul_pow, hp3])⟩
  have hU_le1 : ∀ {U : UJet}, MemUBall a b R_u U → ∀ t ∈ stripS a b, ‖U.1 t‖ ≤ 1 := fun hU t ht => by
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
    have hrb := Real.rpow_le_rpow_of_nonpos hb_pos (b_le_rhoS ha hab ht) (by norm_num : -(4 : ℝ) / 3 ≤ 0)
    have hr_nn : 0 ≤ (rhoS a t) ^ (-(4 : ℝ) / 3) := Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _
    exact ((hU.2.2.2.2 t ht).1.trans (mul_le_mul_of_nonneg_left (tailL_le_one ha.le t) (mul_nonneg hRu hr_nn))).trans
      (by rw [mul_one]; exact (mul_le_mul_of_nonneg_left hrb hRu).trans hsmall)
  have hf_cont : ContinuousOn (fStrip a) (stripS a b) := fun t ht =>
    (hasDerivAt_fStrip (stripS_im_lt ha hb ht)).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℂ (fStrip a) (openStripS a b) := fun t ht =>
    (hasDerivAt_fStrip (stripS_im_lt ha hb ((openStripS_props ha hab).2.2.2.2 ht))).differentiableAt.differentiableWithinAt
  obtain ⟨her_b, her_l⟩ := expRem2_bounds_and_lip
  constructor
  · intro U hU
    refine ⟨?_, ?_, fun t ht => ?_, fun hodd t ht => ?_, fun hreal x => ?_⟩
    · exact continuousOn_const.mul
        (((Complex.continuous_sin.comp_continuousOn ((hf_cont.add hU.1).const_mul 3)).sub
          (Complex.continuous_sin.comp_continuousOn (hf_cont.const_mul 3))).sub
          ((Complex.continuous_cos.comp_continuousOn (hf_cont.const_mul 3)).const_mul 3 |>.mul hU.1))
    · have hu_d : DifferentiableOn ℂ U.1 (openStripS a b) :=
        fun z hz => (hU.2.2.2.1 z hz).1.differentiableAt.differentiableWithinAt
      exact differentiableOn_const _ |>.mul
        ((((hf_diff.add hu_d).const_mul 3).csin.sub ((hf_diff.const_mul 3).csin)).sub
          ((((hf_diff.const_mul 3).ccos).const_mul 3).mul hu_d))
    · rw [sinRem_eq_expRem2 ha U t, norm_mul, norm_neg, norm_div, Complex.norm_I, show ‖(6 : ℂ)‖ = 6 by norm_num]
      have hr_pos := rhoS_pos ha hb hab ht; have ht1 := tailL_le_one ha.le t; have ht_nn := (tailL_pos ha.le t).le
      have hu1 := hU_le1 hU t ht
      have harg_p : ‖3 * Complex.I * U.1 t‖ ≤ 3 := by
        rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_I, mul_one]; linarith
      have harg_n : ‖-3 * Complex.I * U.1 t‖ ≤ 3 := by
        rw [norm_mul, norm_mul, norm_neg, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_I, mul_one]; linarith
      have hu_sq : ‖U.1 t‖ ^ 2 ≤ R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t := by
        have hv := (hU.2.2.2.2 t ht).1
        have hp2 : ((rhoS a t) ^ (-(4 : ℝ) / 3)) ^ 2 = (rhoS a t) ^ (-(8 : ℝ) / 3) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; norm_num
        calc ‖U.1 t‖ ^ 2 ≤ (R_u * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hv 2
          _ = R_u ^ 2 * ((rhoS a t) ^ (-(4 : ℝ) / 3)) ^ 2 * (tailL a t * tailL a t) := by ring
          _ = R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * (tailL a t * tailL a t) := by rw [hp2]
          _ ≤ R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * (1 * tailL a t) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht1 ht_nn) (by positivity)
          _ = _ := by ring
      have he_p : ‖expRem2 (3 * Complex.I * U.1 t)‖ ≤ 576 * R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t := by
        have h := her_b harg_p
        rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_I, mul_one, mul_pow] at h
        calc _ ≤ 64 * (3 ^ 2 * (R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t)) :=
              h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_sq (by norm_num)) (by norm_num))
          _ = _ := by ring
      have he_n : ‖expRem2 (-3 * Complex.I * U.1 t)‖ ≤ 576 * R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t := by
        have h := her_b harg_n
        rw [norm_mul, norm_mul, norm_neg, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_I, mul_one, mul_pow] at h
        calc _ ≤ 64 * (3 ^ 2 * (R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t)) :=
              h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_sq (by norm_num)) (by norm_num))
          _ = _ := by ring
      have hp1 : ‖(expSignF 1 a t) ^ 3 * expRem2 (3 * Complex.I * U.1 t)‖ ≤
          (C_amp ^ 3 * (rhoS a t) ^ (-2 : ℝ)) * (576 * R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t) := by
        rw [norm_mul]; exact mul_le_mul (hEF_b t ht).1 he_p (norm_nonneg _) (by positivity)
      have hp2 : ‖(expSignF (-1) a t) ^ 3 * expRem2 (-3 * Complex.I * U.1 t)‖ ≤
          (C_amp ^ 3 * (rhoS a t) ^ (-2 : ℝ)) * (576 * R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t) := by
        rw [norm_mul]; exact mul_le_mul (hEF_b t ht).2 he_n (norm_nonneg _) (by positivity)
      have htri := (norm_sub_le ((expSignF 1 a t) ^ 3 * expRem2 (3 * Complex.I * U.1 t))
          ((expSignF (-1) a t) ^ 3 * expRem2 (-3 * Complex.I * U.1 t))).trans (add_le_add hp1 hp2)
      have hpow : (rhoS a t) ^ (-2 : ℝ) * (rhoS a t) ^ (-(8 : ℝ) / 3) = (rhoS a t) ^ (-(14 : ℝ) / 3) := by
        rw [← Real.rpow_add hr_pos]; congr 1; norm_num
      have hsum_le : (1 / 6 : ℝ) * ((C_amp ^ 3 * (rhoS a t) ^ (-2 : ℝ)) * (576 * R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t) +
          (C_amp ^ 3 * (rhoS a t) ^ (-2 : ℝ)) * (576 * R_u ^ 2 * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t)) ≤
          (C_sr * R_u ^ 2) * (rhoS a t) ^ (-(14 : ℝ) / 3) * tailL a t := by
        calc _ = (192 * C_amp ^ 3 * R_u ^ 2) * ((rhoS a t) ^ (-2 : ℝ) * (rhoS a t) ^ (-(8 : ℝ) / 3)) * tailL a t := by ring
          _ = (192 * C_amp ^ 3 * R_u ^ 2) * (rhoS a t) ^ (-(14 : ℝ) / 3) * tailL a t := by rw [hpow]
          _ ≤ (C_sr * R_u ^ 2) * (rhoS a t) ^ (-(14 : ℝ) / 3) * tailL a t := by
              unfold C_sr
              have hnn : 0 ≤ C_amp ^ 3 * R_u ^ 2 * (rhoS a t) ^ (-(14 : ℝ) / 3) * tailL a t := by positivity
              linarith
      exact (mul_le_mul_of_nonneg_left htri (by norm_num)).trans hsum_le
    · unfold sinRem; rw [fStrip_neg (stripS_im_lt ha hb ht), hodd t ht]
      rw [show 3 * (-fStrip a t + -U.1 t) = -(3 * (fStrip a t + U.1 t)) by ring,
        show 3 * -fStrip a t = -(3 * fStrip a t) by ring,
        Complex.sin_neg, Complex.sin_neg, Complex.cos_neg]; ring
    · unfold sinRem
      have hf := fStrip_ofReal a x
      have hu : U.1 (x : ℂ) = ((U.1 (x : ℂ)).re : ℂ) := by apply Complex.ext <;> simp [hreal x]
      rw [hf, hu]
      set f0 : ℝ := (4 * Real.arctan (Real.exp (a * x)) - Real.pi) / 3
      set u0 : ℝ := (U.1 (x : ℂ)).re
      have heq : ((a ^ 2 / 3 : ℝ) : ℂ) * (Complex.sin (3 * ((f0 : ℂ) + (u0 : ℂ))) -
          Complex.sin (3 * (f0 : ℂ)) - 3 * Complex.cos (3 * (f0 : ℂ)) * (u0 : ℂ)) =
          (((a ^ 2 / 3) * (Real.sin (3 * (f0 + u0)) - Real.sin (3 * f0) - 3 * Real.cos (3 * f0) * u0) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_sin, Complex.ofReal_sin, Complex.ofReal_cos]; push_cast; ring
      rw [heq]; exact Complex.ofReal_im _
  · intro U₁ U₂ M hU₁ hU₂ hM hD t ht
    rw [sinRem_eq_expRem2 ha U₁ t, sinRem_eq_expRem2 ha U₂ t]
    rw [show -(Complex.I / 6) * ((expSignF 1 a t) ^ 3 * expRem2 (3 * Complex.I * U₁.1 t) -
          (expSignF (-1) a t) ^ 3 * expRem2 (-3 * Complex.I * U₁.1 t)) -
        -(Complex.I / 6) * ((expSignF 1 a t) ^ 3 * expRem2 (3 * Complex.I * U₂.1 t) -
          (expSignF (-1) a t) ^ 3 * expRem2 (-3 * Complex.I * U₂.1 t)) =
        -(Complex.I / 6) * ((expSignF 1 a t) ^ 3 * (expRem2 (3 * Complex.I * U₁.1 t) - expRem2 (3 * Complex.I * U₂.1 t)) -
          (expSignF (-1) a t) ^ 3 * (expRem2 (-3 * Complex.I * U₁.1 t) - expRem2 (-3 * Complex.I * U₂.1 t))) by ring]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_I, show ‖(6 : ℂ)‖ = 6 by norm_num]
    have hr_pos := rhoS_pos ha hb hab ht; have ht1 := tailL_le_one ha.le t; have ht_nn := (tailL_pos ha.le t).le
    have h1 := hU_le1 hU₁ t ht; have h2 := hU_le1 hU₂ t ht
    have hsum_u : ‖U₁.1 t‖ + ‖U₂.1 t‖ ≤ 2 * R_u * (rhoS a t) ^ (-(4 : ℝ) / 3) := by
      have a1 := (hU₁.2.2.2.2 t ht).1.trans (mul_le_of_le_one_right (by positivity) ht1)
      have a2 := (hU₂.2.2.2.2 t ht).1.trans (mul_le_of_le_one_right (by positivity) ht1)
      linarith
    have hprod_u : (‖U₁.1 t‖ + ‖U₂.1 t‖) * ‖U₁.1 t - U₂.1 t‖ ≤
        2 * R_u * M * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t := by
      calc _ ≤ (2 * R_u * (rhoS a t) ^ (-(4 : ℝ) / 3)) * (M * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t) :=
            mul_le_mul hsum_u (hD t ht).1 (norm_nonneg _) (by positivity)
        _ = 2 * R_u * M * ((rhoS a t) ^ (-(4 : ℝ) / 3) * (rhoS a t) ^ (-(4 : ℝ) / 3)) * tailL a t := by ring
        _ = _ := by rw [← Real.rpow_add hr_pos, show (-(4 : ℝ) / 3) + (-(4 : ℝ) / 3) = -(8 : ℝ) / 3 by norm_num]
    have hlp : ‖expRem2 (3 * Complex.I * U₁.1 t) - expRem2 (3 * Complex.I * U₂.1 t)‖ ≤
        1152 * R_u * M * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t := by
      have hn : ∀ w : ℂ, ‖3 * Complex.I * w‖ = 3 * ‖w‖ := fun w => by
        rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_I, mul_one]
      have h := her_l (z₁ := 3 * Complex.I * U₁.1 t) (z₂ := 3 * Complex.I * U₂.1 t)
        (by rw [hn]; linarith) (by rw [hn]; linarith)
      rw [show 3 * Complex.I * U₁.1 t - 3 * Complex.I * U₂.1 t = 3 * Complex.I * (U₁.1 t - U₂.1 t) by ring,
        hn, hn, hn] at h
      calc _ ≤ 576 * ((‖U₁.1 t‖ + ‖U₂.1 t‖) * ‖U₁.1 t - U₂.1 t‖) := by linarith
        _ ≤ 576 * (2 * R_u * M * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t) :=
            mul_le_mul_of_nonneg_left hprod_u (by norm_num)
        _ = _ := by ring
    have hln : ‖expRem2 (-3 * Complex.I * U₁.1 t) - expRem2 (-3 * Complex.I * U₂.1 t)‖ ≤
        1152 * R_u * M * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t := by
      have hn : ∀ w : ℂ, ‖-3 * Complex.I * w‖ = 3 * ‖w‖ := fun w => by
        rw [norm_mul, norm_mul, norm_neg, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_I, mul_one]
      have h := her_l (z₁ := -3 * Complex.I * U₁.1 t) (z₂ := -3 * Complex.I * U₂.1 t)
        (by rw [hn]; linarith) (by rw [hn]; linarith)
      rw [show -3 * Complex.I * U₁.1 t - -3 * Complex.I * U₂.1 t = -3 * Complex.I * (U₁.1 t - U₂.1 t) by ring,
        hn, hn, hn] at h
      calc _ ≤ 576 * ((‖U₁.1 t‖ + ‖U₂.1 t‖) * ‖U₁.1 t - U₂.1 t‖) := by linarith
        _ ≤ 576 * (2 * R_u * M * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t) :=
            mul_le_mul_of_nonneg_left hprod_u (by norm_num)
        _ = _ := by ring
    have hp1 : ‖(expSignF 1 a t) ^ 3 * (expRem2 (3 * Complex.I * U₁.1 t) - expRem2 (3 * Complex.I * U₂.1 t))‖ ≤
        (C_amp ^ 3 * (rhoS a t) ^ (-2 : ℝ)) * (1152 * R_u * M * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t) := by
      rw [norm_mul]; exact mul_le_mul (hEF_b t ht).1 hlp (norm_nonneg _) (by positivity)
    have hp2 : ‖(expSignF (-1) a t) ^ 3 * (expRem2 (-3 * Complex.I * U₁.1 t) - expRem2 (-3 * Complex.I * U₂.1 t))‖ ≤
        (C_amp ^ 3 * (rhoS a t) ^ (-2 : ℝ)) * (1152 * R_u * M * (rhoS a t) ^ (-(8 : ℝ) / 3) * tailL a t) := by
      rw [norm_mul]; exact mul_le_mul (hEF_b t ht).2 hln (norm_nonneg _) (by positivity)
    have htri := (norm_sub_le ((expSignF 1 a t) ^ 3 * (expRem2 (3 * Complex.I * U₁.1 t) - expRem2 (3 * Complex.I * U₂.1 t)))
        ((expSignF (-1) a t) ^ 3 * (expRem2 (-3 * Complex.I * U₁.1 t) - expRem2 (-3 * Complex.I * U₂.1 t)))).trans
      (add_le_add hp1 hp2)
    have hpow : (rhoS a t) ^ (-2 : ℝ) * (rhoS a t) ^ (-(8 : ℝ) / 3) = (rhoS a t) ^ (-(14 : ℝ) / 3) := by
      rw [← Real.rpow_add hr_pos]; congr 1; norm_num
    refine (mul_le_mul_of_nonneg_left htri (by norm_num)).trans ?_
    calc _ = (384 * C_amp ^ 3 * R_u * M) * ((rhoS a t) ^ (-2 : ℝ) * (rhoS a t) ^ (-(8 : ℝ) / 3)) * tailL a t := by ring
      _ = (384 * C_amp ^ 3 * R_u * M) * (rhoS a t) ^ (-(14 : ℝ) / 3) * tailL a t := by rw [hpow]
      _ ≤ (C_sr * R_u * M) * (rhoS a t) ^ (-(14 : ℝ) / 3) * tailL a t := by
          unfold C_sr
          have hnn : 0 ≤ C_amp ^ 3 * R_u * M * (rhoS a t) ^ (-(14 : ℝ) / 3) * tailL a t := by positivity
          linarith

/-! ## 2. Linearity of `scalarGreenStrip` and uniform-limit `HasDerivAt` -/

lemma scalarGreenStrip_sub_eq {a b C₁ C₂ : ℝ} {F₁ F₂ : ℂ → ℂ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc₁ : ContinuousOn F₁ (stripS a b)) (hc₂ : ContinuousOn F₂ (stripS a b))
    (hd₁ : DifferentiableOn ℂ F₁ (openStripS a b)) (hd₂ : DifferentiableOn ℂ F₂ (openStripS a b))
    (ho₁ : ∀ t ∈ stripS a b, F₁ (-t) = -F₁ t) (ho₂ : ∀ t ∈ stripS a b, F₂ (-t) = -F₂ t)
    (hr₁ : ∀ x : ℝ, (F₁ (x : ℂ)).im = 0) (hr₂ : ∀ x : ℝ, (F₂ (x : ℂ)).im = 0)
    (hb₁ : ∀ t ∈ stripS a b, ‖F₁ t‖ ≤ C₁ * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t)
    (hb₂ : ∀ t ∈ stripS a b, ‖F₂ t‖ ≤ C₂ * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t)
    {t : ℂ} (ht : t ∈ stripS a b) :
    scalarGreenStrip a F₁ t - scalarGreenStrip a F₂ t = scalarGreenStrip a (fun z => F₁ z - F₂ z) t ∧
    scalarGreenStripDeriv a F₁ t - scalarGreenStripDeriv a F₂ t =
      scalarGreenStripDeriv a (fun z => F₁ z - F₂ z) t := by
  have hint_in : ∀ {C : ℝ} {F : ℂ → ℂ}, 0 ≤ C → ContinuousOn F (stripS a b) →
      (∀ z ∈ stripS a b, ‖F z‖ ≤ C * (rhoS a z) ^ (-(10 : ℝ) / 3) * tailL a z) →
      ∀ w ∈ stripS a b, IntegrableOn (fun x : ℝ => phiStrip a (w + (x : ℂ)) * F (w + (x : ℂ))) (Ioi (0 : ℝ)) volume := by
    intro C F hC hFc hFb w hw
    have hphi_c : ContinuousOn (phiStrip a) (stripS a b) := fun z hz =>
      (hasDerivAt_phiStrip (stripS_im_lt ha hb hz)).1.continuousAt.continuousWithinAt
    have hsh : ∀ x : ℝ, w + (x : ℂ) ∈ stripS a b := fun x => by simpa [stripS] using hw
    have hmeas : AEStronglyMeasurable (fun x : ℝ => phiStrip a (w + (x : ℂ)) * F (w + (x : ℂ))) (volume.restrict (Ioi 0)) :=
      ((hphi_c.comp_continuous (continuous_const.add Complex.continuous_ofReal) hsh).mul
        (hFc.comp_continuous (continuous_const.add Complex.continuous_ofReal) hsh)).aestronglyMeasurable
    have hdom := (integrableOn_and_integral_tail8 ha).1.const_mul ((36 * (8 : ℝ) ^ 8) * C * (1 + a * |w.re|) ^ 8)
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    have hr1 : 1 ≤ rhoS a (w + (x : ℂ)) := hb.trans (b_le_rhoS ha hab (hsh x))
    have hphi_b : ‖phiStrip a (w + (x : ℂ))‖ ≤ 36 * (8 : ℝ) ^ 8 := by
      have h := (phiStrip_amplitude_and_deriv_bounds ha hb hab (hsh x)).2.2.1
      have hinv : (rhoS a (w + (x : ℂ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      calc ‖phiStrip a (w + (x : ℂ))‖
          ≤ 36 * (8 : ℝ) ^ 8 * (rhoS a (w + (x : ℂ)))⁻¹ * tailL a (w + (x : ℂ)) := h
        _ ≤ 36 * (8 : ℝ) ^ 8 * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity))
              (tailL_le_one ha.le _) (tailL_pos ha.le _).le (by positivity)
        _ = 36 * (8 : ℝ) ^ 8 := by ring
    have hF_b : ‖F (w + (x : ℂ))‖ ≤ C * tailL a (w + (x : ℂ)) :=
      (hFb _ (hsh x)).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)))
        (tailL_pos ha.le _).le)
    have htl : tailL a (w + (x : ℂ)) ≤ (1 + a * |w.re|) ^ 8 * ((1 + a * x) ^ 8)⁻¹ := by
      unfold tailL
      have hbase : 1 + a * x ≤ (1 + a * |w.re|) * (1 + a * |(w + (x : ℂ)).re|) := by
        have hre : x ≤ |w.re + x| + |w.re| := by
          have := abs_add_le (w.re + x) (-w.re)
          rw [show w.re + x + -w.re = x by ring, abs_neg, abs_of_pos hx] at this; exact this
        have ha0 := ha.le; simp only [Complex.add_re, Complex.ofReal_re]
        have hax : a * x ≤ a * |w.re + x| + a * |w.re| := by nlinarith [hre]
        nlinarith [mul_nonneg ha0 (abs_nonneg w.re), mul_nonneg ha0 (abs_nonneg (w.re + x))]
      have hpow : (1 + a * x) ^ 8 ≤ (1 + a * |w.re|) ^ 8 * (1 + a * |(w + (x : ℂ)).re|) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase 8
      have hp1 : 0 < (1 + a * x) ^ 8 := by positivity
      have hp2 : 0 < (1 + a * |(w + (x : ℂ)).re|) ^ 8 := by positivity
      rw [inv_le_iff_one_le_mul₀ hp2]
      calc (1 : ℝ) = (1 + a * x) ^ 8 * ((1 + a * x) ^ 8)⁻¹ := (mul_inv_cancel₀ hp1.ne').symm
        _ ≤ ((1 + a * |w.re|) ^ 8 * (1 + a * |(w + (x : ℂ)).re|) ^ 8) * ((1 + a * x) ^ 8)⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = _ := by ring
    rw [norm_mul]
    calc _ ≤ (36 * (8 : ℝ) ^ 8) * (C * ((1 + a * |w.re|) ^ 8 * ((1 + a * x) ^ 8)⁻¹)) :=
          mul_le_mul hphi_b (hF_b.trans (mul_le_mul_of_nonneg_left htl hC)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hin_sub : ∀ w ∈ stripS a b, innerGreenStrip a F₁ w - innerGreenStrip a F₂ w =
      innerGreenStrip a (fun z => F₁ z - F₂ z) w := fun w hw => by
    unfold innerGreenStrip
    rw [← integral_sub (hint_in hC₁ hc₁ hb₁ w hw) (hint_in hC₂ hc₂ hb₂ w hw)]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  have hqd_sub : ∀ w ∈ stripS a b, quotDerivStrip a F₁ w - quotDerivStrip a F₂ w =
      quotDerivStrip a (fun z => F₁ z - F₂ z) w := fun w hw => by
    unfold quotDerivStrip; rw [← hin_sub w hw]; ring
  have hqc₁ := (inner_and_quotDerivStrip_spec ha ha1 hb hab hC₁ hc₁ hd₁ ho₁ hr₁ hb₁).2.2.2.2.2.1
  have hqc₂ := (inner_and_quotDerivStrip_spec ha ha1 hb hab hC₂ hc₂ hd₂ ho₂ hr₂ hb₂).2.2.2.2.2.1
  have hq_sub : quotStrip a F₁ t - quotStrip a F₂ t = quotStrip a (fun z => F₁ z - F₂ z) t := by
    unfold quotStrip Complex.wedgeIntegral
    simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul]
    have hhi : ∀ {q : ℂ → ℂ}, ContinuousOn q (stripS a b) →
        IntervalIntegrable (fun x : ℝ => q (x : ℂ)) volume 0 t.re := fun hqc =>
      (hqc.comp_continuous Complex.continuous_ofReal fun x => by
        rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha hab).1.le).intervalIntegrable _ _
    have hvi : ∀ {q : ℂ → ℂ}, ContinuousOn q (stripS a b) →
        IntervalIntegrable (fun y : ℝ => q ((t.re : ℂ) + (y : ℂ) * Complex.I)) volume 0 t.im := fun hqc =>
      ((hqc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y hy => by
        change |((t.re : ℂ) + (y : ℂ) * Complex.I).im| ≤ Real.pi / (2 * a) - b
        rw [show ((t.re : ℂ) + (y : ℂ) * Complex.I).im = y by simp]
        exact (abs_le_of_mem_uIcc_zero hy).trans ht)).intervalIntegrable
    have hh : (∫ x : ℝ in (0 : ℝ)..t.re, quotDerivStrip a F₁ (x : ℂ)) -
        (∫ x : ℝ in (0 : ℝ)..t.re, quotDerivStrip a F₂ (x : ℂ)) =
        ∫ x : ℝ in (0 : ℝ)..t.re, quotDerivStrip a (fun z => F₁ z - F₂ z) (x : ℂ) := by
      rw [← intervalIntegral.integral_sub (hhi hqc₁) (hhi hqc₂)]
      refine intervalIntegral.integral_congr fun x _ => hqd_sub (x : ℂ) ?_
      rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha hab).1.le
    have hv : (∫ y : ℝ in (0 : ℝ)..t.im, quotDerivStrip a F₁ ((t.re : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ in (0 : ℝ)..t.im, quotDerivStrip a F₂ ((t.re : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (0 : ℝ)..t.im, quotDerivStrip a (fun z => F₁ z - F₂ z) ((t.re : ℂ) + (y : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_sub (hvi hqc₁) (hvi hqc₂)]
      refine intervalIntegral.integral_congr fun y hy => hqd_sub _ ?_
      rw [mem_stripS, show ((t.re : ℂ) + (y : ℂ) * Complex.I).im = y by simp]
      exact (abs_le_of_mem_uIcc_zero hy).trans ht
    rw [← hh, ← hv]; ring
  exact ⟨by unfold scalarGreenStrip; rw [← hq_sub]; ring,
    by unfold scalarGreenStripDeriv; rw [← hq_sub, ← hin_sub t ht]; ring⟩

lemma hasDerivAt_of_tendstoUniformlyOn {a b : ℝ} (ha : 0 < a) (hab : a * b ≤ 1 / 2)
    {fn gn : ℕ → ℂ → ℂ} {f g : ℂ → ℂ}
    (hgn_c : ∀ m, ContinuousOn (gn m) (stripS a b))
    (hdn : ∀ m, ∀ z ∈ openStripS a b, HasDerivAt (fn m) (gn m z) z)
    (hf_u : TendstoUniformlyOn fn f atTop (stripS a b))
    (hg_u : TendstoUniformlyOn gn g atTop (stripS a b))
    (hg_c : ContinuousOn g (stripS a b)) {t₀ : ℂ} (ht₀ : t₀ ∈ openStripS a b) :
    HasDerivAt f (g t₀) t₀ := by
  obtain ⟨_, hU_open, hU_conv, _, hU_sub⟩ := openStripS_props ha hab
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀
  have hftc : ∀ z ∈ ball t₀ r, f z - f t₀ = ∫ s : ℝ in (0 : ℝ)..1, (z - t₀) * g (t₀ + (s : ℂ) * (z - t₀)) := by
    intro z hz
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, t₀ + (s : ℂ) * (z - t₀) ∈ openStripS a b := fun s hs => by
      have hid : t₀ + (s : ℂ) * (z - t₀) = (1 - s) • t₀ + s • z := by
        simp [Complex.real_smul]; ring
      rw [hid]; exact hU_conv ht₀ (hball hz) (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hgn_int : ∀ m, IntervalIntegrable (fun s : ℝ => (z - t₀) * gn m (t₀ + (s : ℂ) * (z - t₀))) volume 0 1 := fun m =>
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul ((hgn_c m).comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun s hs => hU_sub (hseg s hs)))
    have hg_int : IntervalIntegrable (fun s : ℝ => (z - t₀) * g (t₀ + (s : ℂ) * (z - t₀))) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul (hg_c.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun s hs => hU_sub (hseg s hs)))
    have hfn_eq : ∀ m, fn m z - fn m t₀ = ∫ s : ℝ in (0 : ℝ)..1, (z - t₀) * gn m (t₀ + (s : ℂ) * (z - t₀)) := fun m => by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => fn m (t₀ + (s : ℂ) * (z - t₀)))
        (f' := fun s : ℝ => (z - t₀) * gn m (t₀ + (s : ℂ) * (z - t₀)))
        (fun s hs => by
          rw [uIcc_of_le zero_le_one] at hs
          have hγ : HasDerivAt (fun x : ℝ => t₀ + (x : ℂ) * (z - t₀)) (z - t₀) s := by
            have hadd := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (z - t₀)).const_add t₀
            simpa using hadd
          exact ((hdn m _ (hseg s hs)).comp s hγ).congr_deriv (mul_comm _ _))
        (hgn_int m)
      simpa using h1.symm
    have hlim_l : Tendsto (fun m => fn m z - fn m t₀) atTop (𝓝 (f z - f t₀)) :=
      (hf_u.tendsto_at (hU_sub (hball hz))).sub (hf_u.tendsto_at (hU_sub ht₀))
    have hlim_r : Tendsto (fun m => ∫ s : ℝ in (0 : ℝ)..1, (z - t₀) * gn m (t₀ + (s : ℂ) * (z - t₀)))
        atTop (𝓝 (∫ s : ℝ in (0 : ℝ)..1, (z - t₀) * g (t₀ + (s : ℂ) * (z - t₀)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases eq_or_ne z t₀ with rfl | hne
      · exact ⟨0, fun m _ => by simp [hε]⟩
      · have hne0 : 0 < ‖z - t₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hu := (Metric.tendstoUniformlyOn_iff.mp hg_u) (ε / (2 * ‖z - t₀‖)) (by positivity)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu
        refine ⟨N, fun m hm => ?_⟩
        rw [dist_eq_norm, ← intervalIntegral.integral_sub (hgn_int m) hg_int]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s : ℝ => (z - t₀) * gn m (t₀ + (s : ℂ) * (z - t₀)) - (z - t₀) * g (t₀ + (s : ℂ) * (z - t₀)))
          (C := ε / 2) (a := (0 : ℝ)) (b := 1) fun s hs => by
          rw [uIoc_of_le zero_le_one] at hs
          rw [show (z - t₀) * gn m (t₀ + (s : ℂ) * (z - t₀)) - (z - t₀) * g (t₀ + (s : ℂ) * (z - t₀)) =
            (z - t₀) * (gn m (t₀ + (s : ℂ) * (z - t₀)) - g (t₀ + (s : ℂ) * (z - t₀))) by ring, norm_mul]
          have hsm := hN m hm _ (hU_sub (hseg s ⟨hs.1.le, hs.2⟩))
          rw [dist_comm, dist_eq_norm] at hsm
          calc ‖z - t₀‖ * ‖gn m (t₀ + (s : ℂ) * (z - t₀)) - g (t₀ + (s : ℂ) * (z - t₀))‖
              ≤ ‖z - t₀‖ * (ε / (2 * ‖z - t₀‖)) := mul_le_mul_of_nonneg_left hsm.le hne0.le
            _ = ε / 2 := by field_simp [hne0.ne']
        simp only [sub_zero, abs_one, mul_one] at hbd; linarith
    exact tendsto_nhds_unique (by simpa only [← hfn_eq] using hlim_l) hlim_r
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hg_at : ContinuousAt g t₀ := (hg_c t₀ (hU_sub ht₀)).continuousAt (mem_nhds_iff.mpr ⟨openStripS a b, hU_sub, hU_open, ht₀⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_at c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr_pos hδ_pos)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hz : t₀ + h ∈ ball t₀ r := by simpa [mem_ball, dist_eq_norm] using hh.trans_le (min_le_left _ _)
  have hsub := hftc (t₀ + h) hz; simp only [add_sub_cancel_left] at hsub
  have h1 : (∫ s : ℝ in (0 : ℝ)..1, h * g (t₀ + (s : ℂ) * h)) - h * g t₀ =
      ∫ s : ℝ in (0 : ℝ)..1, h * (g (t₀ + (s : ℂ) * h) - g t₀) := by
    have hi1 : IntervalIntegrable (fun s : ℝ => h * g (t₀ + (s : ℂ) * h)) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul (hg_c.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun s hs => by
            have hid : t₀ + (s : ℂ) * h = (1 - s) • t₀ + s • (t₀ + h) := by simp [Complex.real_smul]; ring
            rw [hid]; exact hU_sub (hU_conv ht₀ (hball hz) (sub_nonneg.mpr hs.2) hs.1 (by ring))))
    rw [show h * g t₀ = ∫ _ : ℝ in (0 : ℝ)..1, h * g t₀ by simp,
      ← intervalIntegral.integral_sub hi1 intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [smul_eq_mul, hsub, h1]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ => h * (g (t₀ + (s : ℂ) * h) - g t₀))
    (C := c * ‖h‖) (a := (0 : ℝ)) (b := 1) fun s hs => by
    rw [uIoc_of_le zero_le_one] at hs; rw [norm_mul]
    have hsh : dist (t₀ + (s : ℂ) * h) t₀ < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      calc s * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖h‖ := one_mul _
        _ < δ := hh.trans_le (min_le_right _ _)
    have := (hδ hsh).le; rw [dist_eq_norm] at this
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg h)).trans_eq (mul_comm _ _)
  simpa using hbd

end R01
end Splitting
end SmallParameterStandardMap
