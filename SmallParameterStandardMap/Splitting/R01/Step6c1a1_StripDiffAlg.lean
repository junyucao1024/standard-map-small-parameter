module

public import SmallParameterStandardMap.Splitting.R01.Step5d4b_StripFullFixedPoint
public import SmallParameterStandardMap.Splitting.R01.Step6a1_KernelPackAndFourier
public import SmallParameterStandardMap.Splitting.R01.Step6b1_GammaAndFourierInv

@[expose] public section

/-!
# `R01` Stage 6c1a1: Strip Profile Definitions, Difference-Mode Algebra, and `phiStrip` Star Bound

1. Defines `epsMod3`, `ySol`, `ySol'`, `forceY`, `forceY'`, `diffEps`, `defectE`, `defectE'`.
2. Proves `forceY_eq_neg_K_sin`, `eMode3_mul_epsMod3`, `mode3_diffEps_eq`,
   `mode3_diffEps_neg_opB` (connecting `diffEps` of `-opB P g` to `opK (kernelOfMult chi_r01)`),
   and `phiStrip_star_bound`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

/-- The `ZMod 3` step corresponding to `eps ∈ {1, -1}`. -/
noncomputable def epsMod3 (eps : ℝ) : ZMod 3 := if eps = 1 then 1 else -1

noncomputable def ySol {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (t : ℂ) (r : ZMod 3) : ℂ :=
  fStrip a t + (uSol P a).1 t + vSol P a (uSol P a) t r

noncomputable def ySol' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (t : ℂ) (r : ZMod 3) : ℂ :=
  phiStrip a t + (uSol P a).2.1 t + deriv (fun w => vSol P a (uSol P a) w r) t

noncomputable def forceY {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (t : ℂ) (r : ZMod 3) : ℂ :=
  forcePair (ampA a (uSol P a) t) (ampB a (uSol P a) t) r (vSol P a (uSol P a) t r)

noncomputable def forceY' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (t : ℂ) (r : ZMod 3) : ℂ :=
  deriv (fun w => forceY P a w r) t

noncomputable def diffEps (eps : ℝ) (F : ℂ → ZMod 3 → ℂ) (t : ℂ) (r : ZMod 3) : ℂ :=
  F (t + 1) (r + epsMod3 eps) - 2 * F t r + F (t - 1) (r - epsMod3 eps)

noncomputable def defectE {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (t : ℂ) (r : ZMod 3) : ℂ :=
  forceY P a t r - diffEps eps (ySol P a) t r

noncomputable def defectE' {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (t : ℂ) (r : ZMod 3) : ℂ :=
  deriv (fun w => defectE P a w r) t

/-- Exact `-K sin(phase3 r (f + u) + v)` formula for `forceY` (`K = 2 a^{2/3}`). -/
lemma forceY_eq_neg_K_sin {eps : ℝ} (P : ModifiedKernelPack eps) (a : ℝ) (t : ℂ) (r : ZMod 3) :
    forceY P a t r = -(((2 * a ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) *
      Complex.sin (phase3 r (fStrip a t + (uSol P a).1 t) + vSol P a (uSol P a) t r) := by
  have hA : ampA a (uSol P a) t =
      (((2 * a ^ ((2 : ℝ) / 3) / 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * (fStrip a t + (uSol P a).1 t)) := by
    unfold ampA expSignF expSignU
    rw [mul_assoc, ← Complex.exp_add]; congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have hB : ampB a (uSol P a) t =
      (((2 * a ^ ((2 : ℝ) / 3) / 2 : ℝ) : ℂ)) * Complex.exp (-Complex.I * (fStrip a t + (uSol P a).1 t)) := by
    unfold ampB expSignF expSignU
    rw [mul_assoc, ← Complex.exp_add]; congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  unfold forceY; rw [hA, hB]
  exact forcePair_eq_neg_mul_sin (2 * a ^ ((2 : ℝ) / 3)) (fStrip a t + (uSol P a).1 t) (vSol P a (uSol P a) t r) r

lemma eMode3_mul_epsMod3 {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (l : ZMod 3) :
    eMode3 (l * epsMod3 eps) = Complex.exp (Complex.I * (eps : ℂ) * (l.val : ℂ) * (ω : ℂ)) := by
  rcases heps with rfl | rfl
  · simp only [epsMod3, ↓reduceIte, mul_one, Complex.ofReal_one]
    unfold eMode3 ω omega3; simp only [Complex.ofReal_natCast]
  · simp only [epsMod3, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, mul_neg_one, Complex.ofReal_neg, Complex.ofReal_one]
    rw [eMode3_neg_eq_exp_neg]; unfold ω omega3; simp only [Complex.ofReal_natCast, neg_mul]

lemma mode3_diffEps_eq {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (F : ℂ → ZMod 3 → ℂ) (t : ℂ) (l : ZMod 3) :
    mode3 (diffEps eps F t) l =
      Complex.exp (Complex.I * (eps : ℂ) * (l.val : ℂ) * (ω : ℂ)) * mode3 (F (t + 1)) l -
        2 * mode3 (F t) l +
      (Complex.exp (Complex.I * (eps : ℂ) * (l.val : ℂ) * (ω : ℂ)))⁻¹ * mode3 (F (t - 1)) l := by
  rw [← eMode3_mul_epsMod3 heps l]
  have hinv : (eMode3 (l * epsMod3 eps))⁻¹ = eMode3 (-(l * epsMod3 eps)) := by
    rw [eMode3_neg_eq_exp_neg]; unfold eMode3; rw [← Complex.exp_neg]; congr 1; ring
  rw [hinv]
  have hshift : ∀ (G : ZMod 3 → ℂ) (k d : ZMod 3),
      mode3 (fun r => G (r + d)) k = eMode3 (k * d) * mode3 G k := fun G k d => by
    have hrt3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    revert k d
    refine zmod3_cases _ ?_ ?_ ?_ <;> refine zmod3_cases _ ?_ ?_ ?_ <;>
      (unfold mode3; simp only [eMode3_vals, zero_add, add_zero, mul_zero, zero_mul, neg_zero, one_mul, mul_one,
        show (1 + 1 : ZMod 3) = 2 by decide, show (1 + 2 : ZMod 3) = 0 by decide,
        show (2 + 1 : ZMod 3) = 0 by decide, show (2 + 2 : ZMod 3) = 1 by decide,
        show (-(1 : ZMod 3)) = 2 by decide, show (-(2 : ZMod 3)) = 1 by decide,
        show (2 * 2 : ZMod 3) = 1 by decide])
    all_goals ring_nf
    all_goals (simp only [Complex.I_sq, hrt3]; ring)
  have hlin : mode3 (diffEps eps F t) l =
      mode3 (fun r => F (t + 1) (r + epsMod3 eps)) l - 2 * mode3 (F t) l +
        mode3 (fun r => F (t - 1) (r + (-epsMod3 eps))) l := by
    unfold mode3 diffEps; simp only [sub_eq_add_neg]; ring
  rw [hlin, hshift (F (t + 1)) l (epsMod3 eps), hshift (F (t - 1)) l (-epsMod3 eps), mul_neg]

/-- Exact convolution identity for `mode3 (diffEps eps (-opB P g)) l` (`l ≠ 0`):
`mode3 (diffEps eps (-opB P g) t) l = opK (kernelOfMult chi_r01) (mode3 g l) t`. -/
lemma mode3_diffEps_neg_opB {eps a b : ℝ} (heps : eps = 1 ∨ eps = -1)
    {g : ℂ → ZMod 3 → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hg_c : ∀ r, ContinuousOn (fun t => g t r) (stripS a b))
    (hg_b : ∀ t ∈ stripS a b, ∀ r, ‖g t r‖ ≤ B)
    {t : ℂ} (ht : t ∈ stripS a b) {l : ZMod 3} (hl : l ≠ 0) :
    let P := r01KernelPack eps heps
    mode3 (diffEps eps (fun w r => -opB P g w r) t) l =
      opK (kernelOfMult (fun ξ => (chi_r01 ξ : ℂ))) (fun w => mode3 (g w) l) t := by
  intro P
  have hsub : ∀ w ∈ stripS a b, mode3 (fun r => -opB P g w r) l = -opK (P.K_B l) (fun z => mode3 (g z) l) w := fun w _ => by
    have h1 : mode3 (fun r => -opB P g w r) l = -mode3 (opB P g w) l := by unfold mode3; ring
    rw [h1, (opB_props P g).1 w l]
  have ht_p : t + 1 ∈ stripS a b := by simpa [stripS] using ht
  have ht_m : t - 1 ∈ stripS a b := by simpa [stripS] using ht
  rw [mode3_diffEps_eq heps _ t l, hsub (t + 1) ht_p, hsub t ht, hsub (t - 1) ht_m]
  let θ : ℂ := Complex.exp (Complex.I * (eps : ℂ) * (l.val : ℂ) * (ω : ℂ))
  have hK_int : Integrable (fun τ : ℝ => ‖P.K_B l τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow (P.rapid_B l) le_rfl
  have hm_int : ∀ (c : ℂ) (d : ℝ), Integrable (fun s : ℝ => c * P.K_B l (s + d) * mode3 (g (t - (s : ℂ))) l) volume := fun c d => by
    have hK_sh : Integrable (fun s : ℝ => ‖P.K_B l (s + d)‖) volume := hK_int.comp_add_right d
    have hmeas : AEStronglyMeasurable (fun s : ℝ => c * P.K_B l (s + d) * mode3 (g (t - (s : ℂ))) l) volume := by
      have hm1 : Continuous (fun s : ℝ => c * P.K_B l (s + d)) :=
        continuous_const.mul ((P.rapid_B l).1.comp (continuous_id.add continuous_const))
      have hm2 : Continuous (fun s : ℝ => mode3 (g (t - (s : ℂ))) l) := by
        have hcr : ∀ r, Continuous (fun s : ℝ => g (t - (s : ℂ)) r) := fun r =>
          (hg_c r).comp_continuous (continuous_const.sub Complex.continuous_ofReal) fun s => sub_real_mem_stripS ht s
        unfold mode3
        exact ((((continuous_const.mul (hcr 0)).add (continuous_const.mul (hcr 1))).add
          (continuous_const.mul (hcr 2))).div_const (3 : ℂ))
      exact (hm1.mul hm2).aestronglyMeasurable
    refine (hK_sh.const_mul (‖c‖ * B)).mono' hmeas (Eventually.of_forall fun s => ?_)
    have hmb : ‖mode3 (g (t - (s : ℂ))) l‖ ≤ B :=
      ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
        ((pi_norm_le_iff_of_nonneg hB).mpr fun r => hg_b _ (sub_real_mem_stripS ht s) r)
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖P.K_B l (s + d)‖ * ‖mode3 (g (t - (s : ℂ))) l‖
        ≤ ‖c‖ * ‖P.K_B l (s + d)‖ * B := mul_le_mul_of_nonneg_left hmb (by positivity)
      _ = ‖c‖ * B * ‖P.K_B l (s + d)‖ := by ring
  have hsh_p : opK (P.K_B l) (fun z => mode3 (g z) l) (t + 1) =
      ∫ s : ℝ, P.K_B l (s + 1) * mode3 (g (t - (s : ℂ))) l := by
    unfold opK
    rw [← MeasureTheory.integral_add_right_eq_self (fun τ : ℝ => P.K_B l τ * mode3 (g (t + 1 - (τ : ℂ))) l) 1]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only; rw [show t + 1 - ((s + 1 : ℝ) : ℂ) = t - (s : ℂ) by push_cast; ring]
  have hsh_m : opK (P.K_B l) (fun z => mode3 (g z) l) (t - 1) =
      ∫ s : ℝ, P.K_B l (s - 1) * mode3 (g (t - (s : ℂ))) l := by
    unfold opK
    rw [← MeasureTheory.integral_sub_right_eq_self (fun τ : ℝ => P.K_B l τ * mode3 (g (t - 1 - (τ : ℂ))) l) 1]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only; rw [show t - 1 - ((s - 1 : ℝ) : ℂ) = t - (s : ℂ) by push_cast; ring]
  rw [hsh_p, hsh_m]; unfold opK
  have h1 : θ * -(∫ s : ℝ, P.K_B l (s + 1) * mode3 (g (t - (s : ℂ))) l) -
      2 * -(∫ s : ℝ, P.K_B l s * mode3 (g (t - (s : ℂ))) l) +
      θ⁻¹ * -(∫ s : ℝ, P.K_B l (s - 1) * mode3 (g (t - (s : ℂ))) l) =
      -(∫ s : ℝ, (θ * P.K_B l (s + 1) - 2 * P.K_B l s + θ⁻¹ * P.K_B l (s - 1)) * mode3 (g (t - (s : ℂ))) l) := by
    have hi1 := hm_int θ 1
    have hi0 : Integrable (fun s : ℝ => (2 : ℂ) * P.K_B l s * mode3 (g (t - (s : ℂ))) l) volume := by
      simpa using hm_int 2 0
    have him1 : Integrable (fun s : ℝ => θ⁻¹ * P.K_B l (s - 1) * mode3 (g (t - (s : ℂ))) l) volume := by
      simpa [sub_eq_add_neg] using hm_int θ⁻¹ (-1)
    have hisub : Integrable (fun s : ℝ =>
        θ * P.K_B l (s + 1) * mode3 (g (t - (s : ℂ))) l - (2 : ℂ) * P.K_B l s * mode3 (g (t - (s : ℂ))) l) volume :=
      hi1.sub hi0
    have hadd := integral_add hisub him1
    have hsub_i := integral_sub hi1 hi0
    rw [hsub_i] at hadd
    have hc1 : (∫ s : ℝ, θ * P.K_B l (s + 1) * mode3 (g (t - (s : ℂ))) l) =
        θ * ∫ s : ℝ, P.K_B l (s + 1) * mode3 (g (t - (s : ℂ))) l := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun s => mul_assoc _ _ _)
    have hc0 : (∫ s : ℝ, (2 : ℂ) * P.K_B l s * mode3 (g (t - (s : ℂ))) l) =
        2 * ∫ s : ℝ, P.K_B l s * mode3 (g (t - (s : ℂ))) l := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun s => mul_assoc _ _ _)
    have hcm1 : (∫ s : ℝ, θ⁻¹ * P.K_B l (s - 1) * mode3 (g (t - (s : ℂ))) l) =
        θ⁻¹ * ∫ s : ℝ, P.K_B l (s - 1) * mode3 (g (t - (s : ℂ))) l := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun s => mul_assoc _ _ _)
    have hcomb : (∫ s : ℝ, (θ * P.K_B l (s + 1) - 2 * P.K_B l s + θ⁻¹ * P.K_B l (s - 1)) * mode3 (g (t - (s : ℂ))) l) =
        (∫ s : ℝ, θ * P.K_B l (s + 1) * mode3 (g (t - (s : ℂ))) l) -
          (∫ s : ℝ, (2 : ℂ) * P.K_B l s * mode3 (g (t - (s : ℂ))) l) +
          (∫ s : ℝ, θ⁻¹ * P.K_B l (s - 1) * mode3 (g (t - (s : ℂ))) l) := by
      rw [← hadd]; exact integral_congr_ae (Eventually.of_forall fun s => by ring)
    rw [hcomb, hc1, hc0, hcm1]; ring
  rw [h1, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hkdiff := kernelOfMult_multB_diff heps hl s
  change -((θ * P.K_B l (s + 1) - 2 * P.K_B l s + θ⁻¹ * P.K_B l (s - 1)) * mode3 (g (t - (s : ℂ))) l) = _
  rw [show P.K_B l = kernelOfMult (fun ξ => (multB_r01 eps l ξ : ℂ)) from rfl, hkdiff]; ring

lemma phiStrip_star_bound {a b : ℝ} {t : ℂ} (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (ht : t ∈ stripS a b) :
    ‖phiStrip a t‖ ≤ (16 * 512 * 40320 : ℝ) * (rhoS a t) ^ (-(1 : ℝ)) * tailL a t := by
  have h1 : ‖phiStrip a t‖ ≤ 6 * (rhoS a t)⁻¹ := (base_separatrix_strip_bounds ha hb hab ht).2.2
  have hr_pos := rhoS_pos ha hb hab ht
  have hx_nn : 0 ≤ a * |t.re| := mul_nonneg ha.le (abs_nonneg t.re)
  by_cases hx : a * |t.re| ≤ 1
  · have htl : (1 / 256 : ℝ) ≤ tailL a t := by
      unfold tailL
      have hle : (1 + a * |t.re|) ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      rw [show (1 / 256 : ℝ) = (2 ^ 8)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) hle
    rw [Real.rpow_neg_one]
    calc ‖phiStrip a t‖ ≤ 6 * (rhoS a t)⁻¹ := h1
      _ ≤ (16 * 512 * 40320 : ℝ) * (rhoS a t)⁻¹ * (1 / 256) := by nlinarith [inv_pos.mpr hr_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_left htl (by positivity)
  · push Not at hx
    let w : ℂ := (a : ℂ) * t
    have hw_re : |w.re| = a * |t.re| := by simp [w, abs_mul, abs_of_pos ha]
    have hcosh_norm_sq : ‖Complex.cosh w‖ ^ 2 = (Real.sinh w.re) ^ 2 + (Real.cos w.im) ^ 2 := by
      rw [Complex.sq_norm, complex_cosh_normSq]
    have hsinh_ge : (1 / 3 : ℝ) * Real.cosh w.re ≤ |Real.sinh w.re| := by
      rw [Real.abs_sinh, ← Real.cosh_abs, Real.sinh_eq, Real.cosh_eq]
      have he1 : (2 : ℝ) ≤ Real.exp |w.re| := by linarith [Real.add_one_le_exp |w.re|, hw_re]
      have he_inv : Real.exp (-|w.re|) ≤ 1 / 2 := by
        rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    have hcosh_lb : (1 / 3 : ℝ) * Real.cosh (a * |t.re|) ≤ ‖Complex.cosh w‖ := by
      have h1' : |Real.sinh w.re| ≤ ‖Complex.cosh w‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (Complex.cosh w)), hcosh_norm_sq]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.cos w.im)])
      rw [← hw_re, Real.cosh_abs]; exact hsinh_ge.trans h1'
    have hexp_ge : (1 + a * |t.re|) ^ 8 / (512 * 40320) ≤ Real.cosh (a * |t.re|) := by
      have hpow : (a * |t.re|) ^ 8 / 40320 ≤ Real.exp (a * |t.re|) := by
        have := Real.sum_le_exp_of_nonneg hx_nn 9
        have hterm : (a * |t.re|) ^ 8 / (Nat.factorial 8 : ℝ) ≤
            ∑ i ∈ Finset.range 9, (a * |t.re|) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ => (a * |t.re|) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num : 8 < 9))
        have hf8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
        rw [hf8] at hterm; exact hterm.trans this
      have hle2 : (1 + a * |t.re|) ^ 8 ≤ 256 * (a * |t.re|) ^ 8 := by
        have h2x : 1 + a * |t.re| ≤ 2 * (a * |t.re|) := by linarith
        calc (1 + a * |t.re|) ^ 8 ≤ (2 * (a * |t.re|)) ^ 8 := pow_le_pow_left₀ (by positivity) h2x 8
          _ = 256 * (a * |t.re|) ^ 8 := by ring
      have hch : Real.exp (a * |t.re|) / 2 ≤ Real.cosh (a * |t.re|) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(a * |t.re|))]
      linarith
    have hcosh_pos : 0 < ‖Complex.cosh w‖ := lt_of_lt_of_le (by positivity) hcosh_lb
    have ha_le_inv_rho : a ≤ (rhoS a t)⁻¹ := by
      rw [le_inv_comm₀ ha hr_pos]; simpa [one_div] using rhoS_le_inv_a a t
    unfold phiStrip
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * a / 3),
      Real.rpow_neg_one]; unfold tailL
    have h2 : (2 * a / 3) / ‖Complex.cosh w‖ ≤ 2 * a / Real.cosh (a * |t.re|) := by
      rw [div_le_div_iff₀ hcosh_pos (Real.cosh_pos _)]
      nlinarith [hcosh_lb, ha]
    have h3 : (Real.cosh (a * |t.re|))⁻¹ ≤ (512 * 40320 : ℝ) * ((1 + a * |t.re|) ^ 8)⁻¹ := by
      rw [inv_le_comm₀ (Real.cosh_pos _) (by positivity), mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
      exact hexp_ge
    calc 2 * a / 3 / ‖Complex.cosh w‖ ≤ 2 * a * (Real.cosh (a * |t.re|))⁻¹ := by
            rw [← div_eq_mul_inv]; exact h2
      _ ≤ 2 * (rhoS a t)⁻¹ * ((512 * 40320 : ℝ) * ((1 + a * |t.re|) ^ 8)⁻¹) :=
            mul_le_mul (by linarith) h3 (inv_nonneg.mpr (Real.cosh_pos _).le) (by positivity)
      _ ≤ _ := by nlinarith [inv_pos.mpr hr_pos, inv_pos.mpr (by positivity : (0 : ℝ) < (1 + a * |t.re|) ^ 8)]

end R01
end Splitting
end SmallParameterStandardMap
