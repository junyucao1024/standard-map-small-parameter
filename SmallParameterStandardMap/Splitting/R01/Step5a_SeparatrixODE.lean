module

public import SmallParameterStandardMap.Splitting.R01.Step2_StripSpaces
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# `R01` Stage 5a: Complex Pendulum Separatrix ODE, Tail Decay, and Shifted-Line `Z` Limit

Establishes the exact complex ODE, symmetries, higher-derivative `O^*` strip bounds, lower/upper
amplitude bounds, exponential `±π/3` tail convergence, and `a → 0⁺` UHP `Z(s) = 4^{1/3} z^{-2/3}`
limits for the branch-cut-free complex pendulum separatrix `fStrip` and `phiStrip` (`R01` Parts 1–3).
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter
open scoped Topology

/-! ## 1. Exact complex ODE and symmetries of `fStrip` and `phiStrip` -/

lemma sepUnit_neg (w : ℂ) : sepUnit (-w) = sepUnitInv w := by
  unfold sepUnit sepUnitInv; rw [Complex.sinh_neg, Complex.cosh_neg]; ring

lemma fStrip_neg {a : ℝ} {t : ℂ} (hw : |((a : ℂ) * t).im| < Real.pi / 2) :
    fStrip a (-t) = -fStrip a t := by
  have hs := sepUnit_re_pos_of_abs_im_lt hw
  have hlog_inv : Complex.log (sepUnitInv ((a : ℂ) * t)) = -Complex.log (sepUnit ((a : ℂ) * t)) := by
    rw [(inv_eq_of_mul_eq_one_right hs.2.2.2.2.2).symm, Complex.log_inv]
    exact (Complex.mem_slitPlane_iff_arg.mp hs.2.2.2.1).1
  unfold fStrip; rw [mul_neg, sepUnit_neg, hlog_inv]; ring

lemma phiStrip_neg (a : ℝ) (t : ℂ) : phiStrip a (-t) = phiStrip a t := by
  unfold phiStrip; rw [mul_neg, Complex.cosh_neg]

lemma phiStrip_ofReal (a x : ℝ) :
    phiStrip a (x : ℂ) = (((2 * a / 3) / Real.cosh (a * x) : ℝ) : ℂ) := by
  unfold phiStrip
  rw [show (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cosh]
  push_cast; rfl

lemma hasDerivAt_sepUnit {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    HasDerivAt sepUnit ((Complex.I / Complex.cosh w) * sepUnit w) w := by
  have hs := sepUnit_re_pos_of_abs_im_lt hw
  have hc_ne : Complex.cosh w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs.1
  have hnum : HasDerivAt (fun z : ℂ => 1 + Complex.I * Complex.sinh z)
      (Complex.I * Complex.cosh w) w := by
    simpa using ((Complex.hasDerivAt_sinh w).const_mul Complex.I).const_add (1 : ℂ)
  refine (hnum.div (Complex.hasDerivAt_cosh w) hc_ne).congr_deriv ?_
  unfold sepUnit
  have hch := Complex.cosh_sq_sub_sinh_sq w
  field_simp [hc_ne]
  calc Complex.I * (Complex.cosh w) ^ 2 - Complex.sinh w * (1 + Complex.I * Complex.sinh w)
      = Complex.I * ((Complex.cosh w) ^ 2 - (Complex.sinh w) ^ 2) - Complex.sinh w := by ring
    _ = Complex.I * 1 - Complex.sinh w := by rw [hch]
    _ = Complex.I * (1 + Complex.I * Complex.sinh w) := by ring_nf; rw [Complex.I_sq]; ring

theorem hasDerivAt_fStrip {a : ℝ} {t : ℂ} (hw : |((a : ℂ) * t).im| < Real.pi / 2) :
    HasDerivAt (fStrip a) (phiStrip a t) t := by
  set w := (a : ℂ) * t
  have hs := sepUnit_re_pos_of_abs_im_lt hw
  have hs_ne : sepUnit w ≠ 0 := Complex.slitPlane_ne_zero hs.2.2.2.1
  have hc_ne : Complex.cosh w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs.1
  have hmul : HasDerivAt (fun z : ℂ => (a : ℂ) * z) (a : ℂ) t := by
    simpa using (hasDerivAt_id t).const_mul (a : ℂ)
  have hsep : HasDerivAt (fun z : ℂ => sepUnit ((a : ℂ) * z))
      (((Complex.I / Complex.cosh w) * sepUnit w) * (a : ℂ)) t := by
    change HasDerivAt (sepUnit ∘ fun z => (a : ℂ) * z) _ t
    exact (hasDerivAt_sepUnit hw).comp t hmul
  have hlog : HasDerivAt (fun z : ℂ => Complex.log (sepUnit ((a : ℂ) * z)))
      ((((Complex.I / Complex.cosh w) * sepUnit w) * (a : ℂ)) / sepUnit w) t :=
    hsep.clog hs.2.2.2.1
  refine (hlog.const_mul (-(2 / 3 : ℂ) * Complex.I)).congr_deriv ?_
  unfold phiStrip; change _ = ((2 * a / 3 : ℝ) : ℂ) / Complex.cosh w
  push_cast; field_simp [hs_ne, hc_ne]; ring_nf; rw [Complex.I_sq]; ring

theorem cos_sin_three_fStrip {a : ℝ} {t : ℂ} (hw : |((a : ℂ) * t).im| < Real.pi / 2) :
    Complex.cos (3 * fStrip a t) = 2 / (Complex.cosh ((a : ℂ) * t)) ^ 2 - 1 ∧
    Complex.sin (3 * fStrip a t) =
      2 * Complex.sinh ((a : ℂ) * t) / (Complex.cosh ((a : ℂ) * t)) ^ 2 := by
  set w := (a : ℂ) * t
  have hs := sepUnit_re_pos_of_abs_im_lt hw
  have hs_ne : sepUnit w ≠ 0 := Complex.slitPlane_ne_zero hs.2.2.2.1
  have hc_ne : Complex.cosh w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs.1
  have hexp_pos : Complex.exp (3 * fStrip a t * Complex.I) = (sepUnit w) ^ 2 := by
    rw [show 3 * fStrip a t * Complex.I = (2 : ℕ) * Complex.log (sepUnit w) by
      unfold fStrip; push_cast; ring_nf; rw [Complex.I_sq]; ring,
      Complex.exp_natCast_mul, Complex.exp_log hs_ne]
  have hexp_neg : Complex.exp (-(3 * fStrip a t * Complex.I)) = (sepUnitInv w) ^ 2 := by
    rw [Complex.exp_neg, hexp_pos, ← inv_pow, inv_eq_of_mul_eq_one_right hs.2.2.2.2.2]
  have hch := Complex.cosh_sq_sub_sinh_sq w
  constructor
  · rw [Complex.cos, show -(3 * fStrip a t) * Complex.I = -(3 * fStrip a t * Complex.I) by ring,
      hexp_pos, hexp_neg]
    unfold sepUnit sepUnitInv; field_simp [hc_ne]
    have hisq : Complex.I ^ 2 * (Complex.sinh w) ^ 2 = -(Complex.sinh w) ^ 2 := by
      rw [Complex.I_sq]; ring
    linear_combination (2 : ℂ) * hisq + 2 * hch
  · rw [Complex.sin, show -(3 * fStrip a t) * Complex.I = -(3 * fStrip a t * Complex.I) by ring,
      hexp_neg, hexp_pos]
    unfold sepUnit sepUnitInv; field_simp [hc_ne]; ring_nf; rw [Complex.I_sq]; ring

theorem hasDerivAt_phiStrip {a : ℝ} {t : ℂ} (hw : |((a : ℂ) * t).im| < Real.pi / 2) :
    HasDerivAt (phiStrip a) (-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)) t ∧
    HasDerivAt (fun z => -(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a z))
      (-(((a ^ 2 : ℝ) : ℂ)) * Complex.cos (3 * fStrip a t) * phiStrip a t) t := by
  set w := (a : ℂ) * t
  have hs := sepUnit_re_pos_of_abs_im_lt hw
  have hc_ne : Complex.cosh w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs.1
  obtain ⟨_, hsin3⟩ := cos_sin_three_fStrip hw
  constructor
  · have hmul : HasDerivAt (fun z : ℂ => (a : ℂ) * z) (a : ℂ) t := by
      simpa using (hasDerivAt_id t).const_mul (a : ℂ)
    have hch_d : HasDerivAt (fun z : ℂ => Complex.cosh ((a : ℂ) * z))
        (Complex.sinh w * (a : ℂ)) t := by
      change HasDerivAt (Complex.cosh ∘ fun z => (a : ℂ) * z) _ t
      exact (Complex.hasDerivAt_cosh w).comp t hmul
    have hphi : HasDerivAt (fun z : ℂ => ((2 * a / 3 : ℝ) : ℂ) * (Complex.cosh ((a : ℂ) * z))⁻¹)
        (((2 * a / 3 : ℝ) : ℂ) * (-(Complex.sinh w * (a : ℂ)) / (Complex.cosh w) ^ 2)) t :=
      (hch_d.inv hc_ne).const_mul ((2 * a / 3 : ℝ) : ℂ)
    refine (hphi.congr_of_eventuallyEq (Eventually.of_forall fun z => by
      dsimp [phiStrip]; rw [div_eq_mul_inv])).congr_deriv ?_
    rw [hsin3]; change _ = -(((a ^ 2 / 3 : ℝ) : ℂ)) * (2 * Complex.sinh w / (Complex.cosh w) ^ 2)
    push_cast; field_simp [hc_ne]
  · have h3f : HasDerivAt (fun z : ℂ => (3 : ℂ) * fStrip a z) ((3 : ℂ) * phiStrip a t) t :=
      (hasDerivAt_fStrip hw).const_mul (3 : ℂ)
    exact ((h3f.csin).const_mul (-(((a ^ 2 / 3 : ℝ) : ℂ)))).congr_deriv (by push_cast; ring)

/-! ## 2. Amplitude, higher-derivative `O^*`, and exponential tail bounds on `stripS a b` -/

lemma exp_neg_le_tail_eight {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (8 : ℝ) ^ 8 * ((1 + x) ^ 8)⁻¹ := by
  have h1 : 1 + x ≤ 8 * (1 + x / 8) := by linarith
  have h2 : 1 + x / 8 ≤ Real.exp (x / 8) := by linarith [Real.add_one_le_exp (x / 8)]
  have h3 : (1 + x) ^ 8 ≤ (8 * Real.exp (x / 8)) ^ 8 :=
    pow_le_pow_left₀ (by positivity) (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) 8
  rw [mul_pow, ← Real.exp_natCast_mul, show (8 : ℕ) * (x / 8) = x by push_cast; ring] at h3
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  have hp : 0 < (1 + x) ^ 8 := by positivity
  calc (1 : ℝ) = (1 + x) ^ 8 * ((1 + x) ^ 8)⁻¹ := (mul_inv_cancel₀ hp.ne').symm
    _ ≤ ((8 : ℝ) ^ 8 * Real.exp x) * ((1 + x) ^ 8)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (8 : ℝ) ^ 8 * ((1 + x) ^ 8)⁻¹ * Real.exp x := by ring

lemma stripS_im_lt {a b : ℝ} {t : ℂ} (ha : 0 < a) (hb : 1 ≤ b) (ht : t ∈ stripS a b) :
    |((a : ℂ) * t).im| < Real.pi / 2 := by
  have h1 : |t.im| ≤ Real.pi / (2 * a) - b := ht
  rw [show ((a : ℂ) * t).im = a * t.im by simp, abs_mul, abs_of_pos ha]
  have h2 : a * |t.im| ≤ Real.pi / 2 - a * b :=
    (mul_le_mul_of_nonneg_left h1 ha.le).trans_eq (by field_simp [ha.ne'])
  linarith [mul_pos ha (lt_of_lt_of_le zero_lt_one hb)]

theorem phiStrip_amplitude_and_deriv_bounds {a b : ℝ} {t : ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2) (ht : t ∈ stripS a b) :
    (a * |t.re| ≤ 1 → (1 / 14 : ℝ) * (rhoS a t)⁻¹ ≤ ‖phiStrip a t‖) ∧
    (1 ≤ a * |t.re| →
      (2 * a / 3) * Real.exp (-a * |t.re|) ≤ ‖phiStrip a t‖ ∧
      ‖phiStrip a t‖ ≤ 4 * a * Real.exp (-a * |t.re|)) ∧
    ‖phiStrip a t‖ ≤ (36 * (8 : ℝ) ^ 8) * (rhoS a t)⁻¹ * tailL a t ∧
    ‖-(((a ^ 2 / 3 : ℝ) : ℂ)) * Complex.sin (3 * fStrip a t)‖ ≤
      (972 * (8 : ℝ) ^ 8) * (rhoS a t) ^ (-(2 : ℝ)) * tailL a t ∧
    ‖-(((a ^ 2 : ℝ) : ℂ)) * Complex.cos (3 * fStrip a t) * phiStrip a t‖ ≤
      (60000 * (8 : ℝ) ^ 8) * (rhoS a t) ^ (-(3 : ℝ)) * tailL a t := by
  set w := (a : ℂ) * t
  have hw_lt := stripS_im_lt ha hb ht
  have hr_pos := rhoS_pos ha hb hab ht
  have harho_pos : 0 < a * rhoS a t := mul_pos ha hr_pos
  have hc_pos : 0 < ‖Complex.cosh w‖ := norm_pos_iff.mpr fun h0 => by
    have hs := sepUnit_re_pos_of_abs_im_lt hw_lt; rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs.1
  have hcosh_sq : ‖Complex.cosh w‖ ^ 2 = (Real.sinh w.re) ^ 2 + (Real.cos w.im) ^ 2 := by
    rw [Complex.sq_norm, complex_cosh_normSq]
  have hw_re : |w.re| = a * |t.re| := by simp [w, abs_mul, abs_of_pos ha]
  have hsinh_ub : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
    have hsq : ‖Complex.sinh w‖ ^ 2 ≤ (Real.cosh w.re) ^ 2 := by
      obtain ⟨hsre, hsim⟩ := complex_sinh_re_im w
      rw [Complex.sq_norm, Complex.normSq_apply, hsre, hsim]
      nlinarith [Real.sin_sq_add_cos_sq w.im, Real.cosh_sq_sub_sinh_sq w.re,
        sq_nonneg (Real.sinh w.re), sq_nonneg (Real.sin w.im)]
    exact le_of_sq_le_sq hsq (by linarith [Real.one_le_cosh w.re])
  have hcosh_ub_exp : Real.cosh w.re ≤ Real.exp (a * |t.re|) := by
    rw [← hw_re, ← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg w.re] : -|w.re| ≤ |w.re|)]
  have hcosh_ge_half_exp : (1 / 2 : ℝ) * Real.exp (a * |t.re|) ≤ Real.cosh w.re := by
    rw [← hw_re, ← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|w.re|)]
  have hcosh_norm_ub : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
    have hsq : ‖Complex.cosh w‖ ^ 2 ≤ (Real.cosh w.re) ^ 2 := by
      rw [hcosh_sq]; nlinarith [Real.sin_sq_add_cos_sq w.im, Real.cosh_sq_sub_sinh_sq w.re,
        sq_nonneg (Real.sin w.im)]
    exact le_of_sq_le_sq hsq (by linarith [Real.one_le_cosh w.re])
  have hcosh_re_pos : 0 < Real.cosh w.re := lt_of_lt_of_le zero_lt_one (Real.one_le_cosh w.re)
  have hcosh_inv_tail : (Real.cosh w.re)⁻¹ ≤ 2 * (8 : ℝ) ^ 8 * tailL a t := by
    have hexp_tail : Real.exp (-(a * |t.re|)) ≤ (8 : ℝ) ^ 8 * tailL a t :=
      exp_neg_le_tail_eight (mul_nonneg ha.le (abs_nonneg t.re))
    calc (Real.cosh w.re)⁻¹ ≤ ((1 / 2 : ℝ) * Real.exp (a * |t.re|))⁻¹ :=
          inv_anti₀ (by positivity) hcosh_ge_half_exp
      _ = 2 * Real.exp (-(a * |t.re|)) := by rw [mul_inv, Real.exp_neg]; norm_num
      _ ≤ 2 * (8 : ℝ) ^ 8 * tailL a t := by linarith
  have he1_le4 : Real.exp 1 ≤ 4 := by
    have he_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hp : Real.exp 1 * (Real.exp (-1 / 2)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, show (1 : ℝ) + (-1 / 2 + -1 / 2) = 0 by ring, Real.exp_zero]
    nlinarith [Real.exp_pos 1, show (1 / 4 : ℝ) ≤ (Real.exp (-1 / 2)) ^ 2 by nlinarith]
  have hcosh_lb27 : (1 / 27 : ℝ) * Real.cosh w.re * (a * rhoS a t) ≤ ‖Complex.cosh w‖ := by
    by_cases hx : 1 ≤ |w.re|
    · have hsinh_ge : (1 / 3 : ℝ) * Real.cosh w.re ≤ |Real.sinh w.re| := by
        rw [Real.abs_sinh, ← Real.cosh_abs, Real.sinh_eq, Real.cosh_eq]
        have he1 : (2 : ℝ) ≤ Real.exp |w.re| := by linarith [Real.add_one_le_exp |w.re|]
        have he_inv : Real.exp (-|w.re|) ≤ 1 / 2 := by
          rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
        linarith
      have harho_le1 : a * rhoS a t ≤ 1 :=
        (mul_le_mul_of_nonneg_left (rhoS_le_inv_a a t) ha.le).trans_eq (mul_one_div_cancel ha.ne')
      have h1 : |Real.sinh w.re| ≤ ‖Complex.cosh w‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (Complex.cosh w)), hcosh_sq]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.cos w.im)])
      exact (by nlinarith [Real.one_le_cosh w.re, harho_pos] :
        (1 / 27 : ℝ) * Real.cosh w.re * (a * rhoS a t) ≤ (1 / 3 : ℝ) * Real.cosh w.re).trans
          (hsinh_ge.trans h1)
    · push Not at hx
      have hcosh_le3 : Real.cosh w.re ≤ 3 := by
        rw [← Real.cosh_abs, Real.cosh_eq]
        linarith [(Real.exp_le_exp.mpr hx.le).trans he1_le4,
          Real.exp_le_one_iff.mpr (by linarith [abs_nonneg w.re] : -|w.re| ≤ 0)]
      have hphi_ub := (base_separatrix_strip_bounds ha hb hab ht).2.2
      unfold phiStrip at hphi_ub
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ hc_pos] at hphi_ub
      have h3 := mul_le_mul_of_nonneg_left hphi_ub hr_pos.le
      rw [show rhoS a t * (6 * (rhoS a t)⁻¹ * ‖Complex.cosh w‖) =
        6 * (rhoS a t * (rhoS a t)⁻¹) * ‖Complex.cosh w‖ by ring,
        mul_inv_cancel₀ hr_pos.ne'] at h3
      nlinarith [harho_pos]
  have hphi_star : ‖phiStrip a t‖ ≤ (36 * (8 : ℝ) ^ 8) * (rhoS a t)⁻¹ * tailL a t := by
    unfold phiStrip; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (2 * a / 3) / ‖Complex.cosh w‖
        ≤ (2 * a / 3) / ((1 / 27 : ℝ) * Real.cosh w.re * (a * rhoS a t)) :=
          div_le_div₀ (by positivity) le_rfl (by positivity) hcosh_lb27
      _ = 18 * (Real.cosh w.re)⁻¹ * (rhoS a t)⁻¹ := by
          field_simp [ha.ne', hr_pos.ne', hcosh_re_pos.ne']; ring
      _ ≤ 18 * (2 * (8 : ℝ) ^ 8 * tailL a t) * (rhoS a t)⁻¹ := by gcongr
      _ = (36 * (8 : ℝ) ^ 8) * (rhoS a t)⁻¹ * tailL a t := by ring
  obtain ⟨hcos3, hsin3⟩ := cos_sin_three_fStrip hw_lt
  refine ⟨?_, ?_, hphi_star, ?_, ?_⟩
  · intro hre_le1
    have hw_le1 : |w.re| ≤ 1 := by rwa [hw_re]
    have hsinh_3x : |Real.sinh w.re| ≤ 3 * a * |t.re| := by
      rw [Real.abs_sinh]
      let g : ℝ → ℝ := fun s => 3 * s - Real.sinh s
      have hdg : ∀ s, HasDerivAt g (3 - Real.cosh s) s := fun s =>
        (((hasDerivAt_id s).const_mul 3).sub (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
      have hm : MonotoneOn g (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s _ => (hdg s).continuousAt.continuousWithinAt)
        (fun s _ => (hdg s).differentiableAt.differentiableWithinAt)
        fun s hs => by
          rw [interior_Icc] at hs
          rw [(hdg s).deriv, Real.cosh_eq]
          linarith [(Real.exp_le_exp.mpr hs.2.le).trans he1_le4,
            Real.exp_le_one_iff.mpr (by linarith [hs.1] : -s ≤ 0)]
      have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg w.re, hw_le1⟩ (abs_nonneg w.re)
      dsimp [g] at h0; rw [Real.sinh_zero] at h0; linarith [hw_re]
    have hcos_im : Real.cos w.im ≤ a * (Real.pi / (2 * a) - |t.im|) := by
      rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
      have h1 : Real.sin (Real.pi / 2 - |w.im|) ≤ Real.pi / 2 - |w.im| := Real.sin_le (by linarith [hw_lt])
      have h2 : Real.pi / 2 - |w.im| = a * (Real.pi / (2 * a) - |t.im|) := by
        rw [show |w.im| = a * |t.im| by simp [w, abs_mul, abs_of_pos ha]]; field_simp [ha.ne']
      linarith
    have hcos_nn : 0 ≤ Real.cos w.im :=
      (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hw_lt).1, (abs_lt.mp hw_lt).2⟩).le
    have hcosh_ub9 : ‖Complex.cosh w‖ ≤ 9 * a * rhoS a t := by
      have h1 : ‖Complex.cosh w‖ ≤ |Real.sinh w.re| + Real.cos w.im := by
        have hsq : ‖Complex.cosh w‖ ^ 2 ≤ (|Real.sinh w.re| + Real.cos w.im) ^ 2 := by
          rw [hcosh_sq]; nlinarith [sq_abs (Real.sinh w.re), abs_nonneg (Real.sinh w.re)]
        exact le_of_sq_le_sq hsq (by positivity)
      have ht_im_ub : 0 ≤ Real.pi / (2 * a) - |t.im| := by have h := ht; dsimp [stripS] at h; linarith
      have hu_le : Real.pi / (2 * a) - |t.im| + |t.re| ≤ 3 * rhoS a t := by
        unfold rhoS; rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
        refine le_min ?_ (by linarith [abs_nonneg t.re])
        have hpi_div : Real.pi / (2 * a) ≤ 2 * (1 / a) := by
          rw [show 2 * (1 / a) = 4 / (2 * a) by ring]
          exact div_le_div_of_nonneg_right Real.pi_lt_four.le (by positivity)
        have htre_div : |t.re| ≤ 1 / a := (le_div_iff₀ ha).mpr (by linarith)
        linarith [abs_nonneg t.im]
      nlinarith
    unfold phiStrip; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 / 14 : ℝ) * (rhoS a t)⁻¹ ≤ (2 * a / 3) / (9 * a * rhoS a t) := by
          rw [show (2 * a / 3) / (9 * a * rhoS a t) = (2 / 27 : ℝ) * (rhoS a t)⁻¹ by
            field_simp [ha.ne', hr_pos.ne']; ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hr_pos.le)
      _ ≤ (2 * a / 3) / ‖Complex.cosh w‖ := div_le_div₀ (by positivity) le_rfl hc_pos hcosh_ub9
  · intro hre_ge1
    have hw_ge1 : 1 ≤ |w.re| := by rwa [hw_re]
    unfold phiStrip; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    constructor
    · calc (2 * a / 3) * Real.exp (-a * |t.re|) = (2 * a / 3) / Real.exp (a * |t.re|) := by
            rw [show -a * |t.re| = -(a * |t.re|) by ring, Real.exp_neg]; ring
        _ ≤ (2 * a / 3) / ‖Complex.cosh w‖ :=
            div_le_div₀ (by positivity) le_rfl hc_pos (hcosh_norm_ub.trans hcosh_ub_exp)
    · have hsinh_ge : (1 / 6 : ℝ) * Real.exp (a * |t.re|) ≤ ‖Complex.cosh w‖ := by
        have h1 : (1 / 3 : ℝ) * Real.cosh w.re ≤ |Real.sinh w.re| := by
          rw [Real.abs_sinh, ← Real.cosh_abs, Real.sinh_eq, Real.cosh_eq]
          have he1 : (2 : ℝ) ≤ Real.exp |w.re| := by linarith [Real.add_one_le_exp |w.re|]
          have he_inv : Real.exp (-|w.re|) ≤ 1 / 2 := by
            rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          linarith
        have h2 : |Real.sinh w.re| ≤ ‖Complex.cosh w‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (Complex.cosh w)), hcosh_sq]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.cos w.im)])
        linarith
      calc (2 * a / 3) / ‖Complex.cosh w‖ ≤ (2 * a / 3) / ((1 / 6 : ℝ) * Real.exp (a * |t.re|)) :=
            div_le_div₀ (by positivity) le_rfl (by positivity) hsinh_ge
        _ = 4 * a * Real.exp (-a * |t.re|) := by
            rw [show -a * |t.re| = -(a * |t.re|) by ring, Real.exp_neg]
            field_simp [(Real.exp_pos (a * |t.re|)).ne']; ring
  · rw [hsin3, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Real.rpow_neg hr_pos.le, Real.rpow_two]
    have hsq_lb : ((1 / 27 : ℝ) * Real.cosh w.re * (a * rhoS a t)) ^ 2 ≤ ‖Complex.cosh w‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcosh_lb27 2
    calc (a ^ 2 / 3) * (2 * ‖Complex.sinh w‖ / ‖Complex.cosh w‖ ^ 2)
        ≤ (a ^ 2 / 3) * (2 * Real.cosh w.re / ((1 / 27 : ℝ) * Real.cosh w.re * (a * rhoS a t)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsinh_ub (by norm_num))
              (by positivity) hsq_lb) (by positivity)
      _ = 486 * (Real.cosh w.re)⁻¹ * ((rhoS a t) ^ 2)⁻¹ := by
          field_simp [ha.ne', hr_pos.ne', hcosh_re_pos.ne']; ring
      _ ≤ 486 * (2 * (8 : ℝ) ^ 8 * tailL a t) * ((rhoS a t) ^ 2)⁻¹ := by gcongr
      _ = (972 * (8 : ℝ) ^ 8) * ((rhoS a t) ^ 2)⁻¹ * tailL a t := by ring
  · rw [hcos3, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hr_pos.le, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hc_lb_simple : (1 / 27 : ℝ) * (a * rhoS a t) ≤ ‖Complex.cosh w‖ :=
      (by nlinarith [Real.one_le_cosh w.re, harho_pos] :
        (1 / 27 : ℝ) * (a * rhoS a t) ≤ (1 / 27 : ℝ) * Real.cosh w.re * (a * rhoS a t)).trans hcosh_lb27
    have ha_le_inv : a ≤ (rhoS a t)⁻¹ :=
      (le_inv_comm₀ ha hr_pos).mpr ((rhoS_le_inv_a a t).trans_eq (one_div a))
    have hcos_factor : a ^ 2 * ‖2 / (Complex.cosh w) ^ 2 - 1‖ ≤ 1500 * ((rhoS a t) ^ 2)⁻¹ := by
      have h1 : ‖2 / (Complex.cosh w) ^ 2 - 1‖ ≤ 2 / ‖Complex.cosh w‖ ^ 2 + 1 :=
        (norm_sub_le _ _).trans (by simp)
      have h2 : 2 / ‖Complex.cosh w‖ ^ 2 ≤ 2 / ((1 / 27 : ℝ) * (a * rhoS a t)) ^ 2 :=
        div_le_div₀ (by norm_num) le_rfl (by positivity) (pow_le_pow_left₀ (by positivity) hc_lb_simple 2)
      have h3 : a ^ 2 ≤ ((rhoS a t) ^ 2)⁻¹ := by
        rw [← inv_pow]; exact pow_le_pow_left₀ ha.le ha_le_inv 2
      calc a ^ 2 * ‖2 / (Complex.cosh w) ^ 2 - 1‖
          ≤ a ^ 2 * (2 / ((1 / 27 : ℝ) * (a * rhoS a t)) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) (sq_nonneg a)
        _ = 1458 * ((rhoS a t) ^ 2)⁻¹ + a ^ 2 := by field_simp [ha.ne', hr_pos.ne']; ring
        _ ≤ 1500 * ((rhoS a t) ^ 2)⁻¹ := by linarith [show (0 : ℝ) ≤ ((rhoS a t) ^ 2)⁻¹ by positivity]
    calc a ^ 2 * ‖2 / (Complex.cosh w) ^ 2 - 1‖ * ‖phiStrip a t‖
        ≤ (1500 * ((rhoS a t) ^ 2)⁻¹) * ((36 * (8 : ℝ) ^ 8) * (rhoS a t)⁻¹ * tailL a t) :=
          mul_le_mul hcos_factor hphi_star (norm_nonneg _) (by positivity)
      _ = 54000 * (8 : ℝ) ^ 8 * ((rhoS a t) ^ 3)⁻¹ * tailL a t := by
          field_simp [hr_pos.ne']; ring
      _ ≤ (60000 * (8 : ℝ) ^ 8) * ((rhoS a t) ^ 3)⁻¹ * tailL a t := by
          nlinarith [show (0 : ℝ) ≤ ((rhoS a t) ^ 3)⁻¹ * tailL a t by
            exact mul_nonneg (by positivity) (tailL_pos ha.le t).le]

/-- Exponential `±π/3` tail convergence of `fStrip a t` on `5 ≤ a * |t.re|` across the full strip. -/
theorem fStrip_tail_bound {a b : ℝ} {t : ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (ht : t ∈ stripS a b) (hre : 5 ≤ a * |t.re|) :
    (0 ≤ t.re → ‖fStrip a t - (Real.pi / 3 : ℂ)‖ ≤ 16 * Real.exp (-a * t.re)) ∧
    (t.re ≤ 0 → ‖fStrip a t - (-(Real.pi / 3 : ℂ))‖ ≤ 16 * Real.exp (a * t.re)) := by
  have hpos_case : ∀ {z : ℂ}, z ∈ stripS a b → 5 ≤ a * z.re →
      ‖fStrip a z - (Real.pi / 3 : ℂ)‖ ≤ 16 * Real.exp (-a * z.re) := by
    intro z hz hz_re
    set w := (a : ℂ) * z
    have hw_re : w.re = a * z.re := by simp [w]
    have hw_ge5 : 5 ≤ w.re := by linarith
    have he5 : (32 : ℝ) ≤ Real.exp w.re := by
      have h2 : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) 5
      rw [← Real.exp_natCast_mul, show (5 : ℕ) * (1 : ℝ) = 5 by norm_num] at h2
      exact (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans (h2.trans (Real.exp_le_exp.mpr hw_ge5))
    have hc_pos : 0 < ‖Complex.cosh w‖ := norm_pos_iff.mpr fun h0 => by
      have hs := sepUnit_re_pos_of_abs_im_lt (stripS_im_lt ha hb hz)
      rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs.1
    have hcosh_lb : (1 / 6 : ℝ) * Real.exp w.re ≤ ‖Complex.cosh w‖ := by
      have hcosh_sq : ‖Complex.cosh w‖ ^ 2 = (Real.sinh w.re) ^ 2 + (Real.cos w.im) ^ 2 := by
        rw [Complex.sq_norm, complex_cosh_normSq]
      have hs1 : (1 / 6 : ℝ) * Real.exp w.re ≤ Real.sinh w.re := by
        rw [Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (by linarith : -w.re ≤ 0)]
      have hs2 : Real.sinh w.re ≤ ‖Complex.cosh w‖ := by
        have hnn : 0 ≤ Real.sinh w.re := by linarith [Real.exp_pos w.re]
        rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (norm_nonneg (Complex.cosh w)), hcosh_sq]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.cos w.im)])
      exact hs1.trans hs2
    have hsep_diff : ‖sepUnit w - Complex.I‖ ≤ 12 * Real.exp (-w.re) := by
      have hid : sepUnit w - Complex.I = (1 - Complex.I * Complex.exp (-w)) / Complex.cosh w := by
        unfold sepUnit; field_simp [norm_pos_iff.mp hc_pos]
        rw [Complex.cosh, Complex.sinh]; ring
      have hnum : ‖1 - Complex.I * Complex.exp (-w)‖ ≤ 2 := by
        calc ‖1 - Complex.I * Complex.exp (-w)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * Complex.exp (-w)‖ := norm_sub_le _ _
          _ = 1 + Real.exp (-w.re) := by simp [Complex.norm_exp]
          _ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr (by linarith : -w.re ≤ 0)]
      rw [hid, norm_div]
      calc ‖1 - Complex.I * Complex.exp (-w)‖ / ‖Complex.cosh w‖
          ≤ 2 / ((1 / 6 : ℝ) * Real.exp w.re) := div_le_div₀ (by norm_num) hnum (by positivity) hcosh_lb
        _ = 12 * Real.exp (-w.re) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos w.re).ne']; ring
    have hsep_half : ‖sepUnit w - Complex.I‖ ≤ 1 / 2 := by
      have hinv : Real.exp (-w.re) ≤ 1 / 32 := by
        rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using he5)
      linarith
    set δ := sepUnit w - Complex.I
    let γ : ℝ → ℂ := fun s => Complex.I + (s : ℂ) * δ
    have hγ_im : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ (γ s).im := by
      intro s hs
      have h1 : |s * δ.im| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hs.1]
        calc s * |δ.im| ≤ 1 * ‖δ‖ := mul_le_mul hs.2 (Complex.abs_im_le_norm δ) (abs_nonneg _) zero_le_one
          _ ≤ 1 / 2 := by linarith
      have him_eq : (γ s).im = 1 + s * δ.im := by simp [γ]
      linarith [(abs_le.mp h1).1]
    have hderiv_log : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.log (γ x)) ((γ s)⁻¹ * δ) s := by
      intro s hs
      have hslit : γ s ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by linarith [hγ_im s hs]))
      have hγ_d : HasDerivAt γ δ s := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * δ) δ s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const δ
        exact h1.const_add Complex.I
      exact ((Complex.hasDerivAt_log hslit).scomp s hγ_d).congr_deriv (by simp [mul_comm])
    have hbound_d : ∀ s ∈ Icc (0 : ℝ) 1, ‖(γ s)⁻¹ * δ‖ ≤ 2 * ‖δ‖ := by
      intro s hs
      have hnorm_γ : 1 / 2 ≤ ‖γ s‖ := (hγ_im s hs).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      rw [norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_right
        ((inv_anti₀ (by norm_num) hnorm_γ).trans_eq (by norm_num)) (norm_nonneg δ)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => Complex.log (γ x))
      (fun s hs => (hderiv_log s hs).hasDerivWithinAt) hbound_d
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hγ1 : γ 1 = sepUnit w := by simp [γ, δ]
    have hγ0 : Complex.log (γ 0) = (Real.pi / 2 : ℂ) * Complex.I := by simp [γ, Complex.log_I]
    rw [hγ1, hγ0, Real.norm_eq_abs, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hmvt
    have hf_id : fStrip a z - (Real.pi / 3 : ℂ) =
        -(2 / 3 : ℂ) * Complex.I * (Complex.log (sepUnit w) - (Real.pi / 2 : ℂ) * Complex.I) := by
      unfold fStrip; ring_nf; rw [Complex.I_sq]; ring
    rw [hf_id, norm_mul, norm_mul, show ‖-(2 / 3 : ℂ)‖ = 2 / 3 by norm_num, Complex.norm_I, mul_one,
      show -a * z.re = -w.re by rw [hw_re]; ring]
    linarith [hsep_diff]
  refine ⟨fun hnn => hpos_case ht (by rwa [abs_of_nonneg hnn] at hre), fun hnp => ?_⟩
  have hnt_mem : -t ∈ stripS a b := by simpa [stripS] using ht
  have hnt_re : 5 ≤ a * (-t).re := by rw [Complex.neg_re]; rwa [abs_of_nonpos hnp] at hre
  have hp := hpos_case hnt_mem hnt_re
  rw [fStrip_neg (stripS_im_lt ha hb ht), Complex.neg_re, show -a * -t.re = a * t.re by ring] at hp
  rwa [show fStrip a t - -(Real.pi / 3 : ℂ) = -(-fStrip a t - (Real.pi / 3 : ℂ)) by ring, norm_neg]

/-! ## 3. Shifted-line `a → 0⁺` convergence `(K/2) e^{±i f} → Z(s), 0` (`R01` L128–131) -/

noncomputable def zPowUhp (b : ℝ) (s : ℂ) : ℂ :=
  ((4 ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * (zLim b s) ^ ((-(2 / 3 : ℝ)) : ℂ)

theorem tendsto_exp_fStrip_tShift {b : ℝ} {s : ℂ} (hb : 0 < b) (hs : s ∈ uhp) :
    Tendsto (fun a : ℝ => ((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
        Complex.exp (Complex.I * fStrip a (tShift a b s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (zPowUhp b s)) ∧
    Tendsto (fun a : ℝ => ((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * fStrip a (tShift a b s)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set z := zLim b s
  have hs_im : 0 ≤ s.im := hs
  have hz_re : 0 < z.re := by simp [z, zLim]; linarith
  have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz_re)
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hd_sin : HasDerivAt (fun x : ℂ => Complex.sin (x * z)) z 0 := by
    have hi : HasDerivAt (fun x : ℂ => x * z) z 0 := by simpa using (hasDerivAt_id (0 : ℂ)).mul_const z
    convert (Complex.hasDerivAt_sin ((0 : ℂ) * z)).comp (0 : ℂ) hi using 1
    · rfl
    · rw [zero_mul, Complex.cos_zero, one_mul]
  have hslope_c : Tendsto (fun x : ℂ => x⁻¹ * Complex.sin (x * z)) (𝓝[≠] (0 : ℂ)) (𝓝 z) := by
    simpa using hd_sin.tendsto_slope_zero
  have hev_ne : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), (a : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a); exact Complex.ofReal_ne_zero.mpr ha.ne'
  have hreal_to_c : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) hev_ne
  have hsin_inv : Tendsto (fun a : ℝ => ((a : ℂ)⁻¹ * Complex.sin ((a : ℂ) * z))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 z⁻¹) := (hslope_c.comp hreal_to_c).inv₀ hz_ne
  have hcos_lim : Tendsto (fun a : ℝ => Complex.cos ((a : ℂ) * z)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto (fun a : ℝ => (a : ℂ) * z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const z
    have hc := (Complex.continuous_cos.tendsto 0).comp h0
    rw [Complex.cos_zero] at hc; exact hc
  have hev_im : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), |((a : ℂ) * tShift a b s).im| < Real.pi / 2 := by
    have hpos_bs : 0 < b + s.im := by linarith
    filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos (by positivity : 0 < 2 * (b + s.im)))]
      with a ⟨ha0, ha_ub⟩
    have him_eq : ((a : ℂ) * tShift a b s).im = -Real.pi / 2 + a * (b + s.im) := by
      simp only [tShift, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
      have : a * (Real.pi / (2 * a) - b) = Real.pi / 2 - a * b := by field_simp [ha0.ne']
      linarith
    rw [him_eq, abs_lt]
    have hab : a * (b + s.im) < Real.pi / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * (b + s.im))).mp ha_ub; linarith
    exact ⟨by linarith [mul_pos ha0 hpos_bs], by linarith [Real.pi_pos]⟩
  constructor
  · have hu_lim : Tendsto (fun a : ℝ => (a : ℂ) * sepUnit ((a : ℂ) * tShift a b s))
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℂ) * z⁻¹)) := by
      have hm := ((tendsto_const_nhds (x := (1 : ℂ))).add hcos_lim).mul hsin_inv
      rw [show ((1 : ℂ) + 1) * z⁻¹ = (2 : ℂ) * z⁻¹ by ring] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      obtain ⟨hch, hsh⟩ := cosh_sinh_tShift ha.ne' s
      unfold sepUnit; rw [hch, hsh]; simp only [mul_inv_rev, inv_inv]; ring
    have h2z_slit : (2 : ℂ) * z⁻¹ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have hnsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
      simp [Complex.inv_re]; positivity
    have h2z_ne : (2 : ℂ) * z⁻¹ ≠ 0 := mul_ne_zero two_ne_zero (inv_ne_zero hz_ne)
    have hlog_lim : Tendsto
        (fun a : ℝ => Complex.exp (Complex.log ((a : ℂ) * sepUnit ((a : ℂ) * tShift a b s)) *
          ((2 / 3 : ℝ) : ℂ)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.exp (Complex.log ((2 : ℂ) * z⁻¹) * ((2 / 3 : ℝ) : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp
        (((Complex.hasDerivAt_log h2z_slit).continuousAt.tendsto.comp hu_lim).mul_const _)
    have hval_eq : Complex.exp (Complex.log ((2 : ℂ) * z⁻¹) * ((2 / 3 : ℝ) : ℂ)) = zPowUhp b s := by
      unfold zPowUhp
      rw [Complex.cpow_def_of_ne_zero hz_ne,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 2) (inv_ne_zero hz_ne),
        Complex.log_inv z (Complex.mem_slitPlane_iff_arg.mp hz_slit).1,
        show ((↑(Real.log 2) + -Complex.log z) * ((2 / 3 : ℝ) : ℂ)) =
          ((Real.log 2 * (2 / 3) : ℝ) : ℂ) + Complex.log z * ((-(2 / 3 : ℝ)) : ℂ) by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp]
      congr 1; congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      congr 1; push_cast; ring
    rw [hval_eq] at hlog_lim
    refine hlog_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_im] with a (ha : 0 < a) him
    rw [(exp_I_mul_fStrip him).1]
    have hs_ne : sepUnit ((a : ℂ) * tShift a b s) ≠ 0 :=
      Complex.slitPlane_ne_zero (sepUnit_re_pos_of_abs_im_lt him).2.2.2.1
    rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.log_ofReal_mul ha hs_ne,
      show (↑(Real.log a) + Complex.log (sepUnit ((a : ℂ) * tShift a b s))) * ((2 / 3 : ℝ) : ℂ) =
        ((Real.log a * (2 / 3) : ℝ) : ℂ) +
          Complex.log (sepUnit ((a : ℂ) * tShift a b s)) * ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos ha,
      show (2 / 3 : ℝ) = (2 : ℝ) / 3 by ring]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hu_inv_c : Tendsto (fun a : ℝ => (a : ℂ) * sepUnitInv ((a : ℂ) * tShift a b s))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hm := ((tendsto_const_nhds (x := (1 : ℂ))).sub hcos_lim).mul hsin_inv
      rw [sub_self, zero_mul] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      obtain ⟨hch, hsh⟩ := cosh_sinh_tShift ha.ne' s
      unfold sepUnitInv; rw [hch, hsh]; simp only [mul_inv_rev, inv_inv]; ring
    have hu_inv_lim : Tendsto (fun a : ℝ => ‖(a : ℂ) * sepUnitInv ((a : ℂ) * tShift a b s)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [norm_zero] using hu_inv_c.norm
    have hrpow := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).tendsto 0).comp hu_inv_lim
    rw [Real.zero_rpow (by norm_num)] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_im] with a (ha : 0 < a) him
    dsimp [Function.comp]; symm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
      (exp_I_mul_fStrip him).2, Complex.norm_cpow_real,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Real.mul_rpow ha.le (norm_nonneg _), show (2 / 3 : ℝ) = (2 : ℝ) / 3 by ring]

end R01
end Splitting
end SmallParameterStandardMap
