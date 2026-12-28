module

public import SmallParameterStandardMap.Splitting.R01.Step5d1b_StripConv

@[expose] public section

/-!
# `R01` Stage 5d (Part 2): Weighted `Jet2` & `StarVal` Strip Algebras and Base `A, B` Generators

Builds the uniform-in-`(a, b)` two-derivative strip algebra (`R01` Parts 1–2):
1. `UJet`, `MemUBall`, `HasDiffU`, `Jet2Spec`, and `StarValSpec`.
2. Algebraic, convolution, and 1st/2nd-order multiplier Taylor closure theorems for `StarValSpec`,
   `Jet2Spec`, and `ZMod 3`-indexed `opB` triples (`opB_jet2_taylor`).
3. Base separatrix and slow-phase generators `expPosF`, `expNegF`, `ampA`, `ampB` in `Jet2Spec` of
   order `2 / 3` (`R01` L86–94).
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology Interval

/-! ## 1. `UJet` ball and weighted `Jet2Spec` / `StarValSpec` strip predicates -/

abbrev UJet := (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ)

def MemUBall (a b R_u : ℝ) (U : UJet) : Prop :=
  ContinuousOn U.1 (stripS a b) ∧ ContinuousOn U.2.1 (stripS a b) ∧ ContinuousOn U.2.2 (stripS a b) ∧
  (∀ z ∈ openStripS a b, HasDerivAt U.1 (U.2.1 z) z ∧ HasDerivAt U.2.1 (U.2.2 z) z) ∧
  ∀ t ∈ stripS a b,
    ‖U.1 t‖ ≤ R_u * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t ∧
    ‖U.2.1 t‖ ≤ R_u * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t ∧
    ‖U.2.2 t‖ ≤ R_u * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t

def HasDiffU (a b M : ℝ) (U₁ U₂ : UJet) : Prop :=
  ∀ t ∈ stripS a b,
    ‖U₁.1 t - U₂.1 t‖ ≤ M * (rhoS a t) ^ (-(4 : ℝ) / 3) * tailL a t ∧
    ‖U₁.2.1 t - U₂.2.1 t‖ ≤ M * (rhoS a t) ^ (-(7 : ℝ) / 3) * tailL a t ∧
    ‖U₁.2.2 t - U₂.2.2 t‖ ≤ M * (rhoS a t) ^ (-(10 : ℝ) / 3) * tailL a t

structure StarValSpec (a b R_u d C : ℝ) (r : UJet → ℂ → ℂ) : Prop where
  hC : 0 ≤ C
  cont : ∀ {U}, MemUBall a b R_u U → ContinuousOn (r U) (stripS a b)
  diff : ∀ {U}, MemUBall a b R_u U → DifferentiableOn ℂ (r U) (openStripS a b)
  val : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b,
    ‖r U t‖ ≤ C * (rhoS a t) ^ (-d) * tailL a t
  var : ∀ {U₁ U₂ M}, MemUBall a b R_u U₁ → MemUBall a b R_u U₂ → 0 ≤ M → HasDiffU a b M U₁ U₂ →
    ∀ t ∈ stripS a b,
      ‖r U₁ t - r U₂ t‖ ≤ (C * M) * (rhoS a t) ^ (-(d + 4 / 3)) * tailL a t

structure Jet2Spec (a b R_u d C : ℝ) (f_pos f_neg : ℂ) (f f' f'' : UJet → ℂ → ℂ) : Prop where
  hC : 0 ≤ C
  end_pos : ‖f_pos‖ ≤ C * a ^ d
  end_neg : ‖f_neg‖ ≤ C * a ^ d
  cont : ∀ {U}, MemUBall a b R_u U →
    ContinuousOn (f U) (stripS a b) ∧ ContinuousOn (f' U) (stripS a b) ∧ ContinuousOn (f'' U) (stripS a b)
  deriv : ∀ {U}, MemUBall a b R_u U → ∀ z ∈ openStripS a b,
    HasDerivAt (f U) (f' U z) z ∧ HasDerivAt (f' U) (f'' U z) z
  val : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b,
    ‖f U t‖ ≤ C * (rhoS a t) ^ (-d) ∧
    ‖f' U t‖ ≤ C * (rhoS a t) ^ (-(d + 1)) * tailL a t ∧
    ‖f'' U t‖ ≤ C * (rhoS a t) ^ (-(d + 2)) * tailL a t
  tail_p : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, 1 ≤ a * t.re →
    ‖f U t - f_pos‖ ≤ C * a ^ d * tailL a t
  tail_n : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, 1 ≤ -a * t.re →
    ‖f U t - f_neg‖ ≤ C * a ^ d * tailL a t
  var : ∀ {U₁ U₂ M}, MemUBall a b R_u U₁ → MemUBall a b R_u U₂ → 0 ≤ M → HasDiffU a b M U₁ U₂ →
    ∀ t ∈ stripS a b,
      ‖f U₁ t - f U₂ t‖ ≤ (C * M) * (rhoS a t) ^ (-(d + 4 / 3)) * tailL a t ∧
      ‖f' U₁ t - f' U₂ t‖ ≤ (C * M) * (rhoS a t) ^ (-(d + 7 / 3)) * tailL a t ∧
      ‖f'' U₁ t - f'' U₂ t‖ ≤ (C * M) * (rhoS a t) ^ (-(d + 10 / 3)) * tailL a t

/-! ## 2. `StarValSpec` and `Jet2Spec` closure rules -/

lemma StarValSpec.const_mul {a b R_u d C : ℝ} {r : UJet → ℂ → ℂ}
    (hr : StarValSpec a b R_u d C r) (c : ℂ) :
    StarValSpec a b R_u d (‖c‖ * C) (fun U t => c * r U t) := by
  have hC := hr.hC
  refine ⟨by positivity, fun {U} hU => continuousOn_const.mul (hr.cont hU),
    fun {U} hU => (hr.diff hU).const_mul c, fun {U} hU t ht => ?_,
    fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hr.val hU t ht) (norm_nonneg c)).trans_eq (by ring)
  · rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hr.var hU₁ hU₂ hM hD t ht) (norm_nonneg c)).trans_eq (by ring)

lemma StarValSpec.add {a b R_u d C₁ C₂ : ℝ} {r₁ r₂ : UJet → ℂ → ℂ}
    (h₁ : StarValSpec a b R_u d C₁ r₁) (h₂ : StarValSpec a b R_u d C₂ r₂) :
    StarValSpec a b R_u d (C₁ + C₂) (fun U t => r₁ U t + r₂ U t) := by
  have hC₁ := h₁.hC; have hC₂ := h₂.hC
  refine ⟨by positivity, fun {U} hU => (h₁.cont hU).add (h₂.cont hU),
    fun {U} hU => (h₁.diff hU).add (h₂.diff hU), fun {U} hU t ht => ?_,
    fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · exact ((norm_add_le _ _).trans (add_le_add (h₁.val hU t ht) (h₂.val hU t ht))).trans_eq (by ring)
  · rw [show (r₁ U₁ t + r₂ U₁ t) - (r₁ U₂ t + r₂ U₂ t) = (r₁ U₁ t - r₁ U₂ t) + (r₂ U₁ t - r₂ U₂ t) by ring]
    exact ((norm_add_le _ _).trans
      (add_le_add (h₁.var hU₁ hU₂ hM hD t ht) (h₂.var hU₁ hU₂ hM hD t ht))).trans_eq (by ring)

lemma StarValSpec.sub {a b R_u d C₁ C₂ : ℝ} {r₁ r₂ : UJet → ℂ → ℂ}
    (h₁ : StarValSpec a b R_u d C₁ r₁) (h₂ : StarValSpec a b R_u d C₂ r₂) :
    StarValSpec a b R_u d (C₁ + C₂) (fun U t => r₁ U t - r₂ U t) := by
  have hm := h₁.add (h₂.const_mul (-1 : ℂ))
  simpa [sub_eq_add_neg] using hm

lemma StarValSpec.mono_order {a b R_u d d' C : ℝ} {r : UJet → ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2) (hdd' : d ≤ d')
    (hr : StarValSpec a b R_u d' C r) :
    StarValSpec a b R_u d C r := by
  have hC := hr.hC
  refine ⟨hC, hr.cont, hr.diff, fun {U} hU t ht => ?_, fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · have hr1 : 1 ≤ rhoS a t := hb.trans (b_le_rhoS ha hab ht)
    exact (hr.val hU t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hC)
      (tailL_pos ha.le t).le)
  · have hr1 : 1 ≤ rhoS a t := hb.trans (b_le_rhoS ha hab ht)
    exact (hr.var hU₁ hU₂ hM hD t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) (mul_nonneg hC hM))
      (tailL_pos ha.le t).le)

lemma StarValSpec.mul_jet2 {a b R_u d₁ d₂ C₁ C₂ : ℝ} {r : UJet → ℂ → ℂ}
    {f_pos f_neg : ℂ} {f f' f'' : UJet → ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hr : StarValSpec a b R_u d₁ C₁ r) (hf : Jet2Spec a b R_u d₂ C₂ f_pos f_neg f f' f'') :
    StarValSpec a b R_u (d₁ + d₂) (2 * C₁ * C₂) (fun U t => r U t * f U t) := by
  have hC₁ := hr.hC; have hC₂ := hf.hC
  refine ⟨by positivity, fun {U} hU => (hr.cont hU).mul (hf.cont hU).1,
    fun {U} hU => (hr.diff hU).mul fun z hz => (hf.deriv hU z hz).1.differentiableAt.differentiableWithinAt,
    fun {U} hU t ht => ?_, fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · have hr_pos := rhoS_pos ha hb hab ht
    have ht_nn := (tailL_pos ha.le t).le
    rw [norm_mul]
    calc ‖r U t‖ * ‖f U t‖
        ≤ (C₁ * (rhoS a t) ^ (-d₁) * tailL a t) * (C₂ * (rhoS a t) ^ (-d₂)) :=
          mul_le_mul (hr.val hU t ht) (hf.val hU t ht).1 (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂)) * tailL a t := by
          rw [show -(d₁ + d₂) = -d₁ + -d₂ by ring, Real.rpow_add hr_pos]; ring
      _ ≤ (2 * C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂)) * tailL a t := by
          nlinarith [mul_nonneg (mul_nonneg hC₁ hC₂)
            (mul_nonneg (Real.rpow_nonneg hr_pos.le (-(d₁ + d₂))) ht_nn)]
  · have hr_pos := rhoS_pos ha hb hab ht
    have ht1 := tailL_le_one ha.le t
    have ht_nn := (tailL_pos ha.le t).le
    rw [show r U₁ t * f U₁ t - r U₂ t * f U₂ t =
      (r U₁ t - r U₂ t) * f U₁ t + r U₂ t * (f U₁ t - f U₂ t) by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    have p1 : ‖r U₁ t - r U₂ t‖ * ‖f U₁ t‖ ≤
        (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 4 / 3)) * tailL a t := by
      calc _ ≤ ((C₁ * M) * (rhoS a t) ^ (-(d₁ + 4 / 3)) * tailL a t) * (C₂ * (rhoS a t) ^ (-d₂)) :=
            mul_le_mul (hr.var hU₁ hU₂ hM hD t ht) (hf.val hU₁ t ht).1 (norm_nonneg _) (by positivity)
        _ = _ := by rw [show -(d₁ + d₂ + 4 / 3) = -(d₁ + 4 / 3) + -d₂ by ring, Real.rpow_add hr_pos]; ring
    have p2 : ‖r U₂ t‖ * ‖f U₁ t - f U₂ t‖ ≤
        (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 4 / 3)) * tailL a t := by
      calc _ ≤ (C₁ * (rhoS a t) ^ (-d₁) * tailL a t) * ((C₂ * M) * (rhoS a t) ^ (-(d₂ + 4 / 3)) * tailL a t) :=
            mul_le_mul (hr.val hU₂ t ht) (hf.var hU₁ hU₂ hM hD t ht).1 (norm_nonneg _) (by positivity)
        _ ≤ (C₁ * (rhoS a t) ^ (-d₁) * 1) * ((C₂ * M) * (rhoS a t) ^ (-(d₂ + 4 / 3)) * tailL a t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 (by positivity)) (by positivity)
        _ = _ := by rw [show -(d₁ + d₂ + 4 / 3) = -d₁ + -(d₂ + 4 / 3) by ring, Real.rpow_add hr_pos]; ring
    exact (add_le_add p1 p2).trans_eq (by ring)

theorem StarValSpec.conv {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_Ks : ℝ, 0 ≤ C_Ks ∧ ∀ {a b R_u C : ℝ} {r : UJet → ℂ → ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 →
      StarValSpec a b R_u d C r →
      StarValSpec a b R_u d (C_Ks * C) (fun U t => opK K (r U) t) := by
  obtain ⟨C₀, hC₀, hK₀⟩ := conv_strip_star_bound hK hd
  obtain ⟨C₁, hC₁, hK₁⟩ := conv_strip_star_bound hK (by linarith : 0 ≤ d + 4 / 3)
  refine ⟨C₀ + C₁, by positivity, ?_⟩
  intro a b R_u C r ha ha1 hb hab hr
  have hC := hr.hC
  have hcd : ∀ {U}, MemUBall a b R_u U →
      ContinuousOn (opK K (r U)) (stripS a b) ∧ DifferentiableOn ℂ (opK K (r U)) (openStripS a b) := by
    intro U hU
    refine conv_strip_cont_diff hK ha hab hC (hr.cont hU) (hr.diff hU) fun z hz => ?_
    have hr1 : 1 ≤ rhoS a z := hb.trans (b_le_rhoS ha hab hz)
    exact (hr.val hU z hz).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (neg_nonpos.mpr hd)) hC)
      (tailL_le_one ha.le z) (tailL_pos ha.le z).le (by positivity)).trans_eq (by rw [Real.one_rpow]; ring))
  refine ⟨by positivity, fun {U} hU => (hcd hU).1, fun {U} hU => (hcd hU).2,
    fun {U} hU t ht => ?_, fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · have hr_pos := rhoS_pos ha hb hab ht
    exact (hK₀ ha ha1 hb hab hC ht (hr.val hU)).trans
      (by nlinarith [mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hr_pos.le (-d)) (tailL_pos ha.le t).le)])
  · have hr_pos := rhoS_pos ha hb hab ht
    have hlin : opK K (r U₁) t - opK K (r U₂) t = opK K (fun z => r U₁ z - r U₂ z) t := by
      unfold opK
      have hi : ∀ {U}, MemUBall a b R_u U → Integrable (fun τ : ℝ => K τ * r U (t - (τ : ℂ))) volume := by
        intro U hU
        have hKn : Integrable (fun τ : ℝ => ‖K τ‖) volume := by
          simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK le_rfl
        refine (hKn.const_mul C).mono'
          ((hK.1.mul ((hr.cont hU).comp_continuous (continuous_const.sub Complex.continuous_ofReal)
            fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable)
          (Eventually.of_forall fun τ => ?_)
        have hz := sub_real_mem_stripS ht τ
        have hr1 : 1 ≤ rhoS a (t - (τ : ℂ)) := hb.trans (b_le_rhoS ha hab hz)
        rw [norm_mul, mul_comm C]
        refine mul_le_mul_of_nonneg_left ((hr.val hU _ hz).trans ?_) (norm_nonneg _)
        exact (mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (neg_nonpos.mpr hd)) hC)
          (tailL_le_one ha.le _) (tailL_pos ha.le _).le (by positivity)).trans_eq (by rw [Real.one_rpow]; ring)
      rw [← integral_sub (hi hU₁) (hi hU₂)]
      exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)
    rw [hlin]
    exact (hK₁ ha ha1 hb hab (mul_nonneg hC hM) ht (hr.var hU₁ hU₂ hM hD)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C₀ + C₁) (mul_nonneg hC hM))
        (Real.rpow_nonneg hr_pos.le _)) (tailL_pos ha.le t).le).trans_eq (by ring))

lemma Jet2Spec.deriv1_toStarVal {a b R_u d C : ℝ} {f_pos f_neg : ℂ} {f f' f'' : UJet → ℂ → ℂ}
    (hf : Jet2Spec a b R_u d C f_pos f_neg f f' f'') :
    StarValSpec a b R_u (d + 1) C f' :=
  ⟨hf.hC, fun {U} hU => (hf.cont hU).2.1,
    fun {U} hU z hz => (hf.deriv hU z hz).2.differentiableAt.differentiableWithinAt,
    fun {U} hU t ht => (hf.val hU t ht).2.1,
    fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => by
      simpa [show d + 1 + 4 / 3 = d + 7 / 3 by ring] using (hf.var hU₁ hU₂ hM hD t ht).2.1⟩

lemma Jet2Spec.toStarVal_of_ends_zero {a b R_u d C : ℝ} {f f' f'' : UJet → ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hf : Jet2Spec a b R_u d C 0 0 f f' f'') :
    StarValSpec a b R_u d (256 * C) f := by
  have hC := hf.hC
  refine ⟨by positivity, fun {U} hU => (hf.cont hU).1,
    fun {U} hU z hz => (hf.deriv hU z hz).1.differentiableAt.differentiableWithinAt,
    fun {U} hU t ht => ?_, fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · have hr_pos := rhoS_pos ha hb hab ht
    have ht_nn := (tailL_pos ha.le t).le
    rcases le_or_gt (a * |t.re|) 1 with hat | hat
    · have htl : 1 ≤ 256 * tailL a t := by
        unfold tailL
        have hp : (1 + a * |t.re|) ^ 8 ≤ 256 :=
          (pow_le_pow_left₀ (by positivity) (by linarith : 1 + a * |t.re| ≤ 2) 8).trans_eq (by norm_num)
        exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
      calc ‖f U t‖ ≤ (C * (rhoS a t) ^ (-d)) * (256 * tailL a t) :=
            ((hf.val hU t ht).1).trans (le_mul_of_one_le_right (by positivity) htl)
        _ = (256 * C) * (rhoS a t) ^ (-d) * tailL a t := by ring
    · have hrho_eq : (rhoS a t) ^ (-d) = a ^ d := by
        rw [rhoS_eq_one_div_of_ge_one ha hb ht hat.le, one_div, Real.inv_rpow ha.le,
          Real.rpow_neg ha.le, inv_inv]
      rcases le_total 0 t.re with hnn | hnp
      · have h1 := hf.tail_p hU t ht (by rw [abs_of_nonneg hnn] at hat; exact hat.le)
        rw [sub_zero, ← hrho_eq] at h1
        exact h1.trans (by nlinarith [mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hr_pos.le (-d)) ht_nn)])
      · have h1 := hf.tail_n hU t ht (by rw [abs_of_nonpos hnp] at hat; linarith)
        rw [sub_zero, ← hrho_eq] at h1
        exact h1.trans (by nlinarith [mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hr_pos.le (-d)) ht_nn)])
  · have hr_pos := rhoS_pos ha hb hab ht
    exact ((hf.var hU₁ hU₂ hM hD t ht).1).trans
      (by nlinarith [mul_nonneg hC hM,
        mul_nonneg (Real.rpow_nonneg hr_pos.le (-(d + 4 / 3))) (tailL_pos ha.le t).le])

lemma Jet2Spec.const_mul {a b R_u d C : ℝ} {f_pos f_neg : ℂ} {f f' f'' : UJet → ℂ → ℂ}
    (hf : Jet2Spec a b R_u d C f_pos f_neg f f' f'') (c : ℂ) :
    Jet2Spec a b R_u d (‖c‖ * C) (c * f_pos) (c * f_neg)
      (fun U t => c * f U t) (fun U t => c * f' U t) (fun U t => c * f'' U t) := by
  have hC := hf.hC
  refine ⟨by positivity,
    by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hf.end_pos (norm_nonneg c)).trans_eq (by ring),
    by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hf.end_neg (norm_nonneg c)).trans_eq (by ring),
    fun {U} hU => ⟨continuousOn_const.mul (hf.cont hU).1, continuousOn_const.mul (hf.cont hU).2.1,
      continuousOn_const.mul (hf.cont hU).2.2⟩,
    fun {U} hU z hz => ⟨(hf.deriv hU z hz).1.const_mul c, (hf.deriv hU z hz).2.const_mul c⟩,
    fun {U} hU t ht => ?_, fun {U} hU t ht hat => ?_, fun {U} hU t ht hat => ?_,
    fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · obtain ⟨v0, v1, v2⟩ := hf.val hU t ht
    exact ⟨by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left v0 (norm_nonneg c)).trans_eq (by ring),
      by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left v1 (norm_nonneg c)).trans_eq (by ring),
      by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left v2 (norm_nonneg c)).trans_eq (by ring)⟩
  · rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hf.tail_p hU t ht hat) (norm_nonneg c)).trans_eq (by ring)
  · rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hf.tail_n hU t ht hat) (norm_nonneg c)).trans_eq (by ring)
  · obtain ⟨d0, d1, d2⟩ := hf.var hU₁ hU₂ hM hD t ht
    exact ⟨by rw [← mul_sub, norm_mul]; exact (mul_le_mul_of_nonneg_left d0 (norm_nonneg c)).trans_eq (by ring),
      by rw [← mul_sub, norm_mul]; exact (mul_le_mul_of_nonneg_left d1 (norm_nonneg c)).trans_eq (by ring),
      by rw [← mul_sub, norm_mul]; exact (mul_le_mul_of_nonneg_left d2 (norm_nonneg c)).trans_eq (by ring)⟩

lemma Jet2Spec.add {a b R_u d C₁ C₂ : ℝ} {p₁ q₁ p₂ q₂ : ℂ}
    {f₁ f₁' f₁'' f₂ f₂' f₂'' : UJet → ℂ → ℂ}
    (h₁ : Jet2Spec a b R_u d C₁ p₁ q₁ f₁ f₁' f₁'') (h₂ : Jet2Spec a b R_u d C₂ p₂ q₂ f₂ f₂' f₂'') :
    Jet2Spec a b R_u d (C₁ + C₂) (p₁ + p₂) (q₁ + q₂)
      (fun U t => f₁ U t + f₂ U t) (fun U t => f₁' U t + f₂' U t) (fun U t => f₁'' U t + f₂'' U t) := by
  have hC₁ := h₁.hC; have hC₂ := h₂.hC
  refine ⟨by positivity,
    ((norm_add_le _ _).trans (add_le_add h₁.end_pos h₂.end_pos)).trans_eq (by ring),
    ((norm_add_le _ _).trans (add_le_add h₁.end_neg h₂.end_neg)).trans_eq (by ring),
    fun {U} hU => ⟨(h₁.cont hU).1.add (h₂.cont hU).1, (h₁.cont hU).2.1.add (h₂.cont hU).2.1,
      (h₁.cont hU).2.2.add (h₂.cont hU).2.2⟩,
    fun {U} hU z hz => ⟨(h₁.deriv hU z hz).1.add (h₂.deriv hU z hz).1,
      (h₁.deriv hU z hz).2.add (h₂.deriv hU z hz).2⟩,
    fun {U} hU t ht => ?_, fun {U} hU t ht hat => ?_, fun {U} hU t ht hat => ?_,
    fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · obtain ⟨u0, u1, u2⟩ := h₁.val hU t ht; obtain ⟨v0, v1, v2⟩ := h₂.val hU t ht
    exact ⟨((norm_add_le _ _).trans (add_le_add u0 v0)).trans_eq (by ring),
      ((norm_add_le _ _).trans (add_le_add u1 v1)).trans_eq (by ring),
      ((norm_add_le _ _).trans (add_le_add u2 v2)).trans_eq (by ring)⟩
  · rw [show (f₁ U t + f₂ U t) - (p₁ + p₂) = (f₁ U t - p₁) + (f₂ U t - p₂) by ring]
    exact ((norm_add_le _ _).trans (add_le_add (h₁.tail_p hU t ht hat) (h₂.tail_p hU t ht hat))).trans_eq (by ring)
  · rw [show (f₁ U t + f₂ U t) - (q₁ + q₂) = (f₁ U t - q₁) + (f₂ U t - q₂) by ring]
    exact ((norm_add_le _ _).trans (add_le_add (h₁.tail_n hU t ht hat) (h₂.tail_n hU t ht hat))).trans_eq (by ring)
  · obtain ⟨u0, u1, u2⟩ := h₁.var hU₁ hU₂ hM hD t ht; obtain ⟨v0, v1, v2⟩ := h₂.var hU₁ hU₂ hM hD t ht
    refine ⟨?_, ?_, ?_⟩
    · rw [show (f₁ U₁ t + f₂ U₁ t) - (f₁ U₂ t + f₂ U₂ t) = (f₁ U₁ t - f₁ U₂ t) + (f₂ U₁ t - f₂ U₂ t) by ring]
      exact ((norm_add_le _ _).trans (add_le_add u0 v0)).trans_eq (by ring)
    · rw [show (f₁' U₁ t + f₂' U₁ t) - (f₁' U₂ t + f₂' U₂ t) = (f₁' U₁ t - f₁' U₂ t) + (f₂' U₁ t - f₂' U₂ t) by ring]
      exact ((norm_add_le _ _).trans (add_le_add u1 v1)).trans_eq (by ring)
    · rw [show (f₁'' U₁ t + f₂'' U₁ t) - (f₁'' U₂ t + f₂'' U₂ t) = (f₁'' U₁ t - f₁'' U₂ t) + (f₂'' U₁ t - f₂'' U₂ t) by ring]
      exact ((norm_add_le _ _).trans (add_le_add u2 v2)).trans_eq (by ring)

lemma Jet2Spec.sub {a b R_u d C₁ C₂ : ℝ} {p₁ q₁ p₂ q₂ : ℂ}
    {f₁ f₁' f₁'' f₂ f₂' f₂'' : UJet → ℂ → ℂ}
    (h₁ : Jet2Spec a b R_u d C₁ p₁ q₁ f₁ f₁' f₁'') (h₂ : Jet2Spec a b R_u d C₂ p₂ q₂ f₂ f₂' f₂'') :
    Jet2Spec a b R_u d (C₁ + C₂) (p₁ - p₂) (q₁ - q₂)
      (fun U t => f₁ U t - f₂ U t) (fun U t => f₁' U t - f₂' U t) (fun U t => f₁'' U t - f₂'' U t) := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.const_mul (-1 : ℂ))

theorem Jet2Spec.mul {a b R_u d₁ d₂ C₁ C₂ : ℝ} {p₁ q₁ p₂ q₂ : ℂ}
    {f₁ f₁' f₁'' f₂ f₂' f₂'' : UJet → ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (h₁ : Jet2Spec a b R_u d₁ C₁ p₁ q₁ f₁ f₁' f₁'')
    (h₂ : Jet2Spec a b R_u d₂ C₂ p₂ q₂ f₂ f₂' f₂'') :
    Jet2Spec a b R_u (d₁ + d₂) (8 * C₁ * C₂) (p₁ * p₂) (q₁ * q₂)
      (fun U t => f₁ U t * f₂ U t)
      (fun U t => f₁' U t * f₂ U t + f₁ U t * f₂' U t)
      (fun U t => f₁'' U t * f₂ U t + 2 * f₁' U t * f₂' U t + f₁ U t * f₂'' U t) := by
  have hC₁ := h₁.hC; have hC₂ := h₂.hC
  have ha_add : a ^ d₁ * a ^ d₂ = a ^ (d₁ + d₂) := (Real.rpow_add ha d₁ d₂).symm
  have hend_p : ‖p₁ * p₂‖ ≤ (8 * C₁ * C₂) * a ^ (d₁ + d₂) := by
    rw [norm_mul]
    calc ‖p₁‖ * ‖p₂‖ ≤ (C₁ * a ^ d₁) * (C₂ * a ^ d₂) :=
          mul_le_mul h₁.end_pos h₂.end_pos (norm_nonneg _) (by positivity)
      _ = 1 * ((C₁ * C₂) * a ^ (d₁ + d₂)) := by rw [← ha_add]; ring
      _ ≤ 8 * ((C₁ * C₂) * a ^ (d₁ + d₂)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have hend_n : ‖q₁ * q₂‖ ≤ (8 * C₁ * C₂) * a ^ (d₁ + d₂) := by
    rw [norm_mul]
    calc ‖q₁‖ * ‖q₂‖ ≤ (C₁ * a ^ d₁) * (C₂ * a ^ d₂) :=
          mul_le_mul h₁.end_neg h₂.end_neg (norm_nonneg _) (by positivity)
      _ = 1 * ((C₁ * C₂) * a ^ (d₁ + d₂)) := by rw [← ha_add]; ring
      _ ≤ 8 * ((C₁ * C₂) * a ^ (d₁ + d₂)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  refine ⟨by positivity, hend_p, hend_n,
    fun {U} hU => ⟨(h₁.cont hU).1.mul (h₂.cont hU).1,
      ((h₁.cont hU).2.1.mul (h₂.cont hU).1).add ((h₁.cont hU).1.mul (h₂.cont hU).2.1),
      (((h₁.cont hU).2.2.mul (h₂.cont hU).1).add
        ((continuousOn_const.mul (h₁.cont hU).2.1).mul (h₂.cont hU).2.1)).add
        ((h₁.cont hU).1.mul (h₂.cont hU).2.2)⟩,
    fun {U} hU z hz => ⟨(h₁.deriv hU z hz).1.mul (h₂.deriv hU z hz).1,
      (((h₁.deriv hU z hz).2.mul (h₂.deriv hU z hz).1).add
        ((h₁.deriv hU z hz).1.mul (h₂.deriv hU z hz).2)).congr_deriv (by ring)⟩,
    fun {U} hU t ht => ?_, fun {U} hU t ht hat => ?_, fun {U} hU t ht hat => ?_,
    fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · obtain ⟨u0, u1, u2⟩ := h₁.val hU t ht; obtain ⟨v0, v1, v2⟩ := h₂.val hU t ht
    have hr_pos := rhoS_pos ha hb hab ht
    have ht1 := tailL_le_one ha.le t; have ht_nn := (tailL_pos ha.le t).le
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_mul]
      calc ‖f₁ U t‖ * ‖f₂ U t‖ ≤ (C₁ * (rhoS a t) ^ (-d₁)) * (C₂ * (rhoS a t) ^ (-d₂)) :=
            mul_le_mul u0 v0 (norm_nonneg _) (by positivity)
        _ = (C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂)) := by
            rw [show -(d₁ + d₂) = -d₁ + -d₂ by ring, Real.rpow_add hr_pos]; ring
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC₁ hC₂) (Real.rpow_nonneg hr_pos.le (-(d₁ + d₂)))]
    · refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      have t1 : ‖f₁' U t‖ * ‖f₂ U t‖ ≤ (C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂ + 1)) * tailL a t := by
        calc _ ≤ (C₁ * (rhoS a t) ^ (-(d₁ + 1)) * tailL a t) * (C₂ * (rhoS a t) ^ (-d₂)) :=
              mul_le_mul u1 v0 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 1) = -(d₁ + 1) + -d₂ by ring, Real.rpow_add hr_pos]; ring
      have t2 : ‖f₁ U t‖ * ‖f₂' U t‖ ≤ (C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂ + 1)) * tailL a t := by
        calc _ ≤ (C₁ * (rhoS a t) ^ (-d₁)) * (C₂ * (rhoS a t) ^ (-(d₂ + 1)) * tailL a t) :=
              mul_le_mul u0 v1 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 1) = -d₁ + -(d₂ + 1) by ring, Real.rpow_add hr_pos]; ring
      exact (add_le_add t1 t2).trans
        (by nlinarith [mul_nonneg (mul_nonneg hC₁ hC₂) (mul_nonneg (Real.rpow_nonneg hr_pos.le (-(d₁ + d₂ + 1))) ht_nn)])
    · refine (norm_add3_le _ _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      have t1 : ‖f₁'' U t‖ * ‖f₂ U t‖ ≤ (C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂ + 2)) * tailL a t := by
        calc _ ≤ (C₁ * (rhoS a t) ^ (-(d₁ + 2)) * tailL a t) * (C₂ * (rhoS a t) ^ (-d₂)) :=
              mul_le_mul u2 v0 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 2) = -(d₁ + 2) + -d₂ by ring, Real.rpow_add hr_pos]; ring
      have t2 : 2 * ‖f₁' U t‖ * ‖f₂' U t‖ ≤ (2 * C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂ + 2)) * tailL a t := by
        calc _ ≤ 2 * (C₁ * (rhoS a t) ^ (-(d₁ + 1)) * 1) * (C₂ * (rhoS a t) ^ (-(d₂ + 1)) * tailL a t) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (u1.trans (mul_le_mul_of_nonneg_left ht1 (by positivity))) zero_le_two)
                v1 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 2) = -(d₁ + 1) + -(d₂ + 1) by ring, Real.rpow_add hr_pos]; ring
      have t3 : ‖f₁ U t‖ * ‖f₂'' U t‖ ≤ (C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂ + 2)) * tailL a t := by
        calc _ ≤ (C₁ * (rhoS a t) ^ (-d₁)) * (C₂ * (rhoS a t) ^ (-(d₂ + 2)) * tailL a t) :=
              mul_le_mul u0 v2 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 2) = -d₁ + -(d₂ + 2) by ring, Real.rpow_add hr_pos]; ring
      exact (add_le_add (add_le_add t1 t2) t3).trans
        (by nlinarith [mul_nonneg (mul_nonneg hC₁ hC₂) (mul_nonneg (Real.rpow_nonneg hr_pos.le (-(d₁ + d₂ + 2))) ht_nn)])
  · have hpos_re : 0 < t.re := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hat) ha.le
    have htl_pos := tailL_pos ha.le t
    have hrho_eq : (rhoS a t) ^ (-d₂) = a ^ d₂ := by
      rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_pos hpos_re]; exact hat),
        one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    have hv0 : ‖f₂ U t‖ ≤ C₂ * a ^ d₂ := ((h₂.val hU t ht).1).trans_eq (by rw [hrho_eq])
    rw [show f₁ U t * f₂ U t - p₁ * p₂ = (f₁ U t - p₁) * f₂ U t + p₁ * (f₂ U t - p₂) by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    have t1 := (mul_le_mul (h₁.tail_p hU t ht hat) hv0 (norm_nonneg _) (by positivity)).trans_eq
      (show (C₁ * a ^ d₁ * tailL a t) * (C₂ * a ^ d₂) = (C₁ * C₂) * a ^ (d₁ + d₂) * tailL a t by
        rw [← ha_add]; ring)
    have t2 := (mul_le_mul h₁.end_pos (h₂.tail_p hU t ht hat) (norm_nonneg _) (by positivity)).trans_eq
      (show (C₁ * a ^ d₁) * (C₂ * a ^ d₂ * tailL a t) = (C₁ * C₂) * a ^ (d₁ + d₂) * tailL a t by
        rw [← ha_add]; ring)
    exact (add_le_add t1 t2).trans
      (by nlinarith [mul_nonneg (mul_nonneg hC₁ hC₂) (mul_nonneg (Real.rpow_nonneg ha.le (d₁ + d₂)) htl_pos.le)])
  · have hneg_re : t.re < 0 := by nlinarith
    have htl_pos := tailL_pos ha.le t
    have hrho_eq : (rhoS a t) ^ (-d₂) = a ^ d₂ := by
      rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_neg hneg_re]; linarith),
        one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    have hv0 : ‖f₂ U t‖ ≤ C₂ * a ^ d₂ := ((h₂.val hU t ht).1).trans_eq (by rw [hrho_eq])
    rw [show f₁ U t * f₂ U t - q₁ * q₂ = (f₁ U t - q₁) * f₂ U t + q₁ * (f₂ U t - q₂) by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    have t1 := (mul_le_mul (h₁.tail_n hU t ht hat) hv0 (norm_nonneg _) (by positivity)).trans_eq
      (show (C₁ * a ^ d₁ * tailL a t) * (C₂ * a ^ d₂) = (C₁ * C₂) * a ^ (d₁ + d₂) * tailL a t by
        rw [← ha_add]; ring)
    have t2 := (mul_le_mul h₁.end_neg (h₂.tail_n hU t ht hat) (norm_nonneg _) (by positivity)).trans_eq
      (show (C₁ * a ^ d₁) * (C₂ * a ^ d₂ * tailL a t) = (C₁ * C₂) * a ^ (d₁ + d₂) * tailL a t by
        rw [← ha_add]; ring)
    exact (add_le_add t1 t2).trans
      (by nlinarith [mul_nonneg (mul_nonneg hC₁ hC₂) (mul_nonneg (Real.rpow_nonneg ha.le (d₁ + d₂)) htl_pos.le)])
  · obtain ⟨du0, du1, du2⟩ := h₁.var hU₁ hU₂ hM hD t ht
    obtain ⟨dv0, dv1, dv2⟩ := h₂.var hU₁ hU₂ hM hD t ht
    obtain ⟨u10, u11, _⟩ := h₁.val hU₁ t ht; obtain ⟨u20, u21, u22⟩ := h₁.val hU₂ t ht
    obtain ⟨v10, v11, v12⟩ := h₂.val hU₁ t ht
    have hr_pos := rhoS_pos ha hb hab ht
    have ht1 := tailL_le_one ha.le t; have ht_nn := (tailL_pos ha.le t).le
    have hCM : 0 ≤ C₁ * C₂ * M := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [show f₁ U₁ t * f₂ U₁ t - f₁ U₂ t * f₂ U₂ t =
        (f₁ U₁ t - f₁ U₂ t) * f₂ U₁ t + f₁ U₂ t * (f₂ U₁ t - f₂ U₂ t) by ring]
      refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      have p1 := (mul_le_mul du0 v10 (norm_nonneg _) (by positivity)).trans_eq
        (show ((C₁ * M) * (rhoS a t) ^ (-(d₁ + 4 / 3)) * tailL a t) * (C₂ * (rhoS a t) ^ (-d₂)) =
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 4 / 3)) * tailL a t by
          rw [show -(d₁ + d₂ + 4 / 3) = -(d₁ + 4 / 3) + -d₂ by ring, Real.rpow_add hr_pos]; ring)
      have p2 := (mul_le_mul u20 dv0 (norm_nonneg _) (by positivity)).trans_eq
        (show (C₁ * (rhoS a t) ^ (-d₁)) * ((C₂ * M) * (rhoS a t) ^ (-(d₂ + 4 / 3)) * tailL a t) =
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 4 / 3)) * tailL a t by
          rw [show -(d₁ + d₂ + 4 / 3) = -d₁ + -(d₂ + 4 / 3) by ring, Real.rpow_add hr_pos]; ring)
      exact ((add_le_add p1 p2).trans_eq (show _ = 2 * ((C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 4 / 3)) * tailL a t) by ring)).trans
        ((mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) (by positivity)).trans_eq (by ring))
    · rw [show (f₁' U₁ t * f₂ U₁ t + f₁ U₁ t * f₂' U₁ t) - (f₁' U₂ t * f₂ U₂ t + f₁ U₂ t * f₂' U₂ t) =
        ((f₁' U₁ t - f₁' U₂ t) * f₂ U₁ t + f₁' U₂ t * (f₂ U₁ t - f₂ U₂ t)) +
        ((f₁ U₁ t - f₁ U₂ t) * f₂' U₁ t + f₁ U₂ t * (f₂' U₁ t - f₂' U₂ t)) by ring]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
      simp only [norm_mul]
      have p1 := (mul_le_mul du1 v10 (norm_nonneg _) (by positivity)).trans_eq
        (show ((C₁ * M) * (rhoS a t) ^ (-(d₁ + 7 / 3)) * tailL a t) * (C₂ * (rhoS a t) ^ (-d₂)) =
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 7 / 3)) * tailL a t by
          rw [show -(d₁ + d₂ + 7 / 3) = -(d₁ + 7 / 3) + -d₂ by ring, Real.rpow_add hr_pos]; ring)
      have p2 : ‖f₁' U₂ t‖ * ‖f₂ U₁ t - f₂ U₂ t‖ ≤
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 7 / 3)) * tailL a t := by
        calc _ ≤ (C₁ * (rhoS a t) ^ (-(d₁ + 1)) * 1) * ((C₂ * M) * (rhoS a t) ^ (-(d₂ + 4 / 3)) * tailL a t) :=
              mul_le_mul (u21.trans (mul_le_mul_of_nonneg_left ht1 (by positivity))) dv0 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 7 / 3) = -(d₁ + 1) + -(d₂ + 4 / 3) by ring, Real.rpow_add hr_pos]; ring
      have p3 : ‖f₁ U₁ t - f₁ U₂ t‖ * ‖f₂' U₁ t‖ ≤
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 7 / 3)) * tailL a t := by
        calc _ ≤ ((C₁ * M) * (rhoS a t) ^ (-(d₁ + 4 / 3)) * 1) * (C₂ * (rhoS a t) ^ (-(d₂ + 1)) * tailL a t) :=
              mul_le_mul (du0.trans (mul_le_mul_of_nonneg_left ht1 (by positivity))) v11 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 7 / 3) = -(d₁ + 4 / 3) + -(d₂ + 1) by ring, Real.rpow_add hr_pos]; ring
      have p4 := (mul_le_mul u20 dv1 (norm_nonneg _) (by positivity)).trans_eq
        (show (C₁ * (rhoS a t) ^ (-d₁)) * ((C₂ * M) * (rhoS a t) ^ (-(d₂ + 7 / 3)) * tailL a t) =
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 7 / 3)) * tailL a t by
          rw [show -(d₁ + d₂ + 7 / 3) = -d₁ + -(d₂ + 7 / 3) by ring, Real.rpow_add hr_pos]; ring)
      exact ((add_le_add (add_le_add p1 p2) (add_le_add p3 p4)).trans_eq
        (show _ = 4 * ((C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 7 / 3)) * tailL a t) by ring)).trans
        ((mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) (by positivity)).trans_eq (by ring))
    · rw [show (f₁'' U₁ t * f₂ U₁ t + 2 * f₁' U₁ t * f₂' U₁ t + f₁ U₁ t * f₂'' U₁ t) -
          (f₁'' U₂ t * f₂ U₂ t + 2 * f₁' U₂ t * f₂' U₂ t + f₁ U₂ t * f₂'' U₂ t) =
        ((f₁'' U₁ t - f₁'' U₂ t) * f₂ U₁ t + f₁'' U₂ t * (f₂ U₁ t - f₂ U₂ t)) +
        (2 * (f₁' U₁ t - f₁' U₂ t) * f₂' U₁ t + 2 * f₁' U₂ t * (f₂' U₁ t - f₂' U₂ t)) +
        ((f₁ U₁ t - f₁ U₂ t) * f₂'' U₁ t + f₁ U₂ t * (f₂'' U₁ t - f₂'' U₂ t)) by ring]
      refine ((norm_add3_le _ _ _).trans
        (add_le_add (add_le_add (norm_add_le _ _) (norm_add_le _ _)) (norm_add_le _ _))).trans ?_
      simp only [norm_mul, Complex.norm_ofNat]
      have q1 := (mul_le_mul du2 v10 (norm_nonneg _) (by positivity)).trans_eq
        (show ((C₁ * M) * (rhoS a t) ^ (-(d₁ + 10 / 3)) * tailL a t) * (C₂ * (rhoS a t) ^ (-d₂)) =
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 10 / 3)) * tailL a t by
          rw [show -(d₁ + d₂ + 10 / 3) = -(d₁ + 10 / 3) + -d₂ by ring, Real.rpow_add hr_pos]; ring)
      have q2 : ‖f₁'' U₂ t‖ * ‖f₂ U₁ t - f₂ U₂ t‖ ≤
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 10 / 3)) * tailL a t := by
        calc _ ≤ (C₁ * (rhoS a t) ^ (-(d₁ + 2)) * 1) * ((C₂ * M) * (rhoS a t) ^ (-(d₂ + 4 / 3)) * tailL a t) :=
              mul_le_mul (u22.trans (mul_le_mul_of_nonneg_left ht1 (by positivity))) dv0 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 10 / 3) = -(d₁ + 2) + -(d₂ + 4 / 3) by ring, Real.rpow_add hr_pos]; ring
      have q3 : 2 * ‖f₁' U₁ t - f₁' U₂ t‖ * ‖f₂' U₁ t‖ ≤
          (2 * C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 10 / 3)) * tailL a t := by
        calc _ ≤ 2 * ((C₁ * M) * (rhoS a t) ^ (-(d₁ + 7 / 3)) * 1) * (C₂ * (rhoS a t) ^ (-(d₂ + 1)) * tailL a t) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (du1.trans (mul_le_mul_of_nonneg_left ht1 (by positivity))) zero_le_two)
                v11 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 10 / 3) = -(d₁ + 7 / 3) + -(d₂ + 1) by ring, Real.rpow_add hr_pos]; ring
      have q4 : 2 * ‖f₁' U₂ t‖ * ‖f₂' U₁ t - f₂' U₂ t‖ ≤
          (2 * C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 10 / 3)) * tailL a t := by
        calc _ ≤ 2 * (C₁ * (rhoS a t) ^ (-(d₁ + 1)) * 1) * ((C₂ * M) * (rhoS a t) ^ (-(d₂ + 7 / 3)) * tailL a t) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (u21.trans (mul_le_mul_of_nonneg_left ht1 (by positivity))) zero_le_two)
                dv1 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 10 / 3) = -(d₁ + 1) + -(d₂ + 7 / 3) by ring, Real.rpow_add hr_pos]; ring
      have q5 : ‖f₁ U₁ t - f₁ U₂ t‖ * ‖f₂'' U₁ t‖ ≤
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 10 / 3)) * tailL a t := by
        calc _ ≤ ((C₁ * M) * (rhoS a t) ^ (-(d₁ + 4 / 3)) * 1) * (C₂ * (rhoS a t) ^ (-(d₂ + 2)) * tailL a t) :=
              mul_le_mul (du0.trans (mul_le_mul_of_nonneg_left ht1 (by positivity))) v12 (norm_nonneg _) (by positivity)
          _ = _ := by rw [show -(d₁ + d₂ + 10 / 3) = -(d₁ + 4 / 3) + -(d₂ + 2) by ring, Real.rpow_add hr_pos]; ring
      have q6 := (mul_le_mul u20 dv2 (norm_nonneg _) (by positivity)).trans_eq
        (show (C₁ * (rhoS a t) ^ (-d₁)) * ((C₂ * M) * (rhoS a t) ^ (-(d₂ + 10 / 3)) * tailL a t) =
          (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 10 / 3)) * tailL a t by
          rw [show -(d₁ + d₂ + 10 / 3) = -d₁ + -(d₂ + 10 / 3) by ring, Real.rpow_add hr_pos]; ring)
      exact ((add_le_add (add_le_add (add_le_add q1 q2) (add_le_add q3 q4)) (add_le_add q5 q6)).trans_eq (by ring))


end R01
end Splitting
end SmallParameterStandardMap
