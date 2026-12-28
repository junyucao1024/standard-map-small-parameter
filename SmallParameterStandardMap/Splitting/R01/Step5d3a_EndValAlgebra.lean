module

public import SmallParameterStandardMap.Splitting.R01.Step5d2b_Jet2Taylor
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

/-!
# `R01` Stage 5d (Part 3a): Zero-Derivative Endpoint-Value Algebra (`EndValSpec`)

Defines `EndValSpec a b R_u d C f_pos f_neg f` (analyticity on `openStripS a b`, continuity and
`O_d` value bound on `stripS a b`, `O(a^d * tailL a t)` decay to `f_pos` / `f_neg` on
`± a * t.re ≥ 1`, and `O^*_{d + 4/3}` variation in `U`) and proves:
1. Bridges `Jet2Spec.toEndVal`, `StarValSpec.toEndVal`, `EndValSpec.toStarVal_of_ends_zero`,
   `EndValSpec.mono_const`, `EndValSpec.mono_order`.
2. Algebraic & convolution closure: `const_mul`, `add`, `sub`, `mul`, `conv`, `opB_endVal`.
3. Quartic exponential Taylor remainder `expRem4`, `fpRem4`, and `EndValSpec.comp_expRem4`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology

structure EndValSpec (a b R_u d C : ℝ) (f_pos f_neg : ℂ) (f : UJet → ℂ → ℂ) : Prop where
  hC : 0 ≤ C
  end_pos : ‖f_pos‖ ≤ C * a ^ d
  end_neg : ‖f_neg‖ ≤ C * a ^ d
  cont : ∀ {U}, MemUBall a b R_u U → ContinuousOn (f U) (stripS a b)
  holo : ∀ {U}, MemUBall a b R_u U → DifferentiableOn ℂ (f U) (openStripS a b)
  val : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, ‖f U t‖ ≤ C * (rhoS a t) ^ (-d)
  tail_p : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, 1 ≤ a * t.re →
    ‖f U t - f_pos‖ ≤ C * a ^ d * tailL a t
  tail_n : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, 1 ≤ -a * t.re →
    ‖f U t - f_neg‖ ≤ C * a ^ d * tailL a t
  var : ∀ {U₁ U₂ M}, MemUBall a b R_u U₁ → MemUBall a b R_u U₂ → 0 ≤ M →
    HasDiffU a b M U₁ U₂ → ∀ t ∈ stripS a b,
      ‖f U₁ t - f U₂ t‖ ≤ (C * M) * (rhoS a t) ^ (-(d + 4 / 3)) * tailL a t

/-! ## 1. Bridges between `Jet2Spec`, `StarValSpec`, and `EndValSpec` -/

lemma Jet2Spec.toEndVal {a b R_u d C : ℝ} {p q : ℂ} {f f' f'' : UJet → ℂ → ℂ}
    (hf : Jet2Spec a b R_u d C p q f f' f'') :
    EndValSpec a b R_u d C p q f :=
  ⟨hf.hC, hf.end_pos, hf.end_neg,
    fun {_} hU => (hf.cont hU).1,
    fun {_} hU z hz => (hf.deriv hU z hz).1.differentiableAt.differentiableWithinAt,
    fun {_} hU t ht => (hf.val hU t ht).1,
    fun {_} hU => hf.tail_p hU,
    fun {_} hU => hf.tail_n hU,
    fun {_ _ _} hU₁ hU₂ hM hD t ht => (hf.var hU₁ hU₂ hM hD t ht).1⟩

lemma StarValSpec.toEndVal {a b R_u d C : ℝ} {r : UJet → ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hr : StarValSpec a b R_u d C r) :
    EndValSpec a b R_u d C 0 0 r := by
  have h0 : ‖(0 : ℂ)‖ ≤ C * a ^ d := by
    rw [norm_zero]; exact mul_nonneg hr.hC (Real.rpow_nonneg ha.le d)
  refine ⟨hr.hC, h0, h0, fun {_} hU => hr.cont hU, fun {_} hU => hr.diff hU,
    fun {_} hU t ht => ?_, fun {_} hU t ht hat => ?_, fun {_} hU t ht hat => ?_,
    fun {_ _ _} hU₁ hU₂ hM hD => hr.var hU₁ hU₂ hM hD⟩
  · have hr_pos := rhoS_pos ha hb hab ht
    exact ((hr.val hU t ht).trans
      (mul_le_mul_of_nonneg_left (tailL_le_one ha.le t)
        (mul_nonneg hr.hC (Real.rpow_nonneg hr_pos.le _)))).trans_eq (mul_one _)
  · have hpos : 0 < t.re := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hat) ha.le
    have hrho : (rhoS a t) ^ (-d) = a ^ d := by
      rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_pos hpos]; exact hat),
        one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    simpa [sub_zero, hrho] using hr.val hU t ht
  · have hneg : t.re < 0 := by nlinarith
    have hrho : (rhoS a t) ^ (-d) = a ^ d := by
      rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_neg hneg]; linarith),
        one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    simpa [sub_zero, hrho] using hr.val hU t ht

lemma EndValSpec.toStarVal_of_ends_zero {a b R_u d C : ℝ} {f : UJet → ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hf : EndValSpec a b R_u d C 0 0 f) :
    StarValSpec a b R_u d (256 * C) f := by
  have hC := hf.hC
  refine ⟨by positivity, fun {_} hU => hf.cont hU, fun {_} hU => hf.holo hU,
    fun {U} hU t ht => ?_, fun {_ _ _} hU₁ hU₂ hM hD t ht => ?_⟩
  · have hr_pos := rhoS_pos ha hb hab ht
    have ht_nn := (tailL_pos ha.le t).le
    rcases le_or_gt 1 (a * |t.re|) with hge | hlt
    · have hrho_eq : a ^ d = (rhoS a t) ^ (-d) := by
        rw [rhoS_eq_one_div_of_ge_one ha hb ht hge, one_div, Real.inv_rpow ha.le,
          Real.rpow_neg ha.le, inv_inv]
      rcases le_or_gt 0 t.re with hre | hre
      · have hp := hf.tail_p hU t ht (by rwa [abs_of_nonneg hre] at hge)
        rw [sub_zero, hrho_eq] at hp
        exact hp.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : C ≤ 256 * C) (Real.rpow_nonneg hr_pos.le _)) ht_nn)
      · have hn := hf.tail_n hU t ht (by rw [abs_of_neg hre] at hge; linarith)
        rw [sub_zero, hrho_eq] at hn
        exact hn.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : C ≤ 256 * C) (Real.rpow_nonneg hr_pos.le _)) ht_nn)
    · have htl : 1 ≤ 256 * tailL a t := by
        unfold tailL
        have hp : (1 + a * |t.re|) ^ 8 ≤ (2 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 8
        exact (le_mul_inv_iff₀ (by positivity)).mpr (by norm_num at hp ⊢; linarith)
      calc ‖f U t‖ ≤ (C * (rhoS a t) ^ (-d)) * (256 * tailL a t) :=
            (hf.val hU t ht).trans (le_mul_of_one_le_right
              (mul_nonneg hC (Real.rpow_nonneg hr_pos.le _)) htl)
        _ = (256 * C) * (rhoS a t) ^ (-d) * tailL a t := by ring
  · have hr_pos := rhoS_pos ha hb hab ht
    exact (hf.var hU₁ hU₂ hM hD t ht).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C ≤ 256 * C) hM)
        (Real.rpow_nonneg hr_pos.le _)) (tailL_pos ha.le t).le).trans_eq (by ring))

lemma EndValSpec.mono_const {a b R_u d C C' : ℝ} {p q : ℂ} {f : UJet → ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hle : C ≤ C') (hf : EndValSpec a b R_u d C p q f) :
    EndValSpec a b R_u d C' p q f :=
  ⟨hf.hC.trans hle,
    hf.end_pos.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le d)),
    hf.end_neg.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le d)),
    fun {_} hU => hf.cont hU, fun {_} hU => hf.holo hU,
    fun {_} hU t ht => (hf.val hU t ht).trans
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)),
    fun {_} hU t ht hat => (hf.tail_p hU t ht hat).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le d))
        (tailL_pos ha.le t).le),
    fun {_} hU t ht hat => (hf.tail_n hU t ht hat).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ha.le d))
        (tailL_pos ha.le t).le),
    fun {_ _ _} hU₁ hU₂ hM hD t ht => (hf.var hU₁ hU₂ hM hD t ht).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM)
          (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _))
        (tailL_pos ha.le t).le)⟩

lemma EndValSpec.mono_order {a b R_u d₁ d₂ C : ℝ} {p q : ℂ} {f : UJet → ℂ → ℂ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2) (hd : d₁ ≤ d₂)
    (hf : EndValSpec a b R_u d₂ C p q f) :
    EndValSpec a b R_u d₁ C p q f := by
  have ha_pow : a ^ d₂ ≤ a ^ d₁ := Real.rpow_le_rpow_of_exponent_ge ha ha1 hd
  refine ⟨hf.hC,
    hf.end_pos.trans (mul_le_mul_of_nonneg_left ha_pow hf.hC),
    hf.end_neg.trans (mul_le_mul_of_nonneg_left ha_pow hf.hC),
    fun {_} hU => hf.cont hU, fun {_} hU => hf.holo hU,
    fun {_} hU t ht => ?_, fun {_} hU t ht hat => ?_, fun {_} hU t ht hat => ?_,
    fun {_ _ _} hU₁ hU₂ hM hD t ht => ?_⟩
  · have hr1 : 1 ≤ rhoS a t := hb.trans (b_le_rhoS ha hab ht)
    exact (hf.val hU t ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hf.hC)
  · exact (hf.tail_p hU t ht hat).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_pow hf.hC) (tailL_pos ha.le t).le)
  · exact (hf.tail_n hU t ht hat).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_pow hf.hC) (tailL_pos ha.le t).le)
  · have hr1 : 1 ≤ rhoS a t := hb.trans (b_le_rhoS ha hab ht)
    exact (hf.var hU₁ hU₂ hM hD t ht).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
          (mul_nonneg hf.hC hM))
        (tailL_pos ha.le t).le)

/-! ## 2. Algebraic and convolution closure of `EndValSpec` -/

lemma EndValSpec.const_mul {a b R_u d C : ℝ} {p q : ℂ} {f : UJet → ℂ → ℂ} (c : ℂ)
    (hf : EndValSpec a b R_u d C p q f) :
    EndValSpec a b R_u d (‖c‖ * C) (c * p) (c * q) (fun U t => c * f U t) := by
  have hc := norm_nonneg c
  refine ⟨mul_nonneg hc hf.hC,
    by rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hf.end_pos hc,
    by rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hf.end_neg hc,
    fun {_} hU => continuousOn_const.mul (hf.cont hU),
    fun {_} hU => differentiableOn_const _ |>.mul (hf.holo hU),
    fun {_} hU t ht => by
      rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.val hU t ht) hc,
    fun {_} hU t ht hat => by
      rw [← mul_sub, norm_mul, mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hf.tail_p hU t ht hat) hc).trans_eq (by ring),
    fun {_} hU t ht hat => by
      rw [← mul_sub, norm_mul, mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hf.tail_n hU t ht hat) hc).trans_eq (by ring),
    fun {_ _ _} hU₁ hU₂ hM hD t ht => by
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hf.var hU₁ hU₂ hM hD t ht) hc).trans_eq (by ring)⟩

lemma EndValSpec.add {a b R_u d C₁ C₂ : ℝ} {p₁ q₁ p₂ q₂ : ℂ} {f₁ f₂ : UJet → ℂ → ℂ}
    (h₁ : EndValSpec a b R_u d C₁ p₁ q₁ f₁) (h₂ : EndValSpec a b R_u d C₂ p₂ q₂ f₂) :
    EndValSpec a b R_u d (C₁ + C₂) (p₁ + p₂) (q₁ + q₂) (fun U t => f₁ U t + f₂ U t) := by
  refine ⟨add_nonneg h₁.hC h₂.hC,
    ((norm_add_le _ _).trans (add_le_add h₁.end_pos h₂.end_pos)).trans_eq (by ring),
    ((norm_add_le _ _).trans (add_le_add h₁.end_neg h₂.end_neg)).trans_eq (by ring),
    fun {_} hU => (h₁.cont hU).add (h₂.cont hU),
    fun {_} hU => (h₁.holo hU).add (h₂.holo hU),
    fun {_} hU t ht =>
      ((norm_add_le _ _).trans (add_le_add (h₁.val hU t ht) (h₂.val hU t ht))).trans_eq (by ring),
    fun {U} hU t ht hat => by
      rw [show (f₁ U t + f₂ U t) - (p₁ + p₂) = (f₁ U t - p₁) + (f₂ U t - p₂) by ring]
      exact ((norm_add_le _ _).trans
        (add_le_add (h₁.tail_p hU t ht hat) (h₂.tail_p hU t ht hat))).trans_eq (by ring),
    fun {U} hU t ht hat => by
      rw [show (f₁ U t + f₂ U t) - (q₁ + q₂) = (f₁ U t - q₁) + (f₂ U t - q₂) by ring]
      exact ((norm_add_le _ _).trans
        (add_le_add (h₁.tail_n hU t ht hat) (h₂.tail_n hU t ht hat))).trans_eq (by ring),
    fun {U₁ U₂ _} hU₁ hU₂ hM hD t ht => by
      rw [show (f₁ U₁ t + f₂ U₁ t) - (f₁ U₂ t + f₂ U₂ t) =
        (f₁ U₁ t - f₁ U₂ t) + (f₂ U₁ t - f₂ U₂ t) by ring]
      exact ((norm_add_le _ _).trans
        (add_le_add (h₁.var hU₁ hU₂ hM hD t ht) (h₂.var hU₁ hU₂ hM hD t ht))).trans_eq (by ring)⟩

lemma EndValSpec.sub {a b R_u d C₁ C₂ : ℝ} {p₁ q₁ p₂ q₂ : ℂ} {f₁ f₂ : UJet → ℂ → ℂ}
    (h₁ : EndValSpec a b R_u d C₁ p₁ q₁ f₁) (h₂ : EndValSpec a b R_u d C₂ p₂ q₂ f₂) :
    EndValSpec a b R_u d (C₁ + C₂) (p₁ - p₂) (q₁ - q₂) (fun U t => f₁ U t - f₂ U t) := by
  have h₂' := h₂.const_mul (-1 : ℂ)
  rw [norm_neg, norm_one, one_mul, neg_one_mul, neg_one_mul] at h₂'
  have hsum := h₁.add h₂'
  simpa [sub_eq_add_neg] using hsum

lemma EndValSpec.mul {a b R_u d₁ d₂ C₁ C₂ : ℝ} {p₁ q₁ p₂ q₂ : ℂ} {f₁ f₂ : UJet → ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (h₁ : EndValSpec a b R_u d₁ C₁ p₁ q₁ f₁) (h₂ : EndValSpec a b R_u d₂ C₂ p₂ q₂ f₂) :
    EndValSpec a b R_u (d₁ + d₂) (2 * C₁ * C₂) (p₁ * p₂) (q₁ * q₂)
      (fun U t => f₁ U t * f₂ U t) := by
  have hC₁ := h₁.hC; have hC₂ := h₂.hC
  have ha_add : a ^ d₁ * a ^ d₂ = a ^ (d₁ + d₂) := (Real.rpow_add ha d₁ d₂).symm
  have hend_p : ‖p₁ * p₂‖ ≤ (2 * C₁ * C₂) * a ^ (d₁ + d₂) := by
    rw [norm_mul]
    calc ‖p₁‖ * ‖p₂‖ ≤ (C₁ * a ^ d₁) * (C₂ * a ^ d₂) :=
          mul_le_mul h₁.end_pos h₂.end_pos (norm_nonneg _) (mul_nonneg hC₁ (Real.rpow_nonneg ha.le _))
      _ = 1 * ((C₁ * C₂) * a ^ (d₁ + d₂)) := by rw [← ha_add]; ring
      _ ≤ 2 * ((C₁ * C₂) * a ^ (d₁ + d₂)) :=
          mul_le_mul_of_nonneg_right one_le_two
            (mul_nonneg (mul_nonneg hC₁ hC₂) (Real.rpow_nonneg ha.le _))
      _ = _ := by ring
  have hend_n : ‖q₁ * q₂‖ ≤ (2 * C₁ * C₂) * a ^ (d₁ + d₂) := by
    rw [norm_mul]
    calc ‖q₁‖ * ‖q₂‖ ≤ (C₁ * a ^ d₁) * (C₂ * a ^ d₂) :=
          mul_le_mul h₁.end_neg h₂.end_neg (norm_nonneg _) (mul_nonneg hC₁ (Real.rpow_nonneg ha.le _))
      _ = 1 * ((C₁ * C₂) * a ^ (d₁ + d₂)) := by rw [← ha_add]; ring
      _ ≤ 2 * ((C₁ * C₂) * a ^ (d₁ + d₂)) :=
          mul_le_mul_of_nonneg_right one_le_two
            (mul_nonneg (mul_nonneg hC₁ hC₂) (Real.rpow_nonneg ha.le _))
      _ = _ := by ring
  refine ⟨by positivity, hend_p, hend_n,
    fun {_} hU => (h₁.cont hU).mul (h₂.cont hU),
    fun {_} hU => (h₁.holo hU).mul (h₂.holo hU),
    fun {_} hU t ht => ?_, fun {U} hU t ht hat => ?_, fun {U} hU t ht hat => ?_,
    fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · have hr_pos := rhoS_pos ha hb hab ht
    rw [norm_mul]
    calc ‖f₁ _ t‖ * ‖f₂ _ t‖ ≤ (C₁ * (rhoS a t) ^ (-d₁)) * (C₂ * (rhoS a t) ^ (-d₂)) :=
          mul_le_mul (h₁.val hU t ht) (h₂.val hU t ht) (norm_nonneg _)
            (mul_nonneg hC₁ (Real.rpow_nonneg hr_pos.le _))
      _ = 1 * ((C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂))) := by
          rw [show -(d₁ + d₂) = -d₁ + -d₂ by ring, Real.rpow_add hr_pos]; ring
      _ ≤ 2 * ((C₁ * C₂) * (rhoS a t) ^ (-(d₁ + d₂))) :=
          mul_le_mul_of_nonneg_right one_le_two
            (mul_nonneg (mul_nonneg hC₁ hC₂) (Real.rpow_nonneg hr_pos.le _))
      _ = _ := by ring
  · have hpos_re : 0 < t.re := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hat) ha.le
    have hrho_eq : (rhoS a t) ^ (-d₂) = a ^ d₂ := by
      rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_pos hpos_re]; exact hat),
        one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    have hv0 : ‖f₂ U t‖ ≤ C₂ * a ^ d₂ := (h₂.val hU t ht).trans_eq (by rw [hrho_eq])
    rw [show f₁ U t * f₂ U t - p₁ * p₂ = (f₁ U t - p₁) * f₂ U t + p₁ * (f₂ U t - p₂) by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    have t1 := (mul_le_mul (h₁.tail_p hU t ht hat) hv0 (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg ha.le _)) (tailL_pos ha.le t).le)).trans_eq
      (show (C₁ * a ^ d₁ * tailL a t) * (C₂ * a ^ d₂) = (C₁ * C₂) * a ^ (d₁ + d₂) * tailL a t by
        rw [← ha_add]; ring)
    have t2 := (mul_le_mul h₁.end_pos (h₂.tail_p hU t ht hat) (norm_nonneg _)
      (mul_nonneg hC₁ (Real.rpow_nonneg ha.le _))).trans_eq
      (show (C₁ * a ^ d₁) * (C₂ * a ^ d₂ * tailL a t) = (C₁ * C₂) * a ^ (d₁ + d₂) * tailL a t by
        rw [← ha_add]; ring)
    exact (add_le_add t1 t2).trans_eq (by ring)
  · have hneg_re : t.re < 0 := by nlinarith
    have hrho_eq : (rhoS a t) ^ (-d₂) = a ^ d₂ := by
      rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_neg hneg_re]; linarith),
        one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    have hv0 : ‖f₂ U t‖ ≤ C₂ * a ^ d₂ := (h₂.val hU t ht).trans_eq (by rw [hrho_eq])
    rw [show f₁ U t * f₂ U t - q₁ * q₂ = (f₁ U t - q₁) * f₂ U t + q₁ * (f₂ U t - q₂) by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    have t1 := (mul_le_mul (h₁.tail_n hU t ht hat) hv0 (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg ha.le _)) (tailL_pos ha.le t).le)).trans_eq
      (show (C₁ * a ^ d₁ * tailL a t) * (C₂ * a ^ d₂) = (C₁ * C₂) * a ^ (d₁ + d₂) * tailL a t by
        rw [← ha_add]; ring)
    have t2 := (mul_le_mul h₁.end_neg (h₂.tail_n hU t ht hat) (norm_nonneg _)
      (mul_nonneg hC₁ (Real.rpow_nonneg ha.le _))).trans_eq
      (show (C₁ * a ^ d₁) * (C₂ * a ^ d₂ * tailL a t) = (C₁ * C₂) * a ^ (d₁ + d₂) * tailL a t by
        rw [← ha_add]; ring)
    exact (add_le_add t1 t2).trans_eq (by ring)
  · have hr_pos := rhoS_pos ha hb hab ht
    rw [show f₁ U₁ t * f₂ U₁ t - f₁ U₂ t * f₂ U₂ t =
      (f₁ U₁ t - f₁ U₂ t) * f₂ U₁ t + f₁ U₂ t * (f₂ U₁ t - f₂ U₂ t) by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    have p1 := (mul_le_mul (h₁.var hU₁ hU₂ hM hD t ht) (h₂.val hU₁ t ht) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hC₁ hM) (Real.rpow_nonneg hr_pos.le _))
        (tailL_pos ha.le t).le)).trans_eq
      (show ((C₁ * M) * (rhoS a t) ^ (-(d₁ + 4 / 3)) * tailL a t) * (C₂ * (rhoS a t) ^ (-d₂)) =
        (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 4 / 3)) * tailL a t by
        rw [show -(d₁ + d₂ + 4 / 3) = -(d₁ + 4 / 3) + -d₂ by ring, Real.rpow_add hr_pos]; ring)
    have p2 := (mul_le_mul (h₁.val hU₂ t ht) (h₂.var hU₁ hU₂ hM hD t ht) (norm_nonneg _)
      (mul_nonneg hC₁ (Real.rpow_nonneg hr_pos.le _))).trans_eq
      (show (C₁ * (rhoS a t) ^ (-d₁)) * ((C₂ * M) * (rhoS a t) ^ (-(d₂ + 4 / 3)) * tailL a t) =
        (C₁ * C₂ * M) * (rhoS a t) ^ (-(d₁ + d₂ + 4 / 3)) * tailL a t by
        rw [show -(d₁ + d₂ + 4 / 3) = -d₁ + -(d₂ + 4 / 3) by ring, Real.rpow_add hr_pos]; ring)
    exact (add_le_add p1 p2).trans_eq (by ring)

theorem EndValSpec.conv {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_Ec : ℝ, 0 ≤ C_Ec ∧ ∀ {a b R_u C : ℝ} {p q : ℂ} {f : UJet → ℂ → ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 →
      EndValSpec a b R_u d C p q f →
      let m₀ : ℂ := ∫ τ : ℝ, K τ
      EndValSpec a b R_u d (C_Ec * C) (m₀ * p) (m₀ * q) (fun U t => opK K (f U) t) := by
  obtain ⟨C_v, hCv, hKv⟩ := conv_strip_val_bound hK hd
  obtain ⟨C_e, hCe, hKe⟩ := conv_strip_endpoint_tail hK hd
  obtain ⟨C_d, hCd, hKd⟩ := conv_strip_star_bound hK (by linarith : 0 ≤ d + 4 / 3)
  let C_m0 : ℝ := ∫ τ : ℝ, ‖K τ‖
  have hCm0 : 0 ≤ C_m0 := integral_nonneg fun _ => norm_nonneg _
  let C_Ec : ℝ := C_m0 + C_v + C_e + C_d
  refine ⟨C_Ec, by positivity, ?_⟩
  intro a b R_u C p q f ha ha1 hb hab hf m₀
  have hC := hf.hC
  have hKn : Integrable (fun τ : ℝ => ‖K τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK le_rfl
  have hbd : ∀ {U}, MemUBall a b R_u U → ∀ z ∈ stripS a b, ‖f U z‖ ≤ C := fun {_} hU z hz => by
    have hr1 : 1 ≤ rhoS a z := hb.trans (b_le_rhoS ha hab hz)
    exact ((hf.val hU z hz).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 (neg_nonpos.mpr hd)) hC)).trans_eq
      (by rw [Real.one_rpow, mul_one])
  have hm₀_b : ‖m₀ * p‖ ≤ (C_Ec * C) * a ^ d ∧ ‖m₀ * q‖ ≤ (C_Ec * C) * a ^ d := by
    have hm₀_le : ‖m₀‖ ≤ C_m0 := norm_integral_le_integral_norm K
    have hle : C_m0 ≤ C_Ec := by dsimp [C_Ec]; linarith
    exact ⟨by rw [norm_mul]; exact ((mul_le_mul hm₀_le hf.end_pos (norm_nonneg _) hCm0).trans
        (mul_le_mul_of_nonneg_right hle (mul_nonneg hC (Real.rpow_nonneg ha.le d)))).trans_eq (by ring),
      by rw [norm_mul]; exact ((mul_le_mul hm₀_le hf.end_neg (norm_nonneg _) hCm0).trans
        (mul_le_mul_of_nonneg_right hle (mul_nonneg hC (Real.rpow_nonneg ha.le d)))).trans_eq (by ring)⟩
  refine ⟨by positivity, hm₀_b.1, hm₀_b.2,
    fun {_} hU => (conv_strip_cont_diff hK ha hab hC (hf.cont hU) (hf.holo hU) (hbd hU)).1,
    fun {_} hU => (conv_strip_cont_diff hK ha hab hC (hf.cont hU) (hf.holo hU) (hbd hU)).2,
    fun {_} hU t ht => ?_, fun {_} hU t ht hat => ?_, fun {_} hU t ht hat => ?_,
    fun {U₁ U₂ _} hU₁ hU₂ hM hD t ht => ?_⟩
  · have hle : C_v ≤ C_Ec := by dsimp [C_Ec]; linarith
    exact (hKv ha hb hab hC ht (hf.val hU)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC)
        (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _))
  · have he := hKe ha ha1 hb hab hC (hf.cont hU) (hf.val hU) hf.end_pos hf.end_neg (hf.tail_p hU) (hf.tail_n hU)
    have hle : C_e ≤ C_Ec := by dsimp [C_Ec]; linarith
    exact (he.2.2.1 t ht hat).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC)
        (Real.rpow_nonneg ha.le d)) (tailL_pos ha.le t).le)
  · have he := hKe ha ha1 hb hab hC (hf.cont hU) (hf.val hU) hf.end_pos hf.end_neg (hf.tail_p hU) (hf.tail_n hU)
    have hle : C_e ≤ C_Ec := by dsimp [C_Ec]; linarith
    exact (he.2.2.2 t ht hat).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC)
        (Real.rpow_nonneg ha.le d)) (tailL_pos ha.le t).le)
  · have hi : ∀ {U}, MemUBall a b R_u U → Integrable (fun τ : ℝ => K τ * f U (t - (τ : ℂ))) volume :=
      fun {_} hU => (hKn.const_mul C).mono'
        ((hK.1.mul ((hf.cont hU).comp_continuous (continuous_const.sub Complex.continuous_ofReal)
          fun τ => sub_real_mem_stripS ht τ)).aestronglyMeasurable)
        (Eventually.of_forall fun τ => by
          rw [norm_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hbd hU _ (sub_real_mem_stripS ht τ)) (norm_nonneg _))
    have hlin : opK K (f U₁) t - opK K (f U₂) t = opK K (fun z => f U₁ z - f U₂ z) t := by
      unfold opK; rw [← integral_sub (hi hU₁) (hi hU₂)]
      exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)
    rw [hlin]
    have hle : C_d ≤ C_Ec := by dsimp [C_Ec]; linarith
    exact (hKd ha ha1 hb hab (mul_nonneg hC hM) ht (hf.var hU₁ hU₂ hM hD)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (mul_nonneg hC hM))
        (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le).trans_eq (by ring))

theorem opB_endVal {eps : ℝ} (P : ModifiedKernelPack eps) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_Be : ℝ, 0 ≤ C_Be ∧ ∀ {a b R_u C : ℝ} {p q : ZMod 3 → ℂ} {f : UJet → ℂ → ZMod 3 → ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 →
      (∀ r : ZMod 3, EndValSpec a b R_u d C (p r) (q r) (fun U t => f U t r)) →
      ∀ r : ZMod 3, EndValSpec a b R_u d (C_Be * C) (projP p r) (projP q r)
        (fun U t => opB P (f U) t r) := by
  obtain ⟨C₀, hC₀, hB₀⟩ := EndValSpec.conv (P.rapid_B 0) hd
  obtain ⟨C₁, hC₁, hB₁⟩ := EndValSpec.conv (P.rapid_B 1) hd
  obtain ⟨C₂, hC₂, hB₂⟩ := EndValSpec.conv (P.rapid_B 2) hd
  refine ⟨C₀ + C₁ + C₂, by positivity, ?_⟩
  intro a b R_u C p q f ha ha1 hb hab hf r
  have hm : ∀ l : ZMod 3, EndValSpec a b R_u d C (mode3 p l) (mode3 q l)
      (fun U t => mode3 (f U t) l) := by
    intro l
    have h0 := (hf 0).const_mul (eMode3 (-(l * 0)) / 3)
    have h1 := (hf 1).const_mul (eMode3 (-(l * 1)) / 3)
    have h2 := (hf 2).const_mul (eMode3 (-(l * 2)) / 3)
    have hsum := (h0.add h1).add h2
    have hnorm : ∀ k : ZMod 3, ‖eMode3 k / 3‖ = 1 / 3 := fun k => by
      rw [norm_div, norm_eMode3, show ‖(3 : ℂ)‖ = 3 by norm_num]
    rw [hnorm, hnorm, hnorm, show (1 / 3 : ℝ) * C + 1 / 3 * C + 1 / 3 * C = C by ring] at hsum
    refine ⟨hsum.hC,
      by simpa [mode3, add_div, mul_div_right_comm] using hsum.end_pos,
      by simpa [mode3, add_div, mul_div_right_comm] using hsum.end_neg,
      fun {_} hU => by simpa [mode3, add_div, mul_div_right_comm] using hsum.cont hU,
      fun {_} hU => by simpa [mode3, add_div, mul_div_right_comm] using hsum.holo hU,
      fun {_} hU t ht => by simpa [mode3, add_div, mul_div_right_comm] using hsum.val hU t ht,
      fun {_} hU t ht hat => by simpa [mode3, add_div, mul_div_right_comm] using hsum.tail_p hU t ht hat,
      fun {_} hU t ht hat => by simpa [mode3, add_div, mul_div_right_comm] using hsum.tail_n hU t ht hat,
      fun {_ _ _} hU₁ hU₂ hM hD t ht => by
        simpa [mode3, add_div, mul_div_right_comm] using hsum.var hU₁ hU₂ hM hD t ht⟩
  have s0 := hB₀ ha ha1 hb hab (hm 0); dsimp only at s0; rw [P.int_K_B 0] at s0
  have s1 := hB₁ ha ha1 hb hab (hm 1); dsimp only at s1; rw [P.int_K_B 1] at s1
  have s2 := hB₂ ha ha1 hb hab (hm 2); dsimp only at s2; rw [P.int_K_B 2] at s2
  have j0 := s0.const_mul (eMode3 (0 * r)); rw [norm_eMode3, one_mul] at j0
  have j1 := s1.const_mul (eMode3 (1 * r)); rw [norm_eMode3, one_mul] at j1
  have j2 := s2.const_mul (eMode3 (2 * r)); rw [norm_eMode3, one_mul] at j2
  have jsum := (j0.add j1).add j2
  rw [show C₀ * C + C₁ * C + C₂ * C = (C₀ + C₁ + C₂) * C by ring] at jsum
  have hp_id : ∀ v : ZMod 3 → ℂ, eMode3 (0 * r) * (pCoeff 0 * mode3 v 0) +
      eMode3 (1 * r) * (pCoeff 1 * mode3 v 1) + eMode3 (2 * r) * (pCoeff 2 * mode3 v 2) = projP v r :=
    fun v => congrFun (mode3_synth3_identities eps v 0).2.2.2.1 r
  rw [hp_id p, hp_id q] at jsum
  exact jsum

/-! ## 3. Quartic exponential Taylor remainder `expRem4` and `fpRem4` in `EndValSpec` -/

noncomputable def expRem3 (z : ℂ) : ℂ :=
  Complex.exp z - (1 + z + z ^ 2 / 2)

noncomputable def expRem4 (z : ℂ) : ℂ :=
  Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)

noncomputable def fpRem4 (A B : ℂ) (r : ZMod 3) (w : ℂ) : ℂ :=
  Complex.I *
    (eMode3 r * A * expRem4 (Complex.I * w) - eMode3 (-r) * B * expRem4 (-Complex.I * w))

lemma forcePair_eq_taylor3_add_fpRem4 (A B : ℂ) (r : ZMod 3) (w : ℂ) :
    forcePair A B r w =
      fp0 A B r + fp1 A B r * w + ((1 / 2 : ℂ)) * fp2 A B r * w ^ 2 +
      ((1 / 6 : ℂ)) * fp3 A B r * w ^ 3 + fpRem4 A B r w := by
  unfold forcePair fp0 fp1 fp2 fp3 fpRem4 expRem4
  rw [show (Complex.I * w) ^ 2 = -(w ^ 2) by rw [mul_pow, Complex.I_sq]; ring,
    show (-Complex.I * w) ^ 2 = -(w ^ 2) by rw [mul_pow, neg_sq, Complex.I_sq]; ring,
    show (Complex.I * w) ^ 3 = -Complex.I * w ^ 3 by rw [mul_pow, pow_succ, Complex.I_sq]; ring,
    show (-Complex.I * w) ^ 3 = Complex.I * w ^ 3 by
      rw [mul_pow, show (-Complex.I) ^ 3 = Complex.I by
        calc (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
          _ = Complex.I := by rw [Complex.I_sq]; ring]]
  linear_combination (eMode3 r * A * w + eMode3 (-r) * B * w -
    (1 / 6 : ℂ) * eMode3 r * A * w ^ 3 - (1 / 6 : ℂ) * eMode3 (-r) * B * w ^ 3) * Complex.I_sq

lemma expRem4_bounds_and_lip :
    (∀ z : ℂ, DifferentiableAt ℂ expRem4 z) ∧
    (∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖expRem4 z‖ ≤ 5 * ‖z‖ ^ 4) ∧
    (∀ {z₁ z₂ : ℂ}, ‖z₁‖ ≤ 1 → ‖z₂‖ ≤ 1 →
      ‖expRem4 z₁ - expRem4 z₂‖ ≤ 5 * (max ‖z₁‖ ‖z₂‖) ^ 3 * ‖z₁ - z₂‖) := by
  obtain ⟨_, _, ht4⟩ := complex_exp_bounds_taylor3
  have hd : ∀ z : ℂ, HasDerivAt expRem4 (expRem3 z) z := fun z => by
    unfold expRem4 expRem3
    have hp1 : HasDerivAt (fun w : ℂ => (1 : ℂ) + w) 1 z := (hasDerivAt_id z).const_add 1
    have hp2 : HasDerivAt (fun w : ℂ => w ^ 2 / 2) z z :=
      (((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by push_cast; ring))
    have hp3 : HasDerivAt (fun w : ℂ => w ^ 3 / 6) (z ^ 2 / 2) z :=
      (((hasDerivAt_pow 3 z).div_const 6).congr_deriv (by push_cast; ring))
    exact (Complex.hasDerivAt_exp z).sub ((hp1.add hp2).add hp3)
  have hr3_b : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖expRem3 z‖ ≤ 5 * ‖z‖ ^ 3 := fun {z} hz => by
    have heq : expRem3 z = expRem4 z + z ^ 3 / 6 := by unfold expRem3 expRem4; ring
    rw [heq]
    have h4 : ‖z‖ ^ 4 ≤ ‖z‖ ^ 3 := by
      calc ‖z‖ ^ 4 = ‖z‖ ^ 3 * ‖z‖ := by ring
        _ ≤ ‖z‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hz (pow_nonneg (norm_nonneg z) 3)
        _ = ‖z‖ ^ 3 := mul_one _
    have h3 : ‖z ^ 3 / 6‖ = ‖z‖ ^ 3 / 6 := by
      rw [norm_div, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
    calc ‖expRem4 z + z ^ 3 / 6‖ ≤ ‖expRem4 z‖ + ‖z ^ 3 / 6‖ := norm_add_le _ _
      _ ≤ 4 * ‖z‖ ^ 4 + ‖z‖ ^ 3 / 6 := add_le_add (ht4 hz) (le_of_eq h3)
      _ ≤ 5 * ‖z‖ ^ 3 := by linarith [pow_nonneg (norm_nonneg z) 3]
  refine ⟨fun z => (hd z).differentiableAt,
    fun {z} hz => (ht4 hz).trans (by linarith [pow_nonneg (norm_nonneg z) 4]),
    fun {z₁ z₂} hz₁ hz₂ => ?_⟩
  let R := max ‖z₁‖ ‖z₂‖
  have hR1 : R ≤ 1 := max_le hz₁ hz₂
  let γ : ℝ → ℂ := fun t => z₂ + (t : ℂ) * (z₁ - z₂)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => expRem4 (γ s)) (expRem3 (γ t) * (z₁ - z₂)) t := fun t => by
    have h1 : HasDerivAt γ (z₁ - z₂) t := by
      have h0 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₁ - z₂)).const_add z₂
      exact h0.congr_deriv (by simp)
    exact ((hd (γ t)).scomp t h1).congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => expRem4 (γ s)) (f' := fun s : ℝ => expRem3 (γ s) * (z₁ - z₂))
    (C := 5 * R ^ 3 * ‖z₁ - z₂‖)
    (fun s _ => (hγ_deriv s).hasDerivWithinAt)
    (fun s hs => by
      have hγ_le : ‖γ s‖ ≤ R := by
        have heq : γ s = ((1 - s : ℝ) : ℂ) * z₂ + (s : ℂ) * z₁ := by dsimp [γ]; push_cast; ring
        rw [heq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
        have h1 : (1 - s) * ‖z₂‖ ≤ (1 - s) * R :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [hs.2])
        have h2 : s * ‖z₁‖ ≤ s * R :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hs.1
        linarith
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hr3_b (hγ_le.trans hR1)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hγ_le 3) (by norm_num)))
        (norm_nonneg _))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = z₂ := by dsimp [γ]; simp
  have hγ1 : γ 1 = z₁ := by dsimp [γ]; ring
  rw [hγ1, hγ0, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

lemma EndValSpec.comp_expRem4 {a b R_u d C σ : ℝ} {p q : ℂ} {w : UJet → ℂ → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hw : EndValSpec a b R_u d C p q w)
    (hp1 : ‖p‖ ≤ 1) (hq1 : ‖q‖ ≤ 1)
    (hw1 : ∀ {U}, MemUBall a b R_u U → ∀ t ∈ stripS a b, ‖w U t‖ ≤ 1) :
    EndValSpec a b R_u (4 * d) (5 * C ^ 4)
      (expRem4 ((σ : ℂ) * Complex.I * p)) (expRem4 ((σ : ℂ) * Complex.I * q))
      (fun U t => expRem4 ((σ : ℂ) * Complex.I * w U t)) := by
  obtain ⟨hdiff, hval4, hlip4⟩ := expRem4_bounds_and_lip
  have hC := hw.hC
  have hσ_n : ‖(σ : ℂ) * Complex.I‖ = 1 := by
    rw [norm_mul, Complex.norm_I, mul_one]; rcases hσ with rfl | rfl <;> simp
  have hn_eq : ∀ z : ℂ, ‖(σ : ℂ) * Complex.I * z‖ = ‖z‖ := fun z => by
    rw [norm_mul, hσ_n, one_mul]
  have ha4 : (a ^ d) ^ 4 = a ^ (4 * d) := by
    rw [← Real.rpow_natCast (a ^ d) 4, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
  have hr4 : ∀ t ∈ stripS a b, ((rhoS a t) ^ (-d)) ^ 4 = (rhoS a t) ^ (-(4 * d)) := fun t ht => by
    have hr := (rhoS_pos ha hb hab ht).le
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hr]; congr 1; push_cast; ring
  have hr3 : ∀ t ∈ stripS a b, ((rhoS a t) ^ (-d)) ^ 3 = (rhoS a t) ^ (-(3 * d)) := fun t ht => by
    have hr := (rhoS_pos ha hb hab ht).le
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr]; congr 1; push_cast; ring
  have hc_r4 : Continuous expRem4 := continuous_iff_continuousAt.mpr fun z => (hdiff z).continuousAt
  refine ⟨by positivity,
    (hval4 (by rw [hn_eq]; exact hp1)).trans
      (by rw [hn_eq]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.end_pos 4)
        (by norm_num)).trans_eq (by rw [mul_pow, ha4]; ring)),
    (hval4 (by rw [hn_eq]; exact hq1)).trans
      (by rw [hn_eq]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.end_neg 4)
        (by norm_num)).trans_eq (by rw [mul_pow, ha4]; ring)),
    fun {_} hU => hc_r4.comp_continuousOn (continuousOn_const.mul (hw.cont hU)),
    fun {_} hU z hz => ((hdiff _).differentiableWithinAt.comp z
      ((differentiableOn_const _ |>.mul (hw.holo hU)) z hz) (mapsTo_univ _ _)),
    fun {_} hU t ht => (hval4 (by rw [hn_eq]; exact hw1 hU t ht)).trans
      (by rw [hn_eq]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw.val hU t ht) 4)
        (by norm_num)).trans_eq (by rw [mul_pow, hr4 t ht]; ring)),
    fun {U} hU t ht hat => ?_, fun {U} hU t ht hat => ?_,
    fun {U₁ U₂ M} hU₁ hU₂ hM hD t ht => ?_⟩
  · have hpos : 0 < t.re := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hat) ha.le
    have hrho : (rhoS a t) ^ (-d) = a ^ d := by
      rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_pos hpos]; exact hat),
        one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    have hmax : max ‖w U t‖ ‖p‖ ≤ C * a ^ d :=
      max_le ((hw.val hU t ht).trans_eq (by rw [hrho])) hw.end_pos
    have hl := hlip4 (by rw [hn_eq]; exact hw1 hU t ht) (by rw [hn_eq]; exact hp1)
    rw [show (σ : ℂ) * Complex.I * w U t - (σ : ℂ) * Complex.I * p =
      (σ : ℂ) * Complex.I * (w U t - p) by ring] at hl
    simp only [hn_eq] at hl
    calc ‖expRem4 ((σ : ℂ) * Complex.I * w U t) - expRem4 ((σ : ℂ) * Complex.I * p)‖
        ≤ 5 * (C * a ^ d) ^ 3 * (C * a ^ d * tailL a t) :=
          hl.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax 3) (by norm_num))
            (hw.tail_p hU t ht hat) (norm_nonneg _) (by positivity))
      _ = (5 * C ^ 4) * a ^ (4 * d) * tailL a t := by
          rw [mul_pow, ← ha4]; ring
  · have hneg : t.re < 0 := by nlinarith
    have hrho : (rhoS a t) ^ (-d) = a ^ d := by
      rw [rhoS_eq_one_div_of_ge_one ha hb ht (by rw [abs_of_neg hneg]; linarith),
        one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    have hmax : max ‖w U t‖ ‖q‖ ≤ C * a ^ d :=
      max_le ((hw.val hU t ht).trans_eq (by rw [hrho])) hw.end_neg
    have hl := hlip4 (by rw [hn_eq]; exact hw1 hU t ht) (by rw [hn_eq]; exact hq1)
    rw [show (σ : ℂ) * Complex.I * w U t - (σ : ℂ) * Complex.I * q =
      (σ : ℂ) * Complex.I * (w U t - q) by ring] at hl
    simp only [hn_eq] at hl
    calc ‖expRem4 ((σ : ℂ) * Complex.I * w U t) - expRem4 ((σ : ℂ) * Complex.I * q)‖
        ≤ 5 * (C * a ^ d) ^ 3 * (C * a ^ d * tailL a t) :=
          hl.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax 3) (by norm_num))
            (hw.tail_n hU t ht hat) (norm_nonneg _) (by positivity))
      _ = (5 * C ^ 4) * a ^ (4 * d) * tailL a t := by
          rw [mul_pow, ← ha4]; ring
  · have hr_pos := rhoS_pos ha hb hab ht
    have hmax : max ‖w U₁ t‖ ‖w U₂ t‖ ≤ C * (rhoS a t) ^ (-d) :=
      max_le (hw.val hU₁ t ht) (hw.val hU₂ t ht)
    have hl := hlip4 (by rw [hn_eq]; exact hw1 hU₁ t ht) (by rw [hn_eq]; exact hw1 hU₂ t ht)
    rw [show (σ : ℂ) * Complex.I * w U₁ t - (σ : ℂ) * Complex.I * w U₂ t =
      (σ : ℂ) * Complex.I * (w U₁ t - w U₂ t) by ring] at hl
    simp only [hn_eq] at hl
    calc ‖expRem4 ((σ : ℂ) * Complex.I * w U₁ t) - expRem4 ((σ : ℂ) * Complex.I * w U₂ t)‖
        ≤ 5 * (C * (rhoS a t) ^ (-d)) ^ 3 * ((C * M) * (rhoS a t) ^ (-(d + 4 / 3)) * tailL a t) :=
          hl.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax 3) (by norm_num))
            (hw.var hU₁ hU₂ hM hD t ht) (norm_nonneg _)
            (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hC (Real.rpow_nonneg hr_pos.le _)) 3)))
      _ = ((5 * C ^ 4) * M) * ((rhoS a t) ^ (-(3 * d)) * (rhoS a t) ^ (-(d + 4 / 3))) * tailL a t := by
          rw [mul_pow, hr3 t ht]; ring
      _ = ((5 * C ^ 4) * M) * (rhoS a t) ^ (-(4 * d + 4 / 3)) * tailL a t := by
          rw [← Real.rpow_add hr_pos, show -(3 * d) + -(d + 4 / 3) = -(4 * d + 4 / 3) by ring]

end R01
end Splitting
end SmallParameterStandardMap
