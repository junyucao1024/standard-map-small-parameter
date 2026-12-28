module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2a2_PowerSeriesComp
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# `R02` Stage 2b1: Uniform Moser Homological Multipliers & Log-Frequency Operator (`R02` Sec 3)

Proves the two uniform `h`-independent analytic operator bounds powering Moser's saddle
normal form contraction (`R02` Sec 3, lines 151–157):
1. The nonresonant multiplier `moserMult h l δ z = h / (exp(h l (1 + z)) - exp(h δ))` satisfies
   `‖moserMult h l δ z‖ ≤ 8` on `‖z‖ ≤ 1/4` for ALL `0 < h ≤ 1/2`, ALL `δ ∈ {1, -1}`, and
   ALL `l : ℤ` with `l ≠ δ`, giving uniform Taylor coefficient bounds `‖α_k‖ ≤ 8 · 4^k`,
   `s2Norm r ≤ 16`, and Lipschitz constant `≤ 128` on `s2Norm r z ≤ 1/8`.
2. The log-frequency operator `A(I) - 1 = h⁻¹ log(1 + h e^{-h} g(I))` via explicit Taylor series
   `logShiftCoeff h`, with `s2Norm r ≤ 2 · s2Norm r g`, Lipschitz constant `≤ 4`, and exact
   exponential identity `exp(h (1 + s2Eval (A - 1) u v)) = exp h + h · s2Eval g u v`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric
open scoped Topology BigOperators
open SmallParameterStandardMap.KAM

/-! ## 1. Uniform bound on the nonresonant Moser multiplier `h / (e^{h l (1 + z)} - e^{h δ})` -/

/-- Nonresonant denominator `exp(h l (1 + z)) - exp(h δ)`. -/
noncomputable def moserDenom (h : ℝ) (l δ : ℤ) (z : ℂ) : ℂ :=
  Complex.exp ((h : ℂ) * (l : ℂ) * (1 + z)) - Complex.exp ((h : ℂ) * (δ : ℂ))

/-- Nonresonant homological multiplier `h / (exp(h l (1 + z)) - exp(h δ))`. -/
noncomputable def moserMult (h : ℝ) (l δ : ℤ) (z : ℂ) : ℂ :=
  (h : ℂ) / moserDenom h l δ z

/-- Taylor coefficients of `moserMult h l δ` at `z = 0`. -/
noncomputable def moserMultCoeff (h : ℝ) (l δ : ℤ) (k : ℕ) : ℂ :=
  iteratedDeriv k (moserMult h l δ) 0 / (k.factorial : ℂ)

private lemma real_exp_sub_one_abs_ge {x t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : t ≤ |x|) :
    t / 2 ≤ |Real.exp x - 1| := by
  rcases le_or_gt 0 x with hxp | hxn
  · rw [abs_of_nonneg hxp] at hx
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_neg hxn] at hx
    have hneg : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hxn
    rw [abs_of_neg (by linarith)]
    have h1 : Real.exp x ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 + t) * Real.exp (-t) ≤ 1 := by
      have he : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-t)]
    -- Since `0 ≤ t ≤ 1`, `(1 + t) * (1 - t/2) = 1 + t/2 - t^2/2 ≥ 1`, so `e^{-t} ≤ 1 - t/2`
    have h3 : 1 ≤ (1 + t) * (1 - t / 2) := by nlinarith
    have h4 : Real.exp (-t) ≤ 1 - t / 2 := by nlinarith
    linarith

lemma moserDenom_norm_ge {h : ℝ} {l δ : ℤ} {z : ℂ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hδ : δ = 1 ∨ δ = -1) (hne : l ≠ δ) (hz : ‖z‖ ≤ 1 / 4) :
    h / 8 ≤ ‖moserDenom h l δ z‖ := by
  have hzre : |z.re| ≤ 1 / 4 := (Complex.abs_re_le_norm z).trans hz
  have hsep : (1 / 2 : ℝ) ≤ |(l : ℝ) * (1 + z.re) - (δ : ℝ)| := by
    have h1 : 3 / 4 ≤ 1 + z.re := by linarith [(abs_le.mp hzre).1]
    have h2 : 1 + z.re ≤ 5 / 4 := by linarith [(abs_le.mp hzre).2]
    rcases eq_or_ne l 0 with rfl | hl0
    · rcases hδ with rfl | rfl <;> norm_num
    · by_cases hld : l = -δ
      · subst hld
        rcases hδ with rfl | rfl
        · push_cast; rw [abs_of_neg (by linarith)]; linarith
        · push_cast; rw [abs_of_nonneg (by linarith)]; linarith
      · have hl2 : (2 : ℝ) ≤ |(l : ℝ)| := by
          have : 2 ≤ l.natAbs := by
            rcases hδ with rfl | rfl <;> omega
          have hcast : (2 : ℝ) ≤ (l.natAbs : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_natAbs, Int.cast_abs] at hcast
        have hδ1 : |(δ : ℝ)| = 1 := by rcases hδ with rfl | rfl <;> norm_num
        have htri := abs_sub_abs_le_abs_sub ((l : ℝ) * (1 + z.re)) (δ : ℝ)
        rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + z.re), hδ1] at htri
        nlinarith
  have hre_eq : ((h : ℂ) * (l : ℂ) * (1 + z)).re = h * (l : ℝ) * (1 + z.re) := by
    simp [Complex.mul_re]
  have hre_δ : ((h : ℂ) * (δ : ℂ)).re = h * (δ : ℝ) := by
    simp [Complex.mul_re]
  have hrev : |Real.exp (h * (l : ℝ) * (1 + z.re)) - Real.exp (h * (δ : ℝ))| ≤ ‖moserDenom h l δ z‖ := by
    unfold moserDenom
    have h1 := abs_norm_sub_norm_le (Complex.exp ((h : ℂ) * (l : ℂ) * (1 + z))) (Complex.exp ((h : ℂ) * (δ : ℂ)))
    rw [Complex.norm_exp, Complex.norm_exp, hre_eq, hre_δ] at h1
    exact h1
  have hfac : |Real.exp (h * (l : ℝ) * (1 + z.re)) - Real.exp (h * (δ : ℝ))| =
      Real.exp (h * (δ : ℝ)) * |Real.exp (h * ((l : ℝ) * (1 + z.re) - (δ : ℝ))) - 1| := by
    rw [show h * (l : ℝ) * (1 + z.re) = h * (δ : ℝ) + h * ((l : ℝ) * (1 + z.re) - (δ : ℝ)) by ring,
      Real.exp_add, show Real.exp (h * (δ : ℝ)) * Real.exp (h * ((l : ℝ) * (1 + z.re) - (δ : ℝ))) -
        Real.exp (h * (δ : ℝ)) = Real.exp (h * (δ : ℝ)) *
          (Real.exp (h * ((l : ℝ) * (1 + z.re) - (δ : ℝ))) - 1) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_δ : (1 / 2 : ℝ) ≤ Real.exp (h * (δ : ℝ)) := by
    have hge : -(1 / 2 : ℝ) ≤ h * (δ : ℝ) := by rcases hδ with rfl | rfl <;> (push_cast; linarith)
    have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (h * (δ : ℝ)) := Real.exp_le_exp.mpr hge
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
    linarith
  have hx_ge : h / 2 ≤ |h * ((l : ℝ) * (1 + z.re) - (δ : ℝ))| := by
    rw [abs_mul, abs_of_pos hh0]; nlinarith
  have hdiff_ge : h / 4 ≤ |Real.exp (h * ((l : ℝ) * (1 + z.re) - (δ : ℝ))) - 1| := by
    have h := real_exp_sub_one_abs_ge (t := h / 2) (by linarith) (by linarith) hx_ge
    linarith
  calc h / 8 = (1 / 2 : ℝ) * (h / 4) := by ring
    _ ≤ Real.exp (h * (δ : ℝ)) * |Real.exp (h * ((l : ℝ) * (1 + z.re) - (δ : ℝ))) - 1| :=
        mul_le_mul hexp_δ hdiff_ge (by positivity) (Real.exp_pos _).le
    _ = |Real.exp (h * (l : ℝ) * (1 + z.re)) - Real.exp (h * (δ : ℝ))| := hfac.symm
    _ ≤ ‖moserDenom h l δ z‖ := hrev

lemma moserMult_norm_le {h : ℝ} {l δ : ℤ} {z : ℂ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hδ : δ = 1 ∨ δ = -1) (hne : l ≠ δ) (hz : ‖z‖ ≤ 1 / 4) :
    ‖moserMult h l δ z‖ ≤ 8 := by
  have hden := moserDenom_norm_ge hh0 hh1 hδ hne hz
  unfold moserMult
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0, div_le_iff₀ (by linarith)]
  linarith

lemma moserMult_differentiableOn {h : ℝ} {l δ : ℤ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hδ : δ = 1 ∨ δ = -1) (hne : l ≠ δ) :
    DifferentiableOn ℂ (moserMult h l δ) (closedBall (0 : ℂ) (1 / 4)) := by
  intro z hz
  have hzn : ‖z‖ ≤ 1 / 4 := by simpa [mem_closedBall] using hz
  have hne0 : moserDenom h l δ z ≠ 0 := fun h0 => by
    have := moserDenom_norm_ge hh0 hh1 hδ hne hzn
    rw [h0, norm_zero] at this; linarith
  have hden_diff : DifferentiableAt ℂ (moserDenom h l δ) z := by
    unfold moserDenom
    exact (Complex.differentiableAt_exp.comp z
      (((differentiableAt_const _).add differentiableAt_id).const_mul _)).sub (differentiableAt_const _)
  exact ((differentiableAt_const (h : ℂ)).div hden_diff hne0).differentiableWithinAt

lemma moserMult_analyticAt_zero {h : ℝ} {l δ : ℤ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hδ : δ = 1 ∨ δ = -1) (hne : l ≠ δ) :
    AnalyticOnNhd ℂ (moserMult h l δ) (ball (0 : ℂ) (1 / 4)) :=
  ((moserMult_differentiableOn hh0 hh1 hδ hne).mono ball_subset_closedBall).analyticOnNhd isOpen_ball

lemma moserMultCoeff_norm_le {h : ℝ} {l δ : ℤ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hδ : δ = 1 ∨ δ = -1) (hne : l ≠ δ) (k : ℕ) :
    ‖moserMultCoeff h l δ k‖ ≤ 8 * (4 : ℝ) ^ k := by
  have hcauchy := norm_iteratedDeriv_le_of_closedBall
    (moserMult_differentiableOn hh0 hh1 hδ hne) (z := 0) (δ := 1 / 4) (A := 8) (by norm_num) Subset.rfl
    (fun w hw => moserMult_norm_le hh0 hh1 hδ hne (by simpa [mem_closedBall] using hw)) k
  unfold moserMultCoeff
  rw [norm_div, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfac_pos]
  have hrhs : (k.factorial : ℝ) * 8 / (1 / 4 : ℝ) ^ k = 8 * (4 : ℝ) ^ k * (k.factorial : ℝ) := by
    rw [one_div, inv_pow, div_inv_eq_mul]; ring
  linarith

lemma moserMult_hasSum {h : ℝ} {l δ : ℤ} {z : ℂ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hδ : δ = 1 ∨ δ = -1) (hne : l ≠ δ) (hz : ‖z‖ < 1 / 4) :
    ∑' k : ℕ, moserMultCoeff h l δ k * z ^ k = moserMult h l δ z := by
  have hdiff : DifferentiableOn ℂ (moserMult h l δ) (ball (0 : ℂ) (1 / 4)) :=
    (moserMult_differentiableOn hh0 hh1 hδ hne).mono ball_subset_closedBall
  have hball : z ∈ ball (0 : ℂ) (1 / 4) := by simpa [mem_ball] using hz
  have hhas := Complex.hasSum_taylorSeries_on_ball hdiff hball
  convert hhas.tsum_eq using 1
  congr 1; funext k
  simp only [moserMultCoeff, sub_zero, smul_eq_mul]; ring

/-- Uniform Banach algebra bounds and evaluation for `s2Comp1 (moserMultCoeff h l δ) z` on `s2Norm r z ≤ 1/8`. -/
theorem moserMult_s2Comp1_spec {r h : ℝ} {l δ : ℤ} (hr : 0 < r) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hδ : δ = 1 ∨ δ = -1) (hne : l ≠ δ) {z : ℕ × ℕ → ℂ} (hz : HasS2Norm r z) (hz_le : s2Norm r z ≤ 1 / 8) :
    HasS2Norm r (s2Comp1 (moserMultCoeff h l δ) z) ∧
    s2Norm r (s2Comp1 (moserMultCoeff h l δ) z) ≤ 16 ∧
    (∀ {u v : ℂ}, ‖u‖ ≤ r → ‖v‖ ≤ r →
      s2Eval (s2Comp1 (moserMultCoeff h l δ) z) u v = moserMult h l δ (s2Eval z u v)) := by
  have hgeom : Summable (fun k : ℕ => 8 * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8
  have hα_pt : ∀ k : ℕ, ‖moserMultCoeff h l δ k‖ * (1 / 8 : ℝ) ^ k ≤ 8 * (1 / 2 : ℝ) ^ k := fun k => by
    calc ‖moserMultCoeff h l δ k‖ * (1 / 8 : ℝ) ^ k
        ≤ (8 * (4 : ℝ) ^ k) * (1 / 8 : ℝ) ^ k := mul_le_mul_of_nonneg_right (moserMultCoeff_norm_le hh0 hh1 hδ hne k) (by positivity)
      _ = 8 * ((4 : ℝ) * (1 / 8 : ℝ)) ^ k := by rw [mul_pow]; ring
      _ = 8 * (1 / 2 : ℝ) ^ k := by norm_num
  have hα : Summable (fun k => ‖moserMultCoeff h l δ k‖ * (1 / 8 : ℝ) ^ k) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hα_pt hgeom
  obtain ⟨hS, hle, heval⟩ := s2Comp1_spec hr hα hz hz_le
  have hle16 : s2Norm r (s2Comp1 (moserMultCoeff h l δ) z) ≤ 16 := by
    have hsum_z : Summable (fun k => ‖moserMultCoeff h l δ k‖ * s2Norm r z ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (s2Norm_nonneg hr.le z) k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s2Norm_nonneg hr.le z) hz_le k) (norm_nonneg _)) hα
    have hts : ∑' k, ‖moserMultCoeff h l δ k‖ * s2Norm r z ^ k ≤ ∑' k : ℕ, 8 * (1 / 2 : ℝ) ^ k :=
      hsum_z.tsum_le_tsum (fun k =>
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s2Norm_nonneg hr.le z) hz_le k) (norm_nonneg _)).trans (hα_pt k)) hgeom
    have hg16 : ∑' k : ℕ, 8 * (1 / 2 : ℝ) ^ k = 16 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    linarith
  refine ⟨hS, hle16, ?_⟩
  intro u v hu hv
  rw [heval hu hv]
  have hze : ‖s2Eval z u v‖ < 1 / 4 := (norm_s2Eval_le hr.le hz hu hv).trans_lt (by linarith)
  exact moserMult_hasSum hh0 hh1 hδ hne hze

theorem moserMult_s2Comp1_lipschitz {r h : ℝ} {l δ : ℤ} (hr : 0 < r) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hδ : δ = 1 ∨ δ = -1) (hne : l ≠ δ) {z₁ z₂ : ℕ × ℕ → ℂ}
    (h1 : HasS2Norm r z₁) (h2 : HasS2Norm r z₂) (hm1 : s2Norm r z₁ ≤ 1 / 8) (hm2 : s2Norm r z₂ ≤ 1 / 8) :
    s2Norm r (s2Comp1 (moserMultCoeff h l δ) z₁ - s2Comp1 (moserMultCoeff h l δ) z₂) ≤
      128 * s2Norm r (z₁ - z₂) := by
  have hgeom : Summable (fun k : ℕ => 8 * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8
  have hα : Summable (fun k => ‖moserMultCoeff h l δ k‖ * (1 / 8 : ℝ) ^ k) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
      calc ‖moserMultCoeff h l δ k‖ * (1 / 8 : ℝ) ^ k
          ≤ (8 * (4 : ℝ) ^ k) * (1 / 8 : ℝ) ^ k := mul_le_mul_of_nonneg_right (moserMultCoeff_norm_le hh0 hh1 hδ hne k) (by positivity)
        _ = 8 * (1 / 2 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num) hgeom
  -- Bound `(k + 1) * ‖α (k + 1)‖ * (1/8)^k ≤ 32 * (k + 1) * (1/2)^k`, sum = `32 * 4 = 128`
  have hgeom' : Summable (fun k : ℕ => 32 * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
    have hsum1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
    have hsum0 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    have hcomb := hsum1.add hsum0
    have heq : (fun k : ℕ => 32 * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) =
        fun k : ℕ => 32 * ((k : ℝ) * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) := by
      funext k; push_cast; ring
    rw [heq]; exact hcomb.mul_left 32
  have hα'_pt : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖moserMultCoeff h l δ (k + 1)‖ * (1 / 8 : ℝ) ^ k ≤
      32 * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := fun k => by
    have hb := moserMultCoeff_norm_le hh0 hh1 hδ hne (k + 1)
    calc ((k + 1 : ℕ) : ℝ) * ‖moserMultCoeff h l δ (k + 1)‖ * (1 / 8 : ℝ) ^ k
        ≤ ((k + 1 : ℕ) : ℝ) * (8 * (4 : ℝ) ^ (k + 1)) * (1 / 8 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (by positivity)
      _ = 32 * ((k + 1 : ℕ) : ℝ) * ((4 : ℝ) * (1 / 8 : ℝ)) ^ k := by rw [pow_succ, mul_pow]; ring
      _ = 32 * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by norm_num
  have hα' : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖moserMultCoeff h l δ (k + 1)‖ * (1 / 8 : ℝ) ^ k) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hα'_pt hgeom'
  have hlip := s2Comp1_lipschitz hr hα hα' h1 h2 hm1 hm2
  have hts : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖moserMultCoeff h l δ (k + 1)‖ * (1 / 8 : ℝ) ^ k ≤ 128 := by
    refine (hα'.tsum_le_tsum hα'_pt hgeom').trans_eq ?_
    have hsum1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    have hsum0 := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    have heq : (fun k : ℕ => 32 * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) =
        fun k : ℕ => 32 * ((k : ℝ) * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) := by
      funext k; push_cast; ring
    rw [heq, tsum_mul_left, hsum1.summable.tsum_add hsum0.summable, hsum1.tsum_eq, hsum0.tsum_eq]
    norm_num
  exact hlip.trans (mul_le_mul_of_nonneg_right hts (s2Norm_nonneg hr.le _))

/-! ## 2. Explicit Taylor series for `A(I) - 1 = h⁻¹ log(1 + h e^{-h} g(I))` -/

/-- Explicit Taylor coefficients of `w ↦ h⁻¹ log(1 + h e^{-h} w)`. -/
noncomputable def logShiftCoeff (h : ℝ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * ((h : ℂ) ^ k * Complex.exp (-((k + 1 : ℕ) : ℂ) * (h : ℂ)))

lemma logShiftCoeff_norm_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (k : ℕ) :
    ‖logShiftCoeff h (k + 1)‖ ≤ (1 / 2 : ℝ) ^ k := by
  unfold logShiftCoeff
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0, Complex.norm_exp]
  have hre : (-((k + 1 : ℕ) : ℂ) * (h : ℂ)).re = -((k + 1 : ℕ) : ℝ) * h := by simp
  rw [hre]
  have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) * h) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _; nlinarith)
  have hdiv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Nat.succ_pos k)]; exact_mod_cast Nat.succ_pos k
  have hpow : h ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hh0.le hh1 k
  have hprod : h ^ k * Real.exp (-((k + 1 : ℕ) : ℝ) * h) ≤ (1 / 2 : ℝ) ^ k := by
    calc h ^ k * Real.exp (-((k + 1 : ℕ) : ℝ) * h) ≤ h ^ k * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = h ^ k := mul_one _
      _ ≤ (1 / 2 : ℝ) ^ k := hpow
  calc (1 / ((k + 1 : ℕ) : ℝ)) * (h ^ k * Real.exp (-((k + 1 : ℕ) : ℝ) * h))
      ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul hdiv hprod (by positivity) zero_le_one
    _ = (1 / 2 : ℝ) ^ k := one_mul _

theorem logShift_s2Comp1_spec {r h : ℝ} (hr : 0 < r) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {g : ℕ × ℕ → ℂ} (hg : HasS2Norm r g) (hg_le : s2Norm r g ≤ 1 / 2) :
    HasS2Norm r (s2Comp1 (logShiftCoeff h) g) ∧
    s2Norm r (s2Comp1 (logShiftCoeff h) g) ≤ (4 / 3 : ℝ) * s2Norm r g ∧
    (∀ {u v : ℂ}, ‖u‖ ≤ r → ‖v‖ ≤ r →
      Complex.exp ((h : ℂ) * (1 + s2Eval (s2Comp1 (logShiftCoeff h) g) u v)) =
        Complex.exp (h : ℂ) + (h : ℂ) * s2Eval g u v) := by
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hα : Summable (fun k => ‖logShiftCoeff h k‖ * (1 / 2 : ℝ) ^ k) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hgeom
    calc ‖logShiftCoeff h (k + 1)‖ * (1 / 2 : ℝ) ^ (k + 1)
        ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (logShiftCoeff_norm_le hh0 hh1 k) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      _ = (1 / 2 : ℝ) ^ k := mul_one _
  obtain ⟨hS, hle, heval⟩ := s2Comp1_spec hr hα hg hg_le
  have hle_g : s2Norm r (s2Comp1 (logShiftCoeff h) g) ≤ (4 / 3 : ℝ) * s2Norm r g := by
    have hsum_z : Summable (fun k => ‖logShiftCoeff h k‖ * s2Norm r g ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (s2Norm_nonneg hr.le g) k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s2Norm_nonneg hr.le g) hg_le k) (norm_nonneg _)) hα
    rw [hsum_z.tsum_eq_zero_add, show logShiftCoeff h 0 = 0 from rfl, norm_zero, zero_mul, zero_add] at hle
    have hgeom4 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k * s2Norm r g) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right _
    have hpt : ∀ k : ℕ, ‖logShiftCoeff h (k + 1)‖ * s2Norm r g ^ (k + 1) ≤ (1 / 4 : ℝ) ^ k * s2Norm r g := fun k => by
      rw [pow_succ]
      have h1 : ‖logShiftCoeff h (k + 1)‖ * s2Norm r g ^ k ≤ (1 / 4 : ℝ) ^ k := by
        calc ‖logShiftCoeff h (k + 1)‖ * s2Norm r g ^ k
            ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
              mul_le_mul (logShiftCoeff_norm_le hh0 hh1 k) (pow_le_pow_left₀ (s2Norm_nonneg hr.le g) hg_le k)
                (pow_nonneg (s2Norm_nonneg hr.le g) k) (by positivity)
          _ = (1 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      calc ‖logShiftCoeff h (k + 1)‖ * (s2Norm r g ^ k * s2Norm r g)
          = (‖logShiftCoeff h (k + 1)‖ * s2Norm r g ^ k) * s2Norm r g := by ring
        _ ≤ (1 / 4 : ℝ) ^ k * s2Norm r g := mul_le_mul_of_nonneg_right h1 (s2Norm_nonneg hr.le g)
    have hts := ((summable_nat_add_iff 1).mpr hsum_z).tsum_le_tsum hpt hgeom4
    have hval : ∑' k : ℕ, (1 / 4 : ℝ) ^ k * s2Norm r g = (4 / 3 : ℝ) * s2Norm r g := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    linarith
  refine ⟨hS, hle_g, ?_⟩
  intro u v hu hv
  rw [heval hu hv]
  set w : ℂ := s2Eval g u v
  have hw_le : ‖w‖ ≤ 1 / 2 := (norm_s2Eval_le hr.le hg hu hv).trans hg_le
  set ζ : ℂ := (h : ℂ) * Complex.exp (-(h : ℂ)) * w
  have hζ_lt1 : ‖ζ‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0, Complex.norm_exp]
    have hre : (-(h : ℂ)).re = -h := by simp
    rw [hre]
    have hexp : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hhe : h * Real.exp (-h) ≤ 1 / 2 := by nlinarith
    nlinarith [norm_nonneg w]
  have hlog : (h : ℂ) * ∑' k : ℕ, logShiftCoeff h k * w ^ k = Complex.log (1 + ζ) := by
    have hhas := Complex.hasSum_taylorSeries_log hζ_lt1
    have hts : ∑' k : ℕ, logShiftCoeff h k * w ^ k = ∑' k : ℕ, logShiftCoeff h (k + 1) * w ^ (k + 1) := by
      have hs : Summable (fun k => logShiftCoeff h k * w ^ k) :=
        Summable.of_norm_bounded hα fun k => by
          rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le k) (norm_nonneg _)
      rw [hs.tsum_eq_zero_add]; simp [logShiftCoeff]
    rw [hts, ← tsum_mul_left, ← hhas.tsum_eq, hhas.summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, div_zero, zero_add]
    congr 1; funext k
    dsimp only [logShiftCoeff]
    have hexp_pow : Complex.exp (-((k + 1 : ℕ) : ℂ) * (h : ℂ)) = Complex.exp (-(h : ℂ)) ^ (k + 1) := by
      rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hexp_pow]
    have hpow_neg : (-1 : ℂ) ^ (k + 1 + 1) = (-1 : ℂ) ^ k := by rw [pow_succ, pow_succ]; ring
    rw [hpow_neg]
    dsimp [ζ]; rw [mul_pow, mul_pow, pow_succ (h : ℂ) k]; ring
  rw [mul_add, mul_one, Complex.exp_add, hlog, Complex.exp_log]
  · dsimp [ζ]
    have hcancel : Complex.exp (h : ℂ) * Complex.exp (-(h : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination (h : ℂ) * w * hcancel
  · intro h0
    have h1 : ‖ζ‖ = 1 := by
      have : ζ = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one]
    linarith

theorem logShift_s2Comp1_lipschitz {r h : ℝ} (hr : 0 < r) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {g₁ g₂ : ℕ × ℕ → ℂ} (h1 : HasS2Norm r g₁) (h2 : HasS2Norm r g₂)
    (hm1 : s2Norm r g₁ ≤ 1 / 2) (hm2 : s2Norm r g₂ ≤ 1 / 2) :
    s2Norm r (s2Comp1 (logShiftCoeff h) g₁ - s2Comp1 (logShiftCoeff h) g₂) ≤
      2 * s2Norm r (g₁ - g₂) := by
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hα : Summable (fun k => ‖logShiftCoeff h k‖ * (1 / 2 : ℝ) ^ k) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hgeom
    calc ‖logShiftCoeff h (k + 1)‖ * (1 / 2 : ℝ) ^ (k + 1)
        ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (logShiftCoeff_norm_le hh0 hh1 k) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ k :=
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)).trans_eq (mul_one _)
  have hgeom' : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) := by
    have hsum1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) (by norm_num)).summable
    have hsum0 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
    have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) =
        fun k : ℕ => (k : ℝ) * (1 / 4 : ℝ) ^ k + (1 / 4 : ℝ) ^ k := by funext k; push_cast; ring
    rw [heq]; exact hsum1.add hsum0
  have hα'_pt : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖logShiftCoeff h (k + 1)‖ * (1 / 2 : ℝ) ^ k ≤
      ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k := fun k => by
    calc ((k + 1 : ℕ) : ℝ) * ‖logShiftCoeff h (k + 1)‖ * (1 / 2 : ℝ) ^ k
        ≤ ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (logShiftCoeff_norm_le hh0 hh1 k) (Nat.cast_nonneg _)) (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
  have hα' : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖logShiftCoeff h (k + 1)‖ * (1 / 2 : ℝ) ^ k) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hα'_pt hgeom'
  have hlip := s2Comp1_lipschitz hr hα hα' h1 h2 hm1 hm2
  have hts : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖logShiftCoeff h (k + 1)‖ * (1 / 2 : ℝ) ^ k ≤ 2 := by
    refine (hα'.tsum_le_tsum hα'_pt hgeom').trans ?_
    have hsum1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    have hsum0 := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
    have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k) =
        fun k : ℕ => (k : ℝ) * (1 / 4 : ℝ) ^ k + (1 / 4 : ℝ) ^ k := by funext k; push_cast; ring
    rw [heq, hsum1.summable.tsum_add hsum0.summable, hsum1.tsum_eq, hsum0.tsum_eq]
    norm_num
  exact hlip.trans (mul_le_mul_of_nonneg_right hts (s2Norm_nonneg hr.le _))

end SmallParameterStandardMap.ReturnGeom.R02
