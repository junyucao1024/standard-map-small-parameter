module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-!
# Track 4 (`SmallParameterStandardMap/Splitting/VolterraConstruct.lean`): `R01` Smooth Cutoff, Multipliers, Schwartz Kernels, and Cutoff Removal (Parts 1 & 6)

Establishes the smooth frequency cutoff, Fourier multipliers, inverse kernels, and Part 6
cutoff-removal Volterra transformation of `R01` (`R01`):
1. Smooth even compactly supported cutoff `chi_r01 : ℝ → ℝ` (`ContDiff ℝ ⊤`, equal to `1` on
   `[-T_r01, T_r01]` and `0` outside `(-T'_r01, T'_r01)` with `T_r01 = 3ω/5`, `T'_r01 = 4ω/5`,
   so `ω/2 < T_r01 < T'_r01 < ω` and `ω < 2 * T_r01`).
2. `C^∞` compactly supported multipliers `multB_r01` and `multM_r01` (`R01` L59–62), smoothness of
   `Real.sinc`, values and first derivatives at `ξ = 0` (`R01` L101, L106, L162), and rapidly
   decaying inverse Fourier kernels `kernelOfMult` with Fourier inversion and exact difference
   identities.
3. `CutoffVolterraData`: Part 6 cutoff-removal theorem (`R01` L171, L268–278) converting any
   solution `(R_0, R_1, R_2)` of the cutoff Volterra equation `(9)` with the Part 3 initial Gamma
   expansions into a genuine `VolterraSolution eps D_eps` with
   `D_eps = (ω ^ 2)⁻¹ * ∑_{j+k'=-ε} ∫_0^ω ℋ_j(x) (1 - χ(ω - x)) R_{k'}(ω - x) dx > 0`.
-/

set_option autoImplicit false

namespace SmallParameterStandardMap
namespace Splitting

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology FourierTransform

/-! ## 1. Smooth Even Cutoff `chi_r01` and Frequency Thresholds `T_r01 < T'_r01` -/

/-- Inner cutoff frequency `T = 3ω / 5 = 2π / 5` (`ω/2 < T` and `2T > ω`). -/
noncomputable def T_r01 : ℝ := 3 * ω / 5

/-- Outer cutoff frequency `T' = 4ω / 5 = 8π / 15` (`T < T' < ω`). -/
noncomputable def T'_r01 : ℝ := 4 * ω / 5

lemma omega_pos : 0 < ω := by
  unfold ω; positivity

lemma T_r01_pos : 0 < T_r01 := by
  unfold T_r01; exact div_pos (mul_pos (by norm_num) omega_pos) (by norm_num)

lemma T'_r01_pos : 0 < T'_r01 := by
  unfold T'_r01; exact div_pos (mul_pos (by norm_num) omega_pos) (by norm_num)

lemma half_omega_lt_T_r01 : ω / 2 < T_r01 := by
  unfold T_r01; linarith [omega_pos]

lemma T_r01_lt_T'_r01 : T_r01 < T'_r01 := by
  unfold T_r01 T'_r01; linarith [omega_pos]

lemma T'_r01_lt_omega : T'_r01 < ω := by
  unfold T'_r01; linarith [omega_pos]

lemma omega_lt_two_mul_T_r01 : ω < 2 * T_r01 := by
  unfold T_r01; linarith [omega_pos]

/-- Bundled `ContDiffBump` datum centered at `0` with radii `T_r01 < T'_r01`. -/
noncomputable def bump_r01 : ContDiffBump (0 : ℝ) where
  rIn := T_r01
  rOut := T'_r01
  rIn_pos := T_r01_pos
  rIn_lt_rOut := T_r01_lt_T'_r01

/-- Smooth even frequency cutoff `χ : ℝ → ℝ` (`R01` L57). -/
noncomputable def chi_r01 (ξ : ℝ) : ℝ := bump_r01 ξ

lemma contDiff_chi_r01 : ContDiff ℝ (⊤ : ℕ∞) chi_r01 :=
  bump_r01.contDiff

lemma continuous_chi_r01 : Continuous chi_r01 :=
  bump_r01.continuous

lemma hasCompactSupport_chi_r01 : HasCompactSupport chi_r01 :=
  bump_r01.hasCompactSupport

lemma chi_r01_even (ξ : ℝ) : chi_r01 (-ξ) = chi_r01 ξ :=
  bump_r01.neg ξ

lemma chi_r01_nonneg (ξ : ℝ) : 0 ≤ chi_r01 ξ :=
  bump_r01.nonneg' ξ

lemma chi_r01_le_one (ξ : ℝ) : chi_r01 ξ ≤ 1 :=
  bump_r01.le_one

lemma chi_r01_eq_one_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ T_r01) : chi_r01 ξ = 1 := by
  apply bump_r01.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, bump_r01] using hξ

lemma chi_r01_zero : chi_r01 0 = 1 :=
  chi_r01_eq_one_of_abs_le (by simp [T_r01_pos.le])

lemma chi_r01_eventuallyEq_one : chi_r01 =ᶠ[𝓝 (0 : ℝ)] 1 :=
  bump_r01.eventuallyEq_one

lemma deriv_chi_r01_zero : deriv chi_r01 0 = 0 := by
  rw [chi_r01_eventuallyEq_one.deriv_eq]
  exact deriv_const (0 : ℝ) (1 : ℝ)

lemma chi_r01_eq_zero_of_le_abs {ξ : ℝ} (hξ : T'_r01 ≤ |ξ|) : chi_r01 ξ = 0 := by
  apply bump_r01.zero_of_le_dist
  simpa [Real.dist_eq, bump_r01] using hξ

lemma chi_r01_pos_of_abs_lt {ξ : ℝ} (hξ : |ξ| < T'_r01) : 0 < chi_r01 ξ := by
  apply bump_r01.pos_of_mem_ball
  simpa [Metric.mem_ball, Real.dist_eq, bump_r01] using hξ

/-! ## 2. Smoothness of `Real.sinc`, Difference Symbols `λ_l(ξ)`, and Multipliers `B_l, M` -/

lemma analyticAt_sinc (x : ℝ) : AnalyticAt ℝ Real.sinc x := by
  rw [Real.sinc_eq_dslope]
  by_cases hx : x = 0
  · subst hx
    obtain ⟨p, hp⟩ := Real.analyticAt_sin (x := (0 : ℝ))
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hev : dslope Real.sin 0 =ᶠ[𝓝 x] fun y : ℝ => Real.sin y / y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [dslope_of_ne _ hy, slope_def_field, Real.sin_zero, sub_zero, sub_zero]
    have han : AnalyticAt ℝ (fun y : ℝ => Real.sin y / y) x :=
      (Real.analyticAt_sin (x := x)).div analyticAt_id hx
    exact han.congr hev.symm

lemma contDiff_sinc : ContDiff ℝ (⊤ : ℕ∞) Real.sinc :=
  by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (analyticAt_sinc x).contDiffAt

lemma sinc_half_pos_of_abs_lt_two_pi {ξ : ℝ} (hξ : |ξ| < 2 * Real.pi) :
    0 < Real.sinc (ξ / 2) := by
  by_cases h0 : ξ = 0
  · subst h0; simp [Real.sinc_zero]
  · have h2 : ξ / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
    rw [Real.sinc_of_ne_zero h2]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hlt0 : ξ / 2 < 0 := by linarith
      have hgt : -Real.pi < ξ / 2 := by
        have := (abs_lt.mp hξ).1; linarith
      have hsin_neg : Real.sin (ξ / 2) < 0 := by
        rw [← neg_neg (ξ / 2), Real.sin_neg]
        exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      exact div_pos_of_neg_of_neg hsin_neg hlt0
    · have hgt0 : 0 < ξ / 2 := by linarith
      have hlt_pi : ξ / 2 < Real.pi := by
        have := (abs_lt.mp hξ).2; linarith
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hgt0 hlt_pi) hgt0

/-- Difference symbol `λ_l(ξ) = 4 sin²((ξ + ε l ω) / 2)` (`R01` L28). -/
noncomputable def lambda_r01 (eps : ℝ) (l : ZMod 3) (ξ : ℝ) : ℝ :=
  4 * Real.sin ((ξ + eps * (l.val : ℝ) * ω) / 2) ^ 2

lemma lambda_r01_nonneg (eps : ℝ) (l : ZMod 3) (ξ : ℝ) : 0 ≤ lambda_r01 eps l ξ := by
  unfold lambda_r01; positivity

lemma contDiff_lambda_r01 (eps : ℝ) (l : ZMod 3) : ContDiff ℝ (⊤ : ℕ∞) (lambda_r01 eps l) := by
  unfold lambda_r01
  exact contDiff_const.mul
    ((Real.contDiff_sin.comp ((contDiff_id.add contDiff_const).div_const 2)).pow 2)

/-- Note: for `l : ZMod 3` with `l ≠ 0` and `eps = ±1`, `(eps * l.val * ω)` is `±ω` mod `2π`,
so `lambda_r01 eps l ξ = 4 sin²((ξ ± ω)/2) > 0` for all `|ξ| < ω`! -/
private lemma zmod3_val_zero : ((0 : ZMod 3).val : ℝ) = 0 := by
  exact_mod_cast (by decide : (0 : ZMod 3).val = 0)

private lemma zmod3_val_one : ((1 : ZMod 3).val : ℝ) = 1 := by
  exact_mod_cast (by decide : (1 : ZMod 3).val = 1)

private lemma zmod3_val_two : ((2 : ZMod 3).val : ℝ) = 2 := by
  exact_mod_cast (by decide : (2 : ZMod 3).val = 2)

private lemma zmod3_val_neg_one : ((-1 : ZMod 3).val : ℝ) = 2 := by
  exact_mod_cast (by decide : (-1 : ZMod 3).val = 2)

private lemma zmod3_val_neg_two : ((-(2 : ZMod 3)).val : ℝ) = 1 := by
  exact_mod_cast (by decide : (-(2 : ZMod 3)).val = 1)

lemma lambda_r01_pos_of_ne_zero {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {l : ZMod 3} (hl : l ≠ 0) {ξ : ℝ} (hξ : |ξ| < ω) :
    0 < lambda_r01 eps l ξ := by
  unfold lambda_r01
  have hω : ω = 2 * Real.pi / 3 := rfl
  have hξ_bounds := abs_lt.mp hξ
  have hsin_ne : Real.sin ((ξ + eps * (l.val : ℝ) * ω) / 2) ≠ 0 := by
    have hl_cases : l = 1 ∨ l = 2 := by
      revert l hl; decide
    rcases heps with rfl | rfl <;> rcases hl_cases with rfl | rfl
    · -- `eps = 1, l = 1`: `(ξ + ω)/2 ∈ (0, 2π/3) ⊂ (0, π)`
      rw [zmod3_val_one]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])).ne'
    · -- `eps = 1, l = 2`: `(ξ + 2ω)/2 = (ξ - ω)/2 + π`, `(ξ - ω)/2 ∈ (-2π/3, 0)`
      rw [zmod3_val_two, show (ξ + 1 * 2 * ω) / 2 = (ξ - ω) / 2 + Real.pi by rw [hω]; ring,
        Real.sin_add_pi]
      refine neg_ne_zero.mpr ?_
      rw [← neg_neg ((ξ - ω) / 2), Real.sin_neg]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])).ne'
    · -- `eps = -1, l = 1`: `(ξ - ω)/2 ∈ (-2π/3, 0)`
      rw [zmod3_val_one]
      rw [← neg_neg ((ξ + -1 * 1 * ω) / 2), Real.sin_neg]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])).ne'
    · -- `eps = -1, l = 2`: `(ξ - 2ω)/2 = (ξ + ω)/2 - π`
      rw [zmod3_val_two, show (ξ + -1 * 2 * ω) / 2 = (ξ + ω) / 2 - Real.pi by rw [hω]; ring,
        Real.sin_sub_pi]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])).ne'
  positivity

lemma lambda_r01_neg_index {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    (l : ZMod 3) (ξ : ℝ) :
    lambda_r01 eps (-l) (-ξ) = lambda_r01 eps l ξ := by
  unfold lambda_r01
  have hω : ω = 2 * Real.pi / 3 := rfl
  have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide
  rcases hl_cases with rfl | rfl | rfl
  · rw [neg_zero, zmod3_val_zero, mul_zero, zero_mul, add_zero, add_zero, neg_div,
      Real.sin_neg, neg_sq]
  · rw [zmod3_val_one, zmod3_val_neg_one]
    rcases heps with rfl | rfl
    · rw [show (-ξ + 1 * 2 * ω) / 2 = -((ξ + 1 * 1 * ω) / 2) + Real.pi by rw [hω]; ring,
        Real.sin_add_pi, Real.sin_neg, neg_neg]
    · rw [show (-ξ + -1 * 2 * ω) / 2 = -((ξ + -1 * 1 * ω) / 2) - Real.pi by rw [hω]; ring,
        Real.sin_sub_pi, Real.sin_neg, neg_neg]
  · rw [zmod3_val_two, zmod3_val_neg_two]
    rcases heps with rfl | rfl
    · rw [show (-ξ + 1 * 1 * ω) / 2 = -((ξ + 1 * 2 * ω) / 2) + Real.pi by rw [hω]; ring,
        Real.sin_add_pi, Real.sin_neg, neg_neg]
    · rw [show (-ξ + -1 * 1 * ω) / 2 = -((ξ + -1 * 2 * ω) / 2) - Real.pi by rw [hω]; ring,
        Real.sin_sub_pi, Real.sin_neg, neg_neg]

/-- Reflection symmetry `λ_j(ω t) = λ_{k'}(ω (1 - t))` when `j + k' = -ε (mod 3)` (`R01` L277). -/
lemma lambda_r01_reflect_one {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {j k' : ZMod 3} (hjk : j + k' = if eps = 1 then -1 else 1) (t : ℝ) :
    lambda_r01 eps j (ω * t) = lambda_r01 eps k' (ω * (1 - t)) := by
  unfold lambda_r01
  have hω : ω = 2 * Real.pi / 3 := rfl
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by clear hjk; revert j; decide
  rcases heps with rfl | rfl
  · simp only [↓reduceIte] at hjk
    rcases hj_cases with rfl | rfl | rfl
    · have hk : k' = 2 := by revert k' hjk; decide
      subst hk
      rw [zmod3_val_zero, zmod3_val_two,
        show (ω * (1 - t) + 1 * 2 * ω) / 2 = -((ω * t + 1 * 0 * ω) / 2) + Real.pi by
          rw [hω]; ring, Real.sin_add_pi, Real.sin_neg, neg_neg]
    · have hk : k' = 1 := by revert k' hjk; decide
      subst hk
      rw [zmod3_val_one,
        show (ω * (1 - t) + 1 * 1 * ω) / 2 = -((ω * t + 1 * 1 * ω) / 2) + Real.pi by
          rw [hω]; ring, Real.sin_add_pi, Real.sin_neg, neg_neg]
    · have hk : k' = 0 := by revert k' hjk; decide
      subst hk
      rw [zmod3_val_two, zmod3_val_zero,
        show (ω * (1 - t) + 1 * 0 * ω) / 2 = -((ω * t + 1 * 2 * ω) / 2) + Real.pi by
          rw [hω]; ring, Real.sin_add_pi, Real.sin_neg, neg_neg]
  · have hcond : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [hcond, ↓reduceIte] at hjk
    rcases hj_cases with rfl | rfl | rfl
    · have hk : k' = 1 := by revert k' hjk; decide
      subst hk
      rw [zmod3_val_zero, zmod3_val_one,
        show (ω * (1 - t) + -1 * 1 * ω) / 2 = -((ω * t + -1 * 0 * ω) / 2) by
          rw [hω]; ring, Real.sin_neg, neg_sq]
    · have hk : k' = 0 := by revert k' hjk; decide
      subst hk
      rw [zmod3_val_one, zmod3_val_zero,
        show (ω * (1 - t) + -1 * 0 * ω) / 2 = -((ω * t + -1 * 1 * ω) / 2) by
          rw [hω]; ring, Real.sin_neg, neg_sq]
    · have hk : k' = 2 := by revert k' hjk; decide
      subst hk
      rw [zmod3_val_two,
        show (ω * (1 - t) + -1 * 2 * ω) / 2 = -((ω * t + -1 * 2 * ω) / 2) - Real.pi by
          rw [hω]; ring, Real.sin_sub_pi, Real.sin_neg, neg_neg]

/-- Nonzero-mode Fourier multiplier `B_0 = 0`, `B_l(ξ) = χ(ξ) / λ_l(ξ)` for `l ≠ 0` (`R01` L59). -/
noncomputable def multB_r01 (eps : ℝ) (l : ZMod 3) (ξ : ℝ) : ℝ :=
  if l = 0 then 0 else if |ξ| < ω then chi_r01 ξ / lambda_r01 eps l ξ else 0

/-- Mean-mode Fourier multiplier `M(ξ) = ξ² χ(ξ) / λ_0(ξ) = χ(ξ) / sinc(ξ/2)²` (`R01` L60). -/
noncomputable def multM_r01 (ξ : ℝ) : ℝ :=
  if |ξ| < 2 * Real.pi then chi_r01 ξ / (Real.sinc (ξ / 2)) ^ 2 else 0

lemma multB_r01_eq_zero_of_le_abs (eps : ℝ) (l : ZMod 3) {ξ : ℝ} (hξ : T'_r01 ≤ |ξ|) :
    multB_r01 eps l ξ = 0 := by
  unfold multB_r01
  simp [chi_r01_eq_zero_of_le_abs hξ]

lemma multM_r01_eq_zero_of_le_abs {ξ : ℝ} (hξ : T'_r01 ≤ |ξ|) :
    multM_r01 ξ = 0 := by
  unfold multM_r01
  simp [chi_r01_eq_zero_of_le_abs hξ]

lemma contDiff_multB_r01 {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (l : ZMod 3) :
    ContDiff ℝ (⊤ : ℕ∞) (multB_r01 eps l) := by
  by_cases hl : l = 0
  · subst hl
    have hfn : multB_r01 eps 0 = fun _ => 0 := by ext ξ; simp [multB_r01]
    rw [hfn]; exact contDiff_const
  · rw [contDiff_iff_contDiffAt]
    intro ξ₀
    by_cases hlt : |ξ₀| < ω
    · have hopen : IsOpen { ξ : ℝ | |ξ| < ω } := isOpen_lt continuous_abs continuous_const
      have hev : multB_r01 eps l =ᶠ[𝓝 ξ₀] fun ξ => chi_r01 ξ / lambda_r01 eps l ξ := by
        filter_upwards [hopen.mem_nhds hlt] with ξ hξ
        simp [multB_r01, hl, hξ]
      have hpos := lambda_r01_pos_of_ne_zero heps hl hlt
      exact (contDiff_chi_r01.contDiffAt.div (contDiff_lambda_r01 eps l).contDiffAt
        hpos.ne').congr_of_eventuallyEq hev
    · have hgt : T'_r01 < |ξ₀| := lt_of_lt_of_le T'_r01_lt_omega (not_lt.mp hlt)
      have hopen : IsOpen { ξ : ℝ | T'_r01 < |ξ| } := isOpen_lt continuous_const continuous_abs
      have hev : multB_r01 eps l =ᶠ[𝓝 ξ₀] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with ξ hξ
        exact multB_r01_eq_zero_of_le_abs eps l (le_of_lt hξ)
      exact contDiffAt_const.congr_of_eventuallyEq hev

lemma contDiff_multM_r01 : ContDiff ℝ (⊤ : ℕ∞) multM_r01 := by
  rw [contDiff_iff_contDiffAt]
  intro ξ₀
  have hT'_lt : T'_r01 < 2 * Real.pi :=
    T'_r01_lt_omega.trans (by unfold ω; linarith [Real.pi_pos])
  by_cases hlt : |ξ₀| < 2 * Real.pi
  · have hopen : IsOpen { ξ : ℝ | |ξ| < 2 * Real.pi } :=
      isOpen_lt continuous_abs continuous_const
    have hev : multM_r01 =ᶠ[𝓝 ξ₀] fun ξ => chi_r01 ξ / (Real.sinc (ξ / 2)) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with ξ hξ
      simp [multM_r01, hξ]
    have hpos := sinc_half_pos_of_abs_lt_two_pi hlt
    have hden : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ => (Real.sinc (ξ / 2)) ^ 2) :=
      (contDiff_sinc.comp (contDiff_id.div_const 2)).pow 2
    exact (contDiff_chi_r01.contDiffAt.div hden.contDiffAt
      (pow_ne_zero 2 hpos.ne')).congr_of_eventuallyEq hev
  · have hgt : T'_r01 < |ξ₀| := lt_of_lt_of_le hT'_lt (not_lt.mp hlt)
    have hopen : IsOpen { ξ : ℝ | T'_r01 < |ξ| } := isOpen_lt continuous_const continuous_abs
    have hev : multM_r01 =ᶠ[𝓝 ξ₀] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with ξ hξ
      exact multM_r01_eq_zero_of_le_abs (le_of_lt hξ)
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma multB_r01_symm {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (l : ZMod 3) (ξ : ℝ) :
    multB_r01 eps (-l) (-ξ) = multB_r01 eps l ξ := by
  unfold multB_r01
  have hl0 : (-l = 0) ↔ (l = 0) := neg_eq_zero
  simp only [hl0, abs_neg, lambda_r01_neg_index heps l ξ, chi_r01_even]

lemma multM_r01_even (ξ : ℝ) : multM_r01 (-ξ) = multM_r01 ξ := by
  unfold multM_r01
  rw [abs_neg, chi_r01_even, neg_div, Real.sinc_neg]

lemma multM_r01_zero : multM_r01 0 = 1 := by
  unfold multM_r01
  have hlt0 : |(0 : ℝ)| < 2 * Real.pi := by rw [abs_zero]; exact Real.two_pi_pos
  simp only [hlt0, ↓reduceIte, chi_r01_zero, zero_div, Real.sinc_zero]
  norm_num

lemma deriv_multM_r01_zero : deriv multM_r01 0 = 0 := by
  have hd : DifferentiableAt ℝ multM_r01 0 :=
    (contDiff_multM_r01.differentiable (by decide)).differentiableAt
  have hd0 : HasDerivAt multM_r01 (deriv multM_r01 0) (-(0 : ℝ)) := by
    simpa only [neg_zero] using hd.hasDerivAt
  have h1 : HasDerivAt (fun ξ => multM_r01 (-ξ)) (-deriv multM_r01 0) 0 := by
    rw [show -deriv multM_r01 0 = deriv multM_r01 0 * -1 by ring]
    exact hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have h2 : HasDerivAt (fun ξ => multM_r01 (-ξ)) (deriv multM_r01 0) 0 := by
    simpa only [multM_r01_even] using hd.hasDerivAt
  have heq := h1.unique h2
  linarith

lemma lambda0_mul_multM_r01 (eps : ℝ) (ξ : ℝ) :
    lambda_r01 eps 0 ξ * multM_r01 ξ = ξ ^ 2 * chi_r01 ξ := by
  have hT'_lt : T'_r01 < 2 * Real.pi :=
    T'_r01_lt_omega.trans (by unfold ω; linarith [Real.pi_pos])
  by_cases hlt : |ξ| < 2 * Real.pi
  · unfold lambda_r01 multM_r01
    simp only [zmod3_val_zero, mul_zero, zero_mul, add_zero, hlt, ↓reduceIte]
    by_cases hξ0 : ξ = 0
    · subst hξ0; simp
    · have h2 : ξ / 2 ≠ 0 := div_ne_zero hξ0 two_ne_zero
      have hsinc_ne : Real.sinc (ξ / 2) ≠ 0 := (sinc_half_pos_of_abs_lt_two_pi hlt).ne'
      have hsin_eq : Real.sin (ξ / 2) = (ξ / 2) * Real.sinc (ξ / 2) := by
        rw [Real.sinc_of_ne_zero h2]; field_simp [h2]
      rw [hsin_eq]
      field_simp [hsinc_ne]
      ring
  · have hχ0 : chi_r01 ξ = 0 :=
      chi_r01_eq_zero_of_le_abs (le_trans (le_of_lt hT'_lt) (not_lt.mp hlt))
    unfold multM_r01
    simp [hlt, hχ0]

lemma lambda_mul_multB_r01 {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {l : ZMod 3} (hl : l ≠ 0) (ξ : ℝ) :
    lambda_r01 eps l ξ * multB_r01 eps l ξ = chi_r01 ξ := by
  by_cases hlt : |ξ| < ω
  · have hpos := lambda_r01_pos_of_ne_zero heps hl hlt
    unfold multB_r01
    simp only [hl, ↓reduceIte, hlt]
    exact mul_div_cancel₀ _ hpos.ne'
  · have hχ0 : chi_r01 ξ = 0 :=
      chi_r01_eq_zero_of_le_abs (le_trans (le_of_lt T'_r01_lt_omega) (not_lt.mp hlt))
    unfold multB_r01
    simp [hl, hlt, hχ0]

lemma multB_r01_zero_val {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (l : ZMod 3) :
    multB_r01 eps l 0 = if l = 0 then 0 else 1 / 3 := by
  by_cases hl : l = 0
  · subst hl; simp [multB_r01]
  · unfold multB_r01
    simp only [hl, ↓reduceIte, abs_zero, omega_pos, chi_r01_zero]
    have hlam : lambda_r01 eps l 0 = 3 := by
      unfold lambda_r01
      have hω : ω = 2 * Real.pi / 3 := rfl
      have hl_cases : l = 1 ∨ l = 2 := by revert l hl; decide
      have hsin_pi3 : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
        rw [Real.sin_pi_div_three]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
      rcases heps with rfl | rfl <;> rcases hl_cases with rfl | rfl
      · rw [zmod3_val_one, show (0 + 1 * 1 * ω) / 2 = Real.pi / 3 by rw [hω]; ring, hsin_pi3]; norm_num
      · rw [zmod3_val_two, show (0 + 1 * 2 * ω) / 2 = Real.pi - Real.pi / 3 by rw [hω]; ring,
          Real.sin_pi_sub, hsin_pi3]; norm_num
      · rw [zmod3_val_one, show (0 + -1 * 1 * ω) / 2 = -(Real.pi / 3) by rw [hω]; ring,
          Real.sin_neg, neg_sq, hsin_pi3]; norm_num
      · rw [zmod3_val_two, show (0 + -1 * 2 * ω) / 2 = -(Real.pi - Real.pi / 3) by rw [hω]; ring,
          Real.sin_neg, neg_sq, Real.sin_pi_sub, hsin_pi3]; norm_num
    rw [hlam]

lemma deriv_multB_r01_one_zero {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    deriv (multB_r01 eps 1) 0 = -eps / (3 * Real.sqrt 3) := by
  have hl1 : (1 : ZMod 3) ≠ 0 := by decide
  have hopen : IsOpen { ξ : ℝ | |ξ| < T_r01 } := isOpen_lt continuous_abs continuous_const
  have hev : multB_r01 eps 1 =ᶠ[𝓝 (0 : ℝ)] fun ξ => (lambda_r01 eps 1 ξ)⁻¹ := by
    filter_upwards [hopen.mem_nhds (by simp [T_r01_pos])] with ξ hξ
    have hlt_ω : |ξ| < ω := lt_trans hξ (lt_trans T_r01_lt_T'_r01 T'_r01_lt_omega)
    unfold multB_r01
    simp only [hl1, ↓reduceIte, hlt_ω, chi_r01_eq_one_of_abs_le (le_of_lt hξ), one_div]
  rw [hev.deriv_eq]
  have hω : ω = 2 * Real.pi / 3 := rfl
  have hd_lam : HasDerivAt (lambda_r01 eps 1) (eps * Real.sqrt 3) 0 := by
    unfold lambda_r01
    rw [zmod3_val_one]
    have h_arg : HasDerivAt (fun ξ : ℝ => (ξ + eps * 1 * ω) / 2) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).add_const (eps * 1 * ω)).div_const 2
    have h_sin := (Real.hasDerivAt_sin ((0 + eps * 1 * ω) / 2)).comp (0 : ℝ) h_arg
    have h_pow : HasDerivAt (fun ξ : ℝ => 4 * Real.sin ((ξ + eps * 1 * ω) / 2) ^ 2)
        (4 * (↑(2 : ℕ) * Real.sin ((0 + eps * 1 * ω) / 2) ^ (2 - 1) *
          (Real.cos ((0 + eps * 1 * ω) / 2) * (1 / 2)))) 0 :=
      (h_sin.pow 2).const_mul 4
    refine h_pow.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rcases heps with rfl | rfl
    · rw [show (0 + 1 * 1 * ω) / 2 = Real.pi / 3 by rw [hω]; ring,
        Real.sin_pi_div_three, Real.cos_pi_div_three]
      ring
    · rw [show (0 + -1 * 1 * ω) / 2 = -(Real.pi / 3) by rw [hω]; ring,
        Real.sin_neg, Real.cos_neg, Real.sin_pi_div_three, Real.cos_pi_div_three]
      ring
  have hlam0 : lambda_r01 eps 1 0 = 3 := by
    have hm := multB_r01_zero_val heps 1
    simp only [hl1, ↓reduceIte] at hm
    unfold multB_r01 at hm
    simp only [hl1, ↓reduceIte, abs_zero, omega_pos, chi_r01_zero] at hm
    have hne : lambda_r01 eps 1 0 ≠ 0 :=
      (lambda_r01_pos_of_ne_zero heps hl1 (by simp [omega_pos])).ne'
    have := (div_eq_div_iff hne (by norm_num : (3 : ℝ) ≠ 0)).mp hm
    linarith
  have hd_inv : HasDerivAt (fun ξ => (lambda_r01 eps 1 ξ)⁻¹)
      (-(eps * Real.sqrt 3) / lambda_r01 eps 1 0 ^ 2) 0 :=
    hd_lam.inv (by rw [hlam0]; norm_num)
  rw [hd_inv.deriv, hlam0]
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs3_ne]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! ## 3. Rapidly Decaying Inverse Fourier Kernels `kernelOfMult` (`R01` Part 1) -/

/-- Inverse Fourier kernel `K_ψ(s) = (2π)⁻¹ ∫_{-T'}^{T'} ψ(ξ) e^{i s ξ} dξ` for a multiplier `ψ`
supported in `[-T'_r01, T'_r01]` (`R01` L52, L62). -/
noncomputable def kernelOfMult (ψ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ ξ in (-T'_r01)..T'_r01, ψ ξ * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))

lemma kernelOfMult_continuous {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    Continuous (kernelOfMult ψ) := by
  unfold kernelOfMult
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]
  intro s₀
  have hK : IsCompact (Icc (-T'_r01) T'_r01) := isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  have hint_B : Integrable (fun _ : ℝ => B) (volume.restrict (Ioc (-T'_r01) T'_r01)) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ => B)
      (Icc (-T'_r01) T'_r01)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hconv :
      Tendsto
        (fun s : ℝ => ∫ ξ in Ioc (-T'_r01) T'_r01,
          ψ ξ * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)))
        (𝓝 s₀)
        (𝓝 (∫ ξ in Ioc (-T'_r01) T'_r01,
          ψ ξ * Complex.exp (Complex.I * (s₀ : ℂ) * (ξ : ℂ)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ hint_B ?_
    · exact Eventually.of_forall fun s =>
        ((hψ.mul (Complex.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))).continuousOn.mono
            Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact Eventually.of_forall fun s =>
        ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ => by
          rw [norm_mul, show Complex.I * (s : ℂ) * (ξ : ℂ) =
              ((s * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hB ξ (Ioc_subset_Icc_self hξ)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun ξ _ =>
        (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).continuousAt
  have heq_fn :
      (fun s : ℝ => ∫ ξ in Ioc (-T'_r01) T'_r01,
          ψ ξ * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))) =
        (fun s : ℝ => ∫ ξ in (-T'_r01)..T'_r01,
          ψ ξ * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))) := by
    ext s
    rw [intervalIntegral.integral_of_le (by linarith [T'_r01_pos])]
  rw [← heq_fn]
  exact hconv

/-- Rapid polynomial decay `(1 + |s|)^m ‖K_ψ(s)‖ ≤ C_m` for any `C^∞` multiplier supported in
`(-T'_r01, T'_r01)` via iterated integration by parts on `[-T'_r01, T'_r01]`. -/
lemma kernelOfMult_rapid_decay {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ ξ : ℝ, T'_r01 ≤ |ξ| → ψ ξ = 0) (m : ℕ) :
    ∃ C_m : ℝ, 0 ≤ C_m ∧ ∀ s : ℝ, (1 + |s|) ^ m * ‖kernelOfMult ψ s‖ ≤ C_m := by
  -- Iterated derivatives of `ψ` also vanish on `{ξ | T'_r01 ≤ |ξ|}`:
  have hiter_zero : ∀ (k : ℕ) (ξ : ℝ), T'_r01 < |ξ| → iteratedDeriv k ψ ξ = 0 := by
    intro k ξ hξ
    have hopen : IsOpen { y : ℝ | T'_r01 < |y| } := isOpen_lt continuous_const continuous_abs
    have hev : ψ =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hξ] with y hy
      exact hsupp y (le_of_lt hy)
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> rfl
  have hiter_bdry : ∀ k : ℕ,
      iteratedDeriv k ψ T'_r01 = 0 ∧ iteratedDeriv k ψ (-T'_r01) = 0 := by
    intro k
    have hcont_k : Continuous (iteratedDeriv k ψ) :=
      hψ.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)
    constructor
    · have hseq : Tendsto (fun n : ℕ => T'_r01 + 1 / ((n : ℝ) + 1)) atTop (𝓝 T'_r01) := by
        have h0 := (tendsto_const_nhds (x := T'_r01)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rwa [add_zero] at h0
      have hzero_seq : ∀ n : ℕ, iteratedDeriv k ψ (T'_r01 + 1 / ((n : ℝ) + 1)) = 0 := by
        intro n
        apply hiter_zero k
        have hpos : 0 < T'_r01 + 1 / ((n : ℝ) + 1) := by
          linarith [T'_r01_pos, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        rw [abs_of_pos hpos]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have ht := (hcont_k.tendsto T'_r01).comp hseq
      have hcomp : iteratedDeriv k ψ ∘ (fun n : ℕ => T'_r01 + 1 / ((n : ℝ) + 1)) = fun _ => 0 :=
        funext hzero_seq
      rw [hcomp] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    · have hseq : Tendsto (fun n : ℕ => -T'_r01 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-T'_r01)) := by
        have h0 := (tendsto_const_nhds (x := -T'_r01)).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rwa [sub_zero] at h0
      have hzero_seq : ∀ n : ℕ, iteratedDeriv k ψ (-T'_r01 - 1 / ((n : ℝ) + 1)) = 0 := by
        intro n
        apply hiter_zero k
        have hneg : -T'_r01 - 1 / ((n : ℝ) + 1) < 0 := by
          linarith [T'_r01_pos, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        rw [abs_of_neg hneg]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have ht := (hcont_k.tendsto (-T'_r01)).comp hseq
      have hcomp : iteratedDeriv k ψ ∘ (fun n : ℕ => -T'_r01 - 1 / ((n : ℝ) + 1)) = fun _ => 0 :=
        funext hzero_seq
      rw [hcomp] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
  -- Integration by parts `k` times:
  have hibp : ∀ (k : ℕ) (s : ℝ),
      (Complex.I * (s : ℂ)) ^ k * kernelOfMult ψ s =
        (-1 : ℂ) ^ k * kernelOfMult (iteratedDeriv k ψ) s := by
    intro k
    induction k with
    | zero => intro s; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro s
      rw [pow_succ, mul_comm ((Complex.I * (s : ℂ)) ^ k), mul_assoc, ih s,
        show (Complex.I * (s : ℂ)) * ((-1 : ℂ) ^ k * kernelOfMult (iteratedDeriv k ψ) s) =
          (-1 : ℂ) ^ k * ((Complex.I * (s : ℂ)) * kernelOfMult (iteratedDeriv k ψ) s) by ring]
      unfold kernelOfMult
      rw [← mul_assoc (Complex.I * (s : ℂ)),
        mul_comm (Complex.I * (s : ℂ)) (2 * Real.pi : ℂ)⁻¹, mul_assoc (2 * Real.pi : ℂ)⁻¹,
        ← intervalIntegral.integral_const_mul]
      have hu : ∀ x ∈ uIcc (-T'_r01) T'_r01,
          HasDerivAt (iteratedDeriv k ψ) (iteratedDeriv (k + 1) ψ x) x := by
        intro x _
        rw [iteratedDeriv_succ]
        exact (hψ.differentiable_iteratedDeriv k
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))).differentiableAt.hasDerivAt
      have hv : ∀ x ∈ uIcc (-T'_r01) T'_r01,
          HasDerivAt (fun ξ : ℝ => Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)))
            (Complex.I * (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun ξ : ℝ => Complex.I * (s : ℂ) * (ξ : ℂ))
            (Complex.I * (s : ℂ)) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (s : ℂ))
        simpa [mul_comm] using h1.cexp
      have hu_int : IntervalIntegrable (iteratedDeriv (k + 1) ψ) volume (-T'_r01) T'_r01 :=
        (hψ.continuous_iteratedDeriv (k + 1) (WithTop.coe_le_coe.mpr le_top)).intervalIntegrable _ _
      have hv_int : IntervalIntegrable
          (fun ξ : ℝ => Complex.I * (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)))
          volume (-T'_r01) T'_r01 :=
        (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))).intervalIntegrable _ _
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
      have hsimp_int :
          (∫ x in (-T'_r01)..T'_r01,
              Complex.I * (s : ℂ) *
                (iteratedDeriv k ψ x * Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)))) =
            ∫ x in (-T'_r01)..T'_r01,
              iteratedDeriv k ψ x *
                (Complex.I * (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))) :=
        intervalIntegral.integral_congr fun x _ => by ring
      rw [hsimp_int, hparts, (hiter_bdry k).1, (hiter_bdry k).2, zero_mul, zero_mul,
        sub_zero, zero_sub, pow_succ]
      ring
  -- Bound `‖kernelOfMult (iteratedDeriv k ψ) s‖` uniformly in `s`:
  have hbound_k : ∀ k : ℕ, ∃ B_k : ℝ, 0 ≤ B_k ∧ ∀ s : ℝ,
      ‖kernelOfMult (iteratedDeriv k ψ) s‖ ≤ B_k := by
    intro k
    have hT'_pos : 0 < T'_r01 := T'_r01_pos
    have hc : Continuous (iteratedDeriv k ψ) :=
      hψ.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨M_k, hM_k⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-T'_r01) T'_r01) hc.continuousOn
    have hM_nn : 0 ≤ M_k := (norm_nonneg _).trans (hM_k 0 ⟨by linarith [hT'_pos], hT'_pos.le⟩)
    refine ⟨(2 * Real.pi)⁻¹ * (M_k * (2 * T'_r01)), by positivity, fun s => ?_⟩
    unfold kernelOfMult
    rw [norm_mul, norm_inv, Complex.norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Complex.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T'_r01) (b := T'_r01) (C := M_k)
      (f := fun ξ : ℝ => iteratedDeriv k ψ ξ * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)))
      fun ξ hξ => by
        rw [uIoc_of_le (by linarith [T'_r01_pos])] at hξ
        rw [norm_mul, show Complex.I * (s : ℂ) * (ξ : ℂ) =
            ((s * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hM_k ξ (Ioc_subset_Icc_self hξ)
    refine hle.trans_eq ?_
    rw [abs_of_pos (by linarith [T'_r01_pos] : 0 < T'_r01 - -T'_r01)]
    ring
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := hbound_k 0
  obtain ⟨B_m, hBm_nn, hBm⟩ := hbound_k m
  refine ⟨(2 : ℝ) ^ m * (B₀ + B_m), by positivity, fun s => ?_⟩
  by_cases hs1 : |s| ≤ 1
  · have h1s : (1 + |s|) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    calc
      (1 + |s|) ^ m * ‖kernelOfMult ψ s‖
        ≤ (2 : ℝ) ^ m * B₀ := mul_le_mul h1s (hB₀ s) (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ m * (B₀ + B_m) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hBm_nn) (by positivity)
  · have hs_gt1 : 1 < |s| := not_le.mp hs1
    have h1s : (1 + |s|) ^ m ≤ (2 : ℝ) ^ m * |s| ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    have hsm_norm : |s| ^ m * ‖kernelOfMult ψ s‖ ≤ B_m := by
      have hnorm_eq := congrArg norm (hibp m s)
      simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_neg, norm_one, one_pow] at hnorm_eq
      rw [hnorm_eq]
      exact hBm s
    calc
      (1 + |s|) ^ m * ‖kernelOfMult ψ s‖
        ≤ (2 : ℝ) ^ m * (|s| ^ m * ‖kernelOfMult ψ s‖) := by
          calc
            (1 + |s|) ^ m * ‖kernelOfMult ψ s‖
              ≤ ((2 : ℝ) ^ m * |s| ^ m) * ‖kernelOfMult ψ s‖ :=
                mul_le_mul_of_nonneg_right h1s (norm_nonneg _)
            _ = _ := by ring
      _ ≤ (2 : ℝ) ^ m * B_m := mul_le_mul_of_nonneg_left hsm_norm (by positivity)
      _ ≤ (2 : ℝ) ^ m * (B₀ + B_m) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB₀_nn) (by positivity)

/-- Fourier inversion for `kernelOfMult`: for any `C^∞` multiplier `ψ` supported in
`(-T'_r01, T'_r01)`, `∫ s : ℝ, K_ψ(s) e^{-i s ξ} ds = ψ(ξ)` (`R01` L52, L62). -/
lemma integral_kernelOfMult_fourier {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ ξ : ℝ, T'_r01 ≤ |ξ| → ψ ξ = 0) (ξ : ℝ) :
    (∫ s : ℝ, kernelOfMult ψ s * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))) = ψ ξ := by
  -- Express `kernelOfMult ψ` via Mathlib's `𝓕⁻ (fun ν => ψ (2π ν))`:
  let φ : ℝ → ℂ := fun ν => ψ (2 * Real.pi * ν)
  have hφ_cont : Continuous φ := hψ.continuous.comp (continuous_const.mul continuous_id)
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-1 : ℝ) 1) isCompact_Icc ?_
    intro ν hν
    rw [Function.mem_support] at hν
    by_contra hnot
    apply hν
    apply hsupp
    have hgt1 : 1 < |ν| := by
      rw [mem_Icc, ← abs_le] at hnot
      exact not_le.mp hnot
    have hT'_lt : T'_r01 < 2 * Real.pi :=
      T'_r01_lt_omega.trans (by unfold ω; linarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  -- Relate `kernelOfMult ψ s` to `𝓕⁻ φ s`:
  have hK_eq_finv : ∀ s : ℝ, kernelOfMult ψ s = (𝓕⁻ φ) s := by
    intro s
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    unfold kernelOfMult
    have hT'_pos : 0 < T'_r01 := T'_r01_pos
    have hchg := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => ψ u * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)))
      (a := -(T'_r01 / (2 * Real.pi))) (b := T'_r01 / (2 * Real.pi))
      Real.two_pi_pos.ne'
    rw [Complex.real_smul] at hchg
    push_cast at hchg
    have hba1 : (2 * Real.pi) * -(T'_r01 / (2 * Real.pi)) = -T'_r01 := by
      field_simp [Real.two_pi_pos.ne']
    have hba2 : (2 * Real.pi) * (T'_r01 / (2 * Real.pi)) = T'_r01 := by
      field_simp [Real.two_pi_pos.ne']
    rw [hba1, hba2] at hchg
    rw [← hchg, intervalIntegral.integral_of_le (by linarith [div_pos hT'_pos Real.two_pi_pos])]
    have hfull :
        (∫ ν : ℝ, Complex.exp (((-2 * Real.pi * ν * (-s) : ℝ) : ℂ) * Complex.I) • φ ν) =
          ∫ ν in Ioc (-(T'_r01 / (2 * Real.pi))) (T'_r01 / (2 * Real.pi)),
            ψ (2 * Real.pi * ν) * Complex.exp (Complex.I * (s : ℂ) * (2 * (Real.pi : ℂ) * (ν : ℂ))) := by
      have hsub : Function.support
          (fun ν : ℝ =>
            Complex.exp (((-2 * Real.pi * ν * (-s) : ℝ) : ℂ) * Complex.I) • φ ν) ⊆
            Ioc (-(T'_r01 / (2 * Real.pi))) (T'_r01 / (2 * Real.pi)) := by
        intro ν hν
        rw [Function.mem_support] at hν
        have hψ_ne : ψ (2 * Real.pi * ν) ≠ 0 := fun h0 => hν (by simp [φ, h0])
        have habs_lt : |2 * Real.pi * ν| < T'_r01 := by
          by_contra hge
          exact hψ_ne (hsupp _ (not_lt.mp hge))
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at habs_lt
        have hlt_div : |ν| < T'_r01 / (2 * Real.pi) :=
          (lt_div_iff₀' Real.two_pi_pos).mpr habs_lt
        exact ⟨by linarith [(abs_lt.mp hlt_div).1], (abs_lt.mp hlt_div).2.le⟩
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun ν hν => Function.notMem_support.mp fun hm => hν (hsub hm))]
      refine setIntegral_congr_fun measurableSet_Ioc fun ν _ => ?_
      dsimp [φ]
      rw [mul_comm]
      congr 2
      push_cast; ring
    rw [hfull]
  -- `kernelOfMult ψ` is integrable by `kernelOfMult_rapid_decay` at `m = 2`:
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := kernelOfMult_rapid_decay hψ hsupp 2
  have hK_int : Integrable (kernelOfMult ψ) volume := by
    have hdom : Integrable (fun s : ℝ => C₂ * (1 + s ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul C₂
    refine hdom.mono' (kernelOfMult_continuous hψ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    have h1 : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by
      nlinarith [abs_nonneg s, sq_abs s]
    have h2 : (1 + s ^ 2) * ‖kernelOfMult ψ s‖ ≤ C₂ :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hC₂ s)
    rw [show C₂ * (1 + s ^ 2)⁻¹ = C₂ / (1 + s ^ 2) by ring]
    exact (le_div_iff₀' (by positivity : 0 < 1 + s ^ 2)).mpr h2
  have hfinv_int : Integrable (𝓕⁻ φ) volume := hK_int.congr (Eventually.of_forall hK_eq_finv)
  have hfour_int : Integrable (𝓕 φ) volume :=
    hfinv_int.comp_neg.congr (Eventually.of_forall fun s => by
      simpa only [neg_neg] using Real.fourierInv_eq_fourier_neg φ (-s))
  have hinv := hφ_cont.fourier_fourierInv_eq hφ_int hfour_int
  have hval := congrFun hinv (ξ / (2 * Real.pi))
  dsimp [φ] at hval
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hval
  rw [← hval, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [hK_eq_finv s, smul_eq_mul, mul_comm]
  congr 2
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [h2pi_ne]

/-- Pointwise mode-`l` difference identity for `kernelOfMult (multB_r01 eps l)`:
`e^{i ε l ω} K_{B_l}(s + 1) - 2 K_{B_l}(s) + e^{-i ε l ω} K_{B_l}(s - 1) = - K_χ(s)`
for `l ≠ 0` and `eps ∈ {1, -1}` (`R01` L68–70). -/
lemma kernelOfMult_multB_diff {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    {l : ZMod 3} (hl : l ≠ 0) (s : ℝ) :
    let θ : ℂ := Complex.exp (Complex.I * (eps : ℂ) * (l.val : ℂ) * (ω : ℂ))
    let K_B := kernelOfMult (fun ξ => (multB_r01 eps l ξ : ℂ))
    let K_χ := kernelOfMult (fun ξ => (chi_r01 ξ : ℂ))
    θ * K_B (s + 1) - 2 * K_B s + θ⁻¹ * K_B (s - 1) = -K_χ s := by
  intro θ K_B K_χ
  dsimp [K_B, K_χ, kernelOfMult]
  have hint1 : IntervalIntegrable
      (fun ξ : ℝ => (multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * ((s + 1 : ℝ) : ℂ) * (ξ : ℂ)))
      volume (-T'_r01) T'_r01 :=
    (((Complex.continuous_ofReal.comp (contDiff_multB_r01 heps l).continuous).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)))).intervalIntegrable _ _
  have hint0 : IntervalIntegrable
      (fun ξ : ℝ => (multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)))
      volume (-T'_r01) T'_r01 :=
    (((Complex.continuous_ofReal.comp (contDiff_multB_r01 heps l).continuous).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)))).intervalIntegrable _ _
  have hintm1 : IntervalIntegrable
      (fun ξ : ℝ => (multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (ξ : ℂ)))
      volume (-T'_r01) T'_r01 :=
    (((Complex.continuous_ofReal.comp (contDiff_multB_r01 heps l).continuous).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)))).intervalIntegrable _ _
  have hcomb :
      θ * ((2 * Real.pi : ℂ)⁻¹ * ∫ ξ in (-T'_r01)..T'_r01,
          (multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * ((s + 1 : ℝ) : ℂ) * (ξ : ℂ))) -
        2 * ((2 * Real.pi : ℂ)⁻¹ * ∫ ξ in (-T'_r01)..T'_r01,
          (multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))) +
        θ⁻¹ * ((2 * Real.pi : ℂ)⁻¹ * ∫ ξ in (-T'_r01)..T'_r01,
          (multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (ξ : ℂ))) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ξ in (-T'_r01)..T'_r01,
        (θ * ((multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * ((s + 1 : ℝ) : ℂ) * (ξ : ℂ))) -
          2 * ((multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))) +
          θ⁻¹ * ((multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (ξ : ℂ)))) := by
    rw [intervalIntegral.integral_add (hint1.const_mul θ |>.sub (hint0.const_mul 2))
        (hintm1.const_mul θ⁻¹),
      intervalIntegral.integral_sub (hint1.const_mul θ) (hint0.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  rw [hcomb, ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  set α : ℝ := ξ + eps * (l.val : ℝ) * ω
  have hθ_pos : θ * Complex.exp (Complex.I * ((s + 1 : ℝ) : ℂ) * (ξ : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)) := by
    dsimp [θ, α]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hθ_neg : θ⁻¹ * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (ξ : ℂ)) =
      Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)) := by
    dsimp [θ, α]
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hsym :
      Complex.exp (Complex.I * (α : ℂ)) - 2 + Complex.exp (-Complex.I * (α : ℂ)) =
        -((lambda_r01 eps l ξ : ℝ) : ℂ) := by
    unfold lambda_r01
    have h1 : Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (-Complex.I * (α : ℂ)) =
        2 * (Real.cos α : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have harg1 : (α : ℂ) * Complex.I = Complex.I * (α : ℂ) := mul_comm _ _
      have harg2 : -(α : ℂ) * Complex.I = -Complex.I * (α : ℂ) := by ring
      rw [harg1, harg2]; ring
    have hcos_double : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
      have := Real.cos_two_mul' (α / 2)
      rw [show 2 * (α / 2) = α by ring] at this
      have hpyth := Real.sin_sq_add_cos_sq (α / 2)
      linarith
    calc
      Complex.exp (Complex.I * (α : ℂ)) - 2 + Complex.exp (-Complex.I * (α : ℂ))
        = (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (-Complex.I * (α : ℂ))) - 2 := by ring
      _ = 2 * (Real.cos α : ℂ) - 2 := by rw [h1]
      _ = -(((2 * (1 - Real.cos α) : ℝ) : ℂ)) := by push_cast; ring
      _ = -(((4 * Real.sin ((ξ + eps * (l.val : ℝ) * ω) / 2) ^ 2 : ℝ) : ℂ)) := by
          rw [hcos_double]; dsimp [α]; push_cast; ring
  have hfactor :
      θ * ((multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * ((s + 1 : ℝ) : ℂ) * (ξ : ℂ))) -
        2 * ((multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))) +
        θ⁻¹ * ((multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (ξ : ℂ))) =
      (Complex.exp (Complex.I * (α : ℂ)) - 2 + Complex.exp (-Complex.I * (α : ℂ))) *
        (multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ)) := by
    calc
      _ = (multB_r01 eps l ξ : ℂ) * (θ * Complex.exp (Complex.I * ((s + 1 : ℝ) : ℂ) * (ξ : ℂ))) -
            2 * ((multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (ξ : ℂ))) +
            (multB_r01 eps l ξ : ℂ) * (θ⁻¹ * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (ξ : ℂ))) := by
          ring
      _ = _ := by rw [hθ_pos, hθ_neg]; ring
  rw [hfactor, hsym, neg_mul, neg_mul, ← Complex.ofReal_mul,
    lambda_mul_multB_r01 heps hl ξ]

/-! ## 4. Part 6 Cutoff-Removal Volterra Transformation (`R01` L171, L268–278) -/

/-- Weighted cutoff Volterra kernel `ℋ_l(ξ) = (ξ χ(ξ) / λ_l(ξ)) R_l(ξ)` on `(0, T'_r01]` (`R01` (9)). -/
noncomputable def cutoffKernelH (eps : ℝ) (R : ZMod 3 → ℝ → ℝ) (l : ZMod 3) (ξ : ℝ) : ℝ :=
  if 0 < ξ ∧ ξ ≤ T'_r01 then
    (ξ * chi_r01 ξ / lambda_r01 eps l ξ) * R l ξ
  else 0

/-- Bundled solution `(R_0, R_1, R_2)` of the limiting cutoff Volterra system `(9)` of `R01` Part 3
with the initial Gamma asymptotics of `R01` L157–170. -/
structure CutoffVolterraData (eps : ℝ) where
  R : ZMod 3 → ℝ → ℝ
  cont : ∀ l : ZMod 3, ContinuousOn (R l) (Ioc 0 ω)
  eq_conv : ∀ l : ZMod 3, ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω →
    ξ * R l ξ = ∑ j : ZMod 3, ∫ s in Ioo 0 ξ, cutoffKernelH eps R j s * R (l - j) (ξ - s)
  asymp0 : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω →
    |R 0 ξ / ((2 / 3 : ℝ) * ξ) - 1| ≤ M₀ * ξ ^ ((4 : ℝ) / 3)
  asymp1 : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω →
    |R 1 ξ / ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * ξ ^ (-(1 : ℝ) / 3)) - 1| ≤
      M₁ * ξ ^ ((4 : ℝ) / 3)
  asymp2 : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω →
    |R 2 ξ / ((4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ξ ^ ((1 : ℝ) / 3)) -
      (1 - eps * ξ / (2 * Real.sqrt 3))| ≤ M₂ * ξ ^ ((4 : ℝ) / 3)

namespace CutoffVolterraData

/-- Limiting endpoint formula `D_ε = (ω²)⁻¹ ∑_{j+k'=-ε} ∫_0^ω ℋ_j(x) (1 - χ(ω - x)) R_{k'}(ω - x) dx`
(`R01` (11), (13), L273–275). -/
noncomputable def endpointD {eps : ℝ} (C : CutoffVolterraData eps) : ℝ :=
  let l_end : ZMod 3 := if eps = 1 then -1 else 1
  (ω ^ 2)⁻¹ * ∑ j : ZMod 3,
    ∫ x in Ioo 0 ω, cutoffKernelH eps C.R j x * (1 - chi_r01 (ω - x)) * C.R (l_end - j) (ω - x)

/-- Continuous extension of `cutoffKernelH eps C.R l` to `[0, ω]` (`2/3` at `0` for `l = 0`,
`0` at `0` for `l ≠ 0`). -/
noncomputable def cutoffKernelExt {eps : ℝ} (C : CutoffVolterraData eps) (l : ZMod 3) (ξ : ℝ) : ℝ :=
  if ξ = 0 then (if l = 0 then (2 / 3 : ℝ) else 0)
  else cutoffKernelH eps C.R l ξ

lemma cutoffKernelExt_eq_of_ne_zero {eps : ℝ} (C : CutoffVolterraData eps) (l : ZMod 3)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    C.cutoffKernelExt l ξ = cutoffKernelH eps C.R l ξ := by
  simp [cutoffKernelExt, hξ]

lemma R_bound_near_zero {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (C : CutoffVolterraData eps) :
    ∃ (B_R : ℝ) (δ₀ : ℝ), 0 < B_R ∧ 0 < δ₀ ∧ δ₀ ≤ T_r01 ∧
      (∀ l : ZMod 3, ∀ ξ : ℝ, 0 < ξ → ξ ≤ δ₀ → 0 < C.R l ξ) ∧
      (∀ l : ZMod 3, ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω → |C.R l ξ| ≤ B_R * ξ ^ (-(1 : ℝ) / 3)) := by
  obtain ⟨M₀, hM₀_nn, h0⟩ := C.asymp0
  obtain ⟨M₁, hM₁_nn, h1⟩ := C.asymp1
  obtain ⟨M₂, hM₂_nn, h2⟩ := C.asymp2
  have hω_pos : 0 < ω := omega_pos
  have heps_abs : |eps| = 1 := by rcases heps with rfl | rfl <;> simp
  let M_max : ℝ := max 1 (max M₀ (max M₁ M₂))
  have hM_pos : 0 < M_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Choose `δ₀ ≤ min T_r01 (min 1 ((4 * M_max)⁻¹))` so `M_max * δ₀^{4/3} ≤ 1/4` and `δ₀ / (2 √3) ≤ 1/2`:
  let δ₀ : ℝ := min T_r01 (min 1 ((4 * M_max)⁻¹))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min T_r01_pos (lt_min zero_lt_one ?_)
    positivity
  have hδ₀_le_T : δ₀ ≤ T_r01 := min_le_left _ _
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_le_M : δ₀ ≤ (4 * M_max)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ₀_lt_ω : δ₀ ≤ ω := hδ₀_le_T.trans (le_trans T_r01_lt_T'_r01.le T'_r01_lt_omega.le)
  -- Positivity on `(0, δ₀]`:
  have hpos_near : ∀ l : ZMod 3, ∀ ξ : ℝ, 0 < ξ → ξ ≤ δ₀ → 0 < C.R l ξ := by
    intro l ξ hξ0 hξδ
    have hξω : ξ ≤ ω := hξδ.trans hδ₀_lt_ω
    have hξ1 : ξ ≤ 1 := hξδ.trans hδ₀_le1
    have hpow43 : ξ ^ ((4 : ℝ) / 3) ≤ ξ := by
      have := Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num : (1 : ℝ) ≤ 4 / 3)
      simpa using this
    have hMξ_le : M_max * ξ ^ ((4 : ℝ) / 3) ≤ 1 / 4 := by
      calc
        M_max * ξ ^ ((4 : ℝ) / 3) ≤ M_max * ξ := mul_le_mul_of_nonneg_left hpow43 hM_pos.le
        _ ≤ M_max * (4 * M_max)⁻¹ := mul_le_mul_of_nonneg_left (hξδ.trans hδ₀_le_M) hM_pos.le
        _ = 1 / 4 := by field_simp [hM_pos.ne']
    have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide
    rcases hl_cases with rfl | rfl | rfl
    · have hc_pos : 0 < (2 / 3 : ℝ) * ξ := by positivity
      have hM₀_le : M₀ ≤ M_max :=
        (le_max_left M₀ (max M₁ M₂)).trans (le_max_right 1 _)
      have habs : |C.R 0 ξ / ((2 / 3 : ℝ) * ξ) - 1| ≤ M_max * ξ ^ ((4 : ℝ) / 3) :=
        (h0 ξ hξ0 hξω).trans (mul_le_mul_of_nonneg_right hM₀_le (Real.rpow_nonneg hξ0.le _))
      have hrat : 1 / 2 ≤ C.R 0 ξ / ((2 / 3 : ℝ) * ξ) := by
        linarith [(abs_le.mp habs).1, hMξ_le]
      exact (div_pos_iff_of_pos_right hc_pos).mp (lt_of_lt_of_le (by norm_num) hrat)
    · have hG2 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
      have hc_pos : 0 < (4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * ξ ^ (-(1 : ℝ) / 3) :=
        mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hG2)
          (Real.rpow_pos_of_pos hξ0 _)
      have hM₁_le : M₁ ≤ M_max :=
        (le_max_left M₁ M₂).trans ((le_max_right M₀ (max M₁ M₂)).trans (le_max_right 1 _))
      have habs : |C.R 1 ξ /
          ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * ξ ^ (-(1 : ℝ) / 3)) - 1| ≤
          M_max * ξ ^ ((4 : ℝ) / 3) :=
        (h1 ξ hξ0 hξω).trans (mul_le_mul_of_nonneg_right hM₁_le (Real.rpow_nonneg hξ0.le _))
      have hrat : 1 / 2 ≤ C.R 1 ξ /
          ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * ξ ^ (-(1 : ℝ) / 3)) := by
        linarith [(abs_le.mp habs).1, hMξ_le]
      exact (div_pos_iff_of_pos_right hc_pos).mp (lt_of_lt_of_le (by norm_num) hrat)
    · have hG1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
      have hc_pos : 0 < (4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ξ ^ ((1 : ℝ) / 3) :=
        mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hG1)
          (Real.rpow_pos_of_pos hξ0 _)
      have hM₂_le : M₂ ≤ M_max :=
        (le_max_right M₁ M₂).trans ((le_max_right M₀ (max M₁ M₂)).trans (le_max_right 1 _))
      have habs : |C.R 2 ξ /
          ((4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ξ ^ ((1 : ℝ) / 3)) -
          (1 - eps * ξ / (2 * Real.sqrt 3))| ≤ M_max * ξ ^ ((4 : ℝ) / 3) :=
        (h2 ξ hξ0 hξω).trans (mul_le_mul_of_nonneg_right hM₂_le (Real.rpow_nonneg hξ0.le _))
      have hlin_term : |eps * ξ / (2 * Real.sqrt 3)| ≤ 1 / 2 := by
        rw [abs_div, abs_mul, heps_abs, one_mul, abs_of_pos hξ0,
          abs_of_pos (by positivity : 0 < 2 * Real.sqrt 3)]
        have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hξ1]
      have hrat : 1 / 4 ≤ C.R 2 ξ /
          ((4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ξ ^ ((1 : ℝ) / 3)) := by
        linarith [(abs_le.mp habs).1, (abs_le.mp hlin_term).2, hMξ_le]
      exact (div_pos_iff_of_pos_right hc_pos).mp (lt_of_lt_of_le (by norm_num) hrat)
  -- Global `ξ^{-1/3}` majorant on `(0, ω]`:
  have hG1_pos : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hG2_pos : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  let c₀ : ℝ := (2 / 3 : ℝ) * ω ^ ((4 : ℝ) / 3) * (1 + M₀ * ω ^ ((4 : ℝ) / 3))
  let c₁ : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * (1 + M₁ * ω ^ ((4 : ℝ) / 3))
  let c₂ : ℝ := (4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ω ^ ((2 : ℝ) / 3) *
    (1 + ω / (2 * Real.sqrt 3) + M₂ * ω ^ ((4 : ℝ) / 3))
  let B_R : ℝ := max 1 (max c₀ (max c₁ c₂))
  refine ⟨B_R, δ₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hδ₀_pos, hδ₀_le_T, hpos_near, ?_⟩
  intro l ξ hξ0 hξω
  have hpow43_le : ξ ^ ((4 : ℝ) / 3) ≤ ω ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow hξ0.le hξω (by norm_num)
  have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide
  rcases hl_cases with rfl | rfl | rfl
  · have hc_pos : 0 < (2 / 3 : ℝ) * ξ := by positivity
    have hrat : |C.R 0 ξ / ((2 / 3 : ℝ) * ξ)| ≤ 1 + M₀ * ω ^ ((4 : ℝ) / 3) := by
      have htri : |C.R 0 ξ / ((2 / 3 : ℝ) * ξ)| ≤ 1 + |C.R 0 ξ / ((2 / 3 : ℝ) * ξ) - 1| := by
        have := abs_add_le (C.R 0 ξ / ((2 / 3 : ℝ) * ξ) - 1) 1
        simpa [add_comm] using this
      exact htri.trans (add_le_add_right
        ((h0 ξ hξ0 hξω).trans (mul_le_mul_of_nonneg_left hpow43_le hM₀_nn)) 1)
    have habs_R : |C.R 0 ξ| ≤ (2 / 3 : ℝ) * ξ * (1 + M₀ * ω ^ ((4 : ℝ) / 3)) := by
      rw [abs_div, abs_of_pos hc_pos, div_le_iff₀' hc_pos] at hrat
      exact hrat
    have hξ_split : ξ = ξ ^ ((4 : ℝ) / 3) * ξ ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_add hξ0, show (4 : ℝ) / 3 + -(1 : ℝ) / 3 = 1 by norm_num, Real.rpow_one]
    calc
      |C.R 0 ξ| ≤ (2 / 3 : ℝ) * (ξ ^ ((4 : ℝ) / 3) * ξ ^ (-(1 : ℝ) / 3)) *
          (1 + M₀ * ω ^ ((4 : ℝ) / 3)) := by rw [← hξ_split]; exact habs_R
      _ ≤ (2 / 3 : ℝ) * (ω ^ ((4 : ℝ) / 3) * ξ ^ (-(1 : ℝ) / 3)) *
          (1 + M₀ * ω ^ ((4 : ℝ) / 3)) := by
          have : 0 ≤ (2 / 3 : ℝ) * (1 + M₀ * ω ^ ((4 : ℝ) / 3)) * ξ ^ (-(1 : ℝ) / 3) :=
            by positivity
          nlinarith
      _ = c₀ * ξ ^ (-(1 : ℝ) / 3) := by dsimp [c₀]; ring
      _ ≤ B_R * ξ ^ (-(1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right
            ((le_max_left c₀ _).trans (le_max_right 1 _)) (Real.rpow_nonneg hξ0.le _)
  · have hc_pos : 0 < (4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * ξ ^ (-(1 : ℝ) / 3) :=
      mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hG2_pos)
        (Real.rpow_pos_of_pos hξ0 _)
    have hrat : |C.R 1 ξ / ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * ξ ^ (-(1 : ℝ) / 3))| ≤
        1 + M₁ * ω ^ ((4 : ℝ) / 3) := by
      have htri := abs_add_le
        (C.R 1 ξ / ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * ξ ^ (-(1 : ℝ) / 3)) - 1) 1
      rw [sub_add_cancel, abs_one] at htri
      exact htri.trans (add_le_add_left
        ((h1 ξ hξ0 hξω).trans (mul_le_mul_of_nonneg_left hpow43_le hM₁_nn)) 1 |>.trans_eq
        (add_comm _ _))
    rw [abs_div, abs_of_pos hc_pos, div_le_iff₀' hc_pos] at hrat
    calc
      |C.R 1 ξ| ≤ c₁ * ξ ^ (-(1 : ℝ) / 3) := by
        refine hrat.trans_eq ?_; dsimp [c₁]; ring
      _ ≤ B_R * ξ ^ (-(1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right
          ((le_max_left c₁ c₂).trans ((le_max_right c₀ _).trans (le_max_right 1 _)))
          (Real.rpow_nonneg hξ0.le _)
  · have hc_pos : 0 < (4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ξ ^ ((1 : ℝ) / 3) :=
      mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hG1_pos)
        (Real.rpow_pos_of_pos hξ0 _)
    have hbase_abs : |1 - eps * ξ / (2 * Real.sqrt 3)| ≤ 1 + ω / (2 * Real.sqrt 3) := by
      calc
        |1 - eps * ξ / (2 * Real.sqrt 3)| ≤ |1| + |eps * ξ / (2 * Real.sqrt 3)| := abs_sub _ _
        _ = 1 + ξ / (2 * Real.sqrt 3) := by
          rw [abs_one, abs_div, abs_mul, heps_abs, one_mul, abs_of_pos hξ0,
            abs_of_pos (by positivity : 0 < 2 * Real.sqrt 3)]
        _ ≤ 1 + ω / (2 * Real.sqrt 3) :=
          add_le_add_right (div_le_div_of_nonneg_right hξω (by positivity)) 1
    have hrat : |C.R 2 ξ / ((4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ξ ^ ((1 : ℝ) / 3))| ≤
        1 + ω / (2 * Real.sqrt 3) + M₂ * ω ^ ((4 : ℝ) / 3) := by
      set q := C.R 2 ξ / ((4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ξ ^ ((1 : ℝ) / 3))
      set b := 1 - eps * ξ / (2 * Real.sqrt 3)
      have htri : |q| ≤ |b| + |q - b| := by
        have := abs_add_le b (q - b); simpa using this
      exact htri.trans (add_le_add hbase_abs
        ((h2 ξ hξ0 hξω).trans (mul_le_mul_of_nonneg_left hpow43_le hM₂_nn)))
    rw [abs_div, abs_of_pos hc_pos, div_le_iff₀' hc_pos] at hrat
    have hξ_split : ξ ^ ((1 : ℝ) / 3) = ξ ^ ((2 : ℝ) / 3) * ξ ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_add hξ0]; congr 1; norm_num
    have hpow23_le : ξ ^ ((2 : ℝ) / 3) ≤ ω ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hξ0.le hξω (by norm_num)
    calc
      |C.R 2 ξ| ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) *
          (ξ ^ ((2 : ℝ) / 3) * ξ ^ (-(1 : ℝ) / 3)) *
          (1 + ω / (2 * Real.sqrt 3) + M₂ * ω ^ ((4 : ℝ) / 3)) := by
        rw [← hξ_split]; exact hrat.trans_eq (by ring)
      _ ≤ c₂ * ξ ^ (-(1 : ℝ) / 3) := by
        dsimp [c₂]
        have : 0 ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) *
            (1 + ω / (2 * Real.sqrt 3) + M₂ * ω ^ ((4 : ℝ) / 3)) * ξ ^ (-(1 : ℝ) / 3) :=
          by positivity
        nlinarith
      _ ≤ B_R * ξ ^ (-(1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right
          ((le_max_right c₁ c₂).trans ((le_max_right c₀ _).trans (le_max_right 1 _)))
          (Real.rpow_nonneg hξ0.le _)

lemma continuousOn_cutoffKernelExt {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    (C : CutoffVolterraData eps) (l : ZMod 3) :
    ContinuousOn (C.cutoffKernelExt l) (Icc 0 ω) := by
  -- Smooth factor `ξ ↦ ξ * chi_r01 ξ / lambda_r01 eps l ξ` on `(0, ω)` and continuity at `0`:
  have hpos_part : ContinuousOn (C.cutoffKernelExt l) (Ioc 0 ω) := by
    have heq_on : EqOn (fun ξ =>
        if l = 0 then (multM_r01 ξ / ξ) * C.R 0 ξ
        else (ξ * multB_r01 eps l ξ) * C.R l ξ)
        (C.cutoffKernelExt l) (Ioc 0 ω) := by
      intro ξ ⟨hξ0, hξω⟩
      unfold cutoffKernelExt cutoffKernelH
      simp only [hξ0.ne', ↓reduceIte]
      by_cases hleT' : ξ ≤ T'_r01
      · simp only [hξ0, hleT', and_self, ↓reduceIte]
        have habs_lt_ω : |ξ| < ω := by
          rw [abs_of_pos hξ0]; exact lt_of_le_of_lt hleT' T'_r01_lt_omega
        by_cases hl : l = 0
        · subst hl; simp only [↓reduceIte]
          have hlam0_pos : 0 < lambda_r01 eps 0 ξ := by
            unfold lambda_r01
            rw [zmod3_val_zero, mul_zero, zero_mul, add_zero]
            have hsin_pos : 0 < Real.sin (ξ / 2) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith)
                (by have := T'_r01_lt_omega; unfold ω at *; linarith [Real.pi_pos])
            positivity
          have hM := lambda0_mul_multM_r01 eps ξ
          have h1 : multM_r01 ξ / ξ = ξ * chi_r01 ξ / lambda_r01 eps 0 ξ := by
            rw [div_eq_div_iff hξ0.ne' hlam0_pos.ne']
            calc
              multM_r01 ξ * lambda_r01 eps 0 ξ = lambda_r01 eps 0 ξ * multM_r01 ξ := mul_comm _ _
              _ = ξ ^ 2 * chi_r01 ξ := hM
              _ = ξ * chi_r01 ξ * ξ := by ring
          rw [h1]
        · simp only [hl, ↓reduceIte]
          unfold multB_r01
          simp only [hl, ↓reduceIte, habs_lt_ω]
          ring
      · have hgt : T'_r01 ≤ |ξ| := by rw [abs_of_pos hξ0]; linarith
        simp only [hξ0, hleT', and_false, ↓reduceIte,
          multM_r01_eq_zero_of_le_abs hgt, multB_r01_eq_zero_of_le_abs eps l hgt,
          zero_div, mul_zero, zero_mul, ite_self]
    refine ContinuousOn.congr ?_ heq_on.symm
    by_cases hl : l = 0
    · subst hl; simp only [↓reduceIte]
      exact ((contDiff_multM_r01.continuous.continuousOn.div continuousOn_id
        fun (x : ℝ) (h : x ∈ Ioc 0 ω) => h.1.ne').mul (C.cont 0))
    · simp only [hl, ↓reduceIte]
      exact ((continuousOn_id.mul (contDiff_multB_r01 heps l).continuous.continuousOn).mul
        (C.cont l))
  intro ξ₀ hξ₀
  rcases eq_or_lt_of_le hξ₀.1 with rfl | hξ₀_pos
  · -- Continuity at `0` from the right on `Icc 0 ω`:
    rw [ContinuousWithinAt]
    have hval0 : C.cutoffKernelExt l 0 = if l = 0 then (2 / 3 : ℝ) else 0 := by
      simp [cutoffKernelExt]
    rw [hval0]
    obtain ⟨B_R, _, hBR_pos, _, _, _, hBR⟩ := C.R_bound_near_zero heps
    obtain ⟨M₀, hM₀_nn, h0⟩ := C.asymp0
    by_cases hl : l = 0
    · subst hl; simp only [↓reduceIte]
      -- Near `0⁺`, `cutoffKernelExt 0 ξ = (2/3) * multM_r01 ξ * (R 0 ξ / ((2/3) ξ)) → 2/3`:
      have hM_at0 : Tendsto multM_r01 (𝓝[Icc 0 ω] 0) (𝓝 1) := by
        simpa only [multM_r01_zero] using
          (contDiff_multM_r01.continuous.continuousAt (x := 0)).tendsto.mono_left
            nhdsWithin_le_nhds
      have hrat_at0 : Tendsto (fun ξ : ℝ => if ξ = 0 then 1 else C.R 0 ξ / ((2 / 3 : ℝ) * ξ))
          (𝓝[Icc 0 ω] 0) (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hmaj : Tendsto (fun ξ : ℝ => M₀ * |ξ| ^ ((4 : ℝ) / 3)) (𝓝[Icc 0 ω] 0) (𝓝 0) := by
          have hc : Continuous (fun ξ : ℝ => M₀ * |ξ| ^ ((4 : ℝ) / 3)) :=
            continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by norm_num))
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
        filter_upwards [self_mem_nhdsWithin] with ξ ⟨hξ0, hξω⟩
        rcases eq_or_lt_of_le hξ0 with rfl | hpos
        · simp
        · simp only [hpos.ne', ↓reduceIte, Real.norm_eq_abs, abs_of_pos hpos]
          exact h0 ξ hpos hξω
      have hprod := ((tendsto_const_nhds (x := (2 / 3 : ℝ)).mul hM_at0).mul hrat_at0)
      simp only [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ξ ⟨hξ0, hξω⟩
      rcases eq_or_lt_of_le hξ0 with rfl | hpos
      · simp [cutoffKernelExt, multM_r01_zero]
      · simp only [cutoffKernelExt, cutoffKernelH, hpos.ne', hpos, ↓reduceIte]
        by_cases hleT' : ξ ≤ T'_r01
        · simp only [hleT', and_self, ↓reduceIte]
          have hlam0_pos : 0 < lambda_r01 eps 0 ξ := by
            unfold lambda_r01
            rw [zmod3_val_zero, mul_zero, zero_mul, add_zero]
            have hsin_pos : 0 < Real.sin (ξ / 2) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith)
                (by have := T'_r01_lt_omega; unfold ω at *; linarith [Real.pi_pos])
            positivity
          have hM := lambda0_mul_multM_r01 eps ξ
          have h1 : multM_r01 ξ = ξ ^ 2 * chi_r01 ξ / lambda_r01 eps 0 ξ := by
            rw [eq_div_iff hlam0_pos.ne', mul_comm]; exact hM
          rw [h1]
          field_simp [hpos.ne', hlam0_pos.ne']
        · have hgt : T'_r01 ≤ |ξ| := by rw [abs_of_pos hpos]; linarith
          simp [hleT', multM_r01_eq_zero_of_le_abs hgt]
    · simp only [hl, ↓reduceIte]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      obtain ⟨B_mult, hBm⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc 0 ω) (contDiff_multB_r01 heps l).continuous.continuousOn
      have hBm_nn : 0 ≤ B_mult :=
        (norm_nonneg _).trans (hBm 0 ⟨le_rfl, omega_pos.le⟩)
      have hmaj : Tendsto (fun ξ : ℝ => B_mult * B_R * |ξ| ^ ((2 : ℝ) / 3))
          (𝓝[Icc 0 ω] 0) (𝓝 0) := by
        have hc : Continuous (fun ξ : ℝ => B_mult * B_R * |ξ| ^ ((2 : ℝ) / 3)) :=
          continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by norm_num))
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
      filter_upwards [self_mem_nhdsWithin] with ξ ⟨hξ0, hξω⟩
      rw [sub_zero, Real.norm_eq_abs]
      rcases eq_or_lt_of_le hξ0 with rfl | hpos
      · simp [cutoffKernelExt, hl]
      · simp only [cutoffKernelExt, cutoffKernelH, hpos.ne', hpos, ↓reduceIte]
        by_cases hleT' : ξ ≤ T'_r01
        · simp only [hleT', and_self, ↓reduceIte]
          have habs_lt_ω : |ξ| < ω := by
            rw [abs_of_pos hpos]; exact lt_of_le_of_lt hleT' T'_r01_lt_omega
          have hB_eq : chi_r01 ξ / lambda_r01 eps l ξ = multB_r01 eps l ξ := by
            unfold multB_r01; simp [hl, habs_lt_ω]
          rw [show ξ * chi_r01 ξ / lambda_r01 eps l ξ * C.R l ξ =
              multB_r01 eps l ξ * (ξ * C.R l ξ) by
            rw [mul_div_assoc, hB_eq]; ring,
            abs_mul, abs_mul, abs_of_pos hpos]
          have hB_le : |multB_r01 eps l ξ| ≤ B_mult := by
            simpa [Real.norm_eq_abs] using hBm ξ ⟨hξ0, hξω⟩
          have hR_le := hBR l ξ hpos hξω
          have hξ_pow : ξ * ξ ^ (-(1 : ℝ) / 3) = ξ ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_one_add' hpos.le (by norm_num)]
            congr 1; norm_num
          calc
            |multB_r01 eps l ξ| * (ξ * |C.R l ξ|)
              ≤ B_mult * (ξ * (B_R * ξ ^ (-(1 : ℝ) / 3))) :=
                mul_le_mul hB_le (mul_le_mul_of_nonneg_left hR_le hpos.le)
                  (by positivity) hBm_nn
            _ = B_mult * B_R * (ξ * ξ ^ (-(1 : ℝ) / 3)) := by ring
            _ = B_mult * B_R * ξ ^ ((2 : ℝ) / 3) := by rw [hξ_pow]
        · simp only [hleT', and_false, ↓reduceIte, abs_zero]
          positivity
  · -- For `0 < ξ₀ ≤ ω`, `Ioc 0 ω` is a neighborhood of `ξ₀` inside `Icc 0 ω`:
    have h1_mem : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 ω] ξ₀ :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hξ₀_pos)
    have hnhds : Ioc 0 ω ∈ 𝓝[Icc 0 ω] ξ₀ :=
      Filter.mem_of_superset (Filter.inter_mem h1_mem self_mem_nhdsWithin)
        fun x ⟨hx1, _, hx2⟩ => ⟨hx1, hx2⟩
    exact (hpos_part ξ₀ ⟨hξ₀_pos, hξ₀.2⟩).mono_of_mem_nhdsWithin hnhds

/-- Strict positivity of `C.R l ξ` for all `l : ZMod 3` and `0 < ξ ≤ ω` (`R01` L171). -/
lemma R_pos_on_Ioc {eps : ℝ} (heps : eps = 1 ∨ eps = -1) (C : CutoffVolterraData eps) :
    ∀ l : ZMod 3, ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω → 0 < C.R l ξ := by
  obtain ⟨B_R, δ₀, hBR_pos, hδ₀_pos, hδ₀_le_T, hpos_near, _⟩ := C.R_bound_near_zero heps
  by_contra hnot
  push Not at hnot
  obtain ⟨l_bad, ξ_bad, hξ_bad0, hξ_badω, hR_bad⟩ := hnot
  let Z_set : Set ℝ := { ξ : ℝ | ξ ∈ Icc δ₀ ω ∧ ∃ l : ZMod 3, C.R l ξ ≤ 0 }
  have hZ_ne : Z_set.Nonempty := by
    refine ⟨ξ_bad, ⟨?_, hξ_badω⟩, l_bad, hR_bad⟩
    by_contra hlt
    exact not_lt.mpr hR_bad (hpos_near l_bad ξ_bad hξ_bad0 (le_of_not_ge hlt))
  have hZ_bdd : BddBelow Z_set := ⟨δ₀, fun _ h => h.1.1⟩
  -- `Z_set` is closed since each `C.R l` is continuous on `Icc δ₀ ω ⊆ Ioc 0 ω`:
  have hZ_closed : IsClosed Z_set := by
    have hZ_eq : Z_set =
        Icc δ₀ ω ∩ ⋃ l : ZMod 3, { ξ : ℝ | ξ ∈ Icc δ₀ ω ∧ C.R l ξ ≤ 0 } := by
      ext ξ
      simp only [Z_set, mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨h1, l, h2⟩ => ⟨h1, l, h1, h2⟩, fun ⟨h1, l, _, h2⟩ => ⟨h1, l, h2⟩⟩
    rw [hZ_eq]
    refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun l => ?_)
    have hsub : Icc δ₀ ω ⊆ Ioc 0 ω := fun x hx => ⟨lt_of_lt_of_le hδ₀_pos hx.1, hx.2⟩
    exact ((C.cont l).mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let ξ_star : ℝ := sInf Z_set
  have hstar_mem : ξ_star ∈ Z_set := hZ_closed.csInf_mem hZ_ne hZ_bdd
  obtain ⟨⟨hstar_ge_δ, hstar_le_ω⟩, l₀, hR_l0_nonpos⟩ := hstar_mem
  have hstar_pos : 0 < ξ_star := lt_of_lt_of_le hδ₀_pos hstar_ge_δ
  have hpos_lt : ∀ l : ZMod 3, ∀ s : ℝ, 0 < s → s < ξ_star → 0 < C.R l s := by
    intro l s hs0 hs_lt
    by_cases hsδ : s ≤ δ₀
    · exact hpos_near l s hs0 hsδ
    · by_contra hle0
      have hmem : s ∈ Z_set := ⟨⟨le_of_not_ge hsδ, le_trans hs_lt.le hstar_le_ω⟩, l, not_lt.mp hle0⟩
      exact not_le_of_gt hs_lt (csInf_le hZ_bdd hmem)
  -- Evaluate `ξ_star * C.R l₀ ξ_star = ∑ j, ∫ s in Ioo 0 ξ_star, H_cut j s * R (l₀ - j) (ξ_star - s)`:
  have heq_star := C.eq_conv l₀ ξ_star hstar_pos hstar_le_ω
  -- Every integrand `H_cut j s * R (l₀ - j) (ξ_star - s)` is `≥ 0` on `Ioo 0 ξ_star`:
  have hterm_nn : ∀ j : ZMod 3, ∀ s ∈ Ioo 0 ξ_star,
      0 ≤ cutoffKernelH eps C.R j s * C.R (l₀ - j) (ξ_star - s) := by
    intro j s ⟨hs0, hs_lt⟩
    refine mul_nonneg ?_ (hpos_lt (l₀ - j) (ξ_star - s) (by linarith) (by linarith)).le
    unfold cutoffKernelH
    split_ifs with hcond
    · exact mul_nonneg
        (div_nonneg (mul_nonneg hs0.le (chi_r01_nonneg s)) (lambda_r01_nonneg eps j s))
        (hpos_lt j s hs0 hs_lt).le
    · exact le_rfl
  -- And for `j = 0` on the nonempty subinterval `Icc (δ₀ / 4) (δ₀ / 2) ⊆ Ioo 0 ξ_star`,
  -- the continuous integrand `cutoffKernelExt 0 s * R l₀ (ξ_star - s)` is strictly positive!
  have hsub_int : Icc (δ₀ / 4) (δ₀ / 2) ⊆ Ioo 0 ξ_star := fun s ⟨h1, h2⟩ =>
    ⟨by linarith, by linarith⟩
  have hint_all : ∀ j : ZMod 3,
      IntegrableOn (fun s : ℝ => cutoffKernelH eps C.R j s * C.R (l₀ - j) (ξ_star - s))
        (Ioo 0 ξ_star) volume := by
    intro j
    obtain ⟨M_K, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc 0 ω) (C.continuousOn_cutoffKernelExt heps j)
    have hMK_pos : 0 < max 1 M_K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨B_R', _, hBR'_pos, _, _, _, hBR'⟩ := C.R_bound_near_zero heps
    -- Integrability of `(ξ_star - s)^{-1/3}` on `Ioo 0 ξ_star`:
    have hsing_int : IntegrableOn (fun s : ℝ => (ξ_star - s) ^ (-(1 : ℝ) / 3))
        (Ioo 0 ξ_star) volume := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) volume 0 ξ_star :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 : IntervalIntegrable (fun s : ℝ => (ξ_star - s) ^ (-(1 : ℝ) / 3))
          volume 0 ξ_star := by
        have := h1.comp_sub_left ξ_star
        rwa [sub_self, sub_zero, IntervalIntegrable.symm_iff] at this
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hstar_pos.le).mp h2
    have hmeas_j : AEStronglyMeasurable
        (fun s : ℝ => cutoffKernelH eps C.R j s * C.R (l₀ - j) (ξ_star - s))
        (volume.restrict (Ioo 0 ξ_star)) := by
      have hc1 : ContinuousOn (C.cutoffKernelExt j) (Ioo 0 ξ_star) :=
        (C.continuousOn_cutoffKernelExt heps j).mono
          (fun s hs => ⟨hs.1.le, hs.2.le.trans hstar_le_ω⟩)
      have hc2 : ContinuousOn (fun s : ℝ => C.R (l₀ - j) (ξ_star - s)) (Ioo 0 ξ_star) :=
        (C.cont (l₀ - j)).comp (continuous_const.sub continuous_id).continuousOn
          fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, hstar_le_ω]⟩
      refine ((hc1.mul hc2).aestronglyMeasurable measurableSet_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [Pi.mul_apply]
      rw [C.cutoffKernelExt_eq_of_ne_zero j hs.1.ne']
    refine (hsing_int.const_mul (max 1 M_K * B_R')).mono' hmeas_j ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨hs0, hs_lt⟩
    rw [Real.norm_eq_abs, abs_mul, ← C.cutoffKernelExt_eq_of_ne_zero j hs0.ne']
    have hK_le : |C.cutoffKernelExt j s| ≤ max 1 M_K :=
      (le_of_eq (Real.norm_eq_abs _).symm).trans
        ((hMK s ⟨hs0.le, hs_lt.le.trans hstar_le_ω⟩).trans (le_max_right 1 _))
    have hR_le := hBR' (l₀ - j) (ξ_star - s) (by linarith) (by linarith)
    calc
      |C.cutoffKernelExt j s| * |C.R (l₀ - j) (ξ_star - s)|
        ≤ max 1 M_K * (B_R' * (ξ_star - s) ^ (-(1 : ℝ) / 3)) :=
          mul_le_mul hK_le hR_le (abs_nonneg _) hMK_pos.le
      _ = max 1 M_K * B_R' * (ξ_star - s) ^ (-(1 : ℝ) / 3) := by ring
  -- Lower bound `j = 0` integral by positive integral over `Ioo (δ₀ / 4) (δ₀ / 2)`:
  have hj0_pos :
      0 < ∫ s in Ioo 0 ξ_star, cutoffKernelH eps C.R 0 s * C.R (l₀ - 0) (ξ_star - s) := by
    have hsub_oo : Ioo (δ₀ / 4) (δ₀ / 2) ⊆ Ioo 0 ξ_star :=
      Ioo_subset_Icc_self.trans hsub_int
    have hmono := setIntegral_mono_set (hint_all 0)
      (ae_restrict_of_forall_mem measurableSet_Ioo (hterm_nn 0))
      hsub_oo.eventuallySubset
    refine lt_of_lt_of_le ?_ hmono
    -- On `Icc (δ₀ / 4) (δ₀ / 2)`, the continuous function has a positive minimum!
    let φ0 : ℝ → ℝ := fun s => C.cutoffKernelExt 0 s * C.R (l₀ - 0) (ξ_star - s)
    have hφ0_cont : ContinuousOn φ0 (Icc (δ₀ / 4) (δ₀ / 2)) :=
      ((C.continuousOn_cutoffKernelExt heps 0).mono
        (fun s hs => ⟨by linarith [hs.1], (hsub_int hs).2.le.trans hstar_le_ω⟩)).mul
      ((C.cont (l₀ - 0)).comp (continuous_const.sub continuous_id).continuousOn
        fun s hs => ⟨by linarith [(hsub_int hs).2], by linarith [(hsub_int hs).1, hstar_le_ω]⟩)
    have hne_Icc : (Icc (δ₀ / 4) (δ₀ / 2)).Nonempty := ⟨δ₀ / 4, le_rfl, by linarith⟩
    obtain ⟨s_min, hs_min_mem, hs_min_le⟩ :=
      isCompact_Icc.exists_isMinOn hne_Icc hφ0_cont
    have hs_min_oo := hsub_int hs_min_mem
    have hφ0_min_pos : 0 < φ0 s_min := by
      dsimp [φ0]
      rw [C.cutoffKernelExt_eq_of_ne_zero 0 hs_min_oo.1.ne']
      refine mul_pos ?_ (hpos_lt (l₀ - 0) (ξ_star - s_min)
        (by linarith [hs_min_oo.2]) (by linarith [hs_min_oo.1]))
      unfold cutoffKernelH
      have hle_T : s_min ≤ T_r01 := hs_min_mem.2.trans ((by linarith : δ₀ / 2 ≤ δ₀).trans hδ₀_le_T)
      have hle_T' : s_min ≤ T'_r01 := hle_T.trans T_r01_lt_T'_r01.le
      simp only [hs_min_oo.1, hle_T', and_self, ↓reduceIte]
      have hχ1 : chi_r01 s_min = 1 :=
        chi_r01_eq_one_of_abs_le (by rw [abs_of_pos hs_min_oo.1]; exact hle_T)
      have hlam_pos : 0 < lambda_r01 eps 0 s_min := by
        unfold lambda_r01
        rw [zmod3_val_zero, mul_zero, zero_mul, add_zero]
        have hsin_pos : 0 < Real.sin (s_min / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hs_min_oo.1])
            (by have := T'_r01_lt_omega; unfold ω at *; linarith [Real.pi_pos, hle_T'])
        positivity
      rw [hχ1]
      exact mul_pos (div_pos (mul_pos hs_min_oo.1 zero_lt_one) hlam_pos)
        (hpos_lt 0 s_min hs_min_oo.1 hs_min_oo.2)
    have hint_sub : IntegrableOn
        (fun s : ℝ => cutoffKernelH eps C.R 0 s * C.R (l₀ - 0) (ξ_star - s))
        (Ioo (δ₀ / 4) (δ₀ / 2)) volume :=
      (hint_all 0).mono_set hsub_oo
    have hconst_int : IntegrableOn (fun _ : ℝ => φ0 s_min) (Ioo (δ₀ / 4) (δ₀ / 2)) volume :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => φ0 s_min)
        (Icc (δ₀ / 4) (δ₀ / 2))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hge_const :
        (∫ _s in Ioo (δ₀ / 4) (δ₀ / 2), φ0 s_min) ≤
          ∫ s in Ioo (δ₀ / 4) (δ₀ / 2),
            cutoffKernelH eps C.R 0 s * C.R (l₀ - 0) (ξ_star - s) := by
      refine setIntegral_mono_on hconst_int hint_sub measurableSet_Ioo fun s hs => ?_
      have h1 : φ0 s_min ≤ φ0 s := hs_min_le (Ioo_subset_Icc_self hs)
      simpa [φ0, C.cutoffKernelExt_eq_of_ne_zero 0 (hsub_oo hs).1.ne'] using h1
    refine lt_of_lt_of_le ?_ hge_const
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ δ₀ / 2 - δ₀ / 4)]
    nlinarith
  -- Sum over `j : ZMod 3` is strictly positive, contradicting `ξ_star * R l₀ ξ_star ≤ 0`!
  have hsum_pos :
      0 < ∑ j : ZMod 3, ∫ s in Ioo 0 ξ_star, cutoffKernelH eps C.R j s * C.R (l₀ - j) (ξ_star - s) :=
    lt_of_lt_of_le hj0_pos
      (Finset.single_le_sum
        (fun j _ => setIntegral_nonneg measurableSet_Ioo (hterm_nn j))
        (Finset.mem_univ (0 : ZMod 3)))
  have hlhs_nonpos : ξ_star * C.R l₀ ξ_star ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hstar_pos.le hR_l0_nonpos
  linarith

private lemma mod3Conv_comm_pos (u v : ZMod 3 → ℝ → ℝ) (m : ZMod 3) {w : ℝ} (_hw0 : 0 < w) :
    mod3Conv u v m w = mod3Conv v u m w := by
  dsimp [mod3Conv]
  rw [← Equiv.sum_comp (Equiv.subLeft m)]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel]
  have himg : (fun s : ℝ => w - s) '' Ioo (0 : ℝ) w = Ioo (0 : ℝ) w := by
    ext x
    constructor
    · rintro ⟨s, ⟨hs0, hsw⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx0, hxw⟩; exact ⟨w - x, ⟨by linarith, by linarith⟩, by ring⟩
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (0 : ℝ) w) (measurableSet_Ioo (a := (0 : ℝ)) (b := w))
    (f := fun s : ℝ => w - s) (f' := fun _ : ℝ => -1)
    (fun s _ => by
      have hd : HasDerivAt (fun x : ℝ => w - x) (0 - 1) s :=
        (hasDerivAt_const s w).sub (hasDerivAt_id s)
      rw [zero_sub] at hd
      exact hd.hasDerivWithinAt)
    (fun s₁ _ s₂ _ h => by linarith)
    (fun x : ℝ => u (m - k') x * v k' (w - x))
  have hjac' : ∫ x in Ioo (0 : ℝ) w, u (m - k') x * v k' (w - x) =
      ∫ s in Ioo (0 : ℝ) w, |(-1 : ℝ)| • (u (m - k') (w - s) * v k' (w - (w - s))) := by
    rw [himg] at hjac; exact hjac
  rw [hjac']
  simp only [abs_neg, abs_one, one_smul]
  refine setIntegral_congr_fun (measurableSet_Ioo (a := (0 : ℝ)) (b := w)) fun s _ => ?_
  rw [sub_sub_cancel, mul_comm]

private lemma mod3Conv_assoc_sing (A B g0 : ZMod 3 → ℝ → ℝ)
    {C_A C_B C_g t : ℝ} (ht0 : 0 < t) (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B)
    (hAm : ∀ i : ZMod 3, AEStronglyMeasurable (A i) (volume.restrict (Ioo 0 t)))
    (hBm : ∀ i : ZMod 3, AEStronglyMeasurable (B i) (volume.restrict (Ioo 0 t)))
    (hgm : ∀ i : ZMod 3, AEStronglyMeasurable (g0 i) (volume.restrict (Ioo 0 t)))
    (hAb : ∀ (i : ZMod 3) (s : ℝ), s ∈ Ioo 0 t → |A i s| ≤ C_A)
    (hBb : ∀ (i : ZMod 3) (s : ℝ), s ∈ Ioo 0 t → |B i s| ≤ C_B)
    (hgb : ∀ (i : ZMod 3) (s : ℝ), s ∈ Ioo 0 t → |g0 i s| ≤ C_g * s ^ (-(1 : ℝ) / 3))
    (l : ZMod 3) :
    mod3Conv A (mod3Conv B g0) l t = mod3Conv (mod3Conv A B) g0 l t := by
  let A_e : ZMod 3 → ℝ → ℝ := fun i => (Ioo 0 t).indicator (A i)
  let B_e : ZMod 3 → ℝ → ℝ := fun j => (Ioo 0 t).indicator (B j)
  let g_e : ZMod 3 → ℝ → ℝ := fun k' => (Ioo 0 t).indicator (g0 k')
  have hAe_meas : ∀ i, AEStronglyMeasurable (A_e i) volume := fun i =>
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (hAm i)
  have hBe_meas : ∀ j, AEStronglyMeasurable (B_e j) volume := fun j =>
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (hBm j)
  have hge_meas : ∀ k', AEStronglyMeasurable (g_e k') volume := fun k' =>
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (hgm k')
  have hBe_le : ∀ j u, |B_e j u| ≤ (Ioo 0 t).indicator (fun _ => C_B) u := by
    intro j u; dsimp [B_e]; by_cases hu : u ∈ Ioo 0 t
    · simp [hu, hBb j u hu]
    · simp [hu]
  have h1_box : Integrable ((Ioo (0 : ℝ) t).indicator fun _ => (1 : ℝ)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ))
      (Icc 0 t)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hge_int : ∀ k' : ZMod 3, Integrable (g_e k') volume := by
    intro k'
    rw [integrable_indicator_iff measurableSet_Ioo]
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp h1).const_mul C_g
    refine h2.mono' (hgm k') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]
    exact hgb k' s hs
  have hshear1_mp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, t - p.1 - p.2))
      (volume.prod volume) (volume.prod volume) := by
    have hneg2 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    let sh : ℝ → ℝ → ℝ := fun s v => v + (t - s)
    have hskew : MeasurePreserving (fun p : ℝ × ℝ => (p.1, sh p.1 p.2))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product
        (measurable_snd.add (measurable_const.sub measurable_fst))
        (Eventually.of_forall fun s => map_add_right_eq_self volume (t - s))
    convert hskew.comp hneg2 using 1
    funext ⟨s, u⟩; dsimp [sh]; congr 1; ring
  have hshear2_mp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.1))
      (volume.prod volume) (volume.prod volume) := by
    let sh : ℝ → ℝ → ℝ := fun s u => u + s
    have hskew : MeasurePreserving (fun p : ℝ × ℝ => (p.1, sh p.1 p.2))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product
        (measurable_snd.add measurable_fst)
        (Eventually.of_forall fun s => map_add_right_eq_self volume s)
    convert (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp hskew using 1
    funext ⟨s, u⟩; dsimp [sh]; congr 1; ring
  let Ψ₁ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ × ℝ → ℝ :=
    fun i j k' p => A_e i p.1 * B_e j p.2 * g_e k' (t - p.1 - p.2)
  let Ψ₂ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ × ℝ → ℝ :=
    fun i j k' q => A_e i q.2 * B_e j (q.1 - q.2) * g_e k' (t - q.1)
  have hΨ₁_int : ∀ i j k', Integrable (Ψ₁ i j k') (volume.prod volume) := by
    intro i j k'
    have h3_m : AEStronglyMeasurable (Ψ₁ i j k') (volume.prod volume) :=
      (((hAe_meas i).comp_fst).mul ((hBe_meas j).comp_snd)).mul
        (((hge_meas k').comp_snd).comp_measurePreserving hshear1_mp)
    have hprod_ge : Integrable
        (fun p : ℝ × ℝ =>
          ((Ioo (0 : ℝ) t).indicator (fun _ => (1 : ℝ)) p.1) * ‖g_e k' p.2‖)
        (volume.prod volume) :=
      h1_box.mul_prod (hge_int k').norm
    have hmaj : Integrable
        (fun p : ℝ × ℝ =>
          (C_A * C_B) *
            (((Ioo (0 : ℝ) t).indicator (fun _ => (1 : ℝ)) p.1) *
              ‖g_e k' (t - p.1 - p.2)‖))
        (volume.prod volume) :=
      (hshear1_mp.integrable_comp_of_integrable hprod_ge).const_mul (C_A * C_B)
    refine hmaj.mono' h3_m (Eventually.of_forall fun ⟨s, u⟩ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [Ψ₁]
    rw [abs_mul, abs_mul]
    by_cases hs : s ∈ Ioo 0 t
    · simp only [Set.indicator_of_mem hs, one_mul]
      have hBu : |B_e j u| ≤ C_B := by
        refine (hBe_le j u).trans ?_
        by_cases hu : u ∈ Ioo 0 t <;> simp [hu, hCB]
      have hAs : |A_e i s| ≤ C_A := by simpa [A_e, hs] using hAb i s hs
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hAs hBu (abs_nonneg _) hCA) (abs_nonneg _)
    · have hA0 : A_e i s = 0 := by simp [A_e, hs]
      simp [hA0, hs]
  have hΨ₂_comp : ∀ i j k', Ψ₂ i j k' ∘ (fun p : ℝ × ℝ => (p.1 + p.2, p.1)) = Ψ₁ i j k' := by
    intro i j k'
    funext ⟨s, u⟩
    dsimp [Ψ₁, Ψ₂]
    rw [add_sub_cancel_left, show t - (s + u) = t - s - u by ring]
  have hΨ₂_int : ∀ i j k', Integrable (Ψ₂ i j k') (volume.prod volume) := by
    intro i j k'
    have hshear2_inv_mp : MeasurePreserving (fun q : ℝ × ℝ => (q.2, q.1 - q.2))
        (volume.prod volume) (volume.prod volume) := by
      let sh : ℝ → ℝ → ℝ := fun u w => w + -u
      have hskew : MeasurePreserving (fun p : ℝ × ℝ => (p.1, sh p.1 p.2))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).skew_product
          (measurable_snd.add measurable_fst.neg)
          (Eventually.of_forall fun u => map_add_right_eq_self volume (-u))
      convert hskew.comp (Measure.measurePreserving_swap (μ := volume) (ν := volume)) using 1
      funext ⟨w, s⟩; dsimp [sh]; congr 1
    have hcomp_inv : Ψ₁ i j k' ∘ (fun q : ℝ × ℝ => (q.2, q.1 - q.2)) = Ψ₂ i j k' := by
      funext ⟨w, s⟩
      dsimp [Ψ₁, Ψ₂]
      rw [show t - s - (w - s) = t - w by ring]
    rw [← hcomp_inv]
    exact hshear2_inv_mp.integrable_comp_of_integrable (hΨ₁_int i j k')
  have hΨ_int_eq : ∀ i j k',
      (∫ p, Ψ₁ i j k' p ∂(volume.prod volume)) = ∫ q, Ψ₂ i j k' q ∂(volume.prod volume) := by
    intro i j k'
    have hmeas_map : AEStronglyMeasurable (Ψ₂ i j k')
        (Measure.map (fun p : ℝ × ℝ => (p.1 + p.2, p.1)) (volume.prod volume)) := by
      rw [hshear2_mp.map_eq]
      exact (hΨ₂_int i j k').aestronglyMeasurable
    have hmap := MeasureTheory.integral_map hshear2_mp.measurable.aemeasurable hmeas_map
    rw [hshear2_mp.map_eq] at hmap
    change (∫ y, Ψ₂ i j k' y ∂(volume.prod volume)) =
      ∫ x, (Ψ₂ i j k' ∘ fun p : ℝ × ℝ => (p.1 + p.2, p.1)) x ∂(volume.prod volume) at hmap
    rw [hΨ₂_comp i j k'] at hmap
    exact hmap.symm
  have hlhs :
      mod3Conv A (mod3Conv B g0) l t =
        ∑ i : ZMod 3, ∑ j : ZMod 3,
          ∫ p, Ψ₁ i j (l - i - j) p ∂(volume.prod volume) := by
    dsimp [mod3Conv]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum_prod :
        (∑ j : ZMod 3, ∫ p, Ψ₁ i j (l - i - j) p ∂(volume.prod volume)) =
          ∫ s : ℝ, ∑ j : ZMod 3, ∫ u : ℝ, Ψ₁ i j (l - i - j) (s, u) := by
      simp_rw [MeasureTheory.integral_prod _ (hΨ₁_int i _ _)]
      rw [← integral_finsetSum Finset.univ fun j _ => (hΨ₁_int i j (l - i - j)).integral_prod_left]
    rw [hsum_prod]
    have hind_eq :
        (fun s : ℝ => ∑ j : ZMod 3, ∫ u : ℝ, Ψ₁ i j (l - i - j) (s, u)) =
          (Ioo 0 t).indicator (fun s : ℝ =>
            A i s * ∑ j : ZMod 3, ∫ u in Ioo 0 (t - s), B j u * g0 (l - i - j) (t - s - u)) := by
      ext s
      by_cases hs : s ∈ Ioo 0 t
      · simp only [Set.indicator_of_mem hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioo]
        congr 1; ext u
        dsimp [Ψ₁, A_e, B_e, g_e]
        simp only [Set.indicator_of_mem hs]
        by_cases hu : u ∈ Ioo 0 (t - s)
        · have hu_t : u ∈ Ioo 0 t := ⟨hu.1, by linarith [hu.2, hs.1]⟩
          have hrem_t : t - s - u ∈ Ioo 0 t := ⟨by linarith [hu.2], by linarith [hs.1, hu.1]⟩
          simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu_t, Set.indicator_of_mem hrem_t,
            mul_assoc]
        · simp only [Set.indicator_of_notMem hu]
          by_cases hu_t : u ∈ Ioo 0 t
          · have hrem_not : t - s - u ∉ Ioo 0 t := fun hc => hu ⟨hu_t.1, by linarith [hc.1]⟩
            simp [Set.indicator_of_notMem hrem_not]
          · simp [Set.indicator_of_notMem hu_t]
      · simp only [Set.indicator_of_notMem hs]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : (fun u : ℝ => Ψ₁ i j (l - i - j) (s, u)) = fun _ => 0 := by
          ext u; dsimp [Ψ₁, A_e]; simp [Set.indicator_of_notMem hs]
        simp [h0]
    rw [hind_eq, MeasureTheory.integral_indicator measurableSet_Ioo]
  have hrhs :
      mod3Conv (mod3Conv A B) g0 l t =
        ∑ i : ZMod 3, ∑ j : ZMod 3,
          ∫ q, Ψ₂ i j (l - i - j) q ∂(volume.prod volume) := by
    dsimp [mod3Conv]
    trans (∑ m : ZMod 3, ∑ i : ZMod 3,
        ∫ q, Ψ₂ i (m - i) (l - m) q ∂(volume.prod volume))
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hsum_prod :
          (∑ i : ZMod 3, ∫ q, Ψ₂ i (m - i) (l - m) q ∂(volume.prod volume)) =
            ∫ w : ℝ, ∑ i : ZMod 3, ∫ s : ℝ, Ψ₂ i (m - i) (l - m) (w, s) := by
        simp_rw [MeasureTheory.integral_prod _ (hΨ₂_int _ (m - _) (l - m))]
        rw [← integral_finsetSum Finset.univ fun i _ =>
          (hΨ₂_int i (m - i) (l - m)).integral_prod_left]
      rw [hsum_prod]
      have hind_eq :
          (fun w : ℝ => ∑ i : ZMod 3, ∫ s : ℝ, Ψ₂ i (m - i) (l - m) (w, s)) =
            (Ioo 0 t).indicator (fun w : ℝ =>
              (∑ i : ZMod 3, ∫ s in Ioo 0 w, A i s * B (m - i) (w - s)) * g0 (l - m) (t - w)) := by
        ext w
        by_cases hw : w ∈ Ioo 0 t
        · simp only [Set.indicator_of_mem hw, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← integral_mul_const, ← MeasureTheory.integral_indicator measurableSet_Ioo]
          congr 1; ext s
          have htw : t - w ∈ Ioo 0 t := ⟨by linarith [hw.2], by linarith [hw.1]⟩
          dsimp [Ψ₂, A_e, B_e, g_e]
          simp only [Set.indicator_of_mem htw]
          by_cases hs : s ∈ Ioo 0 w
          · have hs_t : s ∈ Ioo 0 t := ⟨hs.1, lt_trans hs.2 hw.2⟩
            have hws_t : w - s ∈ Ioo 0 t := ⟨by linarith [hs.2], by linarith [hw.2, hs.1]⟩
            simp [Set.indicator_of_mem hs, Set.indicator_of_mem hs_t, Set.indicator_of_mem hws_t]
          · simp only [Set.indicator_of_notMem hs]
            by_cases hs_t : s ∈ Ioo 0 t
            · have hws_not : w - s ∉ Ioo 0 t := fun hc => hs ⟨hs_t.1, by linarith [hc.1]⟩
              simp [Set.indicator_of_notMem hws_not]
            · simp [Set.indicator_of_notMem hs_t]
        · simp only [Set.indicator_of_notMem hw]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases htw : t - w ∈ Ioo 0 t
          · have h0 : (fun s : ℝ => Ψ₂ i (m - i) (l - m) (w, s)) = fun _ => 0 := by
              ext s; dsimp [Ψ₂, A_e, B_e]
              by_cases hs_t : s ∈ Ioo 0 t
              · have hw_le0 : w ≤ 0 := by
                  by_contra hgt0
                  exact hw ⟨not_le.mp hgt0, by linarith [htw.1]⟩
                have hws_not : w - s ∉ Ioo 0 t := fun hc => by linarith [hs_t.1, hc.1]
                simp [Set.indicator_of_notMem hws_not]
              · simp [Set.indicator_of_notMem hs_t]
            simp [h0]
          · have h0 : (fun s : ℝ => Ψ₂ i (m - i) (l - m) (w, s)) = fun _ => 0 := by
              ext s; dsimp [Ψ₂, g_e]; simp [Set.indicator_of_notMem htw]
            simp [h0]
      rw [hind_eq, MeasureTheory.integral_indicator measurableSet_Ioo]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.coe_addLeft, add_sub_cancel_left, show l - (i + j) = l - i - j by abel]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hΨ_int_eq i j (l - i - j)

private lemma initial_asymp_of_low {eps : ℝ} (C : CutoffVolterraData eps)
    (g : ZMod 3 → ℝ → ℝ)
    (hg_cont : ∀ l : ZMod 3, ContinuousOn (g l) (Ioc 0 1))
    (hg_low : ∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 / 2 → g l t = C.R l (ω * t) / ω) :
    ∀ l : ZMod 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      |g l t / (volterraCoeffA l * t ^ (volterraAlpha l - 1)) -
        (1 - (if l = 2 then eps * ω * t / (2 * Real.sqrt 3) else 0))| ≤
          M * t ^ ((4 : ℝ) / 3) := by
  have hω_pos : 0 < ω := omega_pos
  intro l
  obtain ⟨M₀, hM₀_nn, h0⟩ := C.asymp0
  obtain ⟨M₁, hM₁_nn, h1⟩ := C.asymp1
  obtain ⟨M₂, hM₂_nn, h2⟩ := C.asymp2
  let M_low : ℝ := max M₀ (max M₁ M₂) * ω ^ ((4 : ℝ) / 3)
  have hM_low_nn : 0 ≤ M_low :=
    mul_nonneg (le_trans hM₀_nn (le_max_left _ _)) (Real.rpow_nonneg hω_pos.le _)
  have hlow_asymp : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      |g l t / (volterraCoeffA l * t ^ (volterraAlpha l - 1)) -
        (1 - (if l = 2 then eps * ω * t / (2 * Real.sqrt 3) else 0))| ≤
          M_low * t ^ ((4 : ℝ) / 3) := by
    intro t ht0 ht12
    rw [hg_low l ht0 ht12]
    have ht1 : t ≤ 1 := ht12.trans (by norm_num)
    have hωt_pos : 0 < ω * t := mul_pos hω_pos ht0
    have hωt_le : ω * t ≤ ω := (mul_le_mul_of_nonneg_left ht1 hω_pos.le).trans_eq (mul_one ω)
    have hωt_rpow : (ω * t) ^ ((4 : ℝ) / 3) = ω ^ ((4 : ℝ) / 3) * t ^ ((4 : ℝ) / 3) :=
      Real.mul_rpow hω_pos.le ht0.le
    have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide
    rcases hl_cases with rfl | rfl | rfl
    · have h0_ne : (0 : ZMod 3) ≠ 2 := by decide
      have hA0 : volterraCoeffA 0 = 2 / 3 := rfl
      have hα0 : volterraAlpha 0 = 2 := rfl
      simp only [h0_ne, ↓reduceIte, sub_zero, hA0, hα0,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      have hrat_eq : (C.R 0 (ω * t) / ω) / ((2 / 3 : ℝ) * t) =
          C.R 0 (ω * t) / ((2 / 3 : ℝ) * (ω * t)) := by
        field_simp [hω_pos.ne', ht0.ne']
      rw [hrat_eq]
      calc
        |C.R 0 (ω * t) / ((2 / 3 : ℝ) * (ω * t)) - 1|
          ≤ M₀ * (ω * t) ^ ((4 : ℝ) / 3) := h0 (ω * t) hωt_pos hωt_le
        _ = (M₀ * ω ^ ((4 : ℝ) / 3)) * t ^ ((4 : ℝ) / 3) := by rw [hωt_rpow]; ring
        _ ≤ M_low * t ^ ((4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left M₀ _) (Real.rpow_nonneg hω_pos.le _))
              (Real.rpow_nonneg ht0.le _)
    · have h1_ne : (1 : ZMod 3) ≠ 2 := by decide
      have hA1 : volterraCoeffA 1 =
          (4 : ℝ) ^ ((1 : ℝ) / 3) / (Real.Gamma (2 / 3) * ω ^ ((4 : ℝ) / 3)) := rfl
      have hα1 : volterraAlpha 1 = 2 / 3 := rfl
      simp only [h1_ne, ↓reduceIte, sub_zero, hA1, hα1,
        show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num]
      have hG2_ne : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have hrat_eq :
          (C.R 1 (ω * t) / ω) /
            ((4 : ℝ) ^ ((1 : ℝ) / 3) / (Real.Gamma (2 / 3) * ω ^ ((4 : ℝ) / 3)) *
              t ^ (-(1 : ℝ) / 3)) =
          C.R 1 (ω * t) /
            ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * (ω * t) ^ (-(1 : ℝ) / 3)) := by
        rw [Real.mul_rpow hω_pos.le ht0.le]
        have hω13 : ω ^ ((4 : ℝ) / 3) * ω ^ (-(1 : ℝ) / 3) = ω := by
          rw [← Real.rpow_add hω_pos, show (4 : ℝ) / 3 + -(1 : ℝ) / 3 = 1 by norm_num,
            Real.rpow_one]
        have ht_ne : t ^ (-(1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
        have hωm13_ne : ω ^ (-(1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
        have hω43_ne : ω ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
        have h4_ne : (4 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hω_pos.ne', hG2_ne, ht_ne, hωm13_ne, hω43_ne, h4_ne]
        rw [show (-(1 / 3 : ℝ)) = -(1 : ℝ) / 3 by norm_num]
        linear_combination C.R 1 (ω * t) * hω13
      rw [hrat_eq]
      calc
        |C.R 1 (ω * t) /
            ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * (ω * t) ^ (-(1 : ℝ) / 3)) - 1|
          ≤ M₁ * (ω * t) ^ ((4 : ℝ) / 3) := h1 (ω * t) hωt_pos hωt_le
        _ = (M₁ * ω ^ ((4 : ℝ) / 3)) * t ^ ((4 : ℝ) / 3) := by rw [hωt_rpow]; ring
        _ ≤ M_low * t ^ ((4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                ((le_max_left M₁ M₂).trans (le_max_right M₀ _))
                (Real.rpow_nonneg hω_pos.le _))
              (Real.rpow_nonneg ht0.le _)
    · have hA2 : volterraCoeffA 2 =
          (4 : ℝ) ^ ((2 : ℝ) / 3) / (Real.Gamma (1 / 3) * ω ^ ((2 : ℝ) / 3)) := rfl
      have hα2 : volterraAlpha 2 = 4 / 3 := rfl
      simp only [↓reduceIte, hA2, hα2,
        show (4 : ℝ) / 3 - 1 = (1 : ℝ) / 3 by norm_num]
      have hG1_ne : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have hrat_eq :
          (C.R 2 (ω * t) / ω) /
            ((4 : ℝ) ^ ((2 : ℝ) / 3) / (Real.Gamma (1 / 3) * ω ^ ((2 : ℝ) / 3)) *
              t ^ ((1 : ℝ) / 3)) =
          C.R 2 (ω * t) /
            ((4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * (ω * t) ^ ((1 : ℝ) / 3)) := by
        rw [Real.mul_rpow hω_pos.le ht0.le]
        have hω23 : ω ^ ((2 : ℝ) / 3) * ω ^ ((1 : ℝ) / 3) = ω := by
          rw [← Real.rpow_add hω_pos, show (2 : ℝ) / 3 + (1 : ℝ) / 3 = 1 by norm_num,
            Real.rpow_one]
        have ht_ne : t ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
        have hω13_ne : ω ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
        have hω23_ne : ω ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
        have h4_ne : (4 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hω_pos.ne', hG1_ne, ht_ne, hω13_ne, hω23_ne, h4_ne]
        calc
          C.R 2 (ω * t) * ω ^ ((2 : ℝ) / 3) * ω ^ ((1 : ℝ) / 3)
            = (ω ^ ((2 : ℝ) / 3) * ω ^ ((1 : ℝ) / 3)) * C.R 2 (ω * t) := by ring
          _ = ω * C.R 2 (ω * t) := by rw [hω23]
      rw [hrat_eq, show eps * ω * t = eps * (ω * t) by ring]
      calc
        |C.R 2 (ω * t) /
            ((4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * (ω * t) ^ ((1 : ℝ) / 3)) -
            (1 - eps * (ω * t) / (2 * Real.sqrt 3))|
          ≤ M₂ * (ω * t) ^ ((4 : ℝ) / 3) := h2 (ω * t) hωt_pos hωt_le
        _ = (M₂ * ω ^ ((4 : ℝ) / 3)) * t ^ ((4 : ℝ) / 3) := by rw [hωt_rpow]; ring
        _ ≤ M_low * t ^ ((4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                ((le_max_right M₁ M₂).trans (le_max_right M₀ _))
                (Real.rpow_nonneg hω_pos.le _))
              (Real.rpow_nonneg ht0.le _)
  let err_fn : ℝ → ℝ := fun t =>
    g l t / (volterraCoeffA l * t ^ (volterraAlpha l - 1)) -
      (1 - (if l = 2 then eps * ω * t / (2 * Real.sqrt 3) else 0))
  have hA_pos : 0 < volterraCoeffA l := by
    have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by clear hlow_asymp err_fn; revert l; decide
    have hG1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    have hG2 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    rcases hl_cases with rfl | rfl | rfl
    · change (0 : ℝ) < 2 / 3; norm_num
    · change (0 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) / (Real.Gamma (2 / 3) * ω ^ ((4 : ℝ) / 3))
      positivity
    · change (0 : ℝ) < (4 : ℝ) ^ ((2 : ℝ) / 3) / (Real.Gamma (1 / 3) * ω ^ ((2 : ℝ) / 3))
      positivity
  have herr_cont : ContinuousOn err_fn (Icc (1 / 2 : ℝ) 1) := by
    have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have hden_cont : ContinuousOn
        (fun t : ℝ => volterraCoeffA l * t ^ (volterraAlpha l - 1)) (Icc (1 / 2 : ℝ) 1) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun x hx => Or.inl (by dsimp only [id]; linarith [hx.1]))
    have hlin_cont : ContinuousOn
        (fun t : ℝ => 1 - (if l = 2 then eps * ω * t / (2 * Real.sqrt 3) else 0))
        (Icc (1 / 2 : ℝ) 1) := by
      by_cases hl2 : l = 2 <;> simp only [hl2, ↓reduceIte]
      · exact continuousOn_const.sub
          ((continuousOn_const.mul continuousOn_id).div_const _)
      · exact continuousOn_const
    exact (((hg_cont l).mono hsub).div hden_cont fun t ht =>
      mul_ne_zero hA_pos.ne' (Real.rpow_pos_of_pos (by linarith [ht.1]) _).ne').sub hlin_cont
  obtain ⟨B_hi, hB_hi⟩ := isCompact_Icc.exists_bound_of_continuousOn herr_cont
  have hB_hi_nn : 0 ≤ B_hi :=
    (norm_nonneg _).trans (hB_hi (1 / 2) ⟨le_rfl, by norm_num⟩)
  refine ⟨max M_low (B_hi * (2 : ℝ) ^ ((4 : ℝ) / 3)),
    le_trans hM_low_nn (le_max_left _ _), fun t ht0 ht1 => ?_⟩
  by_cases ht12 : t ≤ 1 / 2
  · exact (hlow_asymp t ht0 ht12).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))
  · have hmem : t ∈ Icc (1 / 2 : ℝ) 1 := ⟨(not_le.mp ht12).le, ht1⟩
    have h1 : |err_fn t| ≤ B_hi := by simpa [Real.norm_eq_abs] using hB_hi t hmem
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) * t ^ ((4 : ℝ) / 3) := by
      rw [← Real.mul_rpow (by norm_num) ht0.le]
      exact Real.one_le_rpow (by linarith [hmem.1]) (by norm_num)
    calc
      |err_fn t| ≤ B_hi * 1 := by linarith
      _ ≤ B_hi * ((2 : ℝ) ^ ((4 : ℝ) / 3) * t ^ ((4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left h2 hB_hi_nn
      _ = (B_hi * (2 : ℝ) ^ ((4 : ℝ) / 3)) * t ^ ((4 : ℝ) / 3) := by ring
      _ ≤ max M_low (B_hi * (2 : ℝ) ^ ((4 : ℝ) / 3)) * t ^ ((4 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le _)

private lemma integrableOn_bdd_mul_sing {u v : ℝ → ℝ} {C_u C_v t : ℝ}
    (ht0 : 0 < t) (_ht1 : t ≤ 1) (hCu : 0 ≤ C_u) (_hCv : 0 ≤ C_v)
    (hu_m : AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) t)))
    (hv_m : AEStronglyMeasurable v (volume.restrict (Ioo (0 : ℝ) t)))
    (hu_b : ∀ s ∈ Ioo (0 : ℝ) t, |u s| ≤ C_u)
    (hv_b : ∀ s ∈ Ioo (0 : ℝ) t, |v s| ≤ C_v * s ^ (-(1 : ℝ) / 3)) :
    IntegrableOn (fun s => u s * v (t - s)) (Ioo (0 : ℝ) t) volume := by
  have hsing_t : IntegrableOn (fun s : ℝ => (t - s) ^ (-(1 : ℝ) / 3)) (Ioo (0 : ℝ) t) volume := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 : ℝ) / 3)) volume 0 t := by
      have := h1.comp_sub_left t
      rwa [sub_self, sub_zero, IntervalIntegrable.symm_iff] at this
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp h2
  have hv_sub_m : AEStronglyMeasurable (fun s => v (t - s))
      (volume.restrict (Ioo (0 : ℝ) t)) := by
    have hmp : MeasurePreserving (fun s : ℝ => t - s)
        (volume.restrict (Ioo (0 : ℝ) t)) (volume.restrict (Ioo (0 : ℝ) t)) := by
      have hm_sub : Measurable (fun s : ℝ => t - s) := measurable_const.sub measurable_id
      refine ⟨hm_sub, ?_⟩
      ext E hE
      rw [Measure.map_apply hm_sub hE,
        Measure.restrict_apply hE,
        Measure.restrict_apply (hm_sub hE)]
      have himg : (fun s : ℝ => t - s) '' ((fun s : ℝ => t - s) ⁻¹' E ∩ Ioo (0 : ℝ) t) =
          E ∩ Ioo (0 : ℝ) t := by
        ext w
        constructor
        · rintro ⟨s, ⟨hsE, hs0, hst⟩, rfl⟩
          exact ⟨hsE, by linarith, by linarith⟩
        · rintro ⟨hwE, hw0, hwt⟩
          exact ⟨t - w, ⟨by simpa [sub_sub_cancel] using hwE, by linarith, by linarith⟩,
            by ring⟩
      have hS_meas : MeasurableSet ((fun s : ℝ => t - s) ⁻¹' E ∩ Ioo (0 : ℝ) t) :=
        (hm_sub hE).inter (measurableSet_Ioo (a := (0 : ℝ)) (b := t))
      have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        hS_meas
        (f := fun s : ℝ => t - s) (f' := fun _ : ℝ => -1)
        (fun s _ => by
          have hd : HasDerivAt (fun x : ℝ => t - x) (0 - 1) s :=
            (hasDerivAt_const s t).sub (hasDerivAt_id s)
          rw [zero_sub] at hd
          exact hd.hasDerivWithinAt)
        (fun s₁ _ s₂ _ h => by linarith)
        (fun _ => (1 : ℝ≥0∞))
      simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, lintegral_const,
        Measure.restrict_apply_univ] at hjac
      rw [himg] at hjac
      exact hjac.symm
    exact hv_m.comp_measurePreserving hmp
  refine (hsing_t.const_mul (C_u * C_v)).mono' (hu_m.mul hv_sub_m) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := t))] with s ⟨hs0, hst⟩
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |u s| * |v (t - s)|
      ≤ C_u * (C_v * (t - s) ^ (-(1 : ℝ) / 3)) :=
        mul_le_mul (hu_b s ⟨hs0, hst⟩) (hv_b (t - s) ⟨by linarith, by linarith⟩)
          (abs_nonneg _) hCu
    _ = (C_u * C_v) * (t - s) ^ (-(1 : ℝ) / 3) := by ring

private lemma endpointD_eq_rescaled {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    (C : CutoffVolterraData eps) {B_R M_h : ℝ} (hBR_pos : 0 < B_R) (hMh_pos : 0 < M_h)
    (g0 h0 U_gt : ZMod 3 → ℝ → ℝ)
    (hg0_def : ∀ l t, g0 l t = if 0 < t ∧ t ≤ 1 then C.R l (ω * t) / ω else 0)
    (hh0_def : ∀ l t, h0 l t = if 0 < t ∧ t ≤ 1 then cutoffKernelH eps C.R l (ω * t) else 0)
    (hU_def : ∀ l t, U_gt l t = if 1 / 2 < t ∧ t ≤ 1 then h0 l t / t else 0)
    (hh0_meas1 : ∀ j : ZMod 3, AEStronglyMeasurable (h0 j) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hU_meas1 : ∀ j : ZMod 3, AEStronglyMeasurable (U_gt j) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg0_meas1 : ∀ j : ZMod 3, AEStronglyMeasurable (g0 j) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hh0_b1 : ∀ (j : ZMod 3), ∀ s ∈ Ioo (0 : ℝ) 1, |h0 j s| ≤ M_h)
    (hU_b1 : ∀ (j : ZMod 3), ∀ s ∈ Ioo (0 : ℝ) 1, |U_gt j s| ≤ 2 * M_h)
    (hg0_bound : ∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 →
      |g0 l t| ≤ (B_R * ω ^ (-(4 : ℝ) / 3)) * t ^ (-(1 : ℝ) / 3))
    (hg0_eq_conv1 : ∀ l : ZMod 3, 1 * g0 l 1 = mod3Conv h0 g0 l 1) :
    let l_end : ZMod 3 := if eps = 1 then -1 else 1
    C.endpointD = g0 l_end 1 - mod3Conv U_gt g0 l_end 1 := by
  have hω_pos : 0 < ω := omega_pos
  intro l_end
  let χ_t : ℝ → ℝ := fun s => chi_r01 (ω * s)
  have hD_rescaled :
      C.endpointD = mod3Conv h0 (fun k' s => (1 - χ_t s) * g0 k' s) l_end 1 := by
    unfold endpointD
    dsimp only [mod3Conv]
    change (ω ^ 2)⁻¹ * (∑ j : ZMod 3,
        ∫ x in Ioo 0 ω, cutoffKernelH eps C.R j x * (1 - chi_r01 (ω - x)) *
          C.R (l_end - j) (ω - x)) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have himg : (fun s : ℝ => ω * s) '' Ioo (0 : ℝ) 1 = Ioo 0 ω := by
      ext x
      constructor
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        exact ⟨mul_pos hω_pos hs0, (mul_lt_mul_of_pos_left hs1 hω_pos).trans_eq (mul_one ω)⟩
      · rintro ⟨hx0, hxω⟩
        exact ⟨x / ω, ⟨div_pos hx0 hω_pos, (div_lt_one hω_pos).mpr hxω⟩,
          mul_div_cancel₀ x hω_pos.ne'⟩
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
      (f := fun s : ℝ => ω * s) (f' := fun _ : ℝ => ω)
      (fun s _ => by simpa using ((hasDerivAt_id s).const_mul ω).hasDerivWithinAt)
      (fun s₁ _ s₂ _ h => mul_left_cancel₀ hω_pos.ne' h)
      (fun x : ℝ => cutoffKernelH eps C.R j x * (1 - chi_r01 (ω - x)) *
        C.R (l_end - j) (ω - x))
    rw [← himg, hjac, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s ⟨hs0, hs1⟩ => ?_
    have h1s0 : 0 < 1 - s := sub_pos.mpr hs1
    have h1s1 : 1 - s ≤ 1 := sub_le_self 1 hs0.le
    rw [hh0_def j s, hg0_def (l_end - j) (1 - s)]
    dsimp only [χ_t]
    simp only [abs_of_pos hω_pos, smul_eq_mul, hs0, hs1.le, h1s0, h1s1, and_self, ↓reduceIte]
    rw [show ω - ω * s = ω * (1 - s) by ring]
    field_simp [hω_pos.ne']
  have hχg0_m : ∀ k' : ZMod 3,
      AEStronglyMeasurable (fun s => χ_t s * g0 k' s) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun k' =>
      ((continuous_chi_r01.comp (continuous_const.mul continuous_id)).continuousOn.aestronglyMeasurable
        measurableSet_Ioo).mul (hg0_meas1 k')
  have hsplit_1 :
      mod3Conv h0 (fun k' s => (1 - χ_t s) * g0 k' s) l_end 1 =
        g0 l_end 1 - mod3Conv h0 (fun k' s => χ_t s * g0 k' s) l_end 1 := by
    have hg0_1 := hg0_eq_conv1 l_end
    rw [one_mul] at hg0_1
    rw [hg0_1]
    dsimp [mod3Conv]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi_all := integrableOn_bdd_mul_sing zero_lt_one le_rfl (C_u := M_h)
      (C_v := B_R * ω ^ (-(4 : ℝ) / 3)) hMh_pos.le (by positivity)
      (hh0_meas1 j) (hg0_meas1 (l_end - j)) (hh0_b1 j)
      (fun s hs => hg0_bound (l_end - j) hs.1 hs.2.le)
    have hi_χ := integrableOn_bdd_mul_sing zero_lt_one le_rfl (C_u := M_h)
      (C_v := B_R * ω ^ (-(4 : ℝ) / 3)) hMh_pos.le (by positivity)
      (hh0_meas1 j) (hχg0_m (l_end - j)) (hh0_b1 j)
      (fun s hs => by
        rw [abs_mul, abs_of_nonneg (chi_r01_nonneg _)]
        calc
          χ_t s * |g0 (l_end - j) s|
            ≤ 1 * ((B_R * ω ^ (-(4 : ℝ) / 3)) * s ^ (-(1 : ℝ) / 3)) :=
              mul_le_mul (chi_r01_le_one _) (hg0_bound (l_end - j) hs.1 hs.2.le)
                (abs_nonneg _) zero_le_one
          _ = (B_R * ω ^ (-(4 : ℝ) / 3)) * s ^ (-(1 : ℝ) / 3) := one_mul _)
    rw [← integral_sub hi_all hi_χ]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    ring
  have hreflect :
      mod3Conv h0 (fun k' s => χ_t s * g0 k' s) l_end 1 = mod3Conv U_gt g0 l_end 1 := by
    dsimp [mod3Conv]
    have hi_full_k : ∀ r : ZMod 3,
        IntegrableOn (fun s => h0 r s * (χ_t (1 - s) * g0 (l_end - r) (1 - s)))
          (Ioo (0 : ℝ) 1) volume := fun r =>
      integrableOn_bdd_mul_sing zero_lt_one le_rfl (C_u := M_h)
        (C_v := B_R * ω ^ (-(4 : ℝ) / 3)) hMh_pos.le (by positivity)
        (hh0_meas1 r) (hχg0_m (l_end - r)) (hh0_b1 r)
        (fun s hs => by
          rw [abs_mul, abs_of_nonneg (chi_r01_nonneg _)]
          calc
            χ_t s * |g0 (l_end - r) s|
              ≤ 1 * ((B_R * ω ^ (-(4 : ℝ) / 3)) * s ^ (-(1 : ℝ) / 3)) :=
                mul_le_mul (chi_r01_le_one _) (hg0_bound (l_end - r) hs.1 hs.2.le)
                  (abs_nonneg _) zero_le_one
            _ = (B_R * ω ^ (-(4 : ℝ) / 3)) * s ^ (-(1 : ℝ) / 3) := one_mul _)
    have hsplit_half : ∀ j : ZMod 3,
        (∫ s in Ioo (0 : ℝ) 1, h0 j s * (χ_t (1 - s) * g0 (l_end - j) (1 - s))) =
          (∫ s in Ioo (0 : ℝ) (1 / 2), h0 j s * (χ_t (1 - s) * g0 (l_end - j) (1 - s))) +
            ∫ s in Ioo (1 / 2 : ℝ) 1, h0 j s * (χ_t (1 - s) * g0 (l_end - j) (1 - s)) := by
      intro j
      have hi_A : IntegrableOn
          (fun s => h0 j s * (χ_t (1 - s) * g0 (l_end - j) (1 - s))) (Ioc 0 (1 / 2)) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo (hb := eNorm_ne_top)]
        exact (hi_full_k j).mono_set (Ioo_subset_Ioo_right (by norm_num))
      have hi_B : IntegrableOn
          (fun s => h0 j s * (χ_t (1 - s) * g0 (l_end - j) (1 - s))) (Ioc (1 / 2) 1) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo (hb := eNorm_ne_top)]
        exact (hi_full_k j).mono_set (Ioo_subset_Ioo_left (by norm_num))
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hi_A)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hi_B),
        intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simp_rw [hsplit_half]
    rw [Finset.sum_add_distrib]
    have hrefl_low :
        (∑ j : ZMod 3, ∫ s in Ioo (0 : ℝ) (1 / 2),
            h0 j s * (χ_t (1 - s) * g0 (l_end - j) (1 - s))) =
          ∑ j : ZMod 3, ∫ u in Ioo (1 / 2 : ℝ) 1,
            h0 (l_end - j) (1 - u) * (χ_t u * g0 j u) := by
      rw [← Equiv.sum_comp (Equiv.subLeft l_end)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.subLeft_apply, sub_sub_cancel]
      have himg : (fun u : ℝ => 1 - u) '' Ioo (1 / 2 : ℝ) 1 = Ioo (0 : ℝ) (1 / 2) := by
        ext s
        constructor
        · rintro ⟨u, ⟨hu12, hu1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨hs0, hs12⟩; exact ⟨1 - s, ⟨by linarith, by linarith⟩, by ring⟩
      have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Ioo (1 / 2 : ℝ) 1) measurableSet_Ioo
        (f := fun u : ℝ => 1 - u) (f' := fun _ : ℝ => -1)
        (fun u _ => by
          have hd : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) u :=
            (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
          rw [zero_sub] at hd
          exact hd.hasDerivWithinAt)
        (fun u₁ _ u₂ _ h => by linarith)
        (fun s : ℝ => h0 (l_end - j) s * (χ_t (1 - s) * g0 j (1 - s)))
      rw [← himg, hjac]
      simp only [abs_neg, abs_one, one_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      rw [sub_sub_cancel]
    rw [hrefl_low, ← Finset.sum_add_distrib]
    have hrhs_high : ∀ j : ZMod 3,
        (∫ s in Ioo (0 : ℝ) 1, U_gt j s * g0 (l_end - j) (1 - s)) =
          ∫ u in Ioo (1 / 2 : ℝ) 1, U_gt j u * g0 (l_end - j) (1 - u) := by
      intro j
      have hi_U := integrableOn_bdd_mul_sing zero_lt_one le_rfl (C_u := 2 * M_h)
        (C_v := B_R * ω ^ (-(4 : ℝ) / 3)) (by positivity) (by positivity)
        (hU_meas1 j) (hg0_meas1 (l_end - j)) (hU_b1 j)
        (fun s hs => hg0_bound (l_end - j) hs.1 hs.2.le)
      have hi_A : IntegrableOn (fun s => U_gt j s * g0 (l_end - j) (1 - s))
          (Ioc 0 (1 / 2)) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo (hb := eNorm_ne_top)]
        exact hi_U.mono_set (Ioo_subset_Ioo_right (by norm_num))
      have hi_B : IntegrableOn (fun s => U_gt j s * g0 (l_end - j) (1 - s))
          (Ioc (1 / 2) 1) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo (hb := eNorm_ne_top)]
        exact hi_U.mono_set (Ioo_subset_Ioo_left (by norm_num))
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hi_A)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hi_B)]
      have hA0 : (∫ s in (0 : ℝ)..(1 / 2), U_gt j s * g0 (l_end - j) (1 - s)) = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        have hnot : ¬ (1 / 2 < s ∧ s ≤ 1) := fun hc => not_lt_of_ge hs.2 hc.1
        rw [hU_def j s]; simp only [hnot, ↓reduceIte, zero_mul]
      rw [hA0, zero_add, intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simp_rw [hrhs_high]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi_refl :
        IntegrableOn (fun u => h0 (l_end - j) (1 - u) * (χ_t u * g0 j u))
          (Ioo (1 / 2 : ℝ) 1) volume := by
      have hi : IntegrableOn
          (fun s => h0 (l_end - j) s * (χ_t (1 - s) * g0 j (1 - s)))
          (Ioo (0 : ℝ) (1 / 2)) volume := by
        simpa only [sub_sub_cancel] using
          (hi_full_k (l_end - j)).mono_set (Ioo_subset_Ioo_right (by norm_num))
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo (hb := eNorm_ne_top),
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hi ⊢
      have hi2 := hi.comp_sub_left 1
      rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, IntervalIntegrable.symm_iff] at hi2
      exact hi2.congr fun u _ => by simp only [sub_sub_cancel]
    have hi_upper :
        IntegrableOn (fun u => h0 j u * (χ_t (1 - u) * g0 (l_end - j) (1 - u)))
          (Ioo (1 / 2 : ℝ) 1) volume :=
      (hi_full_k j).mono_set (Ioo_subset_Ioo_left (by norm_num))
    rw [← integral_add hi_refl hi_upper]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu12, hu1⟩ => ?_
    have hu0 : 0 < u := lt_trans (by norm_num) hu12
    have h1u0 : 0 < 1 - u := sub_pos.mpr hu1
    have h1u12 : 1 - u < 1 / 2 := by linarith
    have h1u1 : 1 - u ≤ 1 := sub_le_self 1 hu0.le
    have hω1u_pos : 0 < ω * (1 - u) := mul_pos hω_pos h1u0
    have hω1u_le_T : ω * (1 - u) ≤ T_r01 := by unfold T_r01; nlinarith [h1u12, hω_pos]
    have hω1u_le_T' : ω * (1 - u) ≤ T'_r01 := hω1u_le_T.trans T_r01_lt_T'_r01.le
    have hχ_1u : χ_t (1 - u) = 1 :=
      chi_r01_eq_one_of_abs_le (by rw [abs_of_pos hω1u_pos]; exact hω1u_le_T)
    have hlam_refl : lambda_r01 eps j (ω * u) = lambda_r01 eps (l_end - j) (ω * (1 - u)) :=
      lambda_r01_reflect_one heps (add_sub_cancel j l_end) u
    rw [hU_def j u, hh0_def j u, hh0_def (l_end - j) (1 - u), hg0_def j u,
      hg0_def (l_end - j) (1 - u)]
    simp only [hu12, hu0, hu1.le, h1u0, h1u1, and_self, ↓reduceIte, hχ_1u, one_mul]
    unfold cutoffKernelH
    have hωu_pos : 0 < ω * u := mul_pos hω_pos hu0
    simp only [hω1u_pos, hω1u_le_T', hωu_pos, and_self, true_and, ↓reduceIte]
    have hχ_1u' : chi_r01 (ω * (1 - u)) = 1 := hχ_1u
    rw [hχ_1u', mul_one, ← hlam_refl]
    by_cases hωu_T' : ω * u ≤ T'_r01
    · simp only [hωu_T', ↓reduceIte]
      dsimp only [χ_t]
      field_simp [hu0.ne', hω_pos.ne']
      ring
    · simp only [hωu_T', ↓reduceIte]
      have hχu_0 : χ_t u = 0 :=
        chi_r01_eq_zero_of_le_abs (by rw [abs_of_pos hωu_pos]; linarith)
      rw [hχu_0]
      ring
  rw [hD_rescaled, hsplit_1, hreflect]

/-- Part 6 cutoff-removal theorem (`R01` L268–278): constructs `VolterraSolution eps C.endpointD`
with `0 < C.endpointD` from `C : CutoffVolterraData eps`. -/
theorem toVolterraSolution {eps : ℝ} (heps : eps = 1 ∨ eps = -1)
    (C : CutoffVolterraData eps) :
    0 < C.endpointD ∧ Nonempty (VolterraSolution eps C.endpointD) := by
  have hω_pos : 0 < ω := omega_pos
  have hR_pos := C.R_pos_on_Ioc heps
  obtain ⟨B_R, _, hBR_pos, _, _, _, hBR⟩ := C.R_bound_near_zero heps
  -- Rescaled cutoff solution `g0 l t = R l (ω t) / ω`, `h0 l t = cutoffKernelH eps R l (ω t)`:
  let g0 : ZMod 3 → ℝ → ℝ := fun l t =>
    if 0 < t ∧ t ≤ 1 then C.R l (ω * t) / ω else 0
  let h0 : ZMod 3 → ℝ → ℝ := fun l t =>
    if 0 < t ∧ t ≤ 1 then cutoffKernelH eps C.R l (ω * t) else 0
  let h0_ext : ZMod 3 → ℝ → ℝ := fun l t => C.cutoffKernelExt l (ω * t)
  let U_gt : ZMod 3 → ℝ → ℝ := fun l t =>
    if 1 / 2 < t ∧ t ≤ 1 then h0 l t / t else 0
  let g : ZMod 3 → ℝ → ℝ := fun l t => g0 l t - mod3Conv U_gt g0 l t
  -- Bounds and continuity of `h0_ext` and `g0`:
  have hh0_ext_cont : ∀ l : ZMod 3, ContinuousOn (h0_ext l) (Icc 0 1) := fun l =>
    (C.continuousOn_cutoffKernelExt heps l).comp
      (continuous_const.mul continuous_id).continuousOn
      fun t ht => ⟨mul_nonneg hω_pos.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 hω_pos.le).trans_eq (mul_one ω)⟩
  have hh0_eq_ext : ∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 → h0 l t = h0_ext l t := by
    intro l t ht0 ht1
    dsimp [h0, h0_ext]
    simp only [ht0, ht1, and_self, ↓reduceIte]
    exact (C.cutoffKernelExt_eq_of_ne_zero l (mul_pos hω_pos ht0).ne').symm
  have hg0_cont : ∀ l : ZMod 3, ContinuousOn (g0 l) (Ioc 0 1) := by
    intro l
    have h1 : ContinuousOn (fun t : ℝ => C.R l (ω * t) / ω) (Ioc 0 1) :=
      ((C.cont l).comp (continuous_const.mul continuous_id).continuousOn
        fun (t : ℝ) (ht : t ∈ Ioc 0 1) => ⟨mul_pos hω_pos ht.1,
          (mul_le_mul_of_nonneg_left ht.2 hω_pos.le).trans_eq (mul_one ω)⟩).div_const ω
    refine h1.congr fun t ht => ?_
    dsimp [g0]; simp [ht.1, ht.2]
  have hg0_pos : ∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 → 0 < g0 l t := by
    intro l t ht0 ht1
    dsimp [g0]; simp only [ht0, ht1, and_self, ↓reduceIte]
    exact div_pos (hR_pos l (ω * t) (mul_pos hω_pos ht0)
      ((mul_le_mul_of_nonneg_left ht1 hω_pos.le).trans_eq (mul_one ω))) hω_pos
  have hg0_bound : ∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 →
      |g0 l t| ≤ (B_R * ω ^ (-(4 : ℝ) / 3)) * t ^ (-(1 : ℝ) / 3) := by
    intro l t ht0 ht1
    dsimp [g0]; simp only [ht0, ht1, and_self, ↓reduceIte, abs_div, abs_of_pos hω_pos]
    have hR_le := hBR l (ω * t) (mul_pos hω_pos ht0)
      ((mul_le_mul_of_nonneg_left ht1 hω_pos.le).trans_eq (mul_one ω))
    rw [Real.mul_rpow hω_pos.le ht0.le] at hR_le
    calc
      |C.R l (ω * t)| / ω
        ≤ (B_R * (ω ^ (-(1 : ℝ) / 3) * t ^ (-(1 : ℝ) / 3))) / ω :=
          div_le_div_of_nonneg_right hR_le hω_pos.le
      _ = B_R * (ω ^ (-(1 : ℝ) / 3) * ω ^ (-1 : ℝ)) * t ^ (-(1 : ℝ) / 3) := by
          rw [Real.rpow_neg_one]; ring
      _ = (B_R * ω ^ (-(4 : ℝ) / 3)) * t ^ (-(1 : ℝ) / 3) := by
          rw [← Real.rpow_add hω_pos]; congr 2; norm_num
  -- Uniform bound `M_h` on `|h0_ext l t|` over `l : ZMod 3` and `t ∈ [0, 1]`:
  obtain ⟨M_h0, hMh0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh0_ext_cont 0)
  obtain ⟨M_h1, hMh1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh0_ext_cont 1)
  obtain ⟨M_h2, hMh2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh0_ext_cont 2)
  let M_h : ℝ := max 1 (max M_h0 (max M_h1 M_h2))
  have hMh_pos : 0 < M_h := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh0_le : ∀ (l : ZMod 3) {t : ℝ}, 0 ≤ t → t ≤ 1 → |h0_ext l t| ≤ M_h := by
    intro l t ht0 ht1
    have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide
    rcases hl_cases with rfl | rfl | rfl
    · exact (le_of_eq (Real.norm_eq_abs _).symm).trans
        ((hMh0 t ⟨ht0, ht1⟩).trans ((le_max_left M_h0 _).trans (le_max_right 1 _)))
    · exact (le_of_eq (Real.norm_eq_abs _).symm).trans
        ((hMh1 t ⟨ht0, ht1⟩).trans
          ((le_max_left M_h1 M_h2).trans ((le_max_right M_h0 _).trans (le_max_right 1 _))))
    · exact (le_of_eq (Real.norm_eq_abs _).symm).trans
        ((hMh2 t ⟨ht0, ht1⟩).trans
          ((le_max_right M_h1 M_h2).trans ((le_max_right M_h0 _).trans (le_max_right 1 _))))
  -- Step 1: Rescaled equation `t * g0 l t = mod3Conv h0 g0 l t` on `(0, 1]`:
  have hg0_eq_conv : ∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 →
      t * g0 l t = mod3Conv h0 g0 l t := by
    intro l t ht0 ht1
    have hξω : ω * t ≤ ω := (mul_le_mul_of_nonneg_left ht1 hω_pos.le).trans_eq (mul_one ω)
    have hR_eq := C.eq_conv l (ω * t) (mul_pos hω_pos ht0) hξω
    dsimp [g0, mod3Conv]
    simp only [ht0, ht1, and_self, ↓reduceIte]
    have hdiv := congrArg (fun z : ℝ => z / ω ^ 2) hR_eq
    have hlhs : (ω * t * C.R l (ω * t)) / ω ^ 2 = t * (C.R l (ω * t) / ω) := by
      field_simp [hω_pos.ne']
    rw [hlhs, Finset.sum_div] at hdiv
    rw [hdiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    -- Change of variable `s = ω * u` on `Ioo 0 t`:
    have himg : (fun u : ℝ => ω * u) '' Ioo 0 t = Ioo 0 (ω * t) := by
      ext s
      constructor
      · rintro ⟨u, ⟨hu0, hut⟩, rfl⟩
        exact ⟨mul_pos hω_pos hu0, mul_lt_mul_of_pos_left hut hω_pos⟩
      · rintro ⟨hs0, hst⟩
        refine ⟨s / ω, ⟨div_pos hs0 hω_pos, (div_lt_iff₀ hω_pos).mpr (by linarith)⟩,
          mul_div_cancel₀ s hω_pos.ne'⟩
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioo 0 t) measurableSet_Ioo
      (f := fun u : ℝ => ω * u) (f' := fun _ : ℝ => ω)
      (fun u _ => by simpa using ((hasDerivAt_id u).const_mul ω).hasDerivWithinAt)
      (fun u₁ _ u₂ _ h => mul_left_cancel₀ hω_pos.ne' h)
      (fun s : ℝ => cutoffKernelH eps C.R j s * C.R (l - j) (ω * t - s))
    rw [← himg, hjac]
    simp only [abs_of_pos hω_pos, smul_eq_mul, integral_const_mul]
    rw [show ω * (∫ x in Ioo 0 t, cutoffKernelH eps C.R j (ω * x) *
          C.R (l - j) (ω * t - ω * x)) / ω ^ 2 =
        (∫ x in Ioo 0 t, cutoffKernelH eps C.R j (ω * x) *
          C.R (l - j) (ω * t - ω * x)) / ω by
      field_simp [hω_pos.ne'],
      ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hut⟩ => ?_
    have hu1 : u ≤ 1 := hut.le.trans ht1
    have htu0 : 0 < t - u := sub_pos.mpr hut
    have htu1 : t - u ≤ 1 := (sub_le_self t hu0.le).trans ht1
    dsimp [h0]
    simp only [hu0, hu1, htu0, htu1, and_self, ↓reduceIte]
    rw [show ω * t - ω * u = ω * (t - u) by ring, mul_div_assoc]
  -- Step 2: `g l t = g0 l t` on `(0, 1/2]`, and continuity of `g l` on `Ioc 0 1`:
  have hg_eq_g0_low : ∀ (l : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 / 2 → g l t = g0 l t := by
    intro l t _ ht12
    dsimp [g, mod3Conv]
    suffices h0_sum : (∑ j : ZMod 3, ∫ s in Ioo 0 t, U_gt j s * g0 (l - j) (t - s)) = 0 by
      rw [h0_sum, sub_zero]
    refine Finset.sum_eq_zero fun j _ =>
      setIntegral_eq_zero_of_forall_eq_zero fun s ⟨_, hst⟩ => ?_
    have hnot : ¬ (1 / 2 < s ∧ s ≤ 1) := fun hc => by linarith
    dsimp only [U_gt]; simp only [hnot, ↓reduceIte, zero_mul]
  have hH_eq_low :
      volterraKernel eps g = fun l t => if 0 < t ∧ t ≤ 1 / 2 then h0 l t else 0 := by
    ext l t
    unfold volterraKernel
    by_cases ht : 0 < t ∧ t ≤ 1 / 2
    · simp only [ht, and_self, ↓reduceIte, hg_eq_g0_low l ht.1 ht.2]
      have ht1 : t ≤ 1 := ht.2.trans (by norm_num)
      dsimp [h0, g0]
      simp only [ht.1, ht1, and_self, ↓reduceIte]
      unfold cutoffKernelH
      have hωt_pos : 0 < ω * t := mul_pos hω_pos ht.1
      have hωt_le_T : ω * t ≤ T_r01 := by
        unfold T_r01
        nlinarith [ht.2, hω_pos]
      have hωt_le_T' : ω * t ≤ T'_r01 := hωt_le_T.trans T_r01_lt_T'_r01.le
      simp only [hωt_pos, hωt_le_T', and_self, ↓reduceIte,
        chi_r01_eq_one_of_abs_le (by rw [abs_of_pos hωt_pos]; exact hωt_le_T), mul_one]
      unfold lambda_r01
      field_simp [hω_pos.ne']
    · simp only [ht, ↓reduceIte]
  -- Continuity of `mod3Conv U_gt g0 l` on `Icc 0 1` (hence `ContinuousOn (g l) (Ioc 0 1)`):
  have hsing_half_int : IntegrableOn (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) (Ioo 0 (1 / 2)) volume := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h1
  have hsing_t_int : ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      IntegrableOn (fun s : ℝ => (t - s) ^ (-(1 : ℝ) / 3)) (Ioo 0 t) volume := by
    intro t ht0 _
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 : ℝ) / 3)) volume 0 t := by
      have := h1.comp_sub_left t
      rwa [sub_self, sub_zero, IntervalIntegrable.symm_iff] at this
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp h2
  have hconv_U_cont : ∀ l : ZMod 3, ContinuousOn (mod3Conv U_gt g0 l) (Icc 0 1) := by
    intro l
    unfold mod3Conv
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    -- Express `∫ s in Ioo 0 t, U_gt j s * g0 (l - j) (t - s)` as an integral over `Ioo 0 (1 / 2)`
    -- via `u = t - s`:
    let q_ext : ℝ → ℝ := fun w =>
      h0_ext j (max (1 / 2) (min 1 w)) / max (1 / 2) (min 1 w)
    have hq_cont : Continuous q_ext := by
      have hclamp : Continuous (fun w : ℝ => max (1 / 2 : ℝ) (min 1 w)) :=
        continuous_const.max (continuous_const.min continuous_id)
      have hmem : ∀ w : ℝ, max (1 / 2 : ℝ) (min 1 w) ∈ Icc (0 : ℝ) 1 := fun w =>
        ⟨le_trans (by norm_num) (le_max_left _ _), max_le (by norm_num) (min_le_left _ _)⟩
      exact ((hh0_ext_cont j).comp_continuous hclamp hmem).div hclamp
        fun w => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)).ne'
    have hq_le : ∀ w : ℝ, |q_ext w| ≤ 2 * M_h := by
      intro w
      dsimp [q_ext]
      set m := max (1 / 2 : ℝ) (min 1 w)
      have hm_ge : (1 / 2 : ℝ) ≤ m := le_max_left _ _
      have hm_le : m ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) hm_ge)]
      calc
        |h0_ext j m| / m ≤ M_h / (1 / 2 : ℝ) :=
          div_le_div₀ hMh_pos.le (hh0_le j (by linarith) hm_le) (by norm_num) hm_ge
        _ = 2 * M_h := by ring
    let Φ_U : ℝ → ℝ → ℝ := fun t u =>
      if u < t - 1 / 2 then q_ext (t - u) * g0 (l - j) u else 0
    have hrewrite : ∀ t ∈ Icc (0 : ℝ) 1,
        (∫ s in Ioo 0 t, U_gt j s * g0 (l - j) (t - s)) =
          ∫ u in Ioo 0 (1 / 2), Φ_U t u := by
      intro t ⟨ht0, ht1⟩
      by_cases ht12 : t ≤ 1 / 2
      · have hlhs0 : (∫ s in Ioo 0 t, U_gt j s * g0 (l - j) (t - s)) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s ⟨_, hst⟩ => by
            have hnot : ¬ (1 / 2 < s ∧ s ≤ 1) := fun hc => by linarith
            dsimp only [U_gt]; simp only [hnot, ↓reduceIte, zero_mul]
        have hrhs0 : (∫ u in Ioo 0 (1 / 2), Φ_U t u) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun u ⟨hu0, _⟩ => by
            have hnot : ¬ (u < t - 1 / 2) := by linarith
            dsimp only [Φ_U]; simp only [hnot, ↓reduceIte]
        rw [hlhs0, hrhs0]
      · have ht_gt12 : 1 / 2 < t := not_le.mp ht12
        -- Split `Ioo 0 t` at `1 / 2` (`U_gt = 0` on `(0, 1/2]`):
        have hU_int_low : IntegrableOn (fun s => U_gt j s * g0 (l - j) (t - s))
            (Ioc 0 (1 / 2)) volume := by
          refine (integrableOn_zero (s := Ioc 0 (1 / 2))).congr_fun (fun s hs => ?_)
            measurableSet_Ioc
          have hnot : ¬ (1 / 2 < s ∧ s ≤ 1) := fun hc => not_lt_of_ge hs.2 hc.1
          dsimp only [U_gt]; simp only [hnot, ↓reduceIte, zero_mul]
        have hU_int_high : IntegrableOn (fun s => U_gt j s * g0 (l - j) (t - s))
            (Ioc (1 / 2) t) volume := by
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          have hsub_oo : Ioo (1 / 2) t ⊆ Ioo 0 t :=
            Ioo_subset_Ioo_left (by norm_num)
          have hmaj := ((hsing_t_int (lt_trans (by norm_num) ht_gt12) ht1).mono_set
            hsub_oo).const_mul ((2 * M_h) * (B_R * ω ^ (-(4 : ℝ) / 3)))
          have hmeas_hi : AEStronglyMeasurable
              (fun s => U_gt j s * g0 (l - j) (t - s)) (volume.restrict (Ioo (1 / 2) t)) := by
            have hc_hi : ContinuousOn (fun s => q_ext s * g0 (l - j) (t - s)) (Ioo (1 / 2) t) :=
              hq_cont.continuousOn.mul
                ((hg0_cont (l - j)).comp (continuous_const.sub continuous_id).continuousOn
                  fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, ht1]⟩)
            refine (hc_hi.aestronglyMeasurable measurableSet_Ioo).congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨hs12, hst⟩
            have hs1 : s ≤ 1 := hst.le.trans ht1
            dsimp [U_gt, q_ext]
            simp only [hs12, hs1, and_self, ↓reduceIte, min_eq_right hs1,
              max_eq_right hs12.le, hh0_eq_ext j (lt_trans (by norm_num) hs12) hs1]
          refine hmaj.mono' hmeas_hi ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨hs12, hst⟩
          have hs1 : s ≤ 1 := hst.le.trans ht1
          rw [Real.norm_eq_abs, abs_mul]
          have hU_eq : U_gt j s = q_ext s := by
            dsimp [U_gt, q_ext]
            simp only [hs12, hs1, and_self, ↓reduceIte, min_eq_right hs1,
              max_eq_right hs12.le, hh0_eq_ext j (lt_trans (by norm_num) hs12) hs1]
          rw [hU_eq]
          calc
            |q_ext s| * |g0 (l - j) (t - s)|
              ≤ (2 * M_h) * ((B_R * ω ^ (-(4 : ℝ) / 3)) * (t - s) ^ (-(1 : ℝ) / 3)) :=
                mul_le_mul (hq_le s) (hg0_bound (l - j) (by linarith) (by linarith))
                  (abs_nonneg _) (by positivity)
            _ = (2 * M_h) * (B_R * ω ^ (-(4 : ℝ) / 3)) * (t - s) ^ (-(1 : ℝ) / 3) := by ring
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith),
          ← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hU_int_low)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_gt12.le).mpr hU_int_high)]
        have hlow0 : (∫ s in (0 : ℝ)..(1 / 2), U_gt j s * g0 (l - j) (t - s)) = 0 := by
          rw [intervalIntegral.integral_of_le (by norm_num)]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
          have hnot : ¬ (1 / 2 < s ∧ s ≤ 1) := fun hc => not_lt_of_ge hs.2 hc.1
          dsimp only [U_gt]; simp only [hnot, ↓reduceIte, zero_mul]
        rw [hlow0, zero_add]
        -- Substitute `s = t - u` on `(1 / 2)..t`:
        have hsub := intervalIntegral.integral_comp_sub_left
          (f := fun u : ℝ => U_gt j (t - u) * g0 (l - j) u) (a := 1 / 2) (b := t) t
        rw [sub_self] at hsub
        have hrewrite_int :
            (∫ s in (1 / 2 : ℝ)..t, U_gt j s * g0 (l - j) (t - s)) =
              ∫ u in (0 : ℝ)..(t - 1 / 2), U_gt j (t - u) * g0 (l - j) u := by
          have h1 : (∫ s in (1 / 2 : ℝ)..t, U_gt j (t - (t - s)) * g0 (l - j) (t - s)) =
              ∫ s in (1 / 2 : ℝ)..t, U_gt j s * g0 (l - j) (t - s) :=
            intervalIntegral.integral_congr fun s _ => by rw [sub_sub_cancel]
          rw [← h1, hsub]
        rw [hrewrite_int, intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        -- Extend `Ioo 0 (t - 1/2)` to `Ioo 0 (1/2)` via `Φ_U t`:
        have hΦ_A : IntegrableOn (Φ_U t) (Ioc 0 (t - 1 / 2)) volume := by
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          have h1 : IntegrableOn (fun u => U_gt j (t - u) * g0 (l - j) u)
              (Ioo 0 (t - 1 / 2)) volume := by
            have hi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_gt12.le).mpr
              hU_int_high).comp_sub_left t
            rw [sub_self, IntervalIntegrable.symm_iff] at hi
            have hi2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hi
            refine hi2.congr_fun (fun u _ => ?_) measurableSet_Ioo
            dsimp only
            rw [sub_sub_cancel]
          refine h1.congr_fun (fun u ⟨hu0, hut⟩ => ?_) measurableSet_Ioo
          have htu_gt : 1 / 2 < t - u := by linarith
          have htu_le1 : t - u ≤ 1 := by linarith
          dsimp only [Φ_U, U_gt, q_ext]
          simp only [htu_gt, htu_le1, and_self, hut, ↓reduceIte, min_eq_right htu_le1,
            max_eq_right htu_gt.le, hh0_eq_ext j (lt_trans (by norm_num) htu_gt) htu_le1]
        have hΦ_B : IntegrableOn (Φ_U t) (Ioc (t - 1 / 2) (1 / 2)) volume := by
          refine (integrableOn_zero (s := Ioc (t - 1 / 2) (1 / 2))).congr_fun
            (fun u hu => ?_) measurableSet_Ioc
          have hnot : ¬ (u < t - 1 / 2) := not_lt_of_ge hu.1.le
          dsimp only [Φ_U]; simp only [hnot, ↓reduceIte]
        symm
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num),
          ← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hΦ_A)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hΦ_B)]
        have hB0 : (∫ u in (t - 1 / 2)..(1 / 2 : ℝ), Φ_U t u) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
          have hnot : ¬ (u < t - 1 / 2) := not_lt_of_ge hu.1.le
          dsimp only [Φ_U]; simp only [hnot, ↓reduceIte]
        rw [hB0, add_zero, intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hut⟩ => ?_
        have htu_gt : 1 / 2 < t - u := by linarith
        have htu_le1 : t - u ≤ 1 := by linarith
        dsimp only [Φ_U, U_gt, q_ext]
        simp only [hut, htu_gt, htu_le1, and_self, ↓reduceIte, min_eq_right htu_le1,
          max_eq_right htu_gt.le, hh0_eq_ext j (lt_trans (by norm_num) htu_gt) htu_le1]
    refine ContinuousOn.congr (f := fun t => ∫ u in Ioo 0 (1 / 2), Φ_U t u) ?_
      (fun t ht => hrewrite t ht)
    intro t₀ ht₀
    let bound_fn : ℝ → ℝ := fun u =>
      (2 * M_h) * (B_R * ω ^ (-(4 : ℝ) / 3)) * u ^ (-(1 : ℝ) / 3)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound_fn ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      have hc : ContinuousOn (fun u : ℝ => q_ext (t - u) * g0 (l - j) u) (Ioo 0 (1 / 2)) :=
        (hq_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
          ((hg0_cont (l - j)).mono (fun u hu => ⟨hu.1, hu.2.le.trans (by norm_num)⟩))
      have hind := (hc.aestronglyMeasurable (μ := volume) measurableSet_Ioo).indicator
        (measurableSet_Iio (a := t - 1 / 2))
      refine hind.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      dsimp only [Φ_U, Set.indicator]; simp only [Set.mem_Iio]
    · filter_upwards [self_mem_nhdsWithin] with t _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, hu12⟩
      dsimp [Φ_U, bound_fn]
      split_ifs with hlt
      · rw [abs_mul]
        calc
          |q_ext (t - u)| * |g0 (l - j) u|
            ≤ (2 * M_h) * ((B_R * ω ^ (-(4 : ℝ) / 3)) * u ^ (-(1 : ℝ) / 3)) :=
              mul_le_mul (hq_le (t - u))
                (hg0_bound (l - j) hu0 (hu12.le.trans (by norm_num)))
                (abs_nonneg _) (by positivity)
          _ = (2 * M_h) * (B_R * ω ^ (-(4 : ℝ) / 3)) * u ^ (-(1 : ℝ) / 3) := by ring
      · rw [abs_zero]; positivity
    · exact hsing_half_int.const_mul _
    · -- Continuity in `t` at `t₀` for all `u ≠ t₀ - 1 / 2`:
      have hae_ne : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))), u ≠ t₀ - 1 / 2 := by
        rw [ae_iff]
        have hset : { u : ℝ | ¬ u ≠ t₀ - 1 / 2 } = ({t₀ - 1 / 2} : Set ℝ) := by ext u; simp
        rw [hset]
        exact nonpos_iff_eq_zero.mp
          ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with u _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hopen : IsOpen { t : ℝ | u < t - 1 / 2 } :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const)
        have hev : (fun t => Φ_U t u) =ᶠ[𝓝 t₀] fun t => q_ext (t - u) * g0 (l - j) u := by
          filter_upwards [hopen.mem_nhds hlt] with t ht
          dsimp only [Φ_U]; simp only [ht, ↓reduceIte]
        have hc_at : ContinuousAt (fun t : ℝ => q_ext (t - u) * g0 (l - j) u) t₀ :=
          ((hq_cont.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousAt
        exact (hc_at.congr hev.symm).continuousWithinAt
      · have hopen : IsOpen { t : ℝ | t - 1 / 2 < u } :=
          isOpen_lt (continuous_id.sub continuous_const) continuous_const
        have hev : (fun t => Φ_U t u) =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hgt] with t ht
          have hnot : ¬ (u < t - 1 / 2) := not_lt_of_gt ht
          dsimp only [Φ_U]; simp only [hnot, ↓reduceIte]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hg_cont : ∀ l : ZMod 3, ContinuousOn (g l) (Ioc 0 1) := fun l =>
    (hg0_cont l).sub ((hconv_U_cont l).mono Ioc_subset_Icc_self)
  -- Step 3: Cutoff-removed Volterra equation `t * g l t = mod3Conv (volterraKernel eps g) g l t`
  -- on `(0, 1]` (`R01` L273–275):
  have hint_bdd_sing :
      ∀ {u v : ℝ → ℝ} {C_u C_v t : ℝ}, 0 < t → t ≤ 1 → 0 ≤ C_u → 0 ≤ C_v →
        AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) t)) →
        AEStronglyMeasurable v (volume.restrict (Ioo (0 : ℝ) t)) →
        (∀ s ∈ Ioo (0 : ℝ) t, |u s| ≤ C_u) →
        (∀ s ∈ Ioo (0 : ℝ) t, |v s| ≤ C_v * s ^ (-(1 : ℝ) / 3)) →
        IntegrableOn (fun s => u s * v (t - s)) (Ioo (0 : ℝ) t) volume :=
    fun ht0 ht1 hCu hCv hu_m hv_m hu_b hv_b =>
      integrableOn_bdd_mul_sing ht0 ht1 hCu hCv hu_m hv_m hu_b hv_b
  let H_low : ZMod 3 → ℝ → ℝ := fun l t => if 0 < t ∧ t ≤ 1 / 2 then h0 l t else 0
  have hh0_meas : ∀ (j : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 →
      AEStronglyMeasurable (h0 j) (volume.restrict (Ioo 0 t)) := by
    intro j t ht0 ht1
    refine (((hh0_ext_cont j).mono
      (fun (s : ℝ) (hs : s ∈ Ioo 0 t) => ⟨hs.1.le, hs.2.le.trans ht1⟩)).aestronglyMeasurable measurableSet_Ioo).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hh0_eq_ext j hs.1 (hs.2.le.trans ht1)).symm
  have hU_meas : ∀ (j : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 →
      AEStronglyMeasurable (U_gt j) (volume.restrict (Ioo 0 t)) := by
    intro j t ht0 ht1
    have hinv_m : AEStronglyMeasurable (fun s : ℝ => s⁻¹) (volume.restrict (Ioo 0 t)) :=
      (continuousOn_id.inv₀ fun (x : ℝ) (hs : x ∈ Ioo 0 t) => hs.1.ne').aestronglyMeasurable measurableSet_Ioo
    have hdiv_m : AEStronglyMeasurable (fun s => h0 j s / s) (volume.restrict (Ioo 0 t)) :=
      ((hh0_meas j ht0 ht1).mul hinv_m).congr
        (Eventually.of_forall fun s => (div_eq_mul_inv (h0 j s) s).symm)
    refine (hdiv_m.indicator (measurableSet_Ioc (a := (1 / 2 : ℝ)) (b := 1))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    dsimp only [U_gt, Set.indicator]; simp only [Set.mem_Ioc]
  have hHlow_meas : ∀ (j : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 →
      AEStronglyMeasurable (H_low j) (volume.restrict (Ioo 0 t)) := by
    intro j t ht0 ht1
    refine ((hh0_meas j ht0 ht1).indicator (measurableSet_Ioc (a := (0 : ℝ)) (b := 1 / 2))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    dsimp only [H_low, Set.indicator]; simp only [Set.mem_Ioc]
  have hg0_meas : ∀ (j : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 →
      AEStronglyMeasurable (g0 j) (volume.restrict (Ioo 0 t)) := fun j t _ ht1 =>
    ((hg0_cont j).mono (fun (s : ℝ) (hs : s ∈ Ioo 0 t) => ⟨hs.1, hs.2.le.trans ht1⟩)).aestronglyMeasurable
      measurableSet_Ioo
  have hUg0_meas : ∀ (j : ZMod 3) {t : ℝ}, 0 < t → t ≤ 1 →
      AEStronglyMeasurable (mod3Conv U_gt g0 j) (volume.restrict (Ioo 0 t)) := fun j t _ ht1 =>
    ((hconv_U_cont j).mono (fun (s : ℝ) (hs : s ∈ Ioo 0 t) => ⟨hs.1.le, hs.2.le.trans ht1⟩)).aestronglyMeasurable
      measurableSet_Ioo
  have hUg0_bound : ∀ (j : ZMod 3) {t : ℝ}, 0 ≤ t → t ≤ 1 →
      |mod3Conv U_gt g0 j t| ≤ 9 * M_h * (B_R * ω ^ (-(4 : ℝ) / 3)) := by
    intro j t ht0 ht1
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · dsimp [mod3Conv]; simp; positivity
    · dsimp [mod3Conv]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcard : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
      have hsing_val : (∫ s in Ioo 0 t, (t - s) ^ (-(1 : ℝ) / 3)) ≤ 3 / 2 := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht_pos.le]
        have hsub := intervalIntegral.integral_comp_sub_left
          (f := fun u : ℝ => u ^ (-(1 : ℝ) / 3)) (a := 0) (b := t) t
        rw [sub_self, sub_zero] at hsub
        rw [hsub, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))]
        simp only [show -(1 : ℝ) / 3 + 1 = 2 / 3 by norm_num,
          Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0), sub_zero]
        have ht_rpow : t ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by norm_num)
        nlinarith
      calc
        (∑ r : ZMod 3, |∫ s in Ioo 0 t, U_gt r s * g0 (j - r) (t - s)|)
          ≤ ∑ _r : ZMod 3, 3 * M_h * (B_R * ω ^ (-(4 : ℝ) / 3)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            refine (le_of_eq (Real.norm_eq_abs _).symm).trans
              ((MeasureTheory.norm_integral_le_integral_norm _).trans ?_)
            have hint_norm : IntegrableOn
                (fun s => (2 * M_h) * (B_R * ω ^ (-(4 : ℝ) / 3)) * (t - s) ^ (-(1 : ℝ) / 3))
                (Ioo 0 t) volume :=
              (hsing_t_int ht_pos ht1).const_mul _
            have hint_fn := hint_bdd_sing ht_pos ht1
              (C_u := 2 * M_h) (C_v := B_R * ω ^ (-(4 : ℝ) / 3))
              (by positivity) (by positivity)
              (hU_meas r ht_pos ht1) (hg0_meas (j - r) ht_pos ht1)
              (fun s hs => by
                dsimp [U_gt]
                split_ifs with hc
                · rw [abs_div, abs_of_pos hs.1, hh0_eq_ext r hs.1 hc.2]
                  calc
                    |h0_ext r s| / s ≤ M_h / (1 / 2 : ℝ) :=
                      div_le_div₀ hMh_pos.le (hh0_le r hs.1.le hc.2) (by norm_num) hc.1.le
                    _ = 2 * M_h := by ring
                · rw [abs_zero]; positivity)
              (fun s hs => hg0_bound (j - r) hs.1 (hs.2.le.trans ht1))
            refine (setIntegral_mono_on hint_fn.norm hint_norm measurableSet_Ioo fun s hs => ?_).trans ?_
            · rw [Real.norm_eq_abs, abs_mul]
              have hU_le : |U_gt r s| ≤ 2 * M_h := by
                dsimp [U_gt]
                split_ifs with hc
                · rw [abs_div, abs_of_pos hs.1, hh0_eq_ext r hs.1 hc.2]
                  calc
                    |h0_ext r s| / s ≤ M_h / (1 / 2 : ℝ) :=
                      div_le_div₀ hMh_pos.le (hh0_le r hs.1.le hc.2) (by norm_num) hc.1.le
                    _ = 2 * M_h := by ring
                · rw [abs_zero]; positivity
              calc
                |U_gt r s| * |g0 (j - r) (t - s)|
                  ≤ (2 * M_h) * ((B_R * ω ^ (-(4 : ℝ) / 3)) * (t - s) ^ (-(1 : ℝ) / 3)) :=
                    mul_le_mul hU_le (hg0_bound (j - r) (by linarith [hs.2]) (by linarith [hs.1]))
                      (abs_nonneg _) (by positivity)
                _ = (2 * M_h) * (B_R * ω ^ (-(4 : ℝ) / 3)) * (t - s) ^ (-(1 : ℝ) / 3) := by ring
            · rw [integral_const_mul]
              have : 0 ≤ (2 * M_h) * (B_R * ω ^ (-(4 : ℝ) / 3)) := by positivity
              nlinarith
        _ = 9 * M_h * (B_R * ω ^ (-(4 : ℝ) / 3)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  -- Convolution associativity `(H_low * (U_gt * g0)) l t = ((H_low * U_gt) * g0) l t`
  -- and `(H_low * U_gt) = (h0 * U_gt)` for `0 < t ≤ 1`:
  have hHU_eq_h0U : ∀ (m : ZMod 3) {w : ℝ}, 0 < w → w ≤ 1 →
      mod3Conv H_low U_gt m w = mod3Conv h0 U_gt m w := by
    intro m w _ hw1
    dsimp [mod3Conv]
    refine Finset.sum_congr rfl fun i _ =>
      setIntegral_congr_fun measurableSet_Ioo fun s ⟨hs0, hsw⟩ => ?_
    by_cases hs12 : s ≤ 1 / 2
    · dsimp only [H_low]; simp only [hs0, hs12, and_self, ↓reduceIte]
    · -- When `s > 1 / 2` and `w ≤ 1`, `w - s < 1 / 2`, so `U_gt (m - i) (w - s) = 0`!
      have hnot : ¬ (1 / 2 < w - s ∧ w - s ≤ 1) := fun hc => by linarith
      dsimp only [U_gt]; simp only [hnot, ↓reduceIte, mul_zero]
  -- Now prove `t * g l t = mod3Conv (volterraKernel eps g) g l t` on `(0, 1]`:
  have hg_eq_conv : ∀ l : ZMod 3, ∀ t : ℝ, 0 < t → t ≤ 1 →
      t * g l t = mod3Conv (volterraKernel eps g) g l t := by
    intro l t ht0 ht1
    rw [hH_eq_low]
    change t * (g0 l t - mod3Conv U_gt g0 l t) = mod3Conv H_low (fun r w => g0 r w - mod3Conv U_gt g0 r w) l t
    -- Split `h0 = H_low + s * U_gt` on `Ioo 0 t`:
    let sU : ZMod 3 → ℝ → ℝ := fun j s => s * U_gt j s
    have hh0_split : ∀ j : ZMod 3, ∀ s ∈ Ioo 0 t, h0 j s = H_low j s + sU j s := by
      intro j s ⟨hs0, hst⟩
      have hs1 : s ≤ 1 := hst.le.trans ht1
      dsimp [H_low, sU, U_gt]
      by_cases hs12 : s ≤ 1 / 2
      · have hnot : ¬ (1 / 2 < s ∧ s ≤ 1) := fun hc => not_lt_of_ge hs12 hc.1
        simp only [hs0, hs12, and_self, hnot, ↓reduceIte, mul_zero, add_zero]
      · have hgt12 : 1 / 2 < s := not_le.mp hs12
        simp only [hs0, hs12, and_false, hgt12, hs1, and_self, ↓reduceIte, zero_add]
        exact (mul_div_cancel₀ _ hs0.ne').symm
    have hH_le : ∀ (j : ZMod 3) (s : ℝ), s ∈ Ioo 0 t → |H_low j s| ≤ M_h := by
      intro j s ⟨hs0, hst⟩
      dsimp [H_low]
      split_ifs with hc
      · rw [hh0_eq_ext j hs0 (hst.le.trans ht1)]
        exact hh0_le j hs0.le (hst.le.trans ht1)
      · rw [abs_zero]; exact hMh_pos.le
    have hU_le : ∀ (j : ZMod 3) (s : ℝ), s ∈ Ioo 0 t → |U_gt j s| ≤ 2 * M_h := by
      intro j s ⟨hs0, hst⟩
      dsimp [U_gt]
      split_ifs with hc
      · rw [abs_div, abs_of_pos hs0, hh0_eq_ext j hs0 hc.2]
        calc
          |h0_ext j s| / s ≤ M_h / (1 / 2 : ℝ) :=
            div_le_div₀ hMh_pos.le (hh0_le j hs0.le hc.2) (by norm_num) hc.1.le
          _ = 2 * M_h := by ring
      · rw [abs_zero]; positivity
    have hh0_b : ∀ (j : ZMod 3) (s : ℝ), s ∈ Ioo 0 t → |h0 j s| ≤ M_h := by
      intro j s ⟨hs0, hst⟩
      rw [hh0_eq_ext j hs0 (hst.le.trans ht1)]
      exact hh0_le j hs0.le (hst.le.trans ht1)
    -- Linearity `mod3Conv h0 g0 l t = mod3Conv H_low g0 l t + mod3Conv sU g0 l t`:
    have hh0_add : mod3Conv h0 g0 l t = mod3Conv H_low g0 l t + mod3Conv sU g0 l t := by
      dsimp [mod3Conv]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi1 := hint_bdd_sing ht0 ht1 (C_u := M_h) (C_v := B_R * ω ^ (-(4 : ℝ) / 3))
        hMh_pos.le (by positivity)
        (hHlow_meas j ht0 ht1) (hg0_meas (l - j) ht0 ht1) (hH_le j)
        (fun s hs => hg0_bound (l - j) hs.1 (hs.2.le.trans ht1))
      have hsU_m : AEStronglyMeasurable (sU j) (volume.restrict (Ioo 0 t)) :=
        (continuousOn_id.aestronglyMeasurable measurableSet_Ioo).mul (hU_meas j ht0 ht1)
      have hi2 := hint_bdd_sing ht0 ht1 (C_u := 2 * M_h) (C_v := B_R * ω ^ (-(4 : ℝ) / 3))
        (by positivity) (by positivity)
        hsU_m (hg0_meas (l - j) ht0 ht1)
        (fun s hs => by
          dsimp [sU]; rw [abs_mul, abs_of_pos hs.1]
          calc
            s * |U_gt j s| ≤ 1 * (2 * M_h) :=
              mul_le_mul (hs.2.le.trans ht1) (hU_le j s hs) (abs_nonneg _) zero_le_one
            _ = 2 * M_h := one_mul _)
        (fun s hs => hg0_bound (l - j) hs.1 (hs.2.le.trans ht1))
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      rw [hh0_split j s hs, add_mul]
    -- Derivation `t * mod3Conv U_gt g0 l t = mod3Conv sU g0 l t + mod3Conv U_gt (mod3Conv h0 g0) l t`:
    have ht_deriv :
        t * mod3Conv U_gt g0 l t =
          mod3Conv sU g0 l t + mod3Conv U_gt (mod3Conv h0 g0) l t := by
      dsimp [mod3Conv]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_const_mul]
      have hsU_m : AEStronglyMeasurable (sU j) (volume.restrict (Ioo 0 t)) :=
        (continuousOn_id.aestronglyMeasurable measurableSet_Ioo).mul (hU_meas j ht0 ht1)
      have hi1 := hint_bdd_sing ht0 ht1 (C_u := 2 * M_h) (C_v := B_R * ω ^ (-(4 : ℝ) / 3))
        (by positivity) (by positivity)
        hsU_m (hg0_meas (l - j) ht0 ht1)
        (fun s hs => by
          dsimp [sU]; rw [abs_mul, abs_of_pos hs.1]
          calc
            s * |U_gt j s| ≤ 1 * (2 * M_h) :=
              mul_le_mul (hs.2.le.trans ht1) (hU_le j s hs) (abs_nonneg _) zero_le_one
            _ = 2 * M_h := one_mul _)
        (fun s hs => hg0_bound (l - j) hs.1 (hs.2.le.trans ht1))
      have hsg0_m : AEStronglyMeasurable (fun w => w * g0 (l - j) w)
          (volume.restrict (Ioo 0 t)) :=
        (continuousOn_id.aestronglyMeasurable measurableSet_Ioo).mul (hg0_meas (l - j) ht0 ht1)
      have hi2 := hint_bdd_sing ht0 ht1 (C_u := 2 * M_h)
        (C_v := B_R * ω ^ (-(4 : ℝ) / 3)) (by positivity) (by positivity)
        (hU_meas j ht0 ht1) hsg0_m (hU_le j)
        (fun w hw => by
          rw [abs_mul, abs_of_pos hw.1]
          calc
            w * |g0 (l - j) w| ≤ 1 * ((B_R * ω ^ (-(4 : ℝ) / 3)) * w ^ (-(1 : ℝ) / 3)) :=
              mul_le_mul (hw.2.le.trans ht1) (hg0_bound (l - j) hw.1 (hw.2.le.trans ht1))
                (abs_nonneg _) zero_le_one
            _ = (B_R * ω ^ (-(4 : ℝ) / 3)) * w ^ (-(1 : ℝ) / 3) := one_mul _)
      have hi2' : IntegrableOn
          (fun s => U_gt j s * (∑ r : ZMod 3, ∫ u in Ioo 0 (t - s), h0 r u * g0 (l - j - r) (t - s - u)))
          (Ioo 0 t) volume := by
        refine hi2.congr_fun (fun s hs => ?_) measurableSet_Ioo
        dsimp only
        rw [hg0_eq_conv (l - j) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans ht1)]
        rfl
      rw [← integral_add hi1 hi2']
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hts_eq := hg0_eq_conv (l - j) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans ht1)
      dsimp [mod3Conv] at hts_eq
      rw [← hts_eq]
      dsimp [sU]
      ring
    -- Linearity `mod3Conv H_low (g0 - U_gt * g0) l t = mod3Conv H_low g0 l t - mod3Conv H_low (U_gt * g0) l t`:
    have hH_sub :
        mod3Conv H_low (fun r w => g0 r w - mod3Conv U_gt g0 r w) l t =
          mod3Conv H_low g0 l t - mod3Conv H_low (mod3Conv U_gt g0) l t := by
      change
        (∑ j : ZMod 3, ∫ s in Ioo 0 t, H_low j s * (g0 (l - j) (t - s) - mod3Conv U_gt g0 (l - j) (t - s))) =
          (∑ j : ZMod 3, ∫ s in Ioo 0 t, H_low j s * g0 (l - j) (t - s)) -
            ∑ j : ZMod 3, ∫ s in Ioo 0 t, H_low j s * mod3Conv U_gt g0 (l - j) (t - s)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi1 := hint_bdd_sing ht0 ht1 (C_u := M_h) (C_v := B_R * ω ^ (-(4 : ℝ) / 3))
        hMh_pos.le (by positivity)
        (hHlow_meas j ht0 ht1) (hg0_meas (l - j) ht0 ht1) (hH_le j)
        (fun s hs => hg0_bound (l - j) hs.1 (hs.2.le.trans ht1))
      have hi2 := hint_bdd_sing ht0 ht1 (C_u := M_h)
        (C_v := 9 * M_h * (B_R * ω ^ (-(4 : ℝ) / 3))) hMh_pos.le (by positivity)
        (hHlow_meas j ht0 ht1) (hUg0_meas (l - j) ht0 ht1) (hH_le j)
        (fun w hw => by
          have hge1 : 1 ≤ w ^ (-(1 : ℝ) / 3) := by
            have := Real.rpow_le_rpow_of_exponent_ge hw.1 (hw.2.le.trans ht1)
              (by norm_num : -(1 : ℝ) / 3 ≤ 0)
            simpa using this
          calc
            |mod3Conv U_gt g0 (l - j) w|
              ≤ (9 * M_h * (B_R * ω ^ (-(4 : ℝ) / 3))) * 1 := by
                linarith [hUg0_bound (l - j) hw.1.le (hw.2.le.trans ht1)]
            _ ≤ (9 * M_h * (B_R * ω ^ (-(4 : ℝ) / 3))) * w ^ (-(1 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_left hge1 (by positivity))
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      ring
    -- Equate `mod3Conv U_gt (mod3Conv h0 g0) l t = mod3Conv H_low (mod3Conv U_gt g0) l t`:
    have hUh0_eq_HU :
        mod3Conv U_gt (mod3Conv h0 g0) l t = mod3Conv H_low (mod3Conv U_gt g0) l t := by
      rw [mod3Conv_assoc_sing U_gt h0 g0 ht0 (by positivity) hMh_pos.le
          (fun i => hU_meas i ht0 ht1) (fun i => hh0_meas i ht0 ht1)
          (fun i => hg0_meas i ht0 ht1) hU_le hh0_b
          (fun i s hs => hg0_bound i hs.1 (hs.2.le.trans ht1)) l,
        mod3Conv_assoc_sing H_low U_gt g0 ht0 hMh_pos.le (by positivity)
          (fun i => hHlow_meas i ht0 ht1) (fun i => hU_meas i ht0 ht1)
          (fun i => hg0_meas i ht0 ht1) hH_le hU_le
          (fun i s hs => hg0_bound i hs.1 (hs.2.le.trans ht1)) l]
      dsimp [mod3Conv]
      refine Finset.sum_congr rfl fun m _ =>
        setIntegral_congr_fun measurableSet_Ioo fun w ⟨hw0, hwt⟩ => ?_
      have heq_w : mod3Conv U_gt h0 m w = mod3Conv H_low U_gt m w := by
        rw [mod3Conv_comm_pos U_gt h0 m hw0, ← hHU_eq_h0U m hw0 (hwt.le.trans ht1)]
      exact congrArg (· * g0 (l - m) (t - w)) heq_w
    rw [mul_sub, hg0_eq_conv l ht0 ht1, hh0_add, ht_deriv, hUh0_eq_HU, hH_sub]
    ring
  -- Step 4: Strict positivity of `g l t` on `Ioc 0 1` (`R01` L275):
  have hg_pos : ∀ l : ZMod 3, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < g l t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨l_bad, t_bad, ht_bad0, ht_bad1, hg_bad⟩ := hnot
    have ht_bad_gt12 : 1 / 2 < t_bad := by
      by_contra hle12
      have hpos := hg0_pos l_bad ht_bad0 ht_bad1
      rw [← hg_eq_g0_low l_bad ht_bad0 (not_lt.mp hle12)] at hpos
      linarith
    let Z_g : Set ℝ := { t : ℝ | t ∈ Icc (1 / 2 : ℝ) 1 ∧ ∃ l : ZMod 3, g l t ≤ 0 }
    have hZg_ne : Z_g.Nonempty := ⟨t_bad, ⟨ht_bad_gt12.le, ht_bad1⟩, l_bad, hg_bad⟩
    have hZg_bdd : BddBelow Z_g := ⟨1 / 2, fun _ h => h.1.1⟩
    have hZg_closed : IsClosed Z_g := by
      have hZg_eq : Z_g =
          Icc (1 / 2 : ℝ) 1 ∩ ⋃ l : ZMod 3, { t : ℝ | t ∈ Icc (1 / 2 : ℝ) 1 ∧ g l t ≤ 0 } := by
        ext t
        simp only [Z_g, mem_inter_iff, mem_iUnion]
        exact ⟨fun ⟨h1, l, h2⟩ => ⟨h1, l, h1, h2⟩, fun ⟨h1, l, _, h2⟩ => ⟨h1, l, h2⟩⟩
      rw [hZg_eq]
      refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun l => ?_)
      have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
      exact ((hg_cont l).mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t_star : ℝ := sInf Z_g
    have hstar_mem : t_star ∈ Z_g := hZg_closed.csInf_mem hZg_ne hZg_bdd
    obtain ⟨⟨hstar_ge12, hstar_le1⟩, l₀, hgl0_nonpos⟩ := hstar_mem
    have hstar_gt12 : 1 / 2 < t_star := by
      rcases eq_or_lt_of_le hstar_ge12 with heq | hlt
      · exfalso
        rw [← heq] at hgl0_nonpos
        have hpos := hg0_pos l₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        rw [← hg_eq_g0_low l₀ (by norm_num) le_rfl] at hpos
        linarith
      · exact hlt
    have hpos_lt : ∀ l : ZMod 3, ∀ s : ℝ, 0 < s → s < t_star → 0 < g l s := by
      intro l s hs0 hs_lt
      by_cases hs12 : s ≤ 1 / 2
      · rw [hg_eq_g0_low l hs0 hs12]
        exact hg0_pos l hs0 (hs12.trans (by norm_num))
      · by_contra hle0
        have hm : s ∈ Z_g := ⟨⟨le_of_not_ge hs12, hs_lt.le.trans hstar_le1⟩, l, not_lt.mp hle0⟩
        exact not_le_of_gt hs_lt (csInf_le hZg_bdd hm)
    have hstar_pos : 0 < t_star := lt_trans (by norm_num) hstar_gt12
    have heq_star := hg_eq_conv l₀ t_star hstar_pos hstar_le1
    rw [hH_eq_low] at heq_star
    -- Nonnegativity of all terms and strict positivity of `j = 0` on `Icc (1/8) (1/4) ⊆ Ioo 0 t_star`:
    have hterm_nn : ∀ j : ZMod 3, ∀ s ∈ Ioo 0 t_star,
        0 ≤ H_low j s * g (l₀ - j) (t_star - s) := by
      intro j s ⟨hs0, hs_lt⟩
      refine mul_nonneg ?_ (hpos_lt (l₀ - j) (t_star - s) (by linarith) (by linarith)).le
      dsimp [H_low, h0]
      split_ifs with hc1 hc2
      · unfold cutoffKernelH
        split_ifs with hc3
        · exact mul_nonneg
            (div_nonneg (mul_nonneg (mul_pos hω_pos hs0).le (chi_r01_nonneg _))
              (lambda_r01_nonneg _ _ _))
            (hR_pos j (ω * s) (mul_pos hω_pos hs0)
              ((mul_le_mul_of_nonneg_left hc2.2 hω_pos.le).trans_eq (mul_one ω))).le
        · exact le_rfl
      · exact le_rfl
      · exact le_rfl
    have hint_j : ∀ j : ZMod 3,
        IntegrableOn (fun s => H_low j s * g (l₀ - j) (t_star - s)) (Ioo 0 t_star) volume := by
      intro j
      have hg_meas_star : AEStronglyMeasurable (g (l₀ - j)) (volume.restrict (Ioo 0 t_star)) :=
        ((hg_cont (l₀ - j)).mono
          (fun (s : ℝ) (hs : s ∈ Ioo 0 t_star) => ⟨hs.1, hs.2.le.trans hstar_le1⟩)).aestronglyMeasurable measurableSet_Ioo
      have hg_b_star : ∀ w ∈ Ioo 0 t_star,
          |g (l₀ - j) w| ≤
            ((B_R + 9 * M_h * B_R) * ω ^ (-(4 : ℝ) / 3)) * w ^ (-(1 : ℝ) / 3) := by
        intro w ⟨hw0, hwt⟩
        have hw1 : w ≤ 1 := hwt.le.trans hstar_le1
        dsimp [g]
        have htri := abs_sub (g0 (l₀ - j) w) (mod3Conv U_gt g0 (l₀ - j) w)
        have hge1 : 1 ≤ w ^ (-(1 : ℝ) / 3) := by
          have := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by norm_num : -(1 : ℝ) / 3 ≤ 0)
          simpa using this
        have hU_w : |mod3Conv U_gt g0 (l₀ - j) w| ≤
            (9 * M_h * B_R * ω ^ (-(4 : ℝ) / 3)) * w ^ (-(1 : ℝ) / 3) := by
          calc
            |mod3Conv U_gt g0 (l₀ - j) w|
              ≤ (9 * M_h * (B_R * ω ^ (-(4 : ℝ) / 3))) * 1 := by
                linarith [hUg0_bound (l₀ - j) hw0.le hw1]
            _ = (9 * M_h * B_R * ω ^ (-(4 : ℝ) / 3)) * 1 := by ring
            _ ≤ (9 * M_h * B_R * ω ^ (-(4 : ℝ) / 3)) * w ^ (-(1 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_left hge1 (by positivity)
        calc
          |g0 (l₀ - j) w - mod3Conv U_gt g0 (l₀ - j) w|
            ≤ (B_R * ω ^ (-(4 : ℝ) / 3)) * w ^ (-(1 : ℝ) / 3) +
                (9 * M_h * B_R * ω ^ (-(4 : ℝ) / 3)) * w ^ (-(1 : ℝ) / 3) :=
              htri.trans (add_le_add (hg0_bound (l₀ - j) hw0 hw1) hU_w)
          _ = ((B_R + 9 * M_h * B_R) * ω ^ (-(4 : ℝ) / 3)) * w ^ (-(1 : ℝ) / 3) := by ring
      exact hint_bdd_sing hstar_pos hstar_le1 (C_u := M_h)
        (C_v := (B_R + 9 * M_h * B_R) * ω ^ (-(4 : ℝ) / 3))
        hMh_pos.le (by positivity)
        (hHlow_meas j hstar_pos hstar_le1) hg_meas_star
        (fun s hs => by
          dsimp [H_low]
          split_ifs with hc
          · rw [hh0_eq_ext j hs.1 (hs.2.le.trans hstar_le1)]
            exact hh0_le j hs.1.le (hs.2.le.trans hstar_le1)
          · rw [abs_zero]; exact hMh_pos.le)
        hg_b_star
    have hsub_18 : Icc (1 / 8 : ℝ) (1 / 4) ⊆ Ioo 0 t_star :=
      fun s ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    have hj0_pos :
        0 < ∫ s in Ioo 0 t_star, H_low 0 s * g (l₀ - 0) (t_star - s) := by
      have hsub_oo : Ioo (1 / 8 : ℝ) (1 / 4) ⊆ Ioo 0 t_star :=
        Ioo_subset_Icc_self.trans hsub_18
      refine lt_of_lt_of_le ?_
        (setIntegral_mono_set (hint_j 0)
          (ae_restrict_of_forall_mem measurableSet_Ioo (hterm_nn 0))
          hsub_oo.eventuallySubset)
      let ψ0 : ℝ → ℝ := fun s => h0_ext 0 s * g (l₀ - 0) (t_star - s)
      have hψ0_cont : ContinuousOn ψ0 (Icc (1 / 8 : ℝ) (1 / 4)) :=
        ((hh0_ext_cont 0).mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).mul
          ((hg_cont (l₀ - 0)).comp (continuous_const.sub continuous_id).continuousOn
            fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      obtain ⟨s_min, hs_min_mem, hs_min_le⟩ :=
        isCompact_Icc.exists_isMinOn ⟨1 / 8, le_rfl, by norm_num⟩ hψ0_cont
      have hs_min_oo := hsub_18 hs_min_mem
      have hψ0_pos : 0 < ψ0 s_min := by
        dsimp [ψ0]
        rw [← hh0_eq_ext 0 hs_min_oo.1 (by linarith [hs_min_mem.2])]
        refine mul_pos ?_ (hpos_lt (l₀ - 0) (t_star - s_min)
          (by linarith [hs_min_oo.2]) (by linarith [hs_min_oo.1]))
        dsimp [h0]
        have hs_le1 : s_min ≤ 1 := by linarith [hs_min_mem.2]
        simp only [hs_min_oo.1, hs_le1, and_self, ↓reduceIte]
        unfold cutoffKernelH
        have hωs_pos : 0 < ω * s_min := mul_pos hω_pos hs_min_oo.1
        have hωs_le_T : ω * s_min ≤ T_r01 := by unfold T_r01; nlinarith [hs_min_mem.2, hω_pos]
        have hωs_le_T' : ω * s_min ≤ T'_r01 := hωs_le_T.trans T_r01_lt_T'_r01.le
        simp only [hωs_pos, hωs_le_T', and_self, ↓reduceIte,
          chi_r01_eq_one_of_abs_le (by rw [abs_of_pos hωs_pos]; exact hωs_le_T), mul_one]
        have hlam_pos : 0 < lambda_r01 eps 0 (ω * s_min) := by
          unfold lambda_r01
          rw [zmod3_val_zero, mul_zero, zero_mul, add_zero]
          have hsin_pos : 0 < Real.sin (ω * s_min / 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith)
              (by unfold ω; nlinarith [Real.pi_pos, hs_min_mem.2])
          positivity
        exact mul_pos (div_pos hωs_pos hlam_pos)
          (hR_pos 0 (ω * s_min) hωs_pos (by nlinarith [hs_min_mem.2, hω_pos]))
      have hconst_int : IntegrableOn (fun _ : ℝ => ψ0 s_min) (Ioo (1 / 8 : ℝ) (1 / 4)) volume :=
        (continuousOn_const : ContinuousOn (fun _ : ℝ => ψ0 s_min)
          (Icc (1 / 8 : ℝ) (1 / 4))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hge_const :
          (∫ _s in Ioo (1 / 8 : ℝ) (1 / 4), ψ0 s_min) ≤
            ∫ s in Ioo (1 / 8 : ℝ) (1 / 4), H_low 0 s * g (l₀ - 0) (t_star - s) := by
        refine setIntegral_mono_on hconst_int ((hint_j 0).mono_set hsub_oo)
          measurableSet_Ioo fun s hs => ?_
        have hs12 : s ≤ 1 / 2 := by linarith [hs.2]
        have hs0 : 0 < s := by linarith [hs.1]
        have hH_eq : H_low 0 s = h0_ext 0 s := by
          dsimp only [H_low]
          simp only [hs0, hs12, and_self, ↓reduceIte, hh0_eq_ext 0 hs0 (by linarith [hs.2])]
        simpa [ψ0, hH_eq] using hs_min_le (Ioo_subset_Icc_self hs)
      refine lt_of_lt_of_le ?_ hge_const
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4 - 1 / 8)]
      nlinarith
    have hsum_pos :
        0 < mod3Conv H_low g l₀ t_star :=
      lt_of_lt_of_le hj0_pos
        (Finset.single_le_sum
          (fun j _ => setIntegral_nonneg measurableSet_Ioo (hterm_nn j))
          (Finset.mem_univ (0 : ZMod 3)))
    change t_star * g l₀ t_star = mod3Conv H_low g l₀ t_star at heq_star
    have hlhs_nonpos : t_star * g l₀ t_star ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hstar_pos.le hgl0_nonpos
    linarith
  -- Step 5: Endpoint reflection `C.endpointD = g (if eps = 1 then -1 else 1) 1` (`R01` L277):
  let l_end : ZMod 3 := if eps = 1 then -1 else 1
  have hend_eq : C.endpointD = g l_end 1 :=
    C.endpointD_eq_rescaled heps hBR_pos hMh_pos g0 h0 U_gt
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun j => hh0_meas j zero_lt_one le_rfl)
      (fun j => hU_meas j zero_lt_one le_rfl)
      (fun j => hg0_meas j zero_lt_one le_rfl)
      (fun j s hs => by rw [hh0_eq_ext j hs.1 hs.2.le]; exact hh0_le j hs.1.le hs.2.le)
      (fun j s hs => by
        dsimp [U_gt]
        split_ifs with hc
        · rw [abs_div, abs_of_pos hs.1, hh0_eq_ext j hs.1 hc.2]
          calc
            |h0_ext j s| / s ≤ M_h / (1 / 2 : ℝ) :=
              div_le_div₀ hMh_pos.le (hh0_le j hs.1.le hc.2) (by norm_num) hc.1.le
            _ = 2 * M_h := by ring
        · rw [abs_zero]; positivity)
      (fun l {t} ht0 ht1 => hg0_bound l ht0 ht1)
      (fun l => hg0_eq_conv l zero_lt_one le_rfl)
  -- Step 6: Initial asymptotics `initial_asymp` (`R01` (4), `Defs.lean` L750–754):
  have hg_initial := C.initial_asymp_of_low g hg_cont fun l {t} ht0 ht12 => by
    rw [hg_eq_g0_low l ht0 ht12]
    have ht1 : t ≤ 1 := ht12.trans (by norm_num)
    dsimp [g0]
    simp only [ht0, ht1, and_self, ↓reduceIte]
  exact ⟨by rw [hend_eq]; exact hg_pos l_end 1 zero_lt_one le_rfl,
    ⟨{ g := g
       pos := hg_pos
       cont := hg_cont
       eq_conv := hg_eq_conv
       endpoint := hend_eq
       initial_asymp := hg_initial }⟩⟩

end CutoffVolterraData

end Splitting
end SmallParameterStandardMap
