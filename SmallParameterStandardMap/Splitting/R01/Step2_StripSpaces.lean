module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! # `R01` Stage 2: Weighted Strip & UHP Spaces, Convolution Losses, and Base Separatrix -/
namespace SmallParameterStandardMap
namespace Splitting
namespace R01
open Set Filter MeasureTheory
open scoped Topology

/-! ## 1. Strip & upper-half-plane weights, order gains, and real-translation stability -/
def stripS (a b : ℝ) : Set ℂ := { t : ℂ | |t.im| ≤ Real.pi / (2 * a) - b }
noncomputable def rhoS (a : ℝ) (t : ℂ) : ℝ :=
  min (1 / a) (Real.pi / (2 * a) - |t.im| + |t.re|)
noncomputable def tailL (a : ℝ) (t : ℂ) : ℝ := ((1 + a * |t.re|) ^ 8)⁻¹
def uhp : Set ℂ := { s : ℂ | 0 ≤ s.im }
noncomputable def zLim (b : ℝ) (s : ℂ) : ℂ := (b : ℂ) - Complex.I * s
noncomputable def rho0 (b : ℝ) (s : ℂ) : ℝ := b + s.im + |s.re|
noncomputable def tShift (a b : ℝ) (s : ℂ) : ℂ :=
  s - Complex.I * ((Real.pi / (2 * a) - b : ℝ) : ℂ)

lemma b_le_rhoS {a b : ℝ} {t : ℂ} (ha : 0 < a) (hab : a * b ≤ 1 / 2)
    (ht : t ∈ stripS a b) : b ≤ rhoS a t := by
  refine le_min ((le_div_iff₀ ha).mpr (by linarith)) ?_
  have h1 : |t.im| ≤ Real.pi / (2 * a) - b := ht; linarith [abs_nonneg t.re]
lemma rhoS_pos {a b : ℝ} {t : ℂ} (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (ht : t ∈ stripS a b) : 0 < rhoS a t :=
  lt_of_lt_of_le zero_lt_one (hb.trans (b_le_rhoS ha hab ht))
lemma rhoS_le_inv_a (a : ℝ) (t : ℂ) : rhoS a t ≤ 1 / a := min_le_left _ _
lemma tailL_pos {a : ℝ} (ha : 0 ≤ a) (t : ℂ) : 0 < tailL a t := by unfold tailL; positivity
lemma tailL_le_one {a : ℝ} (ha : 0 ≤ a) (t : ℂ) : tailL a t ≤ 1 := by
  unfold tailL; refine inv_le_one_of_one_le₀ ?_
  simpa using pow_le_pow_left₀ zero_le_one
    (le_add_of_nonneg_right (mul_nonneg ha (abs_nonneg t.re))) 8
lemma rhoS_rpow_gain {a b : ℝ} {t : ℂ} (ha : 0 < a) (_hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (ht : t ∈ stripS a b) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (rhoS a t) ^ (-(d + δ)) ≤ b ^ (-δ) * (rhoS a t) ^ (-d) := by
  have hr : b ≤ rhoS a t := b_le_rhoS ha hab ht
  have hr_pos : 0 < rhoS a t := lt_of_lt_of_le (by linarith) hr
  rw [show -(d + δ) = -δ + -d by ring, Real.rpow_add hr_pos]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (by linarith) hr (by linarith)) (Real.rpow_nonneg hr_pos.le _)
lemma sub_real_mem_stripS {a b : ℝ} {t : ℂ} (ht : t ∈ stripS a b) (τ : ℝ) :
    t - (τ : ℂ) ∈ stripS a b := by simpa [stripS] using ht
lemma rhoS_translate_le {a b : ℝ} {t : ℂ} (ha : 0 < a) (hb : 1 ≤ b)
    (ht : t ∈ stripS a b) (τ : ℝ) :
    rhoS a t ≤ (1 + |τ|) * rhoS a (t - (τ : ℂ)) := by
  set u := Real.pi / (2 * a) - |t.im|
  have hu : 1 ≤ u := by have h1 : |t.im| ≤ Real.pi / (2 * a) - b := ht; linarith
  have hre : |t.re| ≤ |(t - (τ : ℂ)).re| + |τ| := by simpa using abs_add_le (t.re - τ) τ
  unfold rhoS; rw [show |(t - (τ : ℂ)).im| = |t.im| by simp]
  rcases min_cases (1 / a) (u + |(t - (τ : ℂ)).re|) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq]; exact (min_le_left _ _).trans
      (le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg τ]))
  · rw [heq]
    calc min (1 / a) (u + |t.re|) ≤ u + |(t - (τ : ℂ)).re| + |τ| := (min_le_right _ _).trans (by linarith)
      _ ≤ (1 + |τ|) * (u + |(t - (τ : ℂ)).re|) := by
          nlinarith [abs_nonneg τ, abs_nonneg (t - (τ : ℂ)).re]
lemma rhoS_translate_symm_le {a b : ℝ} {t : ℂ} (ha : 0 < a) (hb : 1 ≤ b)
    (ht : t ∈ stripS a b) (τ : ℝ) :
    rhoS a (t - (τ : ℂ)) ≤ (1 + |τ|) * rhoS a t := by
  simpa [sub_neg_eq_add] using rhoS_translate_le ha hb (sub_real_mem_stripS ht τ) (-τ)

lemma tailL_translate_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : ℂ) (τ : ℝ) :
    tailL a (t - (τ : ℂ)) ≤ (1 + |τ|) ^ 8 * tailL a t := by
  unfold tailL
  have hbase : 1 + a * |t.re| ≤ (1 + |τ|) * (1 + a * |(t - (τ : ℂ)).re|) := by
    have hre : |t.re| ≤ |(t - (τ : ℂ)).re| + |τ| := by simpa using abs_add_le (t.re - τ) τ
    have haτ : a * |τ| ≤ |τ| := mul_le_of_le_one_left (abs_nonneg τ) ha1
    nlinarith [mul_nonneg ha0 (abs_nonneg (t - (τ : ℂ)).re), abs_nonneg τ]
  have hpow : (1 + a * |t.re|) ^ 8 ≤ (1 + |τ|) ^ 8 * (1 + a * |(t - (τ : ℂ)).re|) ^ 8 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase 8
  have hp1 : 0 < (1 + a * |t.re|) ^ 8 := by positivity
  have hp2 : 0 < (1 + a * |(t - (τ : ℂ)).re|) ^ 8 := by positivity
  rw [inv_le_iff_one_le_mul₀ hp2]
  calc (1 : ℝ) = (1 + a * |t.re|) ^ 8 * ((1 + a * |t.re|) ^ 8)⁻¹ := (mul_inv_cancel₀ hp1.ne').symm
    _ ≤ ((1 + |τ|) ^ 8 * (1 + a * |(t - (τ : ℂ)).re|) ^ 8) * ((1 + a * |t.re|) ^ 8)⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (1 + |τ|) ^ 8 * ((1 + a * |t.re|) ^ 8)⁻¹ * (1 + a * |(t - (τ : ℂ)).re|) ^ 8 := by ring

lemma zLim_mem_slitPlane {b : ℝ} {s : ℂ} (hb : 0 < b) (hs : s ∈ uhp) :
    zLim b s ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hs_im : 0 ≤ s.im := hs; simp [zLim]; linarith
lemma rho0_bounds_norm_zLim {b : ℝ} {s : ℂ} (hb : 1 ≤ b) (hs : s ∈ uhp) :
    b ≤ rho0 b s ∧ (1 / 2 : ℝ) * rho0 b s ≤ ‖zLim b s‖ ∧ ‖zLim b s‖ ≤ rho0 b s := by
  have hs_im : 0 ≤ s.im := hs
  have hb_le : b ≤ rho0 b s := by unfold rho0; linarith [abs_nonneg s.re]
  have hsq_norm : ‖zLim b s‖ ^ 2 = (b + s.im) ^ 2 + s.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [zLim]; ring
  have habs : |s.re| ^ 2 = s.re ^ 2 := sq_abs s.re
  have hlo_sq : ((1 / 2 : ℝ) * rho0 b s) ^ 2 ≤ ‖zLim b s‖ ^ 2 := by
    rw [hsq_norm]; unfold rho0; nlinarith [sq_nonneg (b + s.im - |s.re|), abs_nonneg s.re]
  have hhi_sq : ‖zLim b s‖ ^ 2 ≤ (rho0 b s) ^ 2 := by
    rw [hsq_norm]; unfold rho0; nlinarith [abs_nonneg s.re]
  exact ⟨hb_le, le_of_sq_le_sq hlo_sq (norm_nonneg _), le_of_sq_le_sq hhi_sq (by linarith)⟩
lemma rho0_translate_le {b : ℝ} {s : ℂ} (hb : 1 ≤ b) (hs : s ∈ uhp) (τ : ℝ) :
    rho0 b s ≤ (1 + |τ|) * rho0 b (s - (τ : ℂ)) := by
  have hs_im : 0 ≤ s.im := hs
  have hre : |s.re| ≤ |(s - (τ : ℂ)).re| + |τ| := by simpa using abs_add_le (s.re - τ) τ
  unfold rho0; rw [show (s - (τ : ℂ)).im = s.im by simp]
  nlinarith [abs_nonneg τ, abs_nonneg (s - (τ : ℂ)).re]

/-! ## 2. Rapid-decay kernel integrability and strip / UHP convolution & Taylor bounds -/
def RapidKernel (K : ℝ → ℂ) : Prop :=
  Continuous K ∧ ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ τ : ℝ, ‖K τ‖ ≤ C_N / (1 + |τ|) ^ N
lemma integrable_rapidKernel_mul_rpow {K : ℝ → ℂ} (hK : RapidKernel K) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun τ : ℝ => ‖K τ‖ * (1 + |τ|) ^ p) volume := by
  obtain ⟨m, hm⟩ := exists_nat_ge p
  obtain ⟨C_N, hCN_nn, hbound⟩ := hK.2 (m + 2)
  have hmaj : Integrable (fun τ : ℝ => C_N * (1 + τ ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul C_N
  have hmeas : Continuous (fun τ : ℝ => ‖K τ‖ * (1 + |τ|) ^ p) :=
    hK.1.norm.mul ((continuous_const.add continuous_abs).rpow_const fun _ => Or.inr hp)
  refine hmaj.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  have hrpow : (1 + |τ|) ^ p ≤ (1 + |τ|) ^ m := by
    simpa [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg τ)) hm
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
  calc ‖K τ‖ * (1 + |τ|) ^ p ≤ (C_N / (1 + |τ|) ^ (m + 2)) * (1 + |τ|) ^ m :=
        mul_le_mul (hbound τ) hrpow (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = C_N * ((1 + |τ|) ^ 2)⁻¹ := by
        have hpos : (1 + |τ|) ^ m ≠ 0 := pow_ne_zero m (by positivity)
        rw [pow_add]; field_simp [hpos]
    _ ≤ C_N * (1 + τ ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hCN_nn
        have hsq : |τ| ^ 2 = τ ^ 2 := sq_abs τ; nlinarith [abs_nonneg τ]

theorem conv_strip_star_bound {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ {a b C_g : ℝ} {g : ℂ → ℂ} {t : ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 → 0 ≤ C_g →
      t ∈ stripS a b →
      (∀ u ∈ stripS a b, ‖g u‖ ≤ C_g * (rhoS a u) ^ (-d) * tailL a u) →
      ‖∫ τ : ℝ, K τ * g (t - (τ : ℂ))‖ ≤ (C_K * C_g) * (rhoS a t) ^ (-d) * tailL a t := by
  have hint := integrable_rapidKernel_mul_rpow hK (add_nonneg hd (by norm_num : (0 : ℝ) ≤ 8))
  refine ⟨∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ (d + 8),
    integral_nonneg fun τ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _), ?_⟩
  intro a b C_g g t ha ha1 hb hab hCg ht hg
  have hpoint : ∀ τ : ℝ, ‖K τ * g (t - (τ : ℂ))‖ ≤
      (C_g * (rhoS a t) ^ (-d) * tailL a t) * (‖K τ‖ * (1 + |τ|) ^ (d + 8)) := by
    intro τ
    have htτ := sub_real_mem_stripS ht τ
    have hr_pos := rhoS_pos ha hb hab ht
    have hrho_ratio : (rhoS a (t - (τ : ℂ))) ^ (-d) ≤ (1 + |τ|) ^ d * (rhoS a t) ^ (-d) := by
      have h1 : rhoS a t / (1 + |τ|) ≤ rhoS a (t - (τ : ℂ)) :=
        (div_le_iff₀' (by positivity)).mpr (rhoS_translate_le ha hb ht τ)
      have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by positivity)) h1 (neg_nonpos.mpr hd)
      rw [Real.div_rpow hr_pos.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |τ|), neg_neg, mul_comm] at h2
      exact h2
    have htail_ratio := tailL_translate_le ha.le ha1 t τ
    have hp8 : (1 + |τ|) ^ (d + 8) = (1 + |τ|) ^ d * (1 + |τ|) ^ 8 := by
      rw [Real.rpow_add (by positivity), Real.rpow_ofNat]
    rw [norm_mul, hp8]
    calc ‖K τ‖ * ‖g (t - (τ : ℂ))‖
        ≤ ‖K τ‖ * (C_g * ((1 + |τ|) ^ d * (rhoS a t) ^ (-d)) * ((1 + |τ|) ^ 8 * tailL a t)) := by
          refine mul_le_mul_of_nonneg_left ((hg _ htτ).trans ?_) (norm_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrho_ratio hCg) htail_ratio
            (tailL_pos ha.le _).le (by positivity)
      _ = _ := by ring
  calc ‖∫ τ : ℝ, K τ * g (t - (τ : ℂ))‖
      ≤ ∫ τ : ℝ, ‖K τ * g (t - (τ : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ : ℝ, (C_g * (rhoS a t) ^ (-d) * tailL a t) * (‖K τ‖ * (1 + |τ|) ^ (d + 8)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall hpoint)
    _ = (∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ (d + 8)) * C_g * (rhoS a t) ^ (-d) * tailL a t := by
        rw [integral_const_mul]; ring

theorem conv_strip_taylor1_bound {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_K1 : ℝ, 0 ≤ C_K1 ∧ ∀ {a b C_1 : ℝ} {g g' : ℂ → ℂ} {t : ℂ},
      0 < a → a ≤ 1 → 1 ≤ b → a * b ≤ 1 / 2 → 0 ≤ C_1 → t ∈ stripS a b →
      (∀ σ : ℝ, HasDerivAt (fun x : ℝ => g (t - (x : ℂ))) (-g' (t - (σ : ℂ))) σ) →
      (∀ u ∈ stripS a b, ‖g' u‖ ≤ C_1 * (rhoS a u) ^ (-(d + 1)) * tailL a u) →
      ‖∫ τ : ℝ, K τ * (g (t - (τ : ℂ)) - g t)‖ ≤
        (C_K1 * C_1) * (rhoS a t) ^ (-(d + 1)) * tailL a t := by
  have hint := integrable_rapidKernel_mul_rpow hK (by linarith : 0 ≤ d + 10)
  refine ⟨∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ (d + 10),
    integral_nonneg fun τ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _), ?_⟩
  intro a b C_1 g g' t ha ha1 hb hab hC1 ht hderiv hg'
  have hdiff : ∀ τ : ℝ, ‖g (t - (τ : ℂ)) - g t‖ ≤
      (C_1 * (rhoS a t) ^ (-(d + 1)) * tailL a t) * (1 + |τ|) ^ (d + 10) := by
    intro τ
    let M : ℝ := C_1 * (rhoS a t) ^ (-(d + 1)) * tailL a t * (1 + |τ|) ^ (d + 9)
    have hM_bound : ∀ σ ∈ uIcc (0 : ℝ) τ, ‖-g' (t - (σ : ℂ))‖ ≤ M := by
      intro σ hσ
      have hσ_abs : |σ| ≤ |τ| := by
        rw [uIcc] at hσ
        rcases le_total (0 : ℝ) τ with h0τ | hτ0
        · rw [min_eq_left h0τ, max_eq_right h0τ] at hσ
          rw [abs_of_nonneg hσ.1, abs_of_nonneg h0τ]; exact hσ.2
        · rw [min_eq_right hτ0, max_eq_left hτ0] at hσ
          rw [abs_of_nonpos hσ.2, abs_of_nonpos hτ0]; linarith [hσ.1]
      have htσ := sub_real_mem_stripS ht σ
      have hr_pos := rhoS_pos ha hb hab ht
      have hrho_ratio : (rhoS a (t - (σ : ℂ))) ^ (-(d + 1)) ≤
          (1 + |τ|) ^ (d + 1) * (rhoS a t) ^ (-(d + 1)) := by
        have h1 : rhoS a t / (1 + |σ|) ≤ rhoS a (t - (σ : ℂ)) :=
          (div_le_iff₀' (by positivity)).mpr (rhoS_translate_le ha hb ht σ)
        have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by positivity)) h1
          (by linarith : -(d + 1) ≤ 0)
        rw [Real.div_rpow hr_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |σ|), neg_neg, mul_comm] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) (by positivity))
      have htail_ratio : tailL a (t - (σ : ℂ)) ≤ (1 + |τ|) ^ 8 * tailL a t :=
        (tailL_translate_le ha.le ha1 t σ).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 8)
            (tailL_pos ha.le t).le)
      have hp9 : (1 + |τ|) ^ (d + 1) * (1 + |τ|) ^ 8 = (1 + |τ|) ^ (d + 9) := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_add (by positivity)]
        congr 1; push_cast; ring
      rw [norm_neg]
      calc ‖g' (t - (σ : ℂ))‖ ≤ C_1 * (rhoS a (t - (σ : ℂ))) ^ (-(d + 1)) * tailL a (t - (σ : ℂ)) :=
            hg' _ htσ
        _ ≤ C_1 * ((1 + |τ|) ^ (d + 1) * (rhoS a t) ^ (-(d + 1))) * ((1 + |τ|) ^ 8 * tailL a t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrho_ratio hC1) htail_ratio
              (tailL_pos ha.le _).le (by positivity)
        _ = C_1 * (rhoS a t) ^ (-(d + 1)) * tailL a t * ((1 + |τ|) ^ (d + 1) * (1 + |τ|) ^ 8) := by
            ring
        _ = M := by dsimp [M]; rw [hp9]
    have hmvt := (convex_uIcc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => g (t - (x : ℂ)))
      (fun σ _ => (hderiv σ).hasDerivWithinAt) hM_bound left_mem_uIcc right_mem_uIcc
    simp only [Complex.ofReal_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have hp10 : (1 + |τ|) ^ (d + 9) * (1 + |τ|) = (1 + |τ|) ^ (d + 10) := by
      rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
    have hM_nn : 0 ≤ M := by
      dsimp [M]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC1
        (Real.rpow_nonneg (rhoS_pos ha hb hab ht).le _)) (tailL_pos ha.le t).le) (by positivity)
    calc ‖g (t - (τ : ℂ)) - g t‖ ≤ M * |τ| := hmvt
      _ ≤ M * (1 + |τ|) := mul_le_mul_of_nonneg_left (by linarith) hM_nn
      _ = (C_1 * (rhoS a t) ^ (-(d + 1)) * tailL a t) * ((1 + |τ|) ^ (d + 9) * (1 + |τ|)) := by
          dsimp [M]; ring
      _ = (C_1 * (rhoS a t) ^ (-(d + 1)) * tailL a t) * (1 + |τ|) ^ (d + 10) := by rw [hp10]
  calc ‖∫ τ : ℝ, K τ * (g (t - (τ : ℂ)) - g t)‖
      ≤ ∫ τ : ℝ, ‖K τ * (g (t - (τ : ℂ)) - g t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ : ℝ, (C_1 * (rhoS a t) ^ (-(d + 1)) * tailL a t) *
          (‖K τ‖ * (1 + |τ|) ^ (d + 10)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall fun τ => ?_)
        dsimp only; rw [norm_mul]
        calc ‖K τ‖ * ‖g (t - (τ : ℂ)) - g t‖
            ≤ ‖K τ‖ * ((C_1 * (rhoS a t) ^ (-(d + 1)) * tailL a t) * (1 + |τ|) ^ (d + 10)) :=
              mul_le_mul_of_nonneg_left (hdiff τ) (norm_nonneg _)
          _ = _ := by ring
    _ = (∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ (d + 10)) * C_1 * (rhoS a t) ^ (-(d + 1)) * tailL a t := by
        rw [integral_const_mul]; ring

theorem conv_uhp_bound {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ {b C_g : ℝ} {g : ℂ → ℂ} {s : ℂ},
      1 ≤ b → 0 ≤ C_g → s ∈ uhp →
      (∀ u ∈ uhp, ‖g u‖ ≤ C_g * (rho0 b u) ^ (-d)) →
      ‖∫ τ : ℝ, K τ * g (s - (τ : ℂ))‖ ≤ (C_K * C_g) * (rho0 b s) ^ (-d) := by
  have hint := integrable_rapidKernel_mul_rpow hK hd
  refine ⟨∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ d,
    integral_nonneg fun τ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _), ?_⟩
  intro b C_g g s hb hCg hs hg
  have hs_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hs).1)
  calc ‖∫ τ : ℝ, K τ * g (s - (τ : ℂ))‖
      ≤ ∫ τ : ℝ, ‖K τ * g (s - (τ : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ : ℝ, (C_g * (rho0 b s) ^ (-d)) * (‖K τ‖ * (1 + |τ|) ^ d) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall fun τ => ?_)
        dsimp only
        have hsτ : s - (τ : ℂ) ∈ uhp := by simpa [uhp] using hs
        have h1 : rho0 b s / (1 + |τ|) ≤ rho0 b (s - (τ : ℂ)) :=
          (div_le_iff₀' (by positivity)).mpr (rho0_translate_le hb hs τ)
        have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hs_pos (by positivity)) h1
          (neg_nonpos.mpr hd)
        rw [Real.div_rpow hs_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |τ|), neg_neg, mul_comm] at h2
        rw [norm_mul]
        calc ‖K τ‖ * ‖g (s - (τ : ℂ))‖ ≤ ‖K τ‖ * (C_g * ((1 + |τ|) ^ d * (rho0 b s) ^ (-d))) :=
              mul_le_mul_of_nonneg_left ((hg _ hsτ).trans (mul_le_mul_of_nonneg_left h2 hCg))
                (norm_nonneg _)
          _ = _ := by ring
    _ = (∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ d) * C_g * (rho0 b s) ^ (-d) := by
        rw [integral_const_mul]; ring

/-! ## 3. Base complex pendulum separatrix `sepUnit`, `fStrip`, `phiStrip` and `O_{2/3}` bounds -/

noncomputable def sepUnit (w : ℂ) : ℂ := (1 + Complex.I * Complex.sinh w) / Complex.cosh w
noncomputable def sepUnitInv (w : ℂ) : ℂ := (1 - Complex.I * Complex.sinh w) / Complex.cosh w
lemma complex_cosh_re_im (w : ℂ) :
    (Complex.cosh w).re = Real.cosh w.re * Real.cos w.im ∧
    (Complex.cosh w).im = Real.sinh w.re * Real.sin w.im := by
  rw [Complex.cosh, Real.cosh_eq, Real.sinh_eq]
  simp [Complex.exp_re, Complex.exp_im]; constructor <;> ring
lemma complex_sinh_re_im (w : ℂ) :
    (Complex.sinh w).re = Real.sinh w.re * Real.cos w.im ∧
    (Complex.sinh w).im = Real.cosh w.re * Real.sin w.im := by
  rw [Complex.sinh, Real.cosh_eq, Real.sinh_eq]
  simp [Complex.exp_re, Complex.exp_im]; constructor <;> ring
lemma complex_cosh_normSq (w : ℂ) :
    Complex.normSq (Complex.cosh w) = (Real.sinh w.re) ^ 2 + (Real.cos w.im) ^ 2 := by
  obtain ⟨hre, him⟩ := complex_cosh_re_im w; rw [Complex.normSq_apply, hre, him]
  nlinarith [Real.sin_sq_add_cos_sq w.im, Real.cosh_sq_sub_sinh_sq w.re]
theorem sepUnit_re_pos_of_abs_im_lt {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    0 < (Complex.cosh w).re ∧ 0 < (sepUnit w).re ∧ 0 < (sepUnitInv w).re ∧
    sepUnit w ∈ Complex.slitPlane ∧ sepUnitInv w ∈ Complex.slitPlane ∧
    sepUnit w * sepUnitInv w = 1 := by
  rw [abs_lt] at hw
  have hcos_pos : 0 < Real.cos w.im := Real.cos_pos_of_mem_Ioo ⟨hw.1, hw.2⟩
  have hcosh_ge1 : 1 ≤ Real.cosh w.re := Real.one_le_cosh w.re
  have hsin_lt1 : |Real.sin w.im| < 1 := by
    have hsq : |Real.sin w.im| ^ 2 < 1 ^ 2 := by
      rw [sq_abs]; nlinarith [Real.sin_sq_add_cos_sq w.im, sq_pos_of_pos hcos_pos]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  obtain ⟨hcre, hcim⟩ := complex_cosh_re_im w
  obtain ⟨hsre, hsim⟩ := complex_sinh_re_im w
  have hcosh_re_pos : 0 < (Complex.cosh w).re := by rw [hcre]; positivity
  have hnsq_pos : 0 < Complex.normSq (Complex.cosh w) := by
    rw [complex_cosh_normSq]; nlinarith [sq_nonneg (Real.sinh w.re), sq_pos_of_pos hcos_pos]
  have hcosh_ne : Complex.cosh w ≠ 0 := Complex.normSq_pos.mp hnsq_pos
  have hh := Real.cosh_sq_sub_sinh_sq w.re
  have hsep_re : (sepUnit w).re =
      Real.cos w.im * (Real.cosh w.re - Real.sin w.im) / Complex.normSq (Complex.cosh w) := by
    unfold sepUnit
    simp only [Complex.div_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      hcre, hcim, hsre, hsim]
    field_simp [hnsq_pos.ne']; linear_combination -Real.cos w.im * Real.sin w.im * hh
  have hsepinv_re : (sepUnitInv w).re =
      Real.cos w.im * (Real.cosh w.re + Real.sin w.im) / Complex.normSq (Complex.cosh w) := by
    unfold sepUnitInv
    simp only [Complex.div_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      hcre, hcim, hsre, hsim]
    field_simp [hnsq_pos.ne']; linear_combination Real.cos w.im * Real.sin w.im * hh
  rw [abs_lt] at hsin_lt1
  have h1 : 0 < (sepUnit w).re := by
    rw [hsep_re]; exact div_pos (mul_pos hcos_pos (by linarith)) hnsq_pos
  have h2 : 0 < (sepUnitInv w).re := by
    rw [hsepinv_re]; exact div_pos (mul_pos hcos_pos (by linarith)) hnsq_pos
  have hprod : sepUnit w * sepUnitInv w = 1 := by
    unfold sepUnit sepUnitInv
    have hcs2 : (1 + Complex.I * Complex.sinh w) * (1 - Complex.I * Complex.sinh w) =
        (Complex.cosh w) ^ 2 := by
      have hch := Complex.cosh_sq_sub_sinh_sq w
      calc (1 + Complex.I * Complex.sinh w) * (1 - Complex.I * Complex.sinh w)
          = 1 - Complex.I ^ 2 * (Complex.sinh w) ^ 2 := by ring
        _ = 1 + (Complex.sinh w) ^ 2 := by rw [Complex.I_sq]; ring
        _ = (Complex.cosh w) ^ 2 := by linear_combination -hch
    rw [div_mul_div_comm, hcs2, sq]
    exact div_self (mul_ne_zero hcosh_ne hcosh_ne)
  exact ⟨hcosh_re_pos, h1, h2, Complex.mem_slitPlane_iff.mpr (Or.inl h1),
    Complex.mem_slitPlane_iff.mpr (Or.inl h2), hprod⟩

noncomputable def fStrip (a : ℝ) (t : ℂ) : ℂ :=
  -(2 / 3 : ℂ) * Complex.I * Complex.log (sepUnit ((a : ℂ) * t))

noncomputable def phiStrip (a : ℝ) (t : ℂ) : ℂ :=
  ((2 * a / 3 : ℝ) : ℂ) / Complex.cosh ((a : ℂ) * t)

lemma exp_I_mul_fStrip {a : ℝ} {t : ℂ} (hw : |((a : ℂ) * t).im| < Real.pi / 2) :
    Complex.exp (Complex.I * fStrip a t) = (sepUnit ((a : ℂ) * t)) ^ ((2 / 3 : ℝ) : ℂ) ∧
    Complex.exp (-Complex.I * fStrip a t) = (sepUnitInv ((a : ℂ) * t)) ^ ((2 / 3 : ℝ) : ℂ) := by
  have hs := sepUnit_re_pos_of_abs_im_lt hw
  have hne1 : sepUnit ((a : ℂ) * t) ≠ 0 := Complex.slitPlane_ne_zero hs.2.2.2.1
  have hne2 : sepUnitInv ((a : ℂ) * t) ≠ 0 := Complex.slitPlane_ne_zero hs.2.2.2.2.1
  constructor
  · unfold fStrip; rw [Complex.cpow_def_of_ne_zero hne1]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · unfold fStrip
    have hlog_inv : Complex.log (sepUnitInv ((a : ℂ) * t)) = -Complex.log (sepUnit ((a : ℂ) * t)) := by
      rw [(inv_eq_of_mul_eq_one_right hs.2.2.2.2.2).symm, Complex.log_inv]
      exact (Complex.mem_slitPlane_iff_arg.mp hs.2.2.2.1).1
    rw [Complex.cpow_def_of_ne_zero hne2, hlog_inv]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem fStrip_ofReal (a x : ℝ) :
    fStrip a (x : ℂ) = (((4 * Real.arctan (Real.exp (a * x)) - Real.pi) / 3 : ℝ) : ℂ) := by
  set u := Real.exp (a * x)
  have hu : 0 < u := Real.exp_pos _
  set ψ := 2 * Real.arctan u - Real.pi / 2
  have hψ_bounds : -Real.pi < ψ ∧ ψ ≤ Real.pi := by
    dsimp [ψ]
    exact ⟨by linarith [Real.arctan_pos.mpr hu, Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two u, Real.pi_pos]⟩
  have hexp_eq : Complex.exp ((ψ : ℂ) * Complex.I) = sepUnit ((a : ℂ) * (x : ℂ)) := by
    rw [Complex.exp_mul_I]
    have hcos_ψ : Real.cos ψ = 2 * u / (1 + u ^ 2) := by
      dsimp [ψ]
      rw [Real.cos_sub_pi_div_two, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
        mul_assoc, div_mul_div_comm, mul_one, Real.mul_self_sqrt (by positivity), mul_div_assoc']
    have hsin_ψ : Real.sin ψ = (u ^ 2 - 1) / (1 + u ^ 2) := by
      dsimp [ψ]
      rw [show 2 * Real.arctan u - Real.pi / 2 = -(Real.pi / 2 - 2 * Real.arctan u) by ring,
        Real.sin_neg, Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + u ^ 2)]
      field_simp [(by positivity : (1 : ℝ) + u ^ 2 ≠ 0)]; ring
    have hsep_real : sepUnit ((a : ℂ) * (x : ℂ)) =
        (((2 * u / (1 + u ^ 2) : ℝ) : ℂ) + ((u ^ 2 - 1) / (1 + u ^ 2) : ℝ) * Complex.I) := by
      unfold sepUnit
      have hax : (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) := by push_cast; rfl
      rw [hax, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, Real.sinh_eq, Real.cosh_eq,
        show Real.exp (a * x) = u from rfl, show Real.exp (-(a * x)) = u⁻¹ from Real.exp_neg _]
      have hden_ne : (((u + u⁻¹) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have h1u2_ne : ((1 + u ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hu_c_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      push_cast; field_simp [hden_ne, h1u2_ne, hu_c_ne]; ring
    rw [hsep_real, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_ψ, hsin_ψ]
  unfold fStrip
  rw [← hexp_eq, Complex.log_exp (by simpa using hψ_bounds.1) (by simpa using hψ_bounds.2)]
  dsimp [ψ]; push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem base_separatrix_strip_bounds {a b : ℝ} {t : ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2) (ht : t ∈ stripS a b) :
    ‖((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp (Complex.I * fStrip a t)‖ ≤
      16 ^ ((2 : ℝ) / 3) * (rhoS a t) ^ (-(2 : ℝ) / 3) ∧
    ‖((a ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp (-Complex.I * fStrip a t)‖ ≤
      16 ^ ((2 : ℝ) / 3) * (rhoS a t) ^ (-(2 : ℝ) / 3) ∧
    ‖phiStrip a t‖ ≤ 6 * (rhoS a t)⁻¹ := by
  let w := (a : ℂ) * t
  have hw_im : |w.im| ≤ Real.pi / 2 - a * b := by
    have h1 : |t.im| ≤ Real.pi / (2 * a) - b := ht
    rw [show w.im = a * t.im by simp [w], abs_mul, abs_of_pos ha]
    calc a * |t.im| ≤ a * (Real.pi / (2 * a) - b) := mul_le_mul_of_nonneg_left h1 ha.le
      _ = Real.pi / 2 - a * b := by field_simp [ha.ne']
  have hw_lt : |w.im| < Real.pi / 2 := by linarith [mul_pos ha (lt_of_lt_of_le zero_lt_one hb)]
  have hcosh_norm_sq : ‖Complex.cosh w‖ ^ 2 = (Real.sinh w.re) ^ 2 + (Real.cos w.im) ^ 2 := by
    rw [Complex.sq_norm, complex_cosh_normSq]
  have hcosh_lb : (1 / 8 : ℝ) * Real.cosh w.re * (a * rhoS a t) ≤ ‖Complex.cosh w‖ := by
    have harho_pos : 0 < a * rhoS a t := mul_pos ha (rhoS_pos ha hb hab ht)
    by_cases hx : 1 ≤ |w.re|
    · have hsinh_ge : (1 / 3 : ℝ) * Real.cosh w.re ≤ |Real.sinh w.re| := by
        rw [Real.abs_sinh, ← Real.cosh_abs, Real.sinh_eq, Real.cosh_eq]
        have he1 : (2 : ℝ) ≤ Real.exp |w.re| := by linarith [Real.add_one_le_exp |w.re|]
        have he_inv : Real.exp (-|w.re|) ≤ 1 / 2 := by
          rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
        linarith
      have harho_le1 : a * rhoS a t ≤ 1 := by
        calc a * rhoS a t ≤ a * (1 / a) := mul_le_mul_of_nonneg_left (rhoS_le_inv_a a t) ha.le
          _ = 1 := mul_one_div_cancel ha.ne'
      have h1 : |Real.sinh w.re| ≤ ‖Complex.cosh w‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (Complex.cosh w)), hcosh_norm_sq]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.cos w.im)])
      have h2 : (1 / 8 : ℝ) * Real.cosh w.re * (a * rhoS a t) ≤ (1 / 3 : ℝ) * Real.cosh w.re := by
        nlinarith [Real.one_le_cosh w.re, harho_pos]
      exact h2.trans (hsinh_ge.trans h1)
    · push Not at hx
      have hcosh_le3 : Real.cosh w.re ≤ 3 := by
        rw [← Real.cosh_abs, Real.cosh_eq]
        have he_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have he1_le4 : Real.exp 1 ≤ 4 := by
          have hprod : Real.exp 1 * (Real.exp (-1 / 2)) ^ 2 = 1 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add,
              show (1 : ℝ) + (-1 / 2 + -1 / 2) = 0 by ring, Real.exp_zero]
          have hsq_ge : (1 / 4 : ℝ) ≤ (Real.exp (-1 / 2)) ^ 2 := by nlinarith
          nlinarith [Real.exp_pos 1]
        have he_ub : Real.exp |w.re| ≤ 4 := (Real.exp_le_exp.mpr hx.le).trans he1_le4
        have he_inv : Real.exp (-|w.re|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg w.re])
        linarith
      have hsinh_x : |w.re| ≤ |Real.sinh w.re| := by
        rw [Real.abs_sinh]
        let g : ℝ → ℝ := fun s => Real.sinh s - s
        have hdg : ∀ s, HasDerivAt g (Real.cosh s - 1) s := fun s =>
          (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
        have hm : Monotone g := monotone_of_deriv_nonneg (fun s => (hdg s).differentiableAt)
          fun s => by rw [(hdg s).deriv]; linarith [Real.one_le_cosh s]
        have h0 := hm (abs_nonneg w.re); dsimp [g] at h0; rw [Real.sinh_zero] at h0; linarith
      have hcos_y : (1 / 2 : ℝ) * (Real.pi / 2 - |w.im|) ≤ Real.cos w.im := by
        have h1 : (2 / Real.pi) * (Real.pi / 2 - |w.im|) ≤ Real.cos w.im := by
          rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
          exact Real.mul_le_sin (by linarith) (by linarith [abs_nonneg w.im])
        have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
        nlinarith [hw_lt]
      have harho_le : a * rhoS a t ≤ (Real.pi / 2 - |w.im|) + |w.re| := by
        calc a * rhoS a t ≤ a * (Real.pi / (2 * a) - |t.im| + |t.re|) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
          _ = (Real.pi / 2 - a * |t.im|) + a * |t.re| := by field_simp [ha.ne']
          _ = (Real.pi / 2 - |w.im|) + |w.re| := by simp [w, abs_mul, abs_of_pos ha]
      have hlin_ub : (1 / 8 : ℝ) * Real.cosh w.re * (a * rhoS a t) ≤
          (3 / 8 : ℝ) * (2 * Real.cos w.im + |Real.sinh w.re|) := by
        nlinarith [Real.one_le_cosh w.re, harho_pos]
      have hsum_sq : ((1 / 8 : ℝ) * Real.cosh w.re * (a * rhoS a t)) ^ 2 ≤ ‖Complex.cosh w‖ ^ 2 := by
        calc ((1 / 8 : ℝ) * Real.cosh w.re * (a * rhoS a t)) ^ 2
            ≤ ((3 / 8 : ℝ) * (2 * Real.cos w.im + |Real.sinh w.re|)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlin_ub 2
          _ ≤ (Real.sinh w.re) ^ 2 + (Real.cos w.im) ^ 2 := by
              rw [← sq_abs (Real.sinh w.re)]
              nlinarith [sq_nonneg (Real.cos w.im - 2 * |Real.sinh w.re|)]
          _ = ‖Complex.cosh w‖ ^ 2 := hcosh_norm_sq.symm
      exact le_of_sq_le_sq hsum_sq (norm_nonneg _)
  have hnum_ub : ‖1 + Complex.I * Complex.sinh w‖ ≤ 2 * Real.cosh w.re ∧
      ‖1 - Complex.I * Complex.sinh w‖ ≤ 2 * Real.cosh w.re := by
    have hsinh_le : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
      have hsq : ‖Complex.sinh w‖ ^ 2 ≤ (Real.cosh w.re) ^ 2 := by
        obtain ⟨hsre, hsim⟩ := complex_sinh_re_im w
        rw [Complex.sq_norm, Complex.normSq_apply, hsre, hsim]
        nlinarith [Real.sin_sq_add_cos_sq w.im, Real.cosh_sq_sub_sinh_sq w.re,
          sq_nonneg (Real.sinh w.re), sq_nonneg (Real.sin w.im)]
      exact le_of_sq_le_sq hsq (by linarith [Real.one_le_cosh w.re])
    have hc1 := Real.one_le_cosh w.re
    exact ⟨(norm_add_le _ _).trans (by simp; linarith),
      (norm_sub_le _ _).trans (by simp; linarith)⟩
  have hr_pos := rhoS_pos ha hb hab ht
  have harho_pos : 0 < a * rhoS a t := mul_pos ha hr_pos
  have hc_pos : 0 < Real.cosh w.re := lt_of_lt_of_le zero_lt_one (Real.one_le_cosh w.re)
  have hclb_pos : 0 < (1 / 8 : ℝ) * Real.cosh w.re * (a * rhoS a t) := by positivity
  have hsep_ub : ‖sepUnit w‖ ≤ 16 / (a * rhoS a t) ∧ ‖sepUnitInv w‖ ≤ 16 / (a * rhoS a t) := by
    constructor <;> [unfold sepUnit; unfold sepUnitInv] <;> rw [norm_div]
    · exact (div_le_div₀ (by positivity) hnum_ub.1 hclb_pos hcosh_lb).trans_eq
        (by field_simp [hc_pos.ne', harho_pos.ne']; ring)
    · exact (div_le_div₀ (by positivity) hnum_ub.2 hclb_pos hcosh_lb).trans_eq
        (by field_simp [hc_pos.ne', harho_pos.ne']; ring)
  obtain ⟨hexp_pos, hexp_neg⟩ := exp_I_mul_fStrip hw_lt
  have halg : a ^ ((2 : ℝ) / 3) * (16 / (a * rhoS a t)) ^ ((2 : ℝ) / 3) =
      16 ^ ((2 : ℝ) / 3) * (rhoS a t) ^ (-(2 : ℝ) / 3) := by
    rw [Real.div_rpow (by norm_num) harho_pos.le, Real.mul_rpow ha.le hr_pos.le,
      show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hr_pos.le]
    have ha_ne : a ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hr_ne : (rhoS a t) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    field_simp [ha_ne, hr_ne]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), hexp_pos,
      Complex.norm_cpow_real, ← halg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hsep_ub.1 (by norm_num)) (Real.rpow_nonneg ha.le _)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), hexp_neg,
      Complex.norm_cpow_real, ← halg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hsep_ub.2 (by norm_num)) (Real.rpow_nonneg ha.le _)
  · unfold phiStrip; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hlb2 : (1 / 8 : ℝ) * (a * rhoS a t) ≤ ‖Complex.cosh w‖ :=
      (by nlinarith [Real.one_le_cosh w.re, harho_pos] :
        (1 / 8 : ℝ) * (a * rhoS a t) ≤ (1 / 8 : ℝ) * Real.cosh w.re * (a * rhoS a t)).trans hcosh_lb
    calc (2 * a / 3) / ‖Complex.cosh w‖ ≤ (2 * a / 3) / ((1 / 8 : ℝ) * (a * rhoS a t)) :=
          div_le_div₀ (by positivity) le_rfl (by positivity) hlb2
      _ = (16 / 3 : ℝ) * (rhoS a t)⁻¹ := by field_simp [ha.ne', hr_pos.ne']; ring
      _ ≤ 6 * (rhoS a t)⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hr_pos.le)

/-! ## 4. Shifted-line `a → 0⁺` convergence on `t = s - i (η - b)` (`R01` L126–131) -/

lemma cosh_sinh_tShift {a b : ℝ} (ha : a ≠ 0) (s : ℂ) :
    Complex.cosh ((a : ℂ) * tShift a b s) = Complex.sin ((a : ℂ) * zLim b s) ∧
    Complex.I * Complex.sinh ((a : ℂ) * tShift a b s) = Complex.cos ((a : ℂ) * zLim b s) := by
  have harg : (a : ℂ) * tShift a b s =
      Complex.I * ((a : ℂ) * zLim b s - (Real.pi / 2 : ℂ)) := by
    unfold tShift zLim
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    push_cast
    calc (a : ℂ) * (s - Complex.I * ((Real.pi / (2 * (a : ℂ))) - (b : ℂ)))
        = (a : ℂ) * s - Complex.I * ((a : ℂ) * (Real.pi / (2 * (a : ℂ))) - (a : ℂ) * (b : ℂ)) := by ring
      _ = (a : ℂ) * s - Complex.I * (Real.pi / 2 - (a : ℂ) * (b : ℂ)) := by
          congr 2; field_simp [ha_c]
      _ = Complex.I * ((a : ℂ) * ((b : ℂ) - Complex.I * s) - Real.pi / 2) := by
          ring_nf; rw [Complex.I_sq]; ring
  rw [harg]
  constructor
  · rw [show Complex.I * ((a : ℂ) * zLim b s - Real.pi / 2) =
        ((a : ℂ) * zLim b s - Real.pi / 2) * Complex.I by ring,
      Complex.cosh_mul_I, Complex.cos_sub_pi_div_two]
  · rw [show Complex.I * ((a : ℂ) * zLim b s - Real.pi / 2) =
        ((a : ℂ) * zLim b s - Real.pi / 2) * Complex.I by ring,
      Complex.sinh_mul_I, Complex.sin_sub_pi_div_two]
    ring_nf; rw [Complex.I_sq]; ring

theorem tendsto_phiStrip_tShift {b : ℝ} {s : ℂ} (hb : 0 < b) (hs : s ∈ uhp) :
    Tendsto (fun a : ℝ => phiStrip a (tShift a b s)) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 : ℂ) / (3 * zLim b s))) := by
  set z := zLim b s
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb hs)
  have hd_sin : HasDerivAt (fun x : ℂ => Complex.sin (x * z)) z 0 := by
    have hi : HasDerivAt (fun x : ℂ => x * z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const z
    convert (Complex.hasDerivAt_sin ((0 : ℂ) * z)).comp (0 : ℂ) hi using 1
    · rfl
    · rw [zero_mul, Complex.cos_zero, one_mul]
  have hslope_c : Tendsto (fun x : ℂ => x⁻¹ * Complex.sin (x * z)) (𝓝[≠] (0 : ℂ)) (𝓝 z) := by
    simpa using hd_sin.tendsto_slope_zero
  have hev_ne : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), (a : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact Complex.ofReal_ne_zero.mpr ha.ne'
  have hreal_to_c : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) hev_ne
  have hmul := (tendsto_const_nhds (x := ((2 / 3 : ℂ)))).mul ((hslope_c.comp hreal_to_c).inv₀ hz_ne)
  rw [show (2 / 3 : ℂ) * z⁻¹ = (2 : ℂ) / (3 * z) by ring] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  dsimp [Function.comp, phiStrip]
  rw [(cosh_sinh_tShift ha.ne' s).1]
  push_cast; simp only [mul_inv_rev, inv_inv]; ring

end R01
end Splitting
end SmallParameterStandardMap
