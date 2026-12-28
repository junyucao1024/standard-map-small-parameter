module

public import SmallParameterStandardMap.KAM.Strip
public import SmallParameterStandardMap.KAM.Twist
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# `R02` Stage 3a0: Strip Fourier Analysis, Exponential Decay & `√2` Cohomological Solver

Reusable complex-strip Fourier infrastructure shared by `R02` Section 4 (exponentially small
oscillations of the `h`-periodic outside flight map and holomorphic kick) and `R02` Section 6
(local KAM cohomological equation `u(x + √2) - u(x) = g(x)`):

1. `fourierCoeffStrip`: Fourier coefficients `c_n(f) = ∫_0^1 f(x) e^{-2π i n x} dx`.
2. `fourierCoeffStrip_contour_shift`: Cauchy rectangle contour shift to `Im z = y ∈ (-r, r)`.
3. `norm_fourierCoeffStrip_le`: sharp exponential decay `‖c_n(f)‖ ≤ M e^{-2π r |n|}`.
4. `hasSum_fourierSeries_on_strip`: exact Fourier series reconstruction on the full `strip r`.
5. `strip_zero_mean_exp_bound` & `strip_mode1_tail_bound`: quantitative `O(e^{-2π(r-r₁)})` and
   `O(e^{-4π(r-r₁)})` bounds for zero-mean and `|n| ≥ 2` Fourier remainders.
6. `cohomSolve_props`: solves `u(z + √2) - u(z) = g(z)` on `strip (r - δ)` with
   `‖u‖_{r - δ} ≤ M δ⁻²`, real-valuedness on `ℝ`, and zero mean.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM MeasureTheory
open scoped Topology BigOperators

/-! ## 1. Fourier coefficients and Cauchy contour shift on `strip r` -/

/-- `n`-th Fourier coefficient of a `1`-periodic function on `strip r`. -/
noncomputable def fourierCoeffStrip (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..(1 : ℝ), f (x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)))

private lemma exp_two_pi_I_int_add_one (n : ℤ) (z : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
  rw [mul_add, mul_one, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_neg_two_pi_I_int_add_one (n : ℤ) (z : ℂ) :
    Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (z + 1))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * z)) := by
  have h := exp_two_pi_I_int_add_one (-n) z
  simpa [Int.cast_neg] using h

private lemma norm_exp_two_pi_I_int_mul (n : ℤ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)‖ = Real.exp (-2 * Real.pi * (n : ℝ) * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma neg_two_pi_mul_im_le {n : ℤ} {z : ℂ} {r₁ : ℝ} (hz : |z.im| ≤ r₁) :
    -2 * Real.pi * (n : ℝ) * z.im ≤ 2 * Real.pi * r₁ * |(n : ℝ)| := by
  have hab : |-(2 * Real.pi * (n : ℝ) * z.im)| = (2 * Real.pi * |(n : ℝ)|) * |z.im| := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  have h1 : -(2 * Real.pi * (n : ℝ) * z.im) ≤ (2 * Real.pi * |(n : ℝ)|) * |z.im| := by
    rw [← hab]; exact le_abs_self _
  have h2 : (2 * Real.pi * |(n : ℝ)|) * |z.im| ≤ (2 * Real.pi * |(n : ℝ)|) * r₁ :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

private lemma norm_exp_neg_two_pi_I_int_mul (n : ℤ) (z : ℂ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * z))‖ = Real.exp (2 * Real.pi * (n : ℝ) * z.im) := by
  have h := norm_exp_two_pi_I_int_mul (-n) z
  simpa [Int.cast_neg] using h

/-- Contour shift of `fourierCoeffStrip f n` from `Im z = 0` to `Im z = y` for any `|y| < r`. -/
theorem fourierCoeffStrip_contour_shift {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : StripHolomorphic f r)
    {y : ℝ} (hy : |y| < r) (n : ℤ) :
    fourierCoeffStrip f n =
      ∫ x in (0 : ℝ)..(1 : ℝ),
        f ((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) := by
  let g : ℂ → ℂ := fun z => f z * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * z))
  have hg_diff : DifferentiableOn ℂ g (strip r) :=
    hf.differentiableOn.mul
      ((Complex.differentiable_exp.comp
        ((differentiable_id.const_mul (2 * Real.pi * Complex.I * (n : ℂ))).neg)).differentiableOn)
  have hg_per : ∀ z ∈ strip r, g (z + 1) = g z := fun z hz => by
    dsimp only [g]; rw [hf.periodic z hz, exp_neg_two_pi_I_int_add_one]
  let p₁ : ℂ := 0
  let p₂ : ℂ := 1 + (y : ℂ) * Complex.I
  have hrect : Complex.Rectangle p₁ p₂ ⊆ strip r := by
    refine Complex.Convex.rectangle_subset (convex_strip r) ?_ ?_ ?_ ?_
    · simpa [p₁, mem_strip] using hr
    · simpa [p₂, mem_strip] using hy
    · simpa [p₁, p₂, mem_strip] using hy
    · simpa [p₁, p₂, mem_strip] using hr
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g p₁ p₂ (hg_diff.mono hrect)
  simp only [p₁, p₂, Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, sub_self, add_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add,
    Complex.ofReal_zero, Complex.ofReal_one, zero_mul, smul_eq_mul] at hzero
  have hvert : (∫ t in (0 : ℝ)..y, g (1 + (t : ℂ) * Complex.I)) =
      ∫ t in (0 : ℝ)..y, g ((t : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht_mem : (t : ℂ) * Complex.I ∈ strip r := by
      rw [mem_strip]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      rcases le_or_gt 0 y with h0y | h0y
      · rw [Set.uIcc_of_le h0y] at ht
        rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt (by rwa [abs_of_nonneg h0y] at hy)
      · rw [Set.uIcc_of_ge h0y.le] at ht
        rw [abs_of_nonpos ht.2]; linarith [ht.1, abs_of_neg h0y]
    have h1 := hg_per ((t : ℂ) * Complex.I) ht_mem
    rwa [add_comm] at h1
  rw [hvert] at hzero
  have hbot_eq : (∫ x in (0 : ℝ)..(1 : ℝ), g (x : ℂ)) = fourierCoeffStrip f n := rfl
  have htop_eq : (∫ x in (0 : ℝ)..(1 : ℝ), g ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ x in (0 : ℝ)..(1 : ℝ),
        f ((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) := rfl
  rw [← hbot_eq, ← htop_eq]
  linear_combination hzero

/-- Sharp exponential decay of Fourier coefficients on `strip r`: `‖c_n(f)‖ ≤ M e^{-2π r |n|}`. -/
theorem norm_fourierCoeffStrip_le {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : StripHolomorphic f r) (hbound : ∀ z ∈ strip r, ‖f z‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffStrip f n‖ ≤ M * Real.exp (-2 * Real.pi * r * |(n : ℝ)|) := by
  have hlt : ∀ r₁ : ℝ, 0 < r₁ → r₁ < r →
      ‖fourierCoeffStrip f n‖ ≤ M * Real.exp (-2 * Real.pi * r₁ * |(n : ℝ)|) := fun r₁ hr₁ hr₁_lt => by
    let y : ℝ := if (0 : ℤ) ≤ n then -r₁ else r₁
    have hy_abs : |y| = r₁ := by
      dsimp only [y]; split_ifs <;> simp [abs_of_pos hr₁]
    have hy_lt : |y| < r := hy_abs.symm ▸ hr₁_lt
    have hny : (n : ℝ) * y = -r₁ * |(n : ℝ)| := by
      dsimp only [y]; split_ifs with hn
      · have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [abs_of_nonneg hnR]; ring
      · have hnR : (n : ℝ) < 0 := by exact_mod_cast not_le.mp hn
        rw [abs_of_neg hnR]; ring
    rw [fourierCoeffStrip_contour_shift hr hf hy_lt n]
    have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) (1 : ℝ),
        ‖f ((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
          M * Real.exp (-2 * Real.pi * r₁ * |(n : ℝ)|) := fun x _ => by
      rw [norm_mul, norm_exp_neg_two_pi_I_int_mul]
      have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [him, mul_assoc, hny, show 2 * Real.pi * (-r₁ * |(n : ℝ)|) = -2 * Real.pi * r₁ * |(n : ℝ)| by ring]
      refine mul_le_mul_of_nonneg_right (hbound _ ?_) (Real.exp_nonneg _)
      rw [mem_strip, him]; exact hy_lt
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have htend : Tendsto (fun k : ℕ => M * Real.exp (-2 * Real.pi * (r * (1 - 1 / ((k : ℝ) + 2))) * |(n : ℝ)|))
      atTop (𝓝 (M * Real.exp (-2 * Real.pi * r * |(n : ℝ)|))) := by
    have hseq : Tendsto (fun k : ℕ => r * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 r) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hc.congr fun k => ?_
        simp [Nat.cast_add]; ring
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa using h1.const_mul r
    exact ((Real.continuous_exp.continuousAt.tendsto.comp
      (((hseq.const_mul (-2 * Real.pi)).mul_const |(n : ℝ)|)))).const_mul M
  exact ge_of_tendsto htend (Eventually.of_forall fun k => by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
      linarith
    have h2 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    exact hlt _ (mul_pos hr h1) (by nlinarith))

/-- Real-axis symmetry of Fourier coefficients: `c_{-n}(f) = star (c_n(f))` when `IsRealOnReals f`. -/
lemma fourierCoeffStrip_neg_of_real {f : ℂ → ℂ} (hreal : IsRealOnReals f) (n : ℤ) :
    fourierCoeffStrip f (-n) = star (fourierCoeffStrip f n) := by
  unfold fourierCoeffStrip
  have hconj : star (∫ x in (0 : ℝ)..(1 : ℝ), f (x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)))) =
      ∫ x in (0 : ℝ)..(1 : ℝ), star (f (x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)))) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (integral_conj (μ := volume.restrict (Ioc (0 : ℝ) 1))).symm
  rw [hconj]
  refine intervalIntegral.integral_congr fun x _ => ?_
  change _ = starRingEnd ℂ (f (x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))))
  rw [map_mul, Complex.conj_eq_iff_im.mpr (hreal x), ← Complex.exp_conj]
  congr 2; simp [map_ofNat, Int.cast_neg]

lemma fourierCoeffStrip_zero_im_of_real {f : ℂ → ℂ} (hreal : IsRealOnReals f) :
    (fourierCoeffStrip f 0).im = 0 := by
  have h := fourierCoeffStrip_neg_of_real hreal 0
  rw [neg_zero] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-! ## 2. Holomorphy of exponentially decaying Fourier series and exact reconstruction on `strip r` -/

/-- Any Fourier series `∑ c_n e^{2π i n z}` with `‖c_n‖ ≤ M e^{-2π r |n|}` defines a
`StripHolomorphic` function on every strictly narrower strip `strip r₁` (`0 < r₁ < r`). -/
theorem fourierSeries_differentiableOn_strip {c : ℤ → ℂ} {r : ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hc : ∀ n : ℤ, ‖c n‖ ≤ M * Real.exp (-2 * Real.pi * r * |(n : ℝ)|)) :
    DifferentiableOn ℂ (fun z => ∑' n : ℤ, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) (strip r) := by
  intro z₀ hz₀
  have hrad : |z₀.im| < r := hz₀
  set r₁ : ℝ := (|z₀.im| + r) / 2
  have hr₁_gt : |z₀.im| < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < r := by dsimp [r₁]; linarith
  have hδ : 0 < r - r₁ := by linarith
  have h2piδ : 0 < 2 * Real.pi * (r - r₁) := by positivity
  -- Symmetric finite sums `S N z = ∑ n ∈ Icc (-N) N, c n * e^{2π i n z}`
  let term : ℤ → ℂ → ℂ := fun n z => c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)
  let dterm : ℤ → ℂ → ℂ := fun n z => (2 * Real.pi * Complex.I * (n : ℂ)) * term n z
  have hterm_hd : ∀ n z, HasDerivAt (term n) (dterm n z) z := fun n z => by
    have ha : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * (n : ℂ) * w)
        (2 * Real.pi * Complex.I * (n : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (n : ℂ))
    exact (((Complex.hasDerivAt_exp _).comp z ha).const_mul (c n)).congr_deriv (by dsimp [dterm, term]; ring)
  have hterm_bd : ∀ n : ℤ, ∀ z ∈ strip r₁,
      ‖term n z‖ ≤ M * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|) := fun n z hz => by
    dsimp only [term]; rw [norm_mul, norm_exp_two_pi_I_int_mul]
    have h1 := neg_two_pi_mul_im_le (n := n) (mem_strip.mp hz).le
    calc ‖c n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * z.im)
        ≤ (M * Real.exp (-2 * Real.pi * r * |(n : ℝ)|)) * Real.exp (2 * Real.pi * r₁ * |(n : ℝ)|) :=
          mul_le_mul (hc n) (Real.exp_le_exp.mpr h1) (Real.exp_nonneg _) (by positivity)
      _ = M * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hdterm_bd : ∀ n : ℤ, ∀ z ∈ strip r₁,
      ‖dterm n z‖ ≤ (2 * Real.pi * M) * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|)) := fun n z hz => by
    dsimp only [dterm]; rw [norm_mul]
    have hn1 : ‖2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    rw [hn1]
    calc 2 * Real.pi * |(n : ℝ)| * ‖term n z‖
        ≤ 2 * Real.pi * |(n : ℝ)| * (M * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (hterm_bd n z hz) (by positivity)
      _ = (2 * Real.pi * M) * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|)) := by ring
  have hsum_term : Summable (fun n : ℤ => M * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|)) :=
    (hasSum_exp_neg_abs_int h2piδ).summable.mul_left M
  have hsum_dterm : Summable (fun n : ℤ => (2 * Real.pi * M) * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|))) := by
    have h1 : ∀ n : ℤ, |(n : ℝ)| * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|) ≤
        (Real.exp 1 * (Real.pi * (r - r₁)))⁻¹ * Real.exp (-(Real.pi * (r - r₁)) * |(n : ℝ)|) := fun n => by
      have hsp : Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|) =
          Real.exp (-(Real.pi * (r - r₁)) * |(n : ℝ)|) * Real.exp (-(Real.pi * (r - r₁)) * |(n : ℝ)|) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsp, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_exp_neg_le (by positivity)) (Real.exp_nonneg _)
    have hs : Summable (fun n : ℤ => |(n : ℝ)| * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) h1
        ((hasSum_exp_neg_abs_int (by positivity)).summable.mul_left _)
    exact hs.mul_left (2 * Real.pi * M)
  -- Use `Finset.Icc (-N : ℤ) N` finite sums via `differentiableOn_of_tendstoUniformlyOn_deriv`
  let S : ℕ → ℂ → ℂ := fun N z => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term n z
  let dS : ℕ → ℂ → ℂ := fun N z => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dterm n z
  have hS_diff : ∀ N, DifferentiableOn ℂ (S N) (strip r₁) := fun N z _ =>
    (HasDerivAt.fun_sum fun n _ => hterm_hd n z).differentiableAt.differentiableWithinAt
  have hS_deriv : ∀ N z, deriv (S N) z = dS N z := fun N z =>
    (HasDerivAt.fun_sum fun n _ => hterm_hd n z).deriv
  have hIcc_tend : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨(s.sup Int.natAbs), fun N hN n hn => ?_⟩
    rw [Finset.mem_Icc]
    have hle : n.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hn).trans hN
    rcases Int.natAbs_eq n with h | h <;> omega
  have hpt : ∀ z ∈ strip r₁, Tendsto (fun N => S N z) atTop (𝓝 (∑' n : ℤ, term n z)) := fun z hz => by
    have hsum : Summable (fun n : ℤ => term n z) :=
      Summable.of_norm_bounded hsum_term (fun n => hterm_bd n z hz)
    exact hsum.hasSum.comp hIcc_tend
  have hder_unif : TendstoUniformlyOn (fun N z => deriv (S N) z) (fun z => ∑' n : ℤ, dterm n z) atTop (strip r₁) := by
    simp_rw [hS_deriv]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail := hsum_dterm.hasSum.comp hIcc_tend
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨N₀, hN₀⟩ := htail ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN z hz => ?_⟩
    have hs_z : Summable (fun n : ℤ => dterm n z) :=
      Summable.of_norm_bounded hsum_dterm (fun n => hdterm_bd n z hz)
    have hrem : (∑' n : ℤ, dterm n z) - dS N z =
        ∑' n : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)}, dterm n.1 z := by
      have h1 := hs_z.sum_add_tsum_compl (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
      exact (eq_sub_of_add_eq' h1).symm
    have hrem_R : (∑' n : ℤ, (2 * Real.pi * M) * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|))) -
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (2 * Real.pi * M) * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n : ℝ)|)) =
        ∑' n : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)},
          (2 * Real.pi * M) * (|(n.1 : ℝ)| * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n.1 : ℝ)|)) := by
      have h1 := hsum_dterm.sum_add_tsum_compl (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
      exact (eq_sub_of_add_eq' h1).symm
    rw [dist_eq_norm, hrem]
    have hle : ‖∑' n : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)}, dterm n.1 z‖ ≤
        ∑' n : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)},
          (2 * Real.pi * M) * (|(n.1 : ℝ)| * Real.exp (-(2 * Real.pi * (r - r₁)) * |(n.1 : ℝ)|)) :=
      norm_tsum_le_tsum_norm (hs_z.norm.subtype _) |>.trans
        ((hs_z.norm.subtype _).tsum_le_tsum (fun n => hdterm_bd n.1 z hz) (hsum_dterm.subtype _))
    have hlt := hN₀ N hN
    dsimp only [Function.comp_apply] at hlt
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by rw [hrem_R]; exact tsum_nonneg fun _ => by positivity)] at hlt
    linarith [hrem_R]
  have hd_r₁ := (differentiableOn_of_tendstoUniformlyOn_deriv (isOpen_strip r₁) hS_diff hpt hder_unif).1
  exact (hd_r₁.differentiableAt ((isOpen_strip r₁).mem_nhds hr₁_gt)).differentiableWithinAt

/-- Exact Fourier series reconstruction on the entire strip `strip r`. -/
theorem hasSum_fourierSeries_on_strip {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : StripHolomorphic f r)
    {z : ℂ} (hz : z ∈ strip r) :
    HasSum (fun n : ℤ => fourierCoeffStrip f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) (f z) := by
  obtain ⟨M, hM, hbound⟩ := hf.bounded
  have hc : ∀ n : ℤ, ‖fourierCoeffStrip f n‖ ≤ M * Real.exp (-2 * Real.pi * r * |(n : ℝ)|) :=
    norm_fourierCoeffStrip_le hr hf hbound
  -- First prove summability at `z`
  have hδ : 0 < r - |z.im| := sub_pos.mpr hz
  have hsum_z : Summable (fun n : ℤ => fourierCoeffStrip f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) := by
    refine Summable.of_norm_bounded ((hasSum_exp_neg_abs_int (by positivity : 0 < 2 * Real.pi * (r - |z.im|))).summable.mul_left M) fun n => ?_
    rw [norm_mul, norm_exp_two_pi_I_int_mul]
    have h1 : -2 * Real.pi * (n : ℝ) * z.im ≤ 2 * Real.pi * |z.im| * |(n : ℝ)| := by
      have hab : |-(2 * Real.pi * (n : ℝ) * z.im)| = 2 * Real.pi * |(n : ℝ)| * |z.im| := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      have h2 := le_abs_self (-(2 * Real.pi * (n : ℝ) * z.im))
      rw [hab] at h2; nlinarith [Real.pi_pos, abs_nonneg (n : ℝ)]
    calc ‖fourierCoeffStrip f n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * z.im)
        ≤ (M * Real.exp (-2 * Real.pi * r * |(n : ℝ)|)) * Real.exp (2 * Real.pi * |z.im| * |(n : ℝ)|) :=
          mul_le_mul (hc n) (Real.exp_le_exp.mpr h1) (Real.exp_nonneg _) (by positivity)
      _ = M * Real.exp (-(2 * Real.pi * (r - |z.im|)) * |(n : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  suffices htsum : (∑' n : ℤ, fourierCoeffStrip f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) = f z by
    exact htsum ▸ hsum_z.hasSum
  let S : ℂ → ℂ := fun w => ∑' n : ℤ, fourierCoeffStrip f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w)
  -- First show `S x = f x` for all `x : ℝ` via Mathlib's `AddCircle.hasSum_fourier_series_of_summable` on `AddCircle (1 : ℝ)`
  have hreal_eq : ∀ x : ℝ, S (x : ℂ) = f (x : ℂ) := fun x => by
    have hperR : Function.Periodic (fun t : ℝ => f (t : ℂ)) (1 : ℝ) := fun t => by
      simpa using hf.periodic (t : ℂ) (ofReal_mem_strip hr t)
    let F : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨hperR.lift, isQuotientMap_quotient_mk'.continuous_iff.mpr (hf.continuousOn_real hr)⟩
    have hF_apply : ∀ t : ℝ, F (t : AddCircle (1 : ℝ)) = f (t : ℂ) := fun t => rfl
    have hcoeff_eq : ∀ n : ℤ, AddCircle.fourierCoeff (⇑F) n = fourierCoeffStrip f n := fun n => by
      rw [AddCircle.fourierCoeff_eq_intervalIntegral (⇑F) n (0 : ℝ)]
      simp only [zero_add, div_one, one_smul, fourierCoeffStrip]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hF_apply t, smul_eq_mul, AddCircle.fourier_coe_apply, mul_comm]
      congr 2; push_cast; ring
    have hsummF : Summable (AddCircle.fourierCoeff (⇑F)) := by
      have hfun : AddCircle.fourierCoeff (⇑F) = fourierCoeffStrip f := funext hcoeff_eq
      rw [hfun]
      refine Summable.of_norm_bounded ((hasSum_exp_neg_abs_int (by positivity : 0 < 2 * Real.pi * r)).summable.mul_left M)
        fun n => ?_
      have h1 := hc n
      rwa [show -2 * Real.pi * r * |(n : ℝ)| = -(2 * Real.pi * r) * |(n : ℝ)| by ring] at h1
    have hhs := (ContinuousMap.evalCLM ℂ (x : AddCircle (1 : ℝ))).hasSum (AddCircle.hasSum_fourier_series_of_summable hsummF)
    have hterm_eq : ∀ n : ℤ,
        (ContinuousMap.evalCLM ℂ (x : AddCircle (1 : ℝ))) (AddCircle.fourierCoeff (⇑F) n • AddCircle.fourier n) =
        fourierCoeffStrip f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := fun n => by
      change AddCircle.fourierCoeff (⇑F) n • AddCircle.fourier n (x : AddCircle (1 : ℝ)) = _
      rw [hcoeff_eq n, smul_eq_mul, AddCircle.fourier_coe_apply]
      congr 2; push_cast; ring
    simp_rw [hterm_eq] at hhs
    exact hhs.tsum_eq
  -- Extend from `ℝ` to all of `strip r` by the identity theorem
  have hS_an : AnalyticOnNhd ℂ S (strip r) :=
    (fourierSeries_differentiableOn_strip hM hc).analyticOnNhd (isOpen_strip r)
  have hf_an : AnalyticOnNhd ℂ f (strip r) := hf.differentiableOn.analyticOnNhd (isOpen_strip r)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), S w = f w := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    refine ⟨((δ / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hreal_eq (δ / 2)⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    · exact Complex.ofReal_ne_zero.mpr (by linarith)
  exact hS_an.eqOn_of_preconnected_of_frequently_eq hf_an (convex_strip r).isPreconnected
    (ofReal_mem_strip hr 0) hfreq hz

/-! ## 3. Quantitative exponential bounds for zero-mean and `|n| ≥ 2` remainders -/

/-- For a zero-mean `StripHolomorphic` function `f` bounded by `M` on `strip r`, on `|Im z| ≤ r₁ < r`:
`‖f z‖ ≤ M * (2 e^{-2π(r - r₁)} / (1 - e^{-2π(r - r₁)}))`. -/
theorem strip_zero_mean_exp_bound {f : ℂ → ℂ} {r r₁ M : ℝ} (hr : 0 < r) (hrr : r₁ < r)
    (hM : 0 ≤ M) (hf : StripHolomorphic f r) (hbound : ∀ z ∈ strip r, ‖f z‖ ≤ M)
    (hmean : fourierCoeffStrip f 0 = 0) {z : ℂ} (hz : |z.im| ≤ r₁) :
    ‖f z‖ ≤ M * (2 * Real.exp (-2 * Real.pi * (r - r₁)) / (1 - Real.exp (-2 * Real.pi * (r - r₁)))) := by
  have hz_in : z ∈ strip r := hz.trans_lt hrr
  have hhs := hasSum_fourierSeries_on_strip hr hf hz_in
  set x : ℝ := 2 * Real.pi * (r - r₁)
  have hx : 0 < x := by dsimp [x]; positivity
  set q : ℝ := Real.exp (-x)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdom : ∀ n : ℤ, ‖fourierCoeffStrip f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)‖ ≤
      if n = 0 then 0 else M * Real.exp (-x * |(n : ℝ)|) := fun n => by
    split_ifs with hn
    · subst hn; simp [hmean]
    · rw [norm_mul, norm_exp_two_pi_I_int_mul]
      have h1 := neg_two_pi_mul_im_le (n := n) hz
      calc ‖fourierCoeffStrip f n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * z.im)
          ≤ (M * Real.exp (-2 * Real.pi * r * |(n : ℝ)|)) * Real.exp (2 * Real.pi * r₁ * |(n : ℝ)|) :=
            mul_le_mul (norm_fourierCoeffStrip_le hr hf hbound n) (Real.exp_le_exp.mpr h1)
              (Real.exp_nonneg _) (by positivity)
        _ = M * Real.exp (-x * |(n : ℝ)|) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [x]; ring
  have hsum_all := (hasSum_exp_neg_abs_int hx).mul_left M
  have hsum_nz : HasSum (fun n : ℤ => if n = 0 then (0 : ℝ) else M * Real.exp (-x * |(n : ℝ)|))
      (M * (2 * q / (1 - q))) := by
    have hsub := hsum_all.sub (hasSum_ite_eq (0 : ℤ) (M * Real.exp (-x * |(0 : ℤ)|)))
    have hfun : (fun n : ℤ => M * Real.exp (-x * |(n : ℝ)|) - if n = 0 then M * Real.exp (-x * |(0 : ℤ)|) else 0) =
        (fun n : ℤ => if n = 0 then (0 : ℝ) else M * Real.exp (-x * |(n : ℝ)|)) := by
      funext n; split_ifs with hn <;> simp [hn]
    have hval : M * ((1 + Real.exp (-x)) / (1 - Real.exp (-x))) - M * Real.exp (-x * |(0 : ℤ)|) =
        M * (2 * q / (1 - q)) := by
      simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one]
      have hne : 1 - Real.exp (-x) ≠ 0 := by dsimp [q] at hq1; linarith
      dsimp [q]; field_simp [hne]; ring
    rwa [hfun, hval] at hsub
  rw [← hhs.tsum_eq]
  have hle := (norm_tsum_le_tsum_norm hhs.summable.norm).trans
    (hhs.summable.norm.tsum_le_tsum hdom hsum_nz.summable)
  rw [hsum_nz.tsum_eq] at hle
  simpa [q, x, neg_mul] using hle

/-- Mode-1 decomposition remainder `|n| ≥ 2` bound on `|Im z| ≤ r₁ < r`:
`‖f z - (c₀ + c₁ e^{2π i z} + c_{-1} e^{-2π i z})‖ ≤ M * (2 e^{-4π(r - r₁)} / (1 - e^{-2π(r - r₁)}))`. -/
theorem strip_mode1_tail_bound {f : ℂ → ℂ} {r r₁ M : ℝ} (hr : 0 < r) (hrr : r₁ < r)
    (hM : 0 ≤ M) (hf : StripHolomorphic f r) (hbound : ∀ z ∈ strip r, ‖f z‖ ≤ M)
    {z : ℂ} (hz : |z.im| ≤ r₁) :
    ‖f z - (fourierCoeffStrip f 0 +
      fourierCoeffStrip f 1 * Complex.exp (2 * Real.pi * Complex.I * z) +
      fourierCoeffStrip f (-1) * Complex.exp (-(2 * Real.pi * Complex.I * z)))‖ ≤
      M * (2 * Real.exp (-4 * Real.pi * (r - r₁)) / (1 - Real.exp (-2 * Real.pi * (r - r₁)))) := by
  have hz_in : z ∈ strip r := hz.trans_lt hrr
  have hhs := hasSum_fourierSeries_on_strip hr hf hz_in
  set x : ℝ := 2 * Real.pi * (r - r₁)
  have hx : 0 < x := by dsimp [x]; positivity
  set q : ℝ := Real.exp (-x)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let term : ℤ → ℂ := fun n => fourierCoeffStrip f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)
  let S3 : Finset ℤ := {-1, 0, 1}
  have hS3_sum : ∑ n ∈ S3, term n =
      fourierCoeffStrip f 0 +
        fourierCoeffStrip f 1 * Complex.exp (2 * Real.pi * Complex.I * z) +
        fourierCoeffStrip f (-1) * Complex.exp (-(2 * Real.pi * Complex.I * z)) := by
    simp [S3, term]; ring
  have hrem_eq : f z - (fourierCoeffStrip f 0 +
      fourierCoeffStrip f 1 * Complex.exp (2 * Real.pi * Complex.I * z) +
      fourierCoeffStrip f (-1) * Complex.exp (-(2 * Real.pi * Complex.I * z))) =
      ∑' n : ℤ, if n ∈ S3 then (0 : ℂ) else term n := by
    have hsplit := hhs.summable.sum_add_tsum_compl (s := S3)
    rw [hhs.tsum_eq, hS3_sum] at hsplit
    have hsub := eq_sub_of_add_eq' hsplit
    rw [← hsub]
    have htsum_sub := (tsum_subtype_eq_of_support_subset (f := fun n : ℤ => if n ∈ S3 then (0 : ℂ) else term n)
      (s := (S3 : Set ℤ)ᶜ) (fun n hn => by
        simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Finset.mem_coe] at hn ⊢
        intro h; exact hn (by simp [h]))).symm
    rw [htsum_sub]
    refine tsum_congr fun n => ?_
    simp [show (n : ℤ) ∉ S3 from n.2]; rfl
  have hdom : ∀ n : ℤ, ‖if n ∈ S3 then (0 : ℂ) else term n‖ ≤
      if n ∈ S3 then (0 : ℝ) else M * Real.exp (-x * |(n : ℝ)|) := fun n => by
    split_ifs with hn
    · simp
    · dsimp only [term]; rw [norm_mul, norm_exp_two_pi_I_int_mul]
      have h1 := neg_two_pi_mul_im_le (n := n) hz
      calc ‖fourierCoeffStrip f n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * z.im)
          ≤ (M * Real.exp (-2 * Real.pi * r * |(n : ℝ)|)) * Real.exp (2 * Real.pi * r₁ * |(n : ℝ)|) :=
            mul_le_mul (norm_fourierCoeffStrip_le hr hf hbound n) (Real.exp_le_exp.mpr h1)
              (Real.exp_nonneg _) (by positivity)
        _ = M * Real.exp (-x * |(n : ℝ)|) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [x]; ring
  have hsum_all := (hasSum_exp_neg_abs_int hx).mul_left M
  have hsum_S3 : HasSum (fun n : ℤ => if n ∈ S3 then M * Real.exp (-x * |(n : ℝ)|) else 0)
      (M * (1 + 2 * q)) := by
    have hfin : HasSum (fun n : ℤ => if n ∈ S3 then M * Real.exp (-x * |(n : ℝ)|) else 0)
        (∑ n ∈ S3, if n ∈ S3 then M * Real.exp (-x * |(n : ℝ)|) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right_iff.mpr fun h => absurd h hn)
    have hval : (∑ n ∈ S3, if n ∈ S3 then M * Real.exp (-x * |(n : ℝ)|) else 0) = M * (1 + 2 * q) := by
      simp [S3, q]; ring
    rwa [hval] at hfin
  have hsum_tail : HasSum (fun n : ℤ => if n ∈ S3 then (0 : ℝ) else M * Real.exp (-x * |(n : ℝ)|))
      (M * (2 * q ^ 2 / (1 - q))) := by
    have hsub := hsum_all.sub hsum_S3
    have hfun : (fun n : ℤ => M * Real.exp (-x * |(n : ℝ)|) - if n ∈ S3 then M * Real.exp (-x * |(n : ℝ)|) else 0) =
        (fun n : ℤ => if n ∈ S3 then (0 : ℝ) else M * Real.exp (-x * |(n : ℝ)|)) := by
      funext n; split_ifs with hn <;> ring
    have hval : M * ((1 + Real.exp (-x)) / (1 - Real.exp (-x))) - M * (1 + 2 * q) =
        M * (2 * q ^ 2 / (1 - q)) := by
      have hne : 1 - Real.exp (-x) ≠ 0 := by dsimp [q] at hq1; linarith
      dsimp [q]; field_simp [hne]; ring
    rwa [hfun, hval] at hsub
  rw [hrem_eq]
  have hs_rem : Summable (fun n : ℤ => if n ∈ S3 then (0 : ℂ) else term n) :=
    Summable.of_norm_bounded hsum_tail.summable hdom
  have hle := (norm_tsum_le_tsum_norm hs_rem.norm).trans
    (hs_rem.norm.tsum_le_tsum hdom hsum_tail.summable)
  rw [hsum_tail.tsum_eq] at hle
  have hq2 : q ^ 2 = Real.exp (-4 * Real.pi * (r - r₁)) := by
    dsimp [q, x]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hq2] at hle
  simpa [q, x, neg_mul] using hle

/-! ## 4. Analytic `α = √2` cohomological solver `u(z + √2) - u(z) = g(z)` for `R02` Section 6 -/

/-- Fourier solution `u` to the `α = √2` cohomological equation `u(z + √2) - u(z) = g(z)`. -/
noncomputable def cohomSolve (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ,
    (if n = 0 then (0 : ℂ)
     else fourierCoeffStrip g n /
       (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * Real.sqrt 2)) - 1)) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)

/-- Complete analytic estimate for `cohomSolve g` on `strip (r - δ)` (`0 < δ < min r 1`):
`StripHolomorphic (cohomSolve g) (r - δ)`, `‖cohomSolve g z‖ ≤ M δ⁻²`, exact equation
`u(z + √2) - u(z) = g(z)`, real-valuedness on `ℝ`, and zero mean. -/
theorem cohomSolve_props {g : ℂ → ℂ} {r δ M : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr : δ < r) (hδ1 : δ < 1)
    (hM : 0 ≤ M) (hg : StripHolomorphic g r) (hbound : ∀ z ∈ strip r, ‖g z‖ ≤ M)
    (hmean : fourierCoeffStrip g 0 = 0) (hreal : IsRealOnReals g) :
    StripHolomorphic (cohomSolve g) (r - δ) ∧
    (∀ z ∈ strip (r - δ), ‖cohomSolve g z‖ ≤ M * δ⁻¹ ^ 2) ∧
    (∀ z ∈ strip (r - δ), cohomSolve g (z + (Real.sqrt 2 : ℂ)) - cohomSolve g z = g z) ∧
    IsRealOnReals (cohomSolve g) ∧
    fourierCoeffStrip (cohomSolve g) 0 = 0 := by
  let c : ℤ → ℂ := fun n =>
    if n = 0 then 0
    else fourierCoeffStrip g n / (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * Real.sqrt 2)) - 1)
  have hc_bd : ∀ n : ℤ, ‖c n‖ ≤ M * |(n : ℝ)| * Real.exp (-2 * Real.pi * r * |(n : ℝ)|) := fun n => by
    dsimp only [c]; split_ifs with hn
    · subst hn; simp
    · rw [norm_div]
      have hden := norm_exp_sqrt_two_sub_one_ge hn
      have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
      have hden_pos : 0 < ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * Real.sqrt 2)) - 1‖ :=
        lt_of_lt_of_le (inv_pos.mpr hn_pos) hden
      calc ‖fourierCoeffStrip g n‖ / ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * Real.sqrt 2)) - 1‖
          ≤ (M * Real.exp (-2 * Real.pi * r * |(n : ℝ)|)) / |(n : ℝ)|⁻¹ :=
            div_le_div₀ (by positivity) (norm_fourierCoeffStrip_le hr hg hbound n) (inv_pos.mpr hn_pos) hden
        _ = M * |(n : ℝ)| * Real.exp (-2 * Real.pi * r * |(n : ℝ)|) := by rw [div_inv_eq_mul]; ring
  have hterm_bd : ∀ n : ℤ, ∀ z ∈ strip (r - δ),
      ‖c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)‖ ≤
        M * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|)) := fun n z hz => by
    rw [norm_mul, norm_exp_two_pi_I_int_mul]
    have h1 := neg_two_pi_mul_im_le (n := n) (mem_strip.mp hz).le
    calc ‖c n‖ * Real.exp (-2 * Real.pi * (n : ℝ) * z.im)
        ≤ (M * |(n : ℝ)| * Real.exp (-2 * Real.pi * r * |(n : ℝ)|)) * Real.exp (2 * Real.pi * (r - δ) * |(n : ℝ)|) :=
          mul_le_mul (hc_bd n) (Real.exp_le_exp.mpr h1) (Real.exp_nonneg _) (by positivity)
      _ = M * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|)) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring
  have hmaj_sum : Summable (fun n : ℤ => |(n : ℝ)| * Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|)) := by
    have hpt : ∀ n : ℤ, |(n : ℝ)| * Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|) ≤
        (Real.exp 1 * (Real.pi * δ))⁻¹ * Real.exp (-(Real.pi * δ) * |(n : ℝ)|) := fun n => by
      have hsp : Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|) =
          Real.exp (-(Real.pi * δ) * |(n : ℝ)|) * Real.exp (-(Real.pi * δ) * |(n : ℝ)|) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsp, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_exp_neg_le (by positivity)) (Real.exp_nonneg _)
    exact Summable.of_nonneg_of_le (fun _ => by positivity) hpt
      ((hasSum_exp_neg_abs_int (by positivity)).summable.mul_left _)
  -- 1. Uniform bound `M * δ⁻¹ ^ 2` on `strip (r - δ)`
  have hu_bd : ∀ z ∈ strip (r - δ), ‖cohomSolve g z‖ ≤ M * δ⁻¹ ^ 2 := fun z hz => by
    have hs : Summable (fun n : ℤ => c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) :=
      Summable.of_norm_bounded (hmaj_sum.mul_left M) (fun n => hterm_bd n z hz)
    have hle := (norm_tsum_le_tsum_norm hs.norm).trans
      (hs.norm.tsum_le_tsum (fun n => hterm_bd n z hz) (hmaj_sum.mul_left M))
    rw [tsum_mul_left] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (tsum_cohomological_majorant_le hδ hδ1) hM)
  -- 2. Holomorphy on `strip (r - δ)` via `fourierSeries_differentiableOn_strip` on `r' = r - δ/2`
  have hu_diff : DifferentiableOn ℂ (cohomSolve g) (strip (r - δ)) := by
    set r' : ℝ := r - δ / 2
    have hr'_pos : 0 < r' := by dsimp [r']; linarith
    have hc_r' : ∀ n : ℤ, ‖c n‖ ≤ (M * (Real.exp 1 * (Real.pi * δ))⁻¹) * Real.exp (-2 * Real.pi * r' * |(n : ℝ)|) := fun n => by
      have hsp : Real.exp (-2 * Real.pi * r * |(n : ℝ)|) =
          Real.exp (-(Real.pi * δ) * |(n : ℝ)|) * Real.exp (-2 * Real.pi * r' * |(n : ℝ)|) := by
        rw [← Real.exp_add]; congr 1; dsimp [r']; ring
      have h1 := mul_le_mul_of_nonneg_right (mul_exp_neg_le (x := |(n : ℝ)|) (by positivity : 0 < Real.pi * δ))
        (Real.exp_nonneg (-2 * Real.pi * r' * |(n : ℝ)|))
      calc ‖c n‖ ≤ M * |(n : ℝ)| * Real.exp (-2 * Real.pi * r * |(n : ℝ)|) := hc_bd n
        _ = M * (|(n : ℝ)| * Real.exp (-(Real.pi * δ) * |(n : ℝ)|) * Real.exp (-2 * Real.pi * r' * |(n : ℝ)|)) := by
            rw [hsp]; ring
        _ ≤ M * ((Real.exp 1 * (Real.pi * δ))⁻¹ * Real.exp (-2 * Real.pi * r' * |(n : ℝ)|)) :=
            mul_le_mul_of_nonneg_left h1 hM
        _ = (M * (Real.exp 1 * (Real.pi * δ))⁻¹) * Real.exp (-2 * Real.pi * r' * |(n : ℝ)|) := by ring
    exact (fourierSeries_differentiableOn_strip (by positivity) hc_r').mono (strip_mono (by dsimp [r']; linarith))
  -- 3. `1`-periodicity on `strip (r - δ)`
  have hu_per : StripPeriodic (cohomSolve g) (r - δ) := fun z _ => by
    unfold cohomSolve; refine tsum_congr fun n => ?_; rw [exp_two_pi_I_int_add_one]
  have hu_holo : StripHolomorphic (cohomSolve g) (r - δ) :=
    ⟨hu_diff, hu_per, ⟨M * δ⁻¹ ^ 2, by positivity, hu_bd⟩⟩
  -- 4. Exact cohomological equation `u(z + √2) - u(z) = g(z)`
  have hu_eq : ∀ z ∈ strip (r - δ), cohomSolve g (z + (Real.sqrt 2 : ℂ)) - cohomSolve g z = g z := fun z hz => by
    have hz1 : z + (Real.sqrt 2 : ℂ) ∈ strip (r - δ) := add_ofReal_mem_strip hz (Real.sqrt 2)
    have hs1 : Summable (fun n : ℤ => c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z + (Real.sqrt 2 : ℂ)))) :=
      Summable.of_norm_bounded (hmaj_sum.mul_left M) (fun n => hterm_bd n _ hz1)
    have hs2 : Summable (fun n : ℤ => c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) :=
      Summable.of_norm_bounded (hmaj_sum.mul_left M) (fun n => hterm_bd n z hz)
    have hsub : cohomSolve g (z + (Real.sqrt 2 : ℂ)) - cohomSolve g z =
        ∑' n : ℤ, fourierCoeffStrip g n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
      unfold cohomSolve
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun n => ?_
      dsimp only [c]
      split_ifs with hn
      · subst hn; simp [hmean]
      · set E : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * Real.sqrt 2))
        have hden_ne : E - 1 ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (abs_pos.mpr (by exact_mod_cast hn)))
            (norm_exp_sqrt_two_sub_one_ge hn))
        have hexp : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z + (Real.sqrt 2 : ℂ))) =
            E * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
          dsimp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; field_simp [hden_ne]
    rw [hsub, (hasSum_fourierSeries_on_strip hr hg (strip_mono (by linarith) hz)).tsum_eq]
  -- 5. Real-valuedness on `ℝ` via `n ↔ -n` conjugation symmetry
  have hu_real : IsRealOnReals (cohomSolve g) := fun x => by
    have hc_neg : ∀ n : ℤ, c (-n) = starRingEnd ℂ (c n) := fun n => by
      dsimp only [c]
      by_cases hn : n = 0
      · subst hn; simp
      · have hneg_ne : -n ≠ 0 := neg_ne_zero.mpr hn
        rw [ite_eq_right_iff.mpr (fun h => absurd h hneg_ne), ite_eq_right_iff.mpr (fun h => absurd h hn),
          map_div₀, map_sub, map_one, ← Complex.exp_conj]
        have hfc := fourierCoeffStrip_neg_of_real hreal n
        rw [hfc]; congr 1
        congr 2; simp [map_ofNat, Int.cast_neg]
    have hconj_eq : starRingEnd ℂ (cohomSolve g (x : ℂ)) = cohomSolve g (x : ℂ) := by
      change starRingEnd ℂ (∑' n : ℤ, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) = _
      rw [Complex.conj_tsum]
      have hterm : ∀ n : ℤ, starRingEnd ℂ (c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
          c (-n) * Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) := fun n => by
        rw [map_mul, ← hc_neg n, ← Complex.exp_conj]
        congr 2; simp [map_ofNat, Int.cast_neg]
      simp_rw [hterm]
      exact Equiv.tsum_eq (Equiv.neg ℤ) (fun n => c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)))
    exact Complex.conj_eq_iff_im.mp hconj_eq
  -- 6. Zero mean: integrate the uniformly convergent series on `[0, 1]`
  have hu_mean : fourierCoeffStrip (cohomSolve g) 0 = 0 := by
    unfold fourierCoeffStrip
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    have hbound_01 : ∀ n : ℤ, ∀ x : ℝ, ‖c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ ≤
        M * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|)) := fun n x =>
      hterm_bd n (x : ℂ) (ofReal_mem_strip (by linarith) x)
    have hterm_int : ∀ n : ℤ,
        (∫ x in (0 : ℝ)..(1 : ℝ), c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) = 0 := fun n => by
      by_cases hn : n = 0
      · subst hn; simp [c]
      · rw [intervalIntegral.integral_const_mul]
        have hne : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
          have h1 : (2 : ℂ) ≠ 0 := by norm_num
          have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have h3 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero) h3
        have hint : (∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) = 0 := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) / (2 * Real.pi * Complex.I * (n : ℂ)))
            (f' := fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)))
            (fun x _ => by
              have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))
                  (2 * Real.pi * Complex.I * (n : ℂ)) x := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I * (n : ℂ))
              exact (((Complex.hasDerivAt_exp _).comp x h1).div_const _).congr_deriv (by field_simp [hne]))
            ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1)
          rw [hftc]; simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
          have h1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
            rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
              Complex.exp_int_mul_two_pi_mul_I]
          rw [h1, sub_self]
        rw [hint, mul_zero]
    -- Swap integral and `tsum` on `Ioc 0 1` via `MeasureTheory.integral_tsum`
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hswap : (∫ x in Ioc (0 : ℝ) (1 : ℝ), ∑' n : ℤ, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
        ∑' n : ℤ, ∫ x in Ioc (0 : ℝ) (1 : ℝ), c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
      refine MeasureTheory.integral_tsum (fun n =>
        ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)) ?_
      refine ne_of_lt ?_
      calc (∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) (1 : ℝ),
              ‖c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ₑ)
          ≤ ∑' n : ℤ, ENNReal.ofReal (M * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|))) :=
            ENNReal.tsum_le_tsum fun n => by
              have h1 : (∫⁻ x in Ioc (0 : ℝ) (1 : ℝ),
                  ‖c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ₑ) ≤
                  ∫⁻ _ in Ioc (0 : ℝ) (1 : ℝ),
                    ENNReal.ofReal (M * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|))) :=
                MeasureTheory.lintegral_mono_ae (ae_of_all _ fun x => by
                  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound_01 n x))
              simpa [Measure.restrict_apply_univ, Real.volume_Ioc] using h1
        _ = ENNReal.ofReal (∑' n : ℤ, M * (|(n : ℝ)| * Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|))) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hmaj_sum.mul_left M)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    change (∫ x in Ioc (0 : ℝ) (1 : ℝ), ∑' n : ℤ, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) = 0
    rw [hswap]
    have hzero : ∀ n : ℤ, (∫ x in Ioc (0 : ℝ) (1 : ℝ), c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) = 0 := fun n => by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hterm_int n
    simp [hzero]
  exact ⟨hu_holo, hu_bd, hu_eq, hu_real, hu_mean⟩

end SmallParameterStandardMap.ReturnGeom.R02
