module

public import SmallParameterStandardMap.ReturnGeom.R02.Step1b1_SlowChart

@[expose] public section

/-!
# `R02` Stage 1b2: One-Step & Three-Step Slow Map Asymptotics (`R02` (5))

Proves the uniform holomorphic one-step estimate
`slowStep K (q, Y) = (q + ω + a Y + O(K a), Y + (a/3) sin(3 q) + O(K a))` (`R02` (5))
and its 3-step iterate `slowStep3 K (q, Y) = (q + 3 a Y + O(K a), Y + a sin(3 q) + O(K a))`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric
open scoped Topology BigOperators
open SmallParameterStandardMap.KAM

/-! ## 1. Auxiliary Taylor and Cauchy bounds for `φSlow`, `deriv φSlow`, and `NSlow` -/

private lemma norm_sub_deriv_mul_le {f : ℂ → ℂ} {ρ δ M : ℝ}
    (hf : DifferentiableOn ℂ f (strip ρ))
    (hM : ∀ w ∈ strip ρ, ‖f w‖ ≤ M) (hδ : 0 < δ)
    {z Δ : ℂ} (hz : |z.im| < ρ - 2 * δ) (hΔ : ‖Δ‖ ≤ δ) :
    ‖f (z + Δ) - f z - deriv f z * Δ‖ ≤ (2 * M / δ ^ 2) * ‖Δ‖ ^ 2 := by
  have hconv : Convex ℝ (closedBall z ‖Δ‖) := convex_closedBall z ‖Δ‖
  have hsub : closedBall z ‖Δ‖ ⊆ strip (ρ - δ) := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_strip]
    have h1 : |(w - z).im| ≤ δ := (Complex.abs_im_le_norm _).trans (hw.trans hΔ)
    calc |w.im| = |(w - z).im + z.im| := by simp
      _ ≤ |(w - z).im| + |z.im| := abs_add_le _ _
      _ < ρ - δ := by linarith
  have hsub0 : strip (ρ - δ) ⊆ strip ρ := strip_mono (by linarith)
  have hd2 : ∀ w ∈ strip (ρ - δ), ‖deriv (deriv f) w‖ ≤ 2 * M / δ ^ 2 := fun w hw => by
    have h := norm_iteratedDeriv_le_of_strip hf hM hδ hw 2
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hfac] at h
    exact h
  have hd_diff : DifferentiableOn ℂ (deriv f) (strip (ρ - δ)) :=
    ((hf.analyticOnNhd (isOpen_strip ρ)).deriv.differentiableOn).mono hsub0
  let g : ℂ → ℂ := fun w => f w - f z - deriv f z * (w - z)
  have hg_hd : ∀ w ∈ closedBall z ‖Δ‖, HasDerivAt g (deriv f w - deriv f z) w := fun w hw => by
    have hfw := (hf.differentiableAt ((isOpen_strip ρ).mem_nhds (hsub0 (hsub hw)))).hasDerivAt
    have hlin : HasDerivAt (fun u => deriv f z * (u - z)) (deriv f z * 1) w :=
      ((hasDerivAt_id w).sub_const z).const_mul (deriv f z)
    convert (hfw.sub_const (f z)).sub hlin using 1; ring
  have hM0 : 0 ≤ M := (norm_nonneg (f z)).trans (hM z (hsub0 (hsub (mem_closedBall_self (norm_nonneg Δ)))))
  have hg_deriv_bd : ∀ w ∈ closedBall z ‖Δ‖, ‖deriv g w‖ ≤ (2 * M / δ ^ 2) * ‖Δ‖ := fun w hw => by
    rw [(hg_hd w hw).deriv]
    have hm := hconv.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => hd_diff.differentiableAt ((isOpen_strip (ρ - δ)).mem_nhds (hsub hu)))
      (fun u hu => hd2 u (hsub hu)) (mem_closedBall_self (norm_nonneg Δ)) hw
    have hwz : ‖w - z‖ ≤ ‖Δ‖ := by simpa [mem_closedBall, dist_eq_norm] using hw
    exact hm.trans (mul_le_mul_of_nonneg_left hwz (by positivity))
  have hm2 := hconv.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hg_hd w hw).differentiableAt) hg_deriv_bd
    (mem_closedBall_self (norm_nonneg Δ)) (show z + Δ ∈ closedBall z ‖Δ‖ by simp [mem_closedBall])
  have hg0 : g z = 0 := by simp [g]
  have hg1 : g (z + Δ) = f (z + Δ) - f z - deriv f z * Δ := by simp [g]
  rw [hg1, hg0, sub_zero, show z + Δ - z = Δ by ring] at hm2
  calc ‖f (z + Δ) - f z - deriv f z * Δ‖ ≤ (2 * M / δ ^ 2) * ‖Δ‖ * ‖Δ‖ := hm2
    _ = (2 * M / δ ^ 2) * ‖Δ‖ ^ 2 := by ring

private lemma norm_φSlow_taylor1_le {ρ K : ℝ} {z Δ : ℂ} (hz : |z.im| ≤ ρ + 1)
    (hΔ : ‖Δ‖ ≤ 1 / 2) (hK : |K| ≤ kMaxSlow (ρ + 3)) :
    ‖φSlow K (z + Δ) - φSlow K z - deriv (φSlow K) z * Δ‖ ≤
      8 * Real.exp (ρ + 3) * |K| * ‖Δ‖ ^ 2 := by
  have hz' : z ∈ strip (ρ + 3) := by rw [mem_strip]; linarith
  have hrew : φSlow K (z + Δ) - φSlow K z - deriv (φSlow K) z * Δ =
      ξSlow K (z + Δ) - ξSlow K z - deriv (ξSlow K) z * Δ := by
    rw [deriv_φSlow_eq hz' hK]; unfold φSlow; ring
  rw [hrew]
  have h := norm_sub_deriv_mul_le (ρ := ρ + 3) (δ := 1 / 2) (M := (8 / 9 : ℝ) * Real.exp (ρ + 3) * |K|)
    (z := z) (Δ := Δ) (ξSlow_differentiableOn hK)
    (fun _ hw => norm_ξSlow_le (le_of_lt hw) hK) (by norm_num) (by linarith) hΔ
  have hcoeff : 2 * ((8 / 9 : ℝ) * Real.exp (ρ + 3) * |K|) / (1 / 2 : ℝ) ^ 2 ≤ 8 * Real.exp (ρ + 3) * |K| := by
    have hA : 0 ≤ Real.exp (ρ + 3) * |K| := by positivity
    have heq : 2 * ((8 / 9 : ℝ) * Real.exp (ρ + 3) * |K|) / (1 / 2 : ℝ) ^ 2 = (64 / 9 : ℝ) * (Real.exp (ρ + 3) * |K|) := by ring
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

private lemma norm_deriv_φSlow_sub_le {ρ K : ℝ} {z w : ℂ} (hz : |z.im| ≤ ρ + 1)
    (hw : |w.im| ≤ ρ + 1) (hK : |K| ≤ kMaxSlow (ρ + 3)) :
    ‖deriv (φSlow K) z - deriv (φSlow K) w‖ ≤ 8 * Real.exp (ρ + 3) * |K| * ‖z - w‖ := by
  have hconv : Convex ℝ {u : ℂ | |u.im| ≤ ρ + 1} := by
    intro a ha b hb s t hs ht hst
    change |a.im| ≤ ρ + 1 at ha; change |b.im| ≤ ρ + 1 at hb
    change |(s • a + t • b).im| ≤ ρ + 1
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    calc |s * a.im + t * b.im| ≤ |s * a.im| + |t * b.im| := abs_add_le _ _
      _ = s * |a.im| + t * |b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (ρ + 1) + t * (ρ + 1) := by nlinarith
      _ = ρ + 1 := by rw [← add_mul, hst, one_mul]
  have hd_diff : DifferentiableOn ℂ (deriv (ξSlow K)) (strip (ρ + 2)) :=
    (((ξSlow_differentiableOn hK).analyticOnNhd (isOpen_strip (ρ + 3))).deriv.differentiableOn).mono
      (strip_mono (by linarith))
  have hz3 : z ∈ strip (ρ + 3) := by rw [mem_strip]; linarith
  have hw3 : w ∈ strip (ρ + 3) := by rw [mem_strip]; linarith
  rw [deriv_φSlow_eq hz3 hK, deriv_φSlow_eq hw3 hK, add_sub_add_left_eq_sub]
  refine hconv.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => hd_diff.differentiableAt ((isOpen_strip (ρ + 2)).mem_nhds
      (by rw [mem_strip]; change |u.im| ≤ ρ + 1 at hu; linarith)))
    (fun u hu => ?_) hw hz
  have hu' : u ∈ strip ((ρ + 3) - 1 / 2) := by rw [mem_strip]; change |u.im| ≤ ρ + 1 at hu; linarith
  have h2 := norm_iteratedDeriv_ξSlow_le (ρ := ρ + 3) (δ := 1 / 2) (by norm_num) hu' hK 2
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hfac] at h2
  have hA : 0 ≤ Real.exp (ρ + 3) * |K| := by positivity
  have heq : 2 * ((8 / 9 : ℝ) * Real.exp (ρ + 3) * |K|) / (1 / 2 : ℝ) ^ 2 = (64 / 9 : ℝ) * (Real.exp (ρ + 3) * |K|) := by ring
  linarith

private lemma norm_NSlow_le_aSq {ρ K : ℝ} {z : ℂ} (hρ : 0 ≤ ρ) (hK0 : 0 < K)
    (hz : |z.im| ≤ ρ) (hK : K ≤ (1 / 4 : ℝ) * Real.exp (-(2 * ρ + 1))) :
    ‖NSlow K z‖ ≤ 90 * Real.exp (5 * ρ + 1) * aOfK K ^ 2 := by
  have hKa : |K| ≤ (1 / 4 : ℝ) * Real.exp (-(2 * ρ + 1)) := by rwa [abs_of_pos hK0]
  have hK_quarter : K ≤ 1 / 4 := by
    have : Real.exp (-(2 * ρ + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have herr := norm_NSlow_sub_approx_le hρ hz hKa
  have hK3 : |K| ^ 3 = 8 * aOfK K ^ 2 := by rw [abs_of_pos hK0, aOfK_sq hK0.le]; ring
  have hK4 : |K| ^ 4 ≤ 2 * aOfK K ^ 2 := by
    rw [show |K| ^ 4 = |K| * |K| ^ 3 by ring, hK3, abs_of_pos hK0]; nlinarith [sq_nonneg (aOfK K)]
  have hsin3 : ‖Complex.sin (3 * z)‖ ≤ Real.exp (3 * ρ) := by
    refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    have h3 : |(3 * z).im| = 3 * |z.im| := by simp [abs_mul]
    rw [h3]; linarith
  have hmain : ‖(K : ℂ) ^ 3 / 24 * Complex.sin (3 * z)‖ ≤ Real.exp (5 * ρ + 1) * aOfK K ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, hK3]
    have he : Real.exp (3 * ρ) ≤ Real.exp (5 * ρ + 1) := Real.exp_le_exp.mpr (by linarith)
    have hmul : 8 * aOfK K ^ 2 / 24 * ‖Complex.sin (3 * z)‖ ≤
        8 * aOfK K ^ 2 / 24 * Real.exp (5 * ρ + 1) :=
      mul_le_mul_of_nonneg_left (hsin3.trans he) (by positivity)
    have hA : 0 ≤ Real.exp (5 * ρ + 1) * aOfK K ^ 2 := by positivity
    linarith
  have htri : ‖NSlow K z‖ ≤ ‖NSlow K z - (K : ℂ) ^ 3 / 24 * Complex.sin (3 * z)‖ +
      ‖(K : ℂ) ^ 3 / 24 * Complex.sin (3 * z)‖ := by
    have h := norm_add_le (NSlow K z - (K : ℂ) ^ 3 / 24 * Complex.sin (3 * z))
      ((K : ℂ) ^ 3 / 24 * Complex.sin (3 * z))
    rwa [sub_add_cancel] at h
  have h40 : 40 * Real.exp (5 * ρ + 1) * |K| ^ 4 ≤ 80 * Real.exp (5 * ρ + 1) * aOfK K ^ 2 :=
    (mul_le_mul_of_nonneg_left hK4 (by positivity)).trans_eq (by ring)
  have hA : 0 ≤ Real.exp (5 * ρ + 1) * aOfK K ^ 2 := by positivity
  linarith

/-! ## 2. Uniform holomorphic one-step asymptotics (`R02` (5)) -/

/-- Step 1 of `slowStep_asymp`: bounds on `δX`, `q'`, and `Δ = q' - (q + ω)`. -/
private lemma slowStep_delta_bounds {ρ R K : ℝ} {q Y : ℂ}
    (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (hK0 : 0 < K)
    (hKinv : |K| ≤ kMaxInv (ρ + 2)) (hK8 : K ≤ 1 / 8)
    (hKER : 400 * Real.exp (5 * (ρ + 3) + 1) * (R + 2) * K ≤ 1)
    (hq : |q.im| ≤ ρ) (hY : ‖Y‖ ≤ R) :
    let E := Real.exp (5 * (ρ + 3) + 1)
    let X' := (radianStepC K (slowToRad K (q, Y))).1
    let q' := φSlowInv K X'
    let Δ := q' - (q + (ω : ℂ))
    φSlow K q' = X' ∧ |q'.im| ≤ ρ + 1 ∧ ‖Δ‖ ≤ 4 * (R + 1) * aOfK K ∧
    ‖Δ‖ ≤ 1 / 2 ∧ ‖Δ - (aOfK K : ℂ) * Y‖ ≤ 60 * E * (R + 1) * K * aOfK K := by
  intro E X' q' Δ
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have ha_le_K : aOfK K ≤ K := by
    have hsq : aOfK K ^ 2 ≤ K ^ 2 := by rw [aOfK_sq hK0.le]; nlinarith [sq_nonneg K]
    nlinarith
  have hKs4 : |K| ≤ kMaxSlow (ρ + 4) := by
    simpa [show ρ + 2 + 2 = ρ + 4 by ring] using hKinv.trans (kMaxInv_le_kMaxSlow (by linarith : (0 : ℝ) ≤ ρ + 2))
  have hKs3 : |K| ≤ kMaxSlow (ρ + 3) := hKs4.trans (by unfold kMaxSlow; gcongr; linarith)
  have hKt3 : K ≤ (1 / 4 : ℝ) * Real.exp (-(2 * (ρ + 3) + 1)) := by
    have h1 : K ≤ kMaxInv (ρ + 2) := by rwa [abs_of_pos hK0] at hKinv
    unfold kMaxInv at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  set δX := NSlow K q / 2 + (aOfK K : ℂ) * Y / deriv (φSlow K) q
  have hX'_eq : X' = φSlow K (q + (ω : ℂ)) + δX := by
    have h := radianStepC_slowToRad_fst (ρ := ρ + 4) (q := q) (Y := Y) (by linarith) hKs4
    dsimp [X', δX]; linear_combination h
  have hNq_bd : ‖NSlow K q‖ ≤ 90 * E * aOfK K ^ 2 :=
    norm_NSlow_le_aSq (ρ := ρ + 3) (by linarith) hK0 (by linarith) hKt3
  have hφ'_q : ‖deriv (φSlow K) q - 1‖ ≤ 2 * E * K := by
    rw [deriv_φSlow_eq (ρ := ρ + 3) (by rw [mem_strip]; linarith) hKs3, add_sub_cancel_left]
    have h2 := norm_deriv_ξSlow_le (ρ := ρ + 3) (δ := 1) (by norm_num) (by rw [mem_strip]; linarith) hKs3
    rw [div_one, abs_of_pos hK0] at h2
    have he : Real.exp (ρ + 3) ≤ E := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hφ'_lb : (1 / 2 : ℝ) ≤ ‖deriv (φSlow K) q‖ := by
    have h1 := norm_deriv_φSlow_sub_one_le (ρ := ρ + 2) (by linarith) (by linarith) hKinv
    have htri := norm_sub_norm_le (1 : ℂ) (deriv (φSlow K) q)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hinv_diff : ‖(deriv (φSlow K) q)⁻¹ - 1‖ ≤ 4 * E * K := by
    have hne : deriv (φSlow K) q ≠ 0 := fun h0 => by rw [h0, norm_zero] at hφ'_lb; linarith
    have heq : (deriv (φSlow K) q)⁻¹ - 1 = -(deriv (φSlow K) q - 1) / deriv (φSlow K) q := by
      field_simp [hne]; ring
    rw [heq, norm_div, norm_neg, div_le_iff₀ (by linarith)]
    have hmul : 2 * E * K ≤ 4 * E * K * ‖deriv (φSlow K) q‖ := by
      have h0 : 0 ≤ 4 * E * K := by positivity
      calc 2 * E * K = 4 * E * K * (1 / 2) := by ring
        _ ≤ 4 * E * K * ‖deriv (φSlow K) q‖ := mul_le_mul_of_nonneg_left hφ'_lb h0
    linarith
  have hδX_diff : ‖δX - (aOfK K : ℂ) * Y‖ ≤ 50 * E * (R + 1) * K * aOfK K := by
    have hrew : δX - (aOfK K : ℂ) * Y = NSlow K q / 2 + (aOfK K : ℂ) * Y * ((deriv (φSlow K) q)⁻¹ - 1) := by
      dsimp [δX]; ring
    rw [hrew]
    have h1 : ‖NSlow K q / 2‖ ≤ 45 * E * K * aOfK K := by
      rw [norm_div, Complex.norm_ofNat]
      have hsq : aOfK K ^ 2 ≤ K * aOfK K := by nlinarith
      have hE0 : 0 ≤ E := by positivity
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 90 * E)
      linarith
    have h2 : ‖(aOfK K : ℂ) * Y * ((deriv (φSlow K) q)⁻¹ - 1)‖ ≤ 4 * E * R * K * aOfK K := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hY ha0.le) hinv_diff (norm_nonneg _) (by positivity)
      exact hm.trans_eq (by ring)
    have hA : 0 ≤ E * K * aOfK K := by positivity
    have hAR : 0 ≤ E * R * K * aOfK K := by positivity
    calc ‖NSlow K q / 2 + (aOfK K : ℂ) * Y * ((deriv (φSlow K) q)⁻¹ - 1)‖
        ≤ 45 * E * K * aOfK K + 4 * E * R * K * aOfK K := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 50 * E * (R + 1) * K * aOfK K := by linarith
  have hδX_bd : ‖δX‖ ≤ 2 * (R + 1) * aOfK K := by
    have haY : ‖(aOfK K : ℂ) * Y‖ ≤ R * aOfK K := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; nlinarith
    have h50 : 50 * E * (R + 1) * K ≤ 1 := by
      have h1 : 50 * E * (R + 1) ≤ 400 * E * (R + 2) := by nlinarith
      exact (mul_le_mul_of_nonneg_right h1 hK0.le).trans hKER
    have h50a : 50 * E * (R + 1) * K * aOfK K ≤ aOfK K := by
      simpa using mul_le_mul_of_nonneg_right h50 ha0.le
    have htri : ‖δX‖ ≤ ‖δX - (aOfK K : ℂ) * Y‖ + ‖(aOfK K : ℂ) * Y‖ := by
      have h := norm_add_le (δX - (aOfK K : ℂ) * Y) ((aOfK K : ℂ) * Y)
      rwa [sub_add_cancel] at h
    have hRa : 0 ≤ R * aOfK K := by positivity
    linarith
  have hδX_small : ‖δX‖ ≤ 1 / 8 := by
    have h1 : 2 * (R + 1) * aOfK K ≤ 2 * (R + 1) * K := mul_le_mul_of_nonneg_left ha_le_K (by positivity)
    have h2 : 2 * (R + 1) * K ≤ 400 * E * (R + 2) * K / 8 := by
      have h3 : 16 * (R + 1) ≤ 400 * E * (R + 2) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h3 hK0.le]
    linarith
  have hX'_im : |X'.im| ≤ ρ + 1 := by
    rw [hX'_eq]; unfold φSlow
    have hξ := norm_ξSlow_le_quarter (ρ := ρ + 2) (by linarith)
      (by simpa using by linarith : |(q + (ω : ℂ)).im| ≤ (ρ + 2) + 2) hKinv
    have h1 : |(ξSlow K (q + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans hξ
    have h2 : |δX.im| ≤ 1 / 8 := (Complex.abs_im_le_norm _).trans hδX_small
    have h3 : |(q + (ω : ℂ)).im| ≤ ρ := by simpa using hq
    have h4 : (q + (ω : ℂ) + ξSlow K (q + (ω : ℂ)) + δX).im =
        (q + (ω : ℂ)).im + (ξSlow K (q + (ω : ℂ))).im + δX.im := by simp
    rw [h4]
    have ha1 := abs_add_le ((q + (ω : ℂ)).im + (ξSlow K (q + (ω : ℂ))).im) δX.im
    have ha2 := abs_add_le (q + (ω : ℂ)).im (ξSlow K (q + (ω : ℂ))).im
    linarith
  have hφq' : φSlow K q' = X' := (φSlowInv_spec (ρ := ρ + 2) (by linarith) (by linarith) hKinv).2
  have hq'_im2 : |q'.im| ≤ ρ + 2 := by
    have hmem := (φSlowInv_spec (ρ := ρ + 2) (by linarith) (by linarith) hKinv).1
    rw [mem_closedBall, dist_eq_norm] at hmem
    have h1 : |(q' - X').im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hmem
    calc |q'.im| = |(q' - X').im + X'.im| := by simp
      _ ≤ |(q' - X').im| + |X'.im| := abs_add_le _ _
      _ ≤ ρ + 2 := by linarith
  have hΔ_eq : Δ + (ξSlow K q' - ξSlow K (q + (ω : ℂ))) = δX := by
    have : φSlow K q' - φSlow K (q + (ω : ℂ)) = δX := by rw [hφq', hX'_eq]; ring
    unfold φSlow at this; dsimp [Δ]; linear_combination this
  have hξ_lip : ‖ξSlow K q' - ξSlow K (q + (ω : ℂ))‖ ≤ 2 * E * K * ‖Δ‖ := by
    have hconv : Convex ℝ {u : ℂ | |u.im| ≤ ρ + 2} := by
      intro a ha b hb s t hs ht hst
      change |a.im| ≤ ρ + 2 at ha; change |b.im| ≤ ρ + 2 at hb
      change |(s • a + t • b).im| ≤ ρ + 2
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      calc |s * a.im + t * b.im| ≤ |s * a.im| + |t * b.im| := abs_add_le _ _
        _ = s * |a.im| + t * |b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ ≤ s * (ρ + 2) + t * (ρ + 2) := by nlinarith
        _ = ρ + 2 := by rw [← add_mul, hst, one_mul]
    have hm := hconv.norm_image_sub_le_of_norm_deriv_le (f := ξSlow K) (C := 2 * E * K)
      (fun u hu => (ξSlow_differentiableOn hKs3).differentiableAt
        ((isOpen_strip (ρ + 3)).mem_nhds (by rw [mem_strip]; change |u.im| ≤ ρ + 2 at hu; linarith)))
      (fun u hu => by
        have h2 := norm_deriv_ξSlow_le (ρ := ρ + 3) (δ := 1 / 2) (q := u) (by norm_num)
          (by rw [mem_strip]; change |u.im| ≤ ρ + 2 at hu; linarith) hKs3
        rw [abs_of_pos hK0] at h2
        have he : Real.exp (ρ + 3) ≤ E := Real.exp_le_exp.mpr (by linarith)
        have hKnn : 0 ≤ K := hK0.le
        have hm := mul_le_mul_of_nonneg_right he hKnn
        have heq : 8 / 9 * Real.exp (ρ + 3) * K / (1 / 2 : ℝ) = (16 / 9 : ℝ) * (Real.exp (ρ + 3) * K) := by ring
        have hEK : 0 ≤ E * K := by positivity
        linarith)
      (show |((q + (ω : ℂ))).im| ≤ ρ + 2 by simpa using by linarith) hq'_im2
    simpa [Δ] using hm
  have h2EK : 2 * E * K ≤ 1 / 2 := by
    have h1 : 2 * E ≤ 200 * E * (R + 2) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h1 hK0.le]
  have hΔ_bd : ‖Δ‖ ≤ 4 * (R + 1) * aOfK K := by
    have htri : ‖Δ‖ ≤ ‖δX‖ + ‖ξSlow K q' - ξSlow K (q + (ω : ℂ))‖ := by
      have : Δ = δX - (ξSlow K q' - ξSlow K (q + (ω : ℂ))) := by linear_combination hΔ_eq
      rw [this]; exact norm_sub_le _ _
    have hhalf : ‖ξSlow K q' - ξSlow K (q + (ω : ℂ))‖ ≤ (1 / 2 : ℝ) * ‖Δ‖ :=
      hξ_lip.trans (mul_le_mul_of_nonneg_right h2EK (norm_nonneg _))
    linarith
  have hΔ_half : ‖Δ‖ ≤ 1 / 2 := by
    have h1 : 4 * (R + 1) * aOfK K ≤ 4 * (R + 1) * K := mul_le_mul_of_nonneg_left ha_le_K (by positivity)
    have h2 : 8 * (R + 1) ≤ 400 * E * (R + 2) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h2 hK0.le]
  have hq'_im1 : |q'.im| ≤ ρ + 1 := by
    have h1 : |Δ.im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hΔ_half
    have hq'_s : q' = q + (ω : ℂ) + Δ := by dsimp [Δ]; ring
    rw [hq'_s]; simp only [Complex.add_im, Complex.ofReal_im, add_zero]
    linarith [abs_add_le q.im Δ.im]
  have hq'_err : ‖Δ - (aOfK K : ℂ) * Y‖ ≤ 60 * E * (R + 1) * K * aOfK K := by
    have hsub : Δ - δX = -(ξSlow K q' - ξSlow K (q + (ω : ℂ))) := by linear_combination hΔ_eq
    have h1 : ‖Δ - δX‖ ≤ 8 * E * (R + 1) * K * aOfK K := by
      rw [hsub, norm_neg]
      calc ‖ξSlow K q' - ξSlow K (q + (ω : ℂ))‖ ≤ 2 * E * K * ‖Δ‖ := hξ_lip
        _ ≤ 2 * E * K * (4 * (R + 1) * aOfK K) := mul_le_mul_of_nonneg_left hΔ_bd (by positivity)
        _ = 8 * E * (R + 1) * K * aOfK K := by ring
    have htri : ‖Δ - (aOfK K : ℂ) * Y‖ ≤ ‖Δ - δX‖ + ‖δX - (aOfK K : ℂ) * Y‖ := by
      have : Δ - (aOfK K : ℂ) * Y = (Δ - δX) + (δX - (aOfK K : ℂ) * Y) := by ring
      rw [this]; exact norm_add_le _ _
    have hA : 0 ≤ E * (R + 1) * K * aOfK K := by positivity
    linarith
  exact ⟨hφq', hq'_im1, hΔ_bd, hΔ_half, hq'_err⟩

private lemma slowStep_coeff_bounds {E R : ℝ} (hE1 : 1 ≤ E) (hR : 0 ≤ R) :
    256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 +
      90 * E ^ 2 + 90 * E ^ 2 + 360 * E * (R + 1) + 320 * E ≤ 5000 * E ^ 2 * (R + 2) ^ 2 ∧
    60 * E * (R + 1) ≤ 5000 * E ^ 2 * (R + 2) ^ 2 := by
  have hE_le : E ≤ E ^ 2 := by nlinarith
  have hR1 : R + 1 ≤ (R + 2) ^ 2 := by nlinarith
  have hR2 : (R + 1) ^ 2 ≤ (R + 2) ^ 2 := by nlinarith
  have hE2R : E * (R + 1) ≤ E ^ 2 * (R + 2) ^ 2 := by nlinarith
  have hE2R2 : E * (R + 1) ^ 2 ≤ E ^ 2 * (R + 2) ^ 2 := by nlinarith
  have hE2_1 : E ^ 2 ≤ E ^ 2 * (R + 2) ^ 2 := by nlinarith [sq_nonneg E]
  exact ⟨by linarith, by linarith⟩

/-- Uniform one-step asymptotic estimate `q' = q + ω + a Y + O(K a)`,
`Y' = Y + (a/3) sin(3 q) + O(K a)` on any bounded complex domain `|Im q| ≤ ρ, |Y| ≤ R` (`R02` (5)). -/
theorem slowStep_asymp (ρ R : ℝ) (hρ : 0 ≤ ρ) (hR : 0 ≤ R) :
    ∃ K₀ C : ℝ, 0 < K₀ ∧ 0 ≤ C ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        ∀ {q Y : ℂ}, |q.im| ≤ ρ → ‖Y‖ ≤ R →
          ‖(slowStep K (q, Y)).1 - (q + (ω : ℂ) + (aOfK K : ℂ) * Y)‖ ≤ C * K * aOfK K ∧
          ‖(slowStep K (q, Y)).2 - (Y + ((aOfK K : ℂ) / 3) * Complex.sin (3 * q))‖ ≤ C * K * aOfK K := by
  let E : ℝ := Real.exp (5 * (ρ + 3) + 1)
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  let K₀ : ℝ := min (min (kMaxInv (ρ + 2)) (1 / 8)) (1 / (400 * E * (R + 2)))
  have hK₀_pos : 0 < K₀ := by have := kMaxInv_pos (ρ + 2); dsimp [K₀]; positivity
  let C : ℝ := 5000 * E ^ 2 * (R + 2) ^ 2
  refine ⟨K₀, C, hK₀_pos, by dsimp [C]; positivity, ?_⟩
  intro K hK0 hKle q Y hq hY
  have hKinv : |K| ≤ kMaxInv (ρ + 2) := by
    rw [abs_of_pos hK0]; exact hKle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hK8 : K ≤ 1 / 8 := hKle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKER : 400 * E * (R + 2) * K ≤ 1 := by
    have h1 : K ≤ 1 / (400 * E * (R + 2)) := hKle.trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity : 0 < 400 * E * (R + 2))).mp h1]
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have ha_le_K : aOfK K ≤ K := by
    have hsq : aOfK K ^ 2 ≤ K ^ 2 := by rw [aOfK_sq hK0.le]; nlinarith [sq_nonneg K]
    nlinarith
  have hKs4 : |K| ≤ kMaxSlow (ρ + 4) := by
    simpa [show ρ + 2 + 2 = ρ + 4 by ring] using hKinv.trans (kMaxInv_le_kMaxSlow (by linarith : (0 : ℝ) ≤ ρ + 2))
  have hKs3 : |K| ≤ kMaxSlow (ρ + 3) := hKs4.trans (by unfold kMaxSlow; gcongr; linarith)
  have hKt3 : K ≤ (1 / 4 : ℝ) * Real.exp (-(2 * (ρ + 3) + 1)) := by
    have h1 : K ≤ kMaxInv (ρ + 2) := by rwa [abs_of_pos hK0] at hKinv
    unfold kMaxInv at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  set X' := (radianStepC K (slowToRad K (q, Y))).1
  set q' := φSlowInv K X'
  set Δ := q' - (q + (ω : ℂ))
  set δX := NSlow K q / 2 + (aOfK K : ℂ) * Y / deriv (φSlow K) q
  obtain ⟨hφq', hq'_im1, hΔ_bd, hΔ_half, hq'_err⟩ :=
    slowStep_delta_bounds hρ hR hK0 hKinv hK8 hKER hq hY
  change φSlow K q' = X' at hφq'
  change |q'.im| ≤ ρ + 1 at hq'_im1
  change ‖Δ‖ ≤ 4 * (R + 1) * aOfK K at hΔ_bd
  change ‖Δ‖ ≤ 1 / 2 at hΔ_half
  change ‖Δ - (aOfK K : ℂ) * Y‖ ≤ 60 * E * (R + 1) * K * aOfK K at hq'_err
  have hX'_eq : X' = φSlow K (q + (ω : ℂ)) + δX := by
    have h := radianStepC_slowToRad_fst (ρ := ρ + 4) (q := q) (Y := Y) (by linarith) hKs4
    dsimp [X', δX]; linear_combination h
  have hq'_shift : q + (ω : ℂ) + Δ = q' := by dsimp [Δ]; ring
  have hNq_bd : ‖NSlow K q‖ ≤ 90 * E * aOfK K ^ 2 :=
    norm_NSlow_le_aSq (ρ := ρ + 3) (by linarith) hK0 (by linarith) hKt3
  have hNq'_bd : ‖NSlow K q'‖ ≤ 90 * E * aOfK K ^ 2 :=
    norm_NSlow_le_aSq (ρ := ρ + 3) (by linarith) hK0 (by linarith) hKt3
  have hφ'_sub1 : ∀ z : ℂ, |z.im| ≤ ρ + 1 → ‖deriv (φSlow K) z - 1‖ ≤ 2 * E * K ∧ ‖deriv (φSlow K) z‖ ≤ 2 := by
    intro z hz
    have h1 : ‖deriv (φSlow K) z - 1‖ ≤ 2 * E * K := by
      rw [deriv_φSlow_eq (ρ := ρ + 3) (by rw [mem_strip]; linarith) hKs3, add_sub_cancel_left]
      have h2 := norm_deriv_ξSlow_le (ρ := ρ + 3) (δ := 1 / 2) (q := z) (by norm_num) (by rw [mem_strip]; linarith) hKs3
      rw [abs_of_pos hK0] at h2
      have he : Real.exp (ρ + 3) ≤ E := Real.exp_le_exp.mpr (by linarith)
      have hm := mul_le_mul_of_nonneg_right he hK0.le
      have heq : 8 / 9 * Real.exp (ρ + 3) * K / (1 / 2 : ℝ) = (16 / 9 : ℝ) * (Real.exp (ρ + 3) * K) := by ring
      have hEK : 0 ≤ E * K := by positivity
      linarith
    have h2 : ‖deriv (φSlow K) z‖ ≤ 2 := by
      have htri := norm_add_le (deriv (φSlow K) z - 1) 1
      rw [sub_add_cancel, norm_one] at htri
      have h2EK : 2 * E * K ≤ 1 := by
        have : 2 * E ≤ 400 * E * (R + 2) := by nlinarith
        exact (mul_le_mul_of_nonneg_right this hK0.le).trans hKER
      linarith
    exact ⟨h1, h2⟩
  obtain ⟨hφ'_q, hφ'_q_bd⟩ := hφ'_sub1 q (by linarith)
  obtain ⟨hφ'_q', hφ'_q'_bd⟩ := hφ'_sub1 q' hq'_im1
  have hφ'_ne : deriv (φSlow K) q ≠ 0 :=
    deriv_φSlow_ne_zero (ρ := ρ + 2) (by linarith) (by linarith) hKinv
  set r1 : ℂ := φSlow K (q + (ω : ℂ) + Δ) - φSlow K (q + (ω : ℂ)) - deriv (φSlow K) (q + (ω : ℂ)) * Δ
  set r2 : ℂ := φSlow K (q + Δ) - φSlow K q - deriv (φSlow K) q * Δ
  have hr_bd : ‖r1‖ ≤ 128 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 ∧
      ‖r2‖ ≤ 128 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 := by
    have he : Real.exp (ρ + 3) ≤ E := Real.exp_le_exp.mpr (by linarith)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hΔ_bd 2
    have hmk : ∀ z : ℂ, |z.im| ≤ ρ + 1 →
        ‖φSlow K (z + Δ) - φSlow K z - deriv (φSlow K) z * Δ‖ ≤ 128 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 := fun z hz => by
      have h := norm_φSlow_taylor1_le (ρ := ρ) hz hΔ_half hKs3
      rw [abs_of_pos hK0] at h
      have hmul : 8 * Real.exp (ρ + 3) * K ≤ 8 * E * K := mul_le_mul_of_nonneg_right (by linarith) hK0.le
      calc _ ≤ 8 * E * K * (4 * (R + 1) * aOfK K) ^ 2 := h.trans (mul_le_mul hmul hsq (sq_nonneg _) (by positivity))
        _ = 128 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 := by ring
    exact ⟨hmk (q + (ω : ℂ)) (by simpa using by linarith), hmk q (by linarith)⟩
  have hφ'_diff : ‖deriv (φSlow K) q' - deriv (φSlow K) (q + (ω : ℂ))‖ ≤ 32 * E * (R + 1) * K * aOfK K := by
    have h := norm_deriv_φSlow_sub_le (ρ := ρ) (z := q') (w := q + (ω : ℂ)) hq'_im1 (by simpa using by linarith) hKs3
    rw [abs_of_pos hK0] at h
    have he : Real.exp (ρ + 3) ≤ E := Real.exp_le_exp.mpr (by linarith)
    have hmul : 8 * Real.exp (ρ + 3) * K ≤ 8 * E * K := mul_le_mul_of_nonneg_right (by linarith) hK0.le
    calc _ ≤ 8 * E * K * (4 * (R + 1) * aOfK K) := h.trans (mul_le_mul hmul hΔ_bd (norm_nonneg _) (by positivity))
      _ = 32 * E * (R + 1) * K * aOfK K := by ring
  have hN_diff : ‖NSlow K q' - NSlow K q‖ ≤ 720 * E * (R + 1) * K * aOfK K ^ 2 := by
    have hN_ω : NSlow K q' = NSlow K (q + Δ) := by
      rw [← hq'_shift, show q + (ω : ℂ) + Δ = (q + Δ) + (ω : ℂ) by ring]
      exact NSlow_add_omega (ρ := ρ + 3) (by
        simp only [Complex.add_im]
        linarith [abs_add_le q.im Δ.im, (Complex.abs_im_le_norm Δ).trans hΔ_half]) hKs3
    rw [hN_ω]
    have hsub : closedBall q ‖Δ‖ ⊆ strip ((ρ + 3) - 1 / 2) := fun u hu => by
      rw [mem_closedBall, dist_eq_norm] at hu; rw [mem_strip]
      have h1 : |(u - q).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans (hu.trans hΔ_half)
      calc |u.im| = |(u - q).im + q.im| := by simp
        _ ≤ |(u - q).im| + |q.im| := abs_add_le _ _
        _ < (ρ + 3) - 1 / 2 := by linarith
    have hm := (convex_closedBall q ‖Δ‖).norm_image_sub_le_of_norm_deriv_le (f := NSlow K) (C := 180 * E * aOfK K ^ 2)
      (fun u hu => (NSlow_differentiableOn hKs3).differentiableAt
        ((isOpen_strip (ρ + 3)).mem_nhds (strip_mono (by linarith) (hsub hu))))
      (fun u hu => by
        have hd := norm_deriv_le_of_strip (NSlow_differentiableOn hKs3)
          (fun w hw => norm_NSlow_le_aSq (ρ := ρ + 3) (by linarith) hK0 (le_of_lt hw) hKt3)
          (δ := 1 / 2) (by norm_num) (hsub hu)
        linarith)
      (mem_closedBall_self (norm_nonneg Δ)) (show q + Δ ∈ closedBall q ‖Δ‖ by simp [mem_closedBall])
    rw [show q + Δ - q = Δ by ring] at hm
    have hΔK : ‖Δ‖ ≤ 4 * (R + 1) * K := hΔ_bd.trans (mul_le_mul_of_nonneg_left ha_le_K (by positivity))
    calc ‖NSlow K (q + Δ) - NSlow K q‖ ≤ 180 * E * aOfK K ^ 2 * ‖Δ‖ := hm
      _ ≤ 180 * E * aOfK K ^ 2 * (4 * (R + 1) * K) := mul_le_mul_of_nonneg_left hΔK (by positivity)
      _ = 720 * E * (R + 1) * K * aOfK K ^ 2 := by ring
  have hY'_eq : (aOfK K : ℂ) * (slowStep K (q, Y)).2 =
      deriv (φSlow K) q' * (φSlow K (q + Δ) - φSlow K q + NSlow K q' / 2) := by
    have ha_ne : (aOfK K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    have hstep2 : (slowStep K (q, Y)).2 =
        deriv (φSlow K) q' * ((radianStepC K (slowToRad K (q, Y))).2 - LSlow K q') / (aOfK K : ℂ) := rfl
    rw [hstep2, mul_div_cancel₀ _ ha_ne]
    congr 1
    have hp'_eq : (radianStepC K (slowToRad K (q, Y))).2 = X' - φSlow K q := by
      dsimp [X', radianStepC, slowToRad]; ring
    have hq'm : q' - (ω : ℂ) = q + Δ := by dsimp [Δ]; ring
    rw [hp'_eq, ← hφq']; unfold LSlow; rw [hq'm]; ring
  have halg : (aOfK K : ℂ) * (slowStep K (q, Y)).2 - ((aOfK K : ℂ) * Y + NSlow K q) =
      (deriv (φSlow K) q' - deriv (φSlow K) (q + (ω : ℂ))) * deriv (φSlow K) q * Δ +
      deriv (φSlow K) q' * r2 - deriv (φSlow K) q * r1 +
      (deriv (φSlow K) q' - 1) * (NSlow K q' / 2) +
      (deriv (φSlow K) q - 1) * (NSlow K q / 2) +
      (NSlow K q' - NSlow K q) / 2 := by
    have hδX_r1 : deriv (φSlow K) (q + (ω : ℂ)) * Δ = δX - r1 := by
      dsimp [r1]; rw [hq'_shift, hφq', hX'_eq]; ring
    have hφq_r2 : φSlow K (q + Δ) - φSlow K q = deriv (φSlow K) q * Δ + r2 := by dsimp [r2]; ring
    have hprod_δX : deriv (φSlow K) q * δX = deriv (φSlow K) q * (NSlow K q / 2) + (aOfK K : ℂ) * Y := by
      dsimp [δX]; field_simp [hφ'_ne]
    rw [hY'_eq, hφq_r2]
    linear_combination deriv (φSlow K) q * hδX_r1 + hprod_δX
  have hN_sin : ‖NSlow K q - (aOfK K : ℂ) ^ 2 / 3 * Complex.sin (3 * q)‖ ≤ 320 * E * K * aOfK K ^ 2 := by
    have hK3_eq : (K : ℂ) ^ 3 / 24 = (aOfK K : ℂ) ^ 2 / 3 := by
      have : K ^ 3 / 24 = aOfK K ^ 2 / 3 := by rw [aOfK_sq hK0.le]; ring
      exact_mod_cast this
    rw [← hK3_eq]
    have h := norm_NSlow_sub_approx_le (ρ := ρ + 3) (by linarith) (by linarith : |q.im| ≤ ρ + 3)
      (by rwa [abs_of_pos hK0])
    have hK4 : |K| ^ 4 = 8 * K * aOfK K ^ 2 := by
      rw [abs_of_pos hK0, show K ^ 4 = 8 * K * (K ^ 3 / 8) by ring, aOfK_sq hK0.le]
    rw [hK4] at h; exact h.trans_eq (by ring)
  have hY'_total : ‖(aOfK K : ℂ) * ((slowStep K (q, Y)).2 - (Y + (aOfK K : ℂ) / 3 * Complex.sin (3 * q)))‖ ≤
      C * K * aOfK K ^ 2 := by
    have hT1 : ‖(deriv (φSlow K) q' - deriv (φSlow K) (q + (ω : ℂ))) * deriv (φSlow K) q * Δ‖ ≤
        256 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 := by
      rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul hφ'_diff hφ'_q_bd (norm_nonneg _) (by positivity)) hΔ_bd
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hT2 : ‖deriv (φSlow K) q' * r2‖ ≤ 256 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 := by
      rw [norm_mul]; exact (mul_le_mul hφ'_q'_bd hr_bd.2 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have hT3 : ‖deriv (φSlow K) q * r1‖ ≤ 256 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 := by
      rw [norm_mul]; exact (mul_le_mul hφ'_q_bd hr_bd.1 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have hT4 : ‖(deriv (φSlow K) q' - 1) * (NSlow K q' / 2)‖ ≤ 90 * E ^ 2 * K * aOfK K ^ 2 := by
      rw [norm_mul, norm_div, Complex.norm_ofNat]
      exact (mul_le_mul hφ'_q' (div_le_div_of_nonneg_right hNq'_bd (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity) (by positivity)).trans_eq (by ring)
    have hT5 : ‖(deriv (φSlow K) q - 1) * (NSlow K q / 2)‖ ≤ 90 * E ^ 2 * K * aOfK K ^ 2 := by
      rw [norm_mul, norm_div, Complex.norm_ofNat]
      exact (mul_le_mul hφ'_q (div_le_div_of_nonneg_right hNq_bd (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity) (by positivity)).trans_eq (by ring)
    have hT6 : ‖(NSlow K q' - NSlow K q) / 2‖ ≤ 360 * E * (R + 1) * K * aOfK K ^ 2 := by
      rw [norm_div, Complex.norm_ofNat]; linarith
    have hrew : (aOfK K : ℂ) * ((slowStep K (q, Y)).2 - (Y + (aOfK K : ℂ) / 3 * Complex.sin (3 * q))) =
        ((aOfK K : ℂ) * (slowStep K (q, Y)).2 - ((aOfK K : ℂ) * Y + NSlow K q)) +
        (NSlow K q - (aOfK K : ℂ) ^ 2 / 3 * Complex.sin (3 * q)) := by ring
    rw [hrew]
    have htri6 : ∀ a b c d e f : ℂ, ‖a + b - c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ :=
      fun a b c d e f => by
        have := norm_add_le (a + b - c + d + e) f; have := norm_add_le (a + b - c + d) e
        have := norm_add_le (a + b - c) d; have := norm_sub_le (a + b) c; have := norm_add_le a b; linarith
    have hsum_bd : (256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 +
        90 * E ^ 2 + 90 * E ^ 2 + 360 * E * (R + 1) + 320 * E) * (K * aOfK K ^ 2) ≤ C * K * aOfK K ^ 2 :=
      (mul_le_mul_of_nonneg_right (slowStep_coeff_bounds hE1 hR).1 (by positivity : 0 ≤ K * aOfK K ^ 2)).trans_eq (by ring)
    have halg_bd : ‖(aOfK K : ℂ) * (slowStep K (q, Y)).2 - ((aOfK K : ℂ) * Y + NSlow K q)‖ ≤
        (256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 +
          90 * E ^ 2 + 90 * E ^ 2 + 360 * E * (R + 1)) * (K * aOfK K ^ 2) := by
      rw [halg]
      have htri := htri6
        ((deriv (φSlow K) q' - deriv (φSlow K) (q + (ω : ℂ))) * deriv (φSlow K) q * Δ)
        (deriv (φSlow K) q' * r2) (deriv (φSlow K) q * r1)
        ((deriv (φSlow K) q' - 1) * (NSlow K q' / 2))
        ((deriv (φSlow K) q - 1) * (NSlow K q / 2))
        ((NSlow K q' - NSlow K q) / 2)
      have h1 : 256 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 + 256 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 +
          256 * E * (R + 1) ^ 2 * K * aOfK K ^ 2 + 90 * E ^ 2 * K * aOfK K ^ 2 +
          90 * E ^ 2 * K * aOfK K ^ 2 + 360 * E * (R + 1) * K * aOfK K ^ 2 =
          (256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 +
            90 * E ^ 2 + 90 * E ^ 2 + 360 * E * (R + 1)) * (K * aOfK K ^ 2) := by ring
      linarith [htri, hT1, hT2, hT3, hT4, hT5, hT6, h1]
    have hfin := (norm_add_le
      ((aOfK K : ℂ) * (slowStep K (q, Y)).2 - ((aOfK K : ℂ) * Y + NSlow K q))
      (NSlow K q - (aOfK K : ℂ) ^ 2 / 3 * Complex.sin (3 * q))).trans (add_le_add halg_bd hN_sin)
    have hcomb : (256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 +
        90 * E ^ 2 + 90 * E ^ 2 + 360 * E * (R + 1)) * (K * aOfK K ^ 2) + 320 * E * K * aOfK K ^ 2 =
        (256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 + 256 * E * (R + 1) ^ 2 +
          90 * E ^ 2 + 90 * E ^ 2 + 360 * E * (R + 1) + 320 * E) * (K * aOfK K ^ 2) := by ring
    linarith [hfin, hcomb, hsum_bd]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at hY'_total
  refine ⟨?_, ?_⟩
  · have hq1 : (slowStep K (q, Y)).1 - (q + (ω : ℂ) + (aOfK K : ℂ) * Y) = Δ - (aOfK K : ℂ) * Y := by
      dsimp [slowStep, radToSlow, Δ, q', X']; ring
    rw [hq1]
    have hmul := mul_le_mul_of_nonneg_right (slowStep_coeff_bounds hE1 hR).2 (mul_nonneg hK0.le ha0.le)
    have hmul' : 60 * E * (R + 1) * K * aOfK K ≤ C * K * aOfK K := by
      dsimp [C]; linarith [show 60 * E * (R + 1) * (K * aOfK K) = 60 * E * (R + 1) * K * aOfK K by ring,
        show 5000 * E ^ 2 * (R + 2) ^ 2 * (K * aOfK K) = 5000 * E ^ 2 * (R + 2) ^ 2 * K * aOfK K by ring]
    exact hq'_err.trans hmul'
  · exact le_of_mul_le_mul_left (hY'_total.trans_eq (by ring)) ha0

/-! ## 3. Uniform holomorphic three-step asymptotics (`R02` Sec 2) -/

/-- Uniform three-step asymptotic estimate `slowStep3 K (q, Y) = (q + 3 a Y + O(K a),
Y + a sin(3 q) + O(K a))` on any bounded complex domain `|Im q| ≤ ρ, |Y| ≤ R` (`R02` Sec 2). -/
theorem slowStep3_asymp (ρ R : ℝ) (hρ : 0 ≤ ρ) (hR : 0 ≤ R) :
    ∃ K₀ C₃ : ℝ, 0 < K₀ ∧ 0 ≤ C₃ ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        ∀ {q Y : ℂ}, |q.im| ≤ ρ → ‖Y‖ ≤ R →
          ‖(slowStep3 K (q, Y)).1 - (q + 3 * (aOfK K : ℂ) * Y)‖ ≤ C₃ * K * aOfK K ∧
          ‖(slowStep3 K (q, Y)).2 - (Y + (aOfK K : ℂ) * Complex.sin (3 * q))‖ ≤ C₃ * K * aOfK K := by
  obtain ⟨K₁, C₁, hK₁_pos, hC₁_nn, hstep⟩ := slowStep_asymp (ρ + 1) (R + 2) (by linarith) (by linarith)
  let E3 : ℝ := Real.exp (3 * (ρ + 1))
  have hE3_ge1 : 1 ≤ E3 := Real.one_le_exp (by linarith)
  let K₀ : ℝ := min K₁ (1 / (10 * (C₁ + R + E3 + 2)))
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  let C₃ : ℝ := 10 * C₁ + 30 * (R + E3 + 3) * E3
  refine ⟨K₀, C₃, hK₀_pos, by dsimp [C₃]; positivity, ?_⟩
  intro K hK0 hKle q Y hq hY
  have hKK₁ : K ≤ K₁ := hKle.trans (min_le_left _ _)
  have hK_sm : 10 * (C₁ + R + E3 + 2) * K ≤ 1 := by
    have h1 : K ≤ 1 / (10 * (C₁ + R + E3 + 2)) := hKle.trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity : 0 < 10 * (C₁ + R + E3 + 2))).mp h1]
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have ha_le_K : aOfK K ≤ K := by
    have hK1 : K ≤ 1 := by
      have : 1 ≤ 10 * (C₁ + R + E3 + 2) := by linarith
      exact (le_mul_of_one_le_left hK0.le this).trans hK_sm
    have hsq : aOfK K ^ 2 ≤ K ^ 2 := by rw [aOfK_sq hK0.le]; nlinarith [sq_nonneg K]
    nlinarith
  have hstep_disp : ∀ u v : ℂ, |u.im| ≤ ρ + 1 → ‖v‖ ≤ R + 2 →
      ‖(slowStep K (u, v)).1 - (u + (ω : ℂ))‖ ≤ (R + 3) * aOfK K ∧
      ‖(slowStep K (u, v)).2 - v‖ ≤ (E3 + 1) * aOfK K := by
    intro u v hu hv
    obtain ⟨h1, h2⟩ := hstep hK0 hKK₁ hu hv
    have hC1K : C₁ * K ≤ 1 := by
      have : C₁ ≤ 10 * (C₁ + R + E3 + 2) := by linarith
      exact (mul_le_mul_of_nonneg_right this hK0.le).trans hK_sm
    have hsin3_u : ‖Complex.sin (3 * u)‖ ≤ E3 := by
      refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have h3 : |(3 * u).im| = 3 * |u.im| := by simp [abs_mul]
      rw [h3]; linarith
    refine ⟨?_, ?_⟩
    · have htri : ‖(slowStep K (u, v)).1 - (u + (ω : ℂ))‖ ≤
          ‖(slowStep K (u, v)).1 - (u + (ω : ℂ) + (aOfK K : ℂ) * v)‖ + ‖(aOfK K : ℂ) * v‖ := by
        have h := norm_add_le ((slowStep K (u, v)).1 - (u + (ω : ℂ) + (aOfK K : ℂ) * v)) ((aOfK K : ℂ) * v)
        have heq : (slowStep K (u, v)).1 - (u + (ω : ℂ) + (aOfK K : ℂ) * v) + (aOfK K : ℂ) * v =
            (slowStep K (u, v)).1 - (u + (ω : ℂ)) := by ring
        rwa [heq] at h
      have hav : ‖(aOfK K : ℂ) * v‖ ≤ (R + 2) * aOfK K := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
        exact (mul_le_mul_of_nonneg_left hv ha0.le).trans_eq (by ring)
      have hC1a : C₁ * K * aOfK K ≤ aOfK K := by simpa using mul_le_mul_of_nonneg_right hC1K ha0.le
      linarith
    · have htri : ‖(slowStep K (u, v)).2 - v‖ ≤
          ‖(slowStep K (u, v)).2 - (v + ((aOfK K : ℂ) / 3) * Complex.sin (3 * u))‖ +
          ‖((aOfK K : ℂ) / 3) * Complex.sin (3 * u)‖ := by
        have h := norm_add_le ((slowStep K (u, v)).2 - (v + ((aOfK K : ℂ) / 3) * Complex.sin (3 * u)))
          (((aOfK K : ℂ) / 3) * Complex.sin (3 * u))
        have heq : (slowStep K (u, v)).2 - (v + ((aOfK K : ℂ) / 3) * Complex.sin (3 * u)) +
            ((aOfK K : ℂ) / 3) * Complex.sin (3 * u) = (slowStep K (u, v)).2 - v := by ring
        rwa [heq] at h
      have has : ‖((aOfK K : ℂ) / 3) * Complex.sin (3 * u)‖ ≤ E3 * aOfK K := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, Complex.norm_ofNat]
        have hm := mul_le_mul_of_nonneg_left hsin3_u (by positivity : 0 ≤ aOfK K / 3)
        have h3 : aOfK K / 3 * E3 ≤ E3 * aOfK K := by nlinarith
        exact hm.trans h3
      have hC1a : C₁ * K * aOfK K ≤ aOfK K := by simpa using mul_le_mul_of_nonneg_right hC1K ha0.le
      linarith
  set z1 := slowStep K (q, Y)
  set z2 := slowStep K z1
  set z3 := slowStep K z2
  obtain ⟨hq1, hY1⟩ := hstep hK0 hKK₁ (by linarith) (by linarith)
  obtain ⟨hd1q, hd1Y⟩ := hstep_disp q Y (by linarith) (by linarith)
  have hR3a : (R + 3) * aOfK K ≤ 1 / 2 := by
    have h1 : 2 * (R + 3) ≤ 10 * (C₁ + R + E3 + 2) := by linarith
    have h2 := (mul_le_mul_of_nonneg_right h1 hK0.le).trans hK_sm
    have h3 : (R + 3) * aOfK K ≤ (R + 3) * K := mul_le_mul_of_nonneg_left ha_le_K (by positivity)
    linarith
  have hE3a : (E3 + 1) * aOfK K ≤ 1 := by
    have h1 : E3 + 1 ≤ 10 * (C₁ + R + E3 + 2) := by linarith
    exact (mul_le_mul_of_nonneg_left ha_le_K (by positivity)).trans
      ((mul_le_mul_of_nonneg_right h1 hK0.le).trans hK_sm)
  have hz1_im : |z1.1.im| ≤ ρ + 1 / 2 := by
    have h1 : |(z1.1 - (q + (ω : ℂ))).im| ≤ 1 / 2 := ((Complex.abs_im_le_norm _).trans hd1q).trans hR3a
    calc |z1.1.im| = |(z1.1 - (q + (ω : ℂ))).im + q.im| := by simp
      _ ≤ |(z1.1 - (q + (ω : ℂ))).im| + |q.im| := abs_add_le _ _
      _ ≤ ρ + 1 / 2 := by linarith
  have hz1_Y : ‖z1.2‖ ≤ R + 1 := by
    have htri := norm_add_le (z1.2 - Y) Y; rw [sub_add_cancel] at htri; linarith
  obtain ⟨hq2, hY2⟩ := hstep hK0 hKK₁ (by linarith : |z1.1.im| ≤ ρ + 1) (by linarith : ‖z1.2‖ ≤ R + 2)
  obtain ⟨hd2q, hd2Y⟩ := hstep_disp z1.1 z1.2 (by linarith) (by linarith)
  have hz2_im : |z2.1.im| ≤ ρ + 1 := by
    have h1 : |(z2.1 - (z1.1 + (ω : ℂ))).im| ≤ 1 / 2 := ((Complex.abs_im_le_norm _).trans hd2q).trans hR3a
    calc |z2.1.im| = |(z2.1 - (z1.1 + (ω : ℂ))).im + z1.1.im| := by simp
      _ ≤ |(z2.1 - (z1.1 + (ω : ℂ))).im| + |z1.1.im| := abs_add_le _ _
      _ ≤ ρ + 1 := by linarith
  have hz2_Y : ‖z2.2‖ ≤ R + 2 := by
    have htri := norm_add_le (z2.2 - z1.2) z1.2; rw [sub_add_cancel] at htri; linarith
  obtain ⟨hq3, hY3⟩ := hstep hK0 hKK₁ hz2_im hz2_Y
  have hsin_d1 : ‖Complex.sin (3 * z1.1) - Complex.sin (3 * q)‖ ≤ 3 * E3 * (R + 3) * aOfK K := by
    have hω : Complex.sin (3 * q) = Complex.sin (3 * (q + (ω : ℂ))) := by
      have := csin_three_add_omega q 1; simpa using this.symm
    rw [hω]
    have hm1 : |(3 * z1.1).im| ≤ 3 * (ρ + 1) := by
      have h3 : |(3 * z1.1).im| = 3 * |z1.1.im| := by simp [abs_mul]
      rw [h3]; linarith
    have hm2 : |(3 * (q + (ω : ℂ))).im| ≤ 3 * (ρ + 1) := by
      have h3 : |(3 * (q + (ω : ℂ))).im| = 3 * |q.im| := by simp [abs_mul]
      rw [h3]; linarith
    calc ‖Complex.sin (3 * z1.1) - Complex.sin (3 * (q + (ω : ℂ)))‖
        ≤ E3 * ‖3 * z1.1 - 3 * (q + (ω : ℂ))‖ := norm_csin_sub_le hm1 hm2
      _ = 3 * E3 * ‖z1.1 - (q + (ω : ℂ))‖ := by rw [← mul_sub, norm_mul, Complex.norm_ofNat]; ring
      _ ≤ 3 * E3 * ((R + 3) * aOfK K) := mul_le_mul_of_nonneg_left hd1q (by positivity)
      _ = 3 * E3 * (R + 3) * aOfK K := by ring
  have hsin_d2 : ‖Complex.sin (3 * z2.1) - Complex.sin (3 * q)‖ ≤ 6 * E3 * (R + 3) * aOfK K := by
    have hω : Complex.sin (3 * q) = Complex.sin (3 * (q + 2 * (ω : ℂ))) := by
      have := csin_three_add_omega q 2; simpa using this.symm
    rw [hω]
    have hm1 : |(3 * z2.1).im| ≤ 3 * (ρ + 1) := by
      have h3 : |(3 * z2.1).im| = 3 * |z2.1.im| := by simp [abs_mul]
      rw [h3]; linarith
    have hm2 : |(3 * (q + 2 * (ω : ℂ))).im| ≤ 3 * (ρ + 1) := by
      have h3 : |(3 * (q + 2 * (ω : ℂ))).im| = 3 * |q.im| := by simp [abs_mul]
      rw [h3]; linarith
    have hd12 : ‖z2.1 - (q + 2 * (ω : ℂ))‖ ≤ 2 * (R + 3) * aOfK K := by
      have hrew : z2.1 - (q + 2 * (ω : ℂ)) = (z2.1 - (z1.1 + (ω : ℂ))) + (z1.1 - (q + (ω : ℂ))) := by ring
      rw [hrew]; exact (norm_add_le _ _).trans (by linarith)
    calc ‖Complex.sin (3 * z2.1) - Complex.sin (3 * (q + 2 * (ω : ℂ)))‖
        ≤ E3 * ‖3 * z2.1 - 3 * (q + 2 * (ω : ℂ))‖ := norm_csin_sub_le hm1 hm2
      _ = 3 * E3 * ‖z2.1 - (q + 2 * (ω : ℂ))‖ := by rw [← mul_sub, norm_mul, Complex.norm_ofNat]; ring
      _ ≤ 3 * E3 * (2 * (R + 3) * aOfK K) := mul_le_mul_of_nonneg_left hd12 (by positivity)
      _ = 6 * E3 * (R + 3) * aOfK K := by ring
  have h3ω : 3 * (ω : ℂ) = 2 * (Real.pi : ℂ) := by unfold ω; push_cast; ring
  have htri5 : ∀ a b c d e : ℂ, ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := fun a b c d e => by
    have := norm_add_le (a + b + c + d) e; have := norm_add_le (a + b + c) d
    have := norm_add_le (a + b) c; have := norm_add_le a b; linarith
  have hKa0 : 0 ≤ K * aOfK K := by positivity
  refine ⟨?_, ?_⟩
  · have hrew : (slowStep3 K (q, Y)).1 - (q + 3 * (aOfK K : ℂ) * Y) =
        (z3.1 - (z2.1 + (ω : ℂ) + (aOfK K : ℂ) * z2.2)) +
        (z2.1 - (z1.1 + (ω : ℂ) + (aOfK K : ℂ) * z1.2)) +
        (z1.1 - (q + (ω : ℂ) + (aOfK K : ℂ) * Y)) +
        (aOfK K : ℂ) * (z2.2 - z1.2) + 2 * (aOfK K : ℂ) * (z1.2 - Y) := by
      change z3.1 - 2 * (Real.pi : ℂ) - (q + 3 * (aOfK K : ℂ) * Y) = _
      rw [← h3ω]; ring
    rw [hrew]
    have ha1 : ‖(aOfK K : ℂ) * (z2.2 - z1.2)‖ ≤ (E3 + 1) * K * aOfK K := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      calc aOfK K * ‖z2.2 - z1.2‖ ≤ aOfK K * ((E3 + 1) * aOfK K) := mul_le_mul_of_nonneg_left hd2Y ha0.le
        _ ≤ aOfK K * ((E3 + 1) * K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le_K (by positivity)) ha0.le
        _ = (E3 + 1) * K * aOfK K := by ring
    have ha2 : ‖2 * (aOfK K : ℂ) * (z1.2 - Y)‖ ≤ 2 * (E3 + 1) * K * aOfK K := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      calc 2 * aOfK K * ‖z1.2 - Y‖ ≤ 2 * aOfK K * ((E3 + 1) * aOfK K) := mul_le_mul_of_nonneg_left hd1Y (by positivity)
        _ ≤ 2 * aOfK K * ((E3 + 1) * K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le_K (by positivity)) (by positivity)
        _ = 2 * (E3 + 1) * K * aOfK K := by ring
    have hC_ge : 3 * C₁ + 3 * (E3 + 1) ≤ C₃ := by
      have h1 : E3 + 1 ≤ (R + E3 + 3) * E3 := by nlinarith
      dsimp [C₃]; linarith
    have hmul := mul_le_mul_of_nonneg_right hC_ge hKa0
    exact (htri5 _ _ _ _ _).trans (by linarith [hq1, hq2, hq3, ha1, ha2, hmul])
  · have hrew : (slowStep3 K (q, Y)).2 - (Y + (aOfK K : ℂ) * Complex.sin (3 * q)) =
        (z3.2 - (z2.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z2.1))) +
        (z2.2 - (z1.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z1.1))) +
        (z1.2 - (Y + ((aOfK K : ℂ) / 3) * Complex.sin (3 * q))) +
        ((aOfK K : ℂ) / 3) * (Complex.sin (3 * z2.1) - Complex.sin (3 * q)) +
        ((aOfK K : ℂ) / 3) * (Complex.sin (3 * z1.1) - Complex.sin (3 * q)) := by
      change z3.2 - (Y + (aOfK K : ℂ) * Complex.sin (3 * q)) = _; ring
    rw [hrew]
    have hs1 : ‖((aOfK K : ℂ) / 3) * (Complex.sin (3 * z1.1) - Complex.sin (3 * q))‖ ≤
        E3 * (R + 3) * K * aOfK K := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, Complex.norm_ofNat]
      calc aOfK K / 3 * ‖Complex.sin (3 * z1.1) - Complex.sin (3 * q)‖
          ≤ aOfK K / 3 * (3 * E3 * (R + 3) * aOfK K) := mul_le_mul_of_nonneg_left hsin_d1 (by positivity)
        _ ≤ aOfK K / 3 * (3 * E3 * (R + 3) * K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le_K (by positivity)) (by positivity)
        _ = E3 * (R + 3) * K * aOfK K := by ring
    have hs2 : ‖((aOfK K : ℂ) / 3) * (Complex.sin (3 * z2.1) - Complex.sin (3 * q))‖ ≤
        2 * E3 * (R + 3) * K * aOfK K := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, Complex.norm_ofNat]
      calc aOfK K / 3 * ‖Complex.sin (3 * z2.1) - Complex.sin (3 * q)‖
          ≤ aOfK K / 3 * (6 * E3 * (R + 3) * aOfK K) := mul_le_mul_of_nonneg_left hsin_d2 (by positivity)
        _ ≤ aOfK K / 3 * (6 * E3 * (R + 3) * K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le_K (by positivity)) (by positivity)
        _ = 2 * E3 * (R + 3) * K * aOfK K := by ring
    have hC_ge : 3 * C₁ + 3 * E3 * (R + 3) ≤ C₃ := by
      have h1 : E3 * (R + 3) ≤ (R + E3 + 3) * E3 := by nlinarith
      have h2 : 0 ≤ (R + E3 + 3) * E3 := by positivity
      dsimp [C₃]; linarith
    have hmul := mul_le_mul_of_nonneg_right hC_ge hKa0
    exact (htri5 _ _ _ _ _).trans (by linarith [hY1, hY2, hY3, hs1, hs2, hmul])

end SmallParameterStandardMap.ReturnGeom.R02
