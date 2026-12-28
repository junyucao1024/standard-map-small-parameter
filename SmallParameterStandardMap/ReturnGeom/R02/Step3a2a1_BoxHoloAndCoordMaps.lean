module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c3c2_AxisLimit
public import SmallParameterStandardMap.ReturnGeom.R02.Step3a1_ConnLimAndFlow

@[expose] public section

/-!
# `R02` Stage 3a2a1: Arbitrary-Box `slowStep3` Holomorphy & Inverse Arrival Chart `arrTD`

1. `slowStep_holo_det_box`, `slowStep3_holo_det_box`, `slowStep3_iter_revPi`: holomorphy, unit
   determinant, `2π`-periodicity, and exact `slowRevPi`-reversibility of `slowStep K` and
   `slowStep3 K` on any bounded strip box `{|Im q| < ρ_s, ‖Y‖ < R_s}`.
2. `arrTD`: inverse arrival coordinate map `(u, v) ↦ (T, D)` pairing with `arrUV` from
   `Step2c2c3a_ActionAngle`, with exact left/right inverse identities and `det D(arrTD) = 1`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Arbitrary-box holomorphy, `det = 1`, and `slowRevPi`-reversibility of `slowStep3 K` -/

private lemma slowStep_rad_im_lt_box {ρ_s R_s K : ℝ} (hρ : 1 ≤ ρ_s) (hK0 : 0 < K)
    (hK_inv : |K| ≤ kMaxInv (ρ_s + 3))
    (hK_sm : |K| ≤ (1 / 48 : ℝ) * Real.exp (-(5 * ρ_s + 2)))
    (ha_sm : aOfK K ≤ 1 / (4 * (R_s + 1)))
    {z : ℂ × ℂ} (hq : |z.1.im| ≤ ρ_s) (hY : ‖z.2‖ ≤ R_s) :
    |(radianStepC K (slowToRad K z)).1.im| < ρ_s + 2 := by
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have hKs_ρ : |K| ≤ kMaxSlow ρ_s :=
    (hK_inv.trans (kMaxInv_le_kMaxSlow (by linarith : (0 : ℝ) ≤ ρ_s + 3))).trans
      (by unfold kMaxSlow; gcongr; linarith)
  have hKs_ρ2 : |K| ≤ kMaxSlow (ρ_s + 2) :=
    (hK_inv.trans (kMaxInv_le_kMaxSlow (by linarith : (0 : ℝ) ≤ ρ_s + 3))).trans
      (by unfold kMaxSlow; gcongr; linarith)
  have hK_le1 : |K| ≤ 1 := by
    have h1 : Real.exp (-(5 * ρ_s + 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hξ_tight : ‖ξSlow K (z.1 + (ω : ℂ))‖ ≤ 1 / 4 := by
    have hξ := norm_ξSlow_le (ρ := ρ_s) (q := z.1 + (ω : ℂ)) (by simpa using hq) hKs_ρ
    have h1 : Real.exp (-(5 * ρ_s + 2)) * Real.exp ρ_s ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have h2 : |K| * Real.exp ρ_s ≤ 1 / 48 := by nlinarith [Real.exp_pos ρ_s]
    linarith
  have hφ' : 1 / 2 ≤ ‖deriv (φSlow K) z.1‖ := by
    have hd := norm_deriv_ξSlow_le (ρ := ρ_s + 2) (δ := 1) (q := z.1) (by norm_num)
      (by rw [mem_strip]; linarith) hKs_ρ2
    have hφ_d : deriv (φSlow K) z.1 = 1 + deriv (ξSlow K) z.1 := by
      have hd_ξ := (ξSlow_differentiableOn hKs_ρ2).differentiableAt
        ((isOpen_strip (ρ_s + 2)).mem_nhds (by rw [mem_strip]; linarith))
      exact ((hasDerivAt_id z.1).add hd_ξ.hasDerivAt).deriv
    have h1 : Real.exp (-(5 * ρ_s + 2)) * Real.exp (ρ_s + 2) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have h2 : |K| * Real.exp (ρ_s + 2) ≤ 1 / 48 := by nlinarith [Real.exp_pos (ρ_s + 2)]
    rw [hφ_d]
    have htri := norm_sub_norm_le (1 : ℂ) (-deriv (ξSlow K) z.1)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
  have hN_le : ‖NSlow K z.1‖ ≤ 1 / 2 := by
    have hK_n : |K| ≤ (1 / 4 : ℝ) * Real.exp (-(2 * ρ_s + 1)) := by
      have he : Real.exp (-(5 * ρ_s + 2)) ≤ Real.exp (-(2 * ρ_s + 1)) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (-(2 * ρ_s + 1))]
    have hN := norm_NSlow_sub_approx_le (ρ := ρ_s) (q := z.1) (by linarith) hq hK_n
    have hsin3 : ‖Complex.sin (3 * z.1)‖ ≤ Real.exp (3 * ρ_s) := by
      refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have h3 : |(3 * z.1).im| = 3 * |z.1.im| := by simp [abs_mul]
      rw [h3]; linarith
    have htri := norm_add_le (NSlow K z.1 - (K : ℂ) ^ 3 / 24 * Complex.sin (3 * z.1))
      ((K : ℂ) ^ 3 / 24 * Complex.sin (3 * z.1))
    rw [sub_add_cancel] at htri
    have hterm2 : ‖(K : ℂ) ^ 3 / 24 * Complex.sin (3 * z.1)‖ ≤ |K| ^ 3 / 24 * Real.exp (3 * ρ_s) := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hsin3 (by positivity)
    have h1 : Real.exp (-(5 * ρ_s + 2)) * Real.exp (3 * ρ_s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have h2 : |K| * Real.exp (3 * ρ_s) ≤ 1 / 48 := by nlinarith [Real.exp_pos (3 * ρ_s)]
    have h3 : |K| ^ 3 * Real.exp (3 * ρ_s) ≤ 1 / 48 := by
      have : |K| ^ 3 ≤ |K| := by nlinarith [abs_nonneg K, sq_nonneg |K|]
      nlinarith [Real.exp_pos (3 * ρ_s)]
    have h4 : Real.exp (-(5 * ρ_s + 2)) * Real.exp (5 * ρ_s + 1) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)
    have h5 : |K| * Real.exp (5 * ρ_s + 1) ≤ 1 / 48 := by nlinarith [Real.exp_pos (5 * ρ_s + 1)]
    have h6 : |K| ^ 4 * Real.exp (5 * ρ_s + 1) ≤ |K| ^ 3 * (1 / 48) := by
      rw [show |K| ^ 4 * Real.exp (5 * ρ_s + 1) = |K| ^ 3 * (|K| * Real.exp (5 * ρ_s + 1)) by ring]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : |K| ^ 3 ≤ 1 / 48 := by
      have : |K| ≤ 1 / 48 := by linarith [Real.exp_le_one_iff.mpr (by linarith : -(5 * ρ_s + 2) ≤ 0)]
      nlinarith [abs_nonneg K, sq_nonneg |K|]
    linarith
  have hYterm : ‖(aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have hnum : aOfK K * ‖z.2‖ ≤ 1 / 4 := by
      have h1 : aOfK K * (R_s + 1) ≤ 1 / 4 := by
        have hpos : (0 : ℝ) < 4 * (R_s + 1) := by linarith [norm_nonneg z.2]
        have := (le_div_iff₀ hpos).mp ha_sm; linarith
      nlinarith [norm_nonneg z.2]
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [radianStepC_slowToRad_fst (ρ := ρ_s) hq hKs_ρ]
  change |(z.1 + (ω : ℂ) + ξSlow K (z.1 + (ω : ℂ)) + NSlow K z.1 / 2 +
      (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im| < ρ_s + 2
  have hrew : (z.1 + (ω : ℂ) + ξSlow K (z.1 + (ω : ℂ)) + NSlow K z.1 / 2 +
      (aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im =
      z.1.im + (ξSlow K (z.1 + (ω : ℂ))).im + (NSlow K z.1).im / 2 +
      ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im := by simp
  rw [hrew]
  have t1 := abs_add_le (z.1.im + (ξSlow K (z.1 + (ω : ℂ))).im + (NSlow K z.1).im / 2)
    ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1).im
  have t2 := abs_add_le (z.1.im + (ξSlow K (z.1 + (ω : ℂ))).im) ((NSlow K z.1).im / 2)
  have t3 := abs_add_le z.1.im (ξSlow K (z.1 + (ω : ℂ))).im
  have i1 := Complex.abs_im_le_norm (ξSlow K (z.1 + (ω : ℂ)))
  have i2 : |(NSlow K z.1).im / 2| ≤ ‖NSlow K z.1‖ / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Complex.abs_im_le_norm (NSlow K z.1)]
  have i3 := Complex.abs_im_le_norm ((aOfK K : ℂ) * z.2 / deriv (φSlow K) z.1)
  linarith

private lemma slowStep_diff_and_det_box {ρ_s K : ℝ} (hρ : 1 ≤ ρ_s) (hK0 : 0 < K)
    (hK_inv : |K| ≤ kMaxInv (ρ_s + 3)) {z : ℂ × ℂ} (hq : |z.1.im| < ρ_s)
    (hqd : ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4)
    (hrad_im : |(radianStepC K (slowToRad K z)).1.im| < ρ_s + 2) :
    DifferentiableAt ℂ (slowStep K) z ∧ (jacMat (slowStep K) z).det = 1 := by
  have hKinv2 : |K| ≤ kMaxInv (ρ_s + 2) := hK_inv.trans (by unfold kMaxInv; gcongr; linarith)
  have hKinv1 : |K| ≤ kMaxInv (ρ_s + 1) := hK_inv.trans (by unfold kMaxInv; gcongr; linarith)
  have hKinv11 : |K| ≤ kMaxInv ((ρ_s + 1) + 1) := by
    rwa [show (ρ_s + 1) + 1 = ρ_s + 2 by ring]
  have hto := slowToRad_differentiableAt_and_det (ρ := ρ_s) (z := z) (by linarith) (by rw [mem_strip]; linarith) hKinv1
  have hrad := radianStepC_hasFDerivAt K (slowToRad K z)
  have hback := radToSlow_differentiableAt (ρ := ρ_s + 2) (z := radianStepC K (slowToRad K z))
    (by linarith) (by rw [mem_strip]; exact hrad_im) hKinv2
  have hcomp_d : DifferentiableAt ℂ (slowStep K) z := hback.comp z (hrad.1.comp z hto.1)
  set w := slowStep K z
  have hw_im : |w.1.im| < ρ_s + 1 := by
    have h1 : |(w.1 - (z.1 + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans hqd
    calc |w.1.im| = |(w.1 - (z.1 + (ω : ℂ))).im + z.1.im| := by simp
      _ ≤ |(w.1 - (z.1 + (ω : ℂ))).im| + |z.1.im| := abs_add_le _ _
      _ < ρ_s + 1 := by linarith
  have hto_w := slowToRad_differentiableAt_and_det (ρ := ρ_s + 1) (z := w) (by linarith)
    (by rw [mem_strip]; linarith) hKinv11
  have hinv_nhds : radToSlow K ∘ slowToRad K =ᶠ[𝓝 w] id := by
    have hopen : IsOpen { u : ℂ × ℂ | |u.1.im| < ρ_s + 1 } :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const
    filter_upwards [hopen.mem_nhds hw_im] with u hu
    exact radToSlow_slowToRad (ρ := ρ_s + 1) (by linarith) hK0 (le_of_lt hu) hKinv11
  have hback_w : slowToRad K w = radianStepC K (slowToRad K z) :=
    slowToRad_radToSlow (ρ := ρ_s + 2) (by linarith) hK0 hrad_im.le hKinv2
  have hjac_id : jacMat (radToSlow K) (radianStepC K (slowToRad K z)) * jacMat (slowToRad K) w = 1 := by
    rw [← hback_w, ← jacMat_comp (by rwa [hback_w]) hto_w.1, jacMat_congr_nhds hinv_nhds, jacMat_id]
  have hdet_back : (jacMat (radToSlow K) (radianStepC K (slowToRad K z))).det * (aOfK K : ℂ) = 1 := by
    have hd := congrArg Matrix.det hjac_id
    rw [Matrix.det_mul, hto_w.2, Matrix.det_one] at hd; exact hd
  have hrad_det : (jacMat (radianStepC K) (slowToRad K z)).det = 1 := by
    rw [hrad.2, Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨hcomp_d, ?_⟩
  change (jacMat (radToSlow K ∘ (radianStepC K ∘ slowToRad K)) z).det = 1
  rw [jacMat_comp (g := radToSlow K) (f := radianStepC K ∘ slowToRad K) hback (hrad.1.comp z hto.1),
    jacMat_comp (g := radianStepC K) (f := slowToRad K) hrad.1 hto.1, Matrix.det_mul, Matrix.det_mul]
  dsimp only [Function.comp_apply]
  rw [hrad_det, hto.2, one_mul]; exact hdet_back

/-- Arbitrary-box holomorphy, unit determinant, and `2π`-periodicity of `slowStep K` on
`{|Im q| < ρ_s, ‖Y‖ < R_s}`. -/
theorem slowStep_holo_det_box {ρ_s R_s : ℝ} (hρ : 1 ≤ ρ_s) (hR : 1 ≤ R_s) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ K₀ ≤ kMaxInv (ρ_s + 3) ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        ∀ z : ℂ × ℂ, |z.1.im| < ρ_s → ‖z.2‖ < R_s →
          ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 ∧
          ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 ∧
          DifferentiableAt ℂ (slowStep K) z ∧
          (jacMat (slowStep K) z).det = 1 ∧
          slowStep K (z.1 + 2 * (Real.pi : ℂ), z.2) =
            ((slowStep K z).1 + 2 * (Real.pi : ℂ), (slowStep K z).2) := by
  obtain ⟨K₁, C₁, hK₁, hC₁, hasymp⟩ := slowStep_asymp (ρ := ρ_s + 1) (R := R_s + 1) (by linarith) (by linarith)
  have hKinv_pos : 0 < kMaxInv (ρ_s + 3) := kMaxInv_pos (ρ_s + 3)
  set K_a : ℝ := min (1 / 4) (1 / (20 * (R_s + 1) * (Real.exp (3 * ρ_s) + 1) * (C₁ + 1)))
  set K₀ : ℝ := min (min K₁ K_a) (min (kMaxInv (ρ_s + 3)) ((1 / 48 : ℝ) * Real.exp (-(5 * ρ_s + 2))))
  refine ⟨K₀, by dsimp [K₀, K_a]; positivity, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro K hK0 hKK₀ z hq hY
  have hKK₁ : K ≤ K₁ := hKK₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hK_Ka : K ≤ K_a := hKK₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hK_inv : |K| ≤ kMaxInv (ρ_s + 3) := by
    rw [abs_of_pos hK0]; exact hKK₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hK_sm : |K| ≤ (1 / 48 : ℝ) * Real.exp (-(5 * ρ_s + 2)) := by
    rw [abs_of_pos hK0]; exact hKK₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have ha_le_K : aOfK K ≤ K := by
    have hK14 : K ≤ 1 / 4 := hK_Ka.trans (min_le_left _ _)
    have hsq : aOfK K ^ 2 ≤ K ^ 2 := by rw [aOfK_sq hK0.le]; nlinarith [sq_nonneg K]
    nlinarith
  have hK_big : 20 * (R_s + 1) * (Real.exp (3 * ρ_s) + 1) * (C₁ + 1) * K ≤ 1 := by
    have h1 : K ≤ 1 / (20 * (R_s + 1) * (Real.exp (3 * ρ_s) + 1) * (C₁ + 1)) := hK_Ka.trans (min_le_right _ _)
    have hpos : 0 < 20 * (R_s + 1) * (Real.exp (3 * ρ_s) + 1) * (C₁ + 1) := by positivity
    rw [le_div_iff₀ hpos] at h1; linarith
  have ha_sm : aOfK K ≤ 1 / (4 * (R_s + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 1 ≤ (Real.exp (3 * ρ_s) + 1) * (C₁ + 1) := by nlinarith [Real.exp_pos (3 * ρ_s)]
    have h2 : 4 * (R_s + 1) * K ≤ 1 := by nlinarith [hK0]
    nlinarith
  have hC1Ka : C₁ * K * aOfK K ≤ 1 / 10 := by
    have h1 : 1 ≤ (R_s + 1) * (Real.exp (3 * ρ_s) + 1) := by nlinarith [Real.exp_pos (3 * ρ_s)]
    have hCK : 20 * C₁ * K ≤ 1 := by nlinarith [hK0, hC₁]
    have hK14 : K ≤ 1 / 4 := hK_Ka.trans (min_le_left _ _)
    nlinarith
  have has := hasymp hK0 hKK₁ (by linarith) (by linarith)
  have hqd : ‖(slowStep K z).1 - (z.1 + (ω : ℂ))‖ ≤ 1 / 4 := by
    have htri := norm_add_le ((slowStep K z).1 - (z.1 + (ω : ℂ) + (aOfK K : ℂ) * z.2)) ((aOfK K : ℂ) * z.2)
    rw [show (slowStep K z).1 - (z.1 + (ω : ℂ) + (aOfK K : ℂ) * z.2) + (aOfK K : ℂ) * z.2 =
        (slowStep K z).1 - (z.1 + (ω : ℂ)) by ring] at htri
    have haY : ‖(aOfK K : ℂ) * z.2‖ ≤ 1 / 10 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      have h1 : 1 ≤ (Real.exp (3 * ρ_s) + 1) * (C₁ + 1) := by nlinarith [Real.exp_pos (3 * ρ_s)]
      have h2 : 20 * (R_s + 1) * K ≤ 1 := by nlinarith [hK0]
      have h3 : aOfK K * (R_s + 1) ≤ 1 / 20 := by nlinarith
      nlinarith [norm_nonneg z.2]
    linarith
  have hYd : ‖(slowStep K z).2 - z.2‖ ≤ 1 / 4 := by
    have htri := norm_add_le ((slowStep K z).2 - (z.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)))
      (((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1))
    rw [show (slowStep K z).2 - (z.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)) +
        ((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1) = (slowStep K z).2 - z.2 by ring] at htri
    have hsin3 : ‖Complex.sin (3 * z.1)‖ ≤ Real.exp (3 * ρ_s) := by
      refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have h3 : |(3 * z.1).im| = 3 * |z.1.im| := by simp [abs_mul]
      rw [h3]; linarith
    have hsin_bd : ‖((aOfK K : ℂ) / 3) * Complex.sin (3 * z.1)‖ ≤ 1 / 10 := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, Complex.norm_ofNat]
      have h1 : 1 ≤ (R_s + 1) * (C₁ + 1) := by nlinarith
      have h2 : 20 * (Real.exp (3 * ρ_s) + 1) * K ≤ 1 := by nlinarith [hK0, Real.exp_pos (3 * ρ_s)]
      have h3 : aOfK K * Real.exp (3 * ρ_s) ≤ 1 / 20 := by nlinarith [Real.exp_pos (3 * ρ_s)]
      nlinarith [norm_nonneg (Complex.sin (3 * z.1))]
    linarith
  have hrad := slowStep_rad_im_lt_box hρ hK0 hK_inv hK_sm ha_sm hq.le hY.le
  obtain ⟨hdiff, hdet⟩ := slowStep_diff_and_det_box hρ hK0 hK_inv hq hqd hrad
  have hK_inv2 : |K| ≤ kMaxInv (ρ_s + 2) := hK_inv.trans (by unfold kMaxInv; gcongr; linarith)
  have hK_s : |K| ≤ kMaxSlow ρ_s :=
    (hK_inv.trans (kMaxInv_le_kMaxSlow (by linarith : (0 : ℝ) ≤ ρ_s + 3))).trans
      (by unfold kMaxSlow; gcongr; linarith)
  have hper : slowStep K (z.1 + 2 * (Real.pi : ℂ), z.2) =
      ((slowStep K z).1 + 2 * (Real.pi : ℂ), (slowStep K z).2) := by
    unfold slowStep
    rw [slowToRad_add_two_pi (ρ := ρ_s) hq hK_s, radianStepC_add_two_pi,
      radToSlow_add_two_pi (ρ := ρ_s + 2) (by linarith) hrad.le hK_inv2]
  exact ⟨hqd, hYd, hdiff, hdet, hper⟩

/-- Arbitrary-box `slowStep3 K` holomorphy, `det = 1`, and exact `slowRevPi`-reversibility. -/
theorem slowStep3_holo_det_box {ρ_s R_s : ℝ} (hρ : 1 ≤ ρ_s) (hR : 1 ≤ R_s) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        ∀ z : ℂ × ℂ, |z.1.im| < ρ_s → ‖z.2‖ < R_s →
          DifferentiableAt ℂ (slowStep3 K) z ∧
          (jacMat (slowStep3 K) z).det = 1 ∧
          slowRevPi (slowStep3 K (slowRevPi (slowStep3 K z))) = z := by
  obtain ⟨K₁, hK₁, hK₁_inv, hbox⟩ := slowStep_holo_det_box (ρ_s := ρ_s + 3) (R_s := R_s + 3)
    (by linarith) (by linarith)
  set K₀ : ℝ := min (min K₁ (min (1 / 4) (1 / (4 * (R_s + 4)))))
    ((1 / 48 : ℝ) * Real.exp (-(5 * (ρ_s + 3) + 2)))
  refine ⟨K₀, by dsimp [K₀]; positivity, ?_⟩
  intro K hK0 hKK₀ z hq hY
  have hKK₁ : K ≤ K₁ := hKK₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have ha_sm : aOfK K ≤ 1 / (4 * (R_s + 4)) := by
    have hK14 : K ≤ 1 / 4 := hKK₀.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hK_r : K ≤ 1 / (4 * (R_s + 4)) :=
      hKK₀.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hsq : aOfK K ^ 2 ≤ K ^ 2 := by rw [aOfK_sq hK0.le]; nlinarith [sq_nonneg K]
    nlinarith
  have hK_inv : |K| ≤ kMaxInv (ρ_s + 3 + 3) := by rw [abs_of_pos hK0]; exact hKK₁.trans hK₁_inv
  have hK_sm : |K| ≤ (1 / 48 : ℝ) * Real.exp (-(5 * (ρ_s + 3) + 2)) := by
    rw [abs_of_pos hK0]; exact hKK₀.trans (min_le_right _ _)
  have hstep_bd : ∀ w : ℂ × ℂ, |w.1.im| < ρ_s + 3 → ‖w.2‖ < R_s + 3 →
      |(slowStep K w).1.im| < |w.1.im| + 1 / 3 ∧ ‖(slowStep K w).2‖ < ‖w.2‖ + 1 / 3 ∧
      DifferentiableAt ℂ (slowStep K) w ∧ (jacMat (slowStep K) w).det = 1 ∧
      slowStep K (w.1 + 2 * (Real.pi : ℂ), w.2) =
        ((slowStep K w).1 + 2 * (Real.pi : ℂ), (slowStep K w).2) := fun w hwq hwY => by
    obtain ⟨d1, d2, hd, hdet, hper⟩ := hbox hK0 hKK₁ w hwq hwY
    have hq' : |(slowStep K w).1.im| < |w.1.im| + 1 / 3 := by
      have hi : |((slowStep K w).1 - (w.1 + (ω : ℂ))).im| ≤ 1 / 4 := (Complex.abs_im_le_norm _).trans d1
      calc |(slowStep K w).1.im| = |((slowStep K w).1 - (w.1 + (ω : ℂ))).im + w.1.im| := by simp
        _ ≤ |((slowStep K w).1 - (w.1 + (ω : ℂ))).im| + |w.1.im| := abs_add_le _ _
        _ < |w.1.im| + 1 / 3 := by linarith
    have hY' : ‖(slowStep K w).2‖ < ‖w.2‖ + 1 / 3 := by
      have htri := norm_add_le ((slowStep K w).2 - w.2) w.2; rw [sub_add_cancel] at htri; linarith
    exact ⟨hq', hY', hd, hdet, hper⟩
  set z1 := slowStep K z
  set z2 := slowStep K z1
  set z3 := slowStep K z2
  obtain ⟨hq1, hY1, hd0, hdet0, _⟩ := hstep_bd z (by linarith) (by linarith)
  obtain ⟨hq2, hY2, hd1, hdet1, _⟩ := hstep_bd z1 (by linarith) (by linarith)
  obtain ⟨hq3, hY3, hd2, hdet2, _⟩ := hstep_bd z2 (by linarith) (by linarith)
  have hdiff3 : DifferentiableAt ℂ (slowStep3 K) z ∧ (jacMat (slowStep3 K) z).det = 1 := by
    let sh : ℂ × ℂ → ℂ × ℂ := fun w => (w.1 - 2 * (Real.pi : ℂ), w.2)
    have hsh_hd : HasFDerivAt sh (ContinuousLinearMap.id ℂ (ℂ × ℂ)) z3 :=
      ((hasFDerivAt_fst (𝕜 := ℂ) (p := z3)).sub_const (2 * (Real.pi : ℂ))).prodMk
        (hasFDerivAt_snd (𝕜 := ℂ) (p := z3))
    have hsh_det : (jacMat sh z3).det = 1 := by
      have hJ := jacMat_eq_of_hasFDerivAt (M := (1 : Matrix (Fin 2) (Fin 2) ℂ)) hsh_hd (by simp) (by simp)
      rw [hJ, Matrix.det_one]
    have hc1 := hd1.comp z hd0
    have hc2 := hd2.comp z hc1
    change DifferentiableAt ℂ (sh ∘ (slowStep K ∘ (slowStep K ∘ slowStep K))) z ∧
      (jacMat (sh ∘ (slowStep K ∘ (slowStep K ∘ slowStep K))) z).det = 1
    refine ⟨hsh_hd.differentiableAt.comp z hc2, ?_⟩
    rw [jacMat_comp (g := sh) (f := slowStep K ∘ (slowStep K ∘ slowStep K)) hsh_hd.differentiableAt hc2,
      jacMat_comp (g := slowStep K) (f := slowStep K ∘ slowStep K) hd2 hc1,
      jacMat_comp (g := slowStep K) (f := slowStep K) hd1 hd0,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    dsimp only [Function.comp_apply]
    rw [hsh_det, hdet2, hdet1, hdet0]; ring
  refine ⟨hdiff3.1, hdiff3.2, ?_⟩
  have hrev1 : ∀ w : ℂ × ℂ, |w.1.im| < ρ_s + 2 → ‖w.2‖ < R_s + 2 →
      slowRev (slowStep K (slowRev (slowStep K w))) = w := fun w hwq hwY => by
    obtain ⟨hwq1, hwY1, _, _, _⟩ := hstep_bd w (by linarith) (by linarith)
    have hq_rw1 : |(slowRev (slowStep K w)).1.im| < ρ_s + 7 / 3 := by
      change |-(slowStep K w).1.im| < _; rw [abs_neg]; linarith
    have hY_rw1 : ‖(slowRev (slowStep K w)).2‖ < R_s + 3 := by
      change ‖(slowStep K w).2‖ < _; linarith
    obtain ⟨hwq2, _, _, _, _⟩ := hstep_bd (slowRev (slowStep K w)) (by linarith) hY_rw1
    have hK_inv5 : |K| ≤ kMaxInv (ρ_s + 5) :=
      hK_inv.trans (by unfold kMaxInv; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    have hK_inv4 : |K| ≤ kMaxInv ((ρ_s + 3) + 1) :=
      hK_inv.trans (by unfold kMaxInv; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    have hK_s3 : |K| ≤ kMaxSlow (ρ_s + 3) :=
      (hK_inv.trans (kMaxInv_le_kMaxSlow (by linarith : (0 : ℝ) ≤ ρ_s + 3 + 3))).trans
        (by unfold kMaxSlow; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    have hr1 : |(radianStepC K (slowToRad K w)).1.im| ≤ ρ_s + 5 := by
      have := slowStep_rad_im_lt_box (ρ_s := ρ_s + 3) (R_s := R_s + 3) (z := w) (by linarith)
        hK0 hK_inv hK_sm (by rwa [show R_s + 3 + 1 = R_s + 4 by ring]) (by linarith) (by linarith)
      linarith
    have hr2 : |(radianStepC K (slowToRad K (slowRev (slowStep K w)))).1.im| ≤ ρ_s + 5 := by
      have := slowStep_rad_im_lt_box (ρ_s := ρ_s + 3) (R_s := R_s + 3) (z := slowRev (slowStep K w)) (by linarith)
        hK0 hK_inv hK_sm (by rwa [show R_s + 3 + 1 = R_s + 4 by ring]) (by linarith) hY_rw1.le
      linarith
    have hrad1 : slowToRad K (slowStep K w) = radianStepC K (slowToRad K w) :=
      slowToRad_radToSlow (ρ := ρ_s + 5) (by linarith) hK0 hr1 hK_inv5
    have hrad2 : slowToRad K (slowStep K (slowRev (slowStep K w))) =
        radianStepC K (slowToRad K (slowRev (slowStep K w))) :=
      slowToRad_radToSlow (ρ := ρ_s + 5) (by linarith) hK0 hr2 hK_inv5
    have hfull : slowToRad K (slowRev (slowStep K (slowRev (slowStep K w)))) = slowToRad K w := by
      rw [slowToRad_slowRev (ρ := ρ_s + 3) (by rw [mem_strip]; linarith) hK_s3,
        hrad2, slowToRad_slowRev (ρ := ρ_s + 3) (by rw [mem_strip]; linarith) hK_s3,
        hrad1, radianRevZeroC_radianStepC_invol]
    have happly := congrArg (radToSlow K) hfull
    rwa [radToSlow_slowToRad (ρ := ρ_s + 3) (by linarith) hK0
        (by change |-(slowStep K _).1.im| ≤ ρ_s + 3; rw [abs_neg]; linarith) hK_inv4,
      radToSlow_slowToRad (ρ := ρ_s + 3) (by linarith) hK0 (by linarith) hK_inv4] at happly
  have hshift4 : ∀ w : ℂ × ℂ, |w.1.im| < ρ_s + 3 → ‖w.2‖ < R_s + 3 →
      slowStep K (w.1 + 4 * (Real.pi : ℂ), w.2) =
        ((slowStep K w).1 + 4 * (Real.pi : ℂ), (slowStep K w).2) := fun w hwq hwY => by
    have h1 := (hstep_bd w hwq hwY).2.2.2.2
    have h2 := (hstep_bd (w.1 + 2 * (Real.pi : ℂ), w.2) (by simpa using hwq) hwY).2.2.2.2
    dsimp only at h2
    rw [show w.1 + 4 * (Real.pi : ℂ) = (w.1 + 2 * (Real.pi : ℂ)) + 2 * (Real.pi : ℂ) by ring, h2, h1]
    exact Prod.ext (by ring) rfl
  have hrp_eq : slowRevPi (slowStep3 K z) = ((slowRev z3).1 + 4 * (Real.pi : ℂ), (slowRev z3).2) := by
    unfold slowRevPi slowRev slowStep3
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    dsimp only [z3, z2, z1]; exact Prod.ext (by dsimp only; ring) rfl
  have hrz3_q : |(slowRev z3).1.im| < ρ_s + 3 := by change |-z3.1.im| < _; rw [abs_neg]; linarith
  have hrz3_Y : ‖(slowRev z3).2‖ < R_s + 3 := by change ‖z3.2‖ < _; linarith
  have h1 := congrArg slowRev (hrev1 z2 (by linarith) (by linarith)); rw [slowRev_invol] at h1
  have h2 := congrArg slowRev (hrev1 z1 (by linarith) (by linarith)); rw [slowRev_invol] at h2
  have hrz2_q : |(slowRev z2).1.im| < ρ_s + 3 := by change |-z2.1.im| < _; rw [abs_neg]; linarith
  have hrz2_Y : ‖(slowRev z2).2‖ < R_s + 3 := by change ‖z2.2‖ < _; linarith
  have hrz1_q : |(slowRev z1).1.im| < ρ_s + 3 := by change |-z1.1.im| < _; rw [abs_neg]; linarith
  have hrz1_Y : ‖(slowRev z1).2‖ < R_s + 3 := by change ‖z1.2‖ < _; linarith
  have h3steps : slowStep3 K (slowRevPi (slowStep3 K z)) = slowRevPi z := by
    rw [hrp_eq]; unfold slowStep3; dsimp only
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      hshift4 (slowRev z3) hrz3_q hrz3_Y, h1,
      hshift4 (slowRev z2) hrz2_q hrz2_Y, h2,
      hshift4 (slowRev z1) hrz1_q hrz1_Y]
    have h3 := congrArg slowRev (hrev1 z (by linarith) (by linarith)); rw [slowRev_invol] at h3
    rw [h3]; unfold slowRevPi slowRev; dsimp only; exact Prod.ext (by dsimp only; ring) rfl
  rw [h3steps, slowRevPi_invol]

/-- `n`-step `slowRevPi`-reversibility along any orbit staying inside `{|Im q| < ρ_s, ‖Y‖ < R_s}`. -/
lemma slowStep3_iter_revPi {K ρ_s R_s : ℝ}
    (h1 : ∀ z : ℂ × ℂ, |z.1.im| < ρ_s → ‖z.2‖ < R_s → slowRevPi (slowStep3 K (slowRevPi (slowStep3 K z))) = z) :
    ∀ (n : ℕ) (z : ℂ × ℂ),
      (∀ k < n, |((slowStep3 K)^[k] z).1.im| < ρ_s ∧ ‖((slowStep3 K)^[k] z).2‖ < R_s) →
      slowRevPi ((slowStep3 K)^[n] (slowRevPi ((slowStep3 K)^[n] z))) = z := by
  intro n; induction n with
  | zero => intro z _; simp [slowRevPi_invol]
  | succ n ih =>
    intro z hstay
    have hstay_n : ∀ k < n, |((slowStep3 K)^[k] z).1.im| < ρ_s ∧ ‖((slowStep3 K)^[k] z).2‖ < R_s :=
      fun k hk => hstay k (Nat.lt_succ_of_lt hk)
    have hzn := hstay n (Nat.lt_succ_self n)
    have hinner : (slowStep3 K)^[n + 1] z = slowStep3 K ((slowStep3 K)^[n] z) :=
      Function.iterate_succ_apply' _ n z
    have houter : ∀ w, (slowStep3 K)^[n + 1] w = (slowStep3 K)^[n] (slowStep3 K w) :=
      fun w => Function.iterate_succ_apply _ n w
    have hstep_rev : slowStep3 K (slowRevPi (slowStep3 K ((slowStep3 K)^[n] z))) =
        slowRevPi ((slowStep3 K)^[n] z) := by
      have h := congrArg slowRevPi (h1 _ hzn.1 hzn.2)
      rwa [slowRevPi_invol] at h
    rw [hinner, houter, hstep_rev]
    exact ih z hstay_n

/-! ## 2. Inverse arrival coordinate map `arrTD` pairing with `arrUV` -/

/-- Inverse arrival coordinate map `(u, v) ↦ (T, D)` with `T = -log(sgn · v / d) / A(uv)`, `D = E(uv)`. -/
noncomputable def arrTD (A E_fn : ℂ → ℂ) (sgn d : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (-(Complex.log ((sgn : ℂ) * w.2 / (d : ℂ))) / A (w.1 * w.2), E_fn (w.1 * w.2))

lemma arrTD_arrUV {A E_fn I_of_E : ℂ → ℂ} {sgn d : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hd : 0 < d)
    {p : ℂ × ℂ} (hA_ne : A (I_of_E p.2) ≠ 0) (hEI : E_fn (I_of_E p.2) = p.2)
    (him : |(p.1 * A (I_of_E p.2)).im| < Real.pi) :
    arrTD A E_fn sgn d (arrUV A I_of_E sgn d p) = p := by
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_sqC : (sgn : ℂ) * (sgn : ℂ) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hprod := arrUV_prod_eq A I_of_E hsgn_sq hd.ne' p
  unfold arrTD
  rw [hprod, hEI]
  have harg : (sgn : ℂ) * (arrUV A I_of_E sgn d p).2 / (d : ℂ) =
      Complex.exp (-(p.1 * A (I_of_E p.2))) := by
    unfold arrUV; dsimp only
    rw [show (sgn : ℂ) * ((sgn : ℂ) * (d : ℂ) * Complex.exp (-(p.1 * A (I_of_E p.2)))) / (d : ℂ) =
        ((sgn : ℂ) * (sgn : ℂ)) * ((d : ℂ) / (d : ℂ)) * Complex.exp (-(p.1 * A (I_of_E p.2))) by ring,
      hsgn_sqC, div_self hd_ne, one_mul, one_mul]
  rw [harg, Complex.log_exp (by simp only [Complex.neg_im]; linarith [(abs_lt.mp him).2])
    (by simp only [Complex.neg_im]; linarith [(abs_lt.mp him).1]), neg_neg, mul_div_cancel_right₀ _ hA_ne]

lemma arrUV_arrTD {A E_fn I_of_E : ℂ → ℂ} {sgn d : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hd : 0 < d)
    {w : ℂ × ℂ} (hA_ne : A (w.1 * w.2) ≠ 0) (hIE : I_of_E (E_fn (w.1 * w.2)) = w.1 * w.2)
    (hv_ne : w.2 ≠ 0) :
    arrUV A I_of_E sgn d (arrTD A E_fn sgn d w) = w := by
  have hsgn_ne : (sgn : ℂ) ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_sqC : (sgn : ℂ) * (sgn : ℂ) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hdiv_ne : (sgn : ℂ) * w.2 / (d : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero hsgn_ne hv_ne) hd_ne
  unfold arrUV arrTD; dsimp only
  rw [hIE]
  have harg : -(Complex.log ((sgn : ℂ) * w.2 / (d : ℂ))) / A (w.1 * w.2) * A (w.1 * w.2) =
      -(Complex.log ((sgn : ℂ) * w.2 / (d : ℂ))) := div_mul_cancel₀ _ hA_ne
  rw [harg, neg_neg, Complex.exp_neg, Complex.exp_log hdiv_ne]
  refine Prod.ext ?_ ?_
  · dsimp only; field_simp [hsgn_ne, hd_ne, hv_ne]
  · dsimp only
    rw [show (sgn : ℂ) * (d : ℂ) * ((sgn : ℂ) * w.2 / (d : ℂ)) =
        ((sgn : ℂ) * (sgn : ℂ)) * ((d : ℂ) / (d : ℂ)) * w.2 by ring,
      hsgn_sqC, div_self hd_ne, one_mul, one_mul]

lemma arrTD_diff_and_det {A E_fn : ℂ → ℂ} {sgn d : ℝ} (hsgn : sgn ≠ 0) (hd : 0 < d)
    {w : ℂ × ℂ} (hA_diff : DifferentiableAt ℂ A (w.1 * w.2)) (hA_ne : A (w.1 * w.2) ≠ 0)
    (hE_der : HasDerivAt E_fn (A (w.1 * w.2)) (w.1 * w.2))
    (hslit : (sgn : ℂ) * w.2 / (d : ℂ) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (arrTD A E_fn sgn d) w ∧ (jacMat (arrTD A E_fn sgn d) w).det = 1 := by
  set I := w.1 * w.2
  set a := A I
  set a' := deriv A I
  set L := Complex.log ((sgn : ℂ) * w.2 / (d : ℂ))
  have hsgn_ne : (sgn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsgn
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hv_ne : w.2 ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_div] at hslit
    exact Complex.zero_notMem_slitPlane hslit
  have hI_fd : HasFDerivAt (fun q : ℂ × ℂ => q.1 * q.2)
      (w.2 • ContinuousLinearMap.fst ℂ ℂ ℂ + w.1 • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
    have hm := (hasFDerivAt_fst (𝕜 := ℂ) (p := w)).mul (hasFDerivAt_snd (𝕜 := ℂ) (p := w))
    refine hm.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp; ring
  have hAI_fd : HasFDerivAt (fun q : ℂ × ℂ => A (q.1 * q.2))
      ((a' * w.2) • ContinuousLinearMap.fst ℂ ℂ ℂ + (a' * w.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
    have hc := hA_diff.hasDerivAt.hasFDerivAt.comp w hI_fd
    refine hc.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [a']; ring
  have hAI_inv_fd : HasFDerivAt (fun q : ℂ × ℂ => (A (q.1 * q.2))⁻¹)
      ((-a' * w.2 / a ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (-a' * w.1 / a ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
    have hi := (hasDerivAt_inv hA_ne).hasFDerivAt.comp w hAI_fd
    refine hi.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [a, a']; ring
  have hD_fd : HasFDerivAt (fun q : ℂ × ℂ => E_fn (q.1 * q.2))
      ((a * w.2) • ContinuousLinearMap.fst ℂ ℂ ℂ + (a * w.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
    have hc := hE_der.hasFDerivAt.comp w hI_fd
    refine hc.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [a]; ring
  have hlog_fd : HasFDerivAt (fun q : ℂ × ℂ => -(Complex.log ((sgn : ℂ) * q.2 / (d : ℂ))))
      ((-w.2⁻¹) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
    have hlin : HasFDerivAt (fun q : ℂ × ℂ => (sgn : ℂ) * q.2 / (d : ℂ))
        (((sgn : ℂ) / (d : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
      have hm := (hasFDerivAt_snd (𝕜 := ℂ) (p := w)).const_mul ((sgn : ℂ) / (d : ℂ))
      have heq : (fun q : ℂ × ℂ => (sgn : ℂ) / (d : ℂ) * q.2) = fun q => (sgn : ℂ) * q.2 / (d : ℂ) := by
        funext q; ring
      rwa [heq] at hm
    have hl := ((Complex.hasDerivAt_log hslit).hasFDerivAt.comp w hlin).neg
    refine hl.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    simp; field_simp [hsgn_ne, hd_ne, hv_ne]
  have hT_fd : HasFDerivAt (fun q : ℂ × ℂ => -(Complex.log ((sgn : ℂ) * q.2 / (d : ℂ))) / A (q.1 * q.2))
      ((L * a' * w.2 / a ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ((-w.2⁻¹) / a + L * a' * w.1 / a ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
    have hm := (hlog_fd.mul hAI_inv_fd).congr_of_eventuallyEq
      (Eventually.of_forall fun q => (div_eq_mul_inv _ _).symm)
    refine hm.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, L, a, a', I]
    have hA_ne' : A (w.1 * w.2) ≠ 0 := hA_ne
    field_simp [hA_ne', hv_ne]; ring
  have hfd := hT_fd.prodMk hD_fd
  refine ⟨hfd.differentiableAt, ?_⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    !![L * a' * w.2 / a ^ 2, (-w.2⁻¹) / a + L * a' * w.1 / a ^ 2; a * w.2, a * w.1]
  have hJ : jacMat (arrTD A E_fn sgn d) w = M :=
    jacMat_eq_of_hasFDerivAt (M := M) hfd (by ext <;> simp [M]) (by ext <;> simp [M])
  rw [hJ, Matrix.det_fin_two]; simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hA_ne, hv_ne]; ring

end SmallParameterStandardMap.ReturnGeom.R02
