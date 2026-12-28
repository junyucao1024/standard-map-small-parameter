module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4b1b_KickInvAndCylInj

@[expose] public section

/-!
# `R02` Stage 4b2a: Inverse Delay Shear, Euclidean Ball MVT, and Real-Matrix `jacMat` Helpers

Builds on `Step4b1b_KickInvAndCylInj` to provide the analytic helper infrastructure for return germs:
1. `delayMapInv`, `delayMapInv_delayMap`, `delayMap_delayMapInv`: exact global inverse of `delayMap`.
2. `delayShear_fderiv_and_norm`: `det = 1` and operator norm `≤ 1 + M_p` for holomorphic shears.
3. `convex_eucBall2D`, `norm_lt_of_mem_eucBall2D`, `norm_sub_zero_le_of_fderiv_le_eucBall2D`:
   convexity and MVT on Euclidean balls `U_r = { ζ | ‖ζ.1‖² + ‖ζ.2‖² < r² }`.
4. `fderiv_real_eq_matApp` and `jacMat_real_of_preserves_real`: real-matrix action of a
   real-preserving holomorphic map.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Explicit inverse delay shear `T_inv i (u, v) = (u - delayHolo i v, v)`. -/
noncomputable def delayMapInv (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 - delayHolo pack ρ₂_s loc K b_k i p.2, p.2)

lemma delayMapInv_delayMap (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℂ × ℂ) :
    delayMapInv pack ρ₂_s loc K b_k i (delayMap pack ρ₂_s loc K b_k i p) = p := by
  ext <;> simp [delayMapInv, delayMap]

lemma delayMap_delayMapInv (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℂ × ℂ) :
    delayMap pack ρ₂_s loc K b_k i (delayMapInv pack ρ₂_s loc K b_k i p) = p := by
  ext <;> simp [delayMapInv, delayMap]

lemma delayShear_fderiv_and_norm {P : ℂ → ℂ} {p : ℂ × ℂ} {M_p : ℝ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hM : 0 ≤ M_p) (hdiff : DifferentiableAt ℂ P p.2) (hder : ‖deriv P p.2‖ ≤ M_p) :
    let T : ℂ × ℂ → ℂ × ℂ := fun q => (q.1 + (s : ℂ) * P q.2, q.2)
    DifferentiableAt ℂ T p ∧ (jacMat T p).det = 1 ∧ ‖fderiv ℂ T p‖ ≤ 1 + M_p := by
  let T : ℂ × ℂ → ℂ × ℂ := fun q => (q.1 + (s : ℂ) * P q.2, q.2)
  have hd : HasFDerivAt T
      ((ContinuousLinearMap.fst ℂ ℂ ℂ + ((s : ℂ) * deriv P p.2) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
        (ContinuousLinearMap.snd ℂ ℂ ℂ)) p := by
    have hP : HasFDerivAt (fun q : ℂ × ℂ => (s : ℂ) * P q.2)
        (((s : ℂ) * deriv P p.2) • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
      have h1 := (hdiff.hasDerivAt.const_mul (s : ℂ)).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℂ))
      refine h1.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp; ring
    exact ((hasFDerivAt_fst (𝕜 := ℂ)).add hP).prodMk (hasFDerivAt_snd (𝕜 := ℂ))
  refine ⟨hd.differentiableAt, by unfold jacMat; rw [hd.fderiv, Matrix.det_fin_two]; simp, ?_⟩
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Prod.norm_def]
  have hv1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hv2 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  have hs1 : ‖(s : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; rcases hs with rfl | rfl <;> norm_num
  refine max_le ?_ (hv2.trans (by nlinarith [norm_nonneg v]))
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have h1 := norm_add_le v.1 ((s : ℂ) * deriv P p.2 * v.2)
  rw [norm_mul, norm_mul, hs1, one_mul] at h1
  have hm := mul_le_mul hder hv2 (norm_nonneg _) hM
  linarith

lemma convex_eucBall2D (r : ℝ) : Convex ℝ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 } := by
  intro a ha b hb s t hs ht hst
  have h1 : ‖(s • a + t • b).1‖ ≤ s * ‖a.1‖ + t * ‖b.1‖ := by
    simp only [Prod.fst_add, Prod.smul_fst]
    calc ‖s • a.1 + t • b.1‖ ≤ ‖s • a.1‖ + ‖t • b.1‖ := norm_add_le _ _
      _ = s * ‖a.1‖ + t * ‖b.1‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hs, abs_of_nonneg ht]
  have h2 : ‖(s • a + t • b).2‖ ≤ s * ‖a.2‖ + t * ‖b.2‖ := by
    simp only [Prod.snd_add, Prod.smul_snd]
    calc ‖s • a.2 + t • b.2‖ ≤ ‖s • a.2‖ + ‖t • b.2‖ := norm_add_le _ _
      _ = s * ‖a.2‖ + t * ‖b.2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hs, abs_of_nonneg ht]
  have hsq1 : ‖(s • a + t • b).1‖ ^ 2 ≤ s * ‖a.1‖ ^ 2 + t * ‖b.1‖ ^ 2 := by
    have hle := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcvx : (s * ‖a.1‖ + t * ‖b.1‖) ^ 2 ≤ s * ‖a.1‖ ^ 2 + t * ‖b.1‖ ^ 2 := by
      have : s * ‖a.1‖ ^ 2 + t * ‖b.1‖ ^ 2 - (s * ‖a.1‖ + t * ‖b.1‖) ^ 2 =
          s * t * (‖a.1‖ - ‖b.1‖) ^ 2 := by
        calc s * ‖a.1‖ ^ 2 + t * ‖b.1‖ ^ 2 - (s * ‖a.1‖ + t * ‖b.1‖) ^ 2
            = (s + t) * (s * ‖a.1‖ ^ 2 + t * ‖b.1‖ ^ 2) - (s * ‖a.1‖ + t * ‖b.1‖) ^ 2 := by rw [hst, one_mul]
          _ = s * t * (‖a.1‖ - ‖b.1‖) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (‖a.1‖ - ‖b.1‖))]
    linarith
  have hsq2 : ‖(s • a + t • b).2‖ ^ 2 ≤ s * ‖a.2‖ ^ 2 + t * ‖b.2‖ ^ 2 := by
    have hle := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hcvx : (s * ‖a.2‖ + t * ‖b.2‖) ^ 2 ≤ s * ‖a.2‖ ^ 2 + t * ‖b.2‖ ^ 2 := by
      have : s * ‖a.2‖ ^ 2 + t * ‖b.2‖ ^ 2 - (s * ‖a.2‖ + t * ‖b.2‖) ^ 2 =
          s * t * (‖a.2‖ - ‖b.2‖) ^ 2 := by
        calc s * ‖a.2‖ ^ 2 + t * ‖b.2‖ ^ 2 - (s * ‖a.2‖ + t * ‖b.2‖) ^ 2
            = (s + t) * (s * ‖a.2‖ ^ 2 + t * ‖b.2‖ ^ 2) - (s * ‖a.2‖ + t * ‖b.2‖) ^ 2 := by rw [hst, one_mul]
          _ = s * t * (‖a.2‖ - ‖b.2‖) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (‖a.2‖ - ‖b.2‖))]
    linarith
  have ha' : ‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 < r ^ 2 := ha
  have hb' : ‖b.1‖ ^ 2 + ‖b.2‖ ^ 2 < r ^ 2 := hb
  have hst_lt : s * (‖a.1‖ ^ 2 + ‖a.2‖ ^ 2) + t * (‖b.1‖ ^ 2 + ‖b.2‖ ^ 2) < r ^ 2 := by
    rcases hs.eq_or_lt with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      rw [ht1]; linarith
    · have h1 := mul_lt_mul_of_pos_left ha' hs_pos
      have h2 := mul_le_mul_of_nonneg_left hb'.le ht
      linarith [show s * r ^ 2 + t * r ^ 2 = r ^ 2 by rw [← add_mul, hst, one_mul]]
  change ‖(s • a + t • b).1‖ ^ 2 + ‖(s • a + t • b).2‖ ^ 2 < r ^ 2
  linarith

lemma norm_lt_of_mem_eucBall2D {r : ℝ} (hr : 0 < r) {ζ : ℂ × ℂ}
    (hζ : ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2) : ‖ζ‖ < r := by
  rw [Prod.norm_def]
  refine max_lt ?_ ?_
  · exact lt_of_pow_lt_pow_left₀ 2 hr.le (by nlinarith [sq_nonneg ‖ζ.2‖])
  · exact lt_of_pow_lt_pow_left₀ 2 hr.le (by nlinarith [sq_nonneg ‖ζ.1‖])

lemma norm_sub_zero_le_of_fderiv_le_eucBall2D {f : ℂ × ℂ → ℂ × ℂ} {r B : ℝ}
    (hr : 0 < r) (hf0 : f (0, 0) = (0, 0))
    (hdiff : ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 → DifferentiableAt ℂ f ζ ∧ ‖fderiv ℂ f ζ‖ ≤ B)
    {ζ : ℂ × ℂ} (hζ : ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2) :
    ‖f ζ‖ ≤ B * ‖ζ‖ := by
  have hconv := convex_eucBall2D r
  have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ { z : ℂ × ℂ | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2 } := by
    change ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < r ^ 2; simp [sq_pos_of_pos hr]
  have hR : ∀ z ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 },
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ B := fun z hz => by
    have hC := (hdiff z hz).1.hasFDerivAt.restrictScalars ℝ
    refine ⟨hC.differentiableAt, ?_⟩
    rw [hC.fderiv]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
      (fderiv ℂ f z).le_opNorm v).trans (hdiff z hz).2
  have hm := hconv.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hR z hz).1)
    (fun z hz => (hR z hz).2) h0_mem hζ
  rw [hf0] at hm
  have h1 : f ζ - ((0 : ℂ), (0 : ℂ)) = f ζ := by ext <;> simp
  have h2 : ζ - ((0 : ℂ), (0 : ℂ)) = ζ := by ext <;> simp
  rwa [h1, h2] at hm

/-- Real-matrix projection of a real-preserving complex `jacMat`. -/
lemma fderiv_real_eq_matApp {f : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ}
    (hreal : ∀ r c : Fin 2, (jacMat f p r c).im = 0) (u v : ℝ) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c => (jacMat f p r c).re
    let w := matApp D (u, v)
    fderiv ℂ f p ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ)) := by
  dsimp only
  have h1 : ((u : ℂ), (v : ℂ)) = (u : ℂ) • ((1 : ℂ), (0 : ℂ)) + (v : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  conv_lhs => rw [h1]
  rw [map_add, map_smul, map_smul]
  have hre : ∀ r c : Fin 2, jacMat f p r c = ((jacMat f p r c).re : ℂ) := fun r c =>
    Complex.ext rfl (by simpa using hreal r c)
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, matApp, Matrix.of_apply, Complex.ofReal_add, Complex.ofReal_mul]
    have h00 := hre 0 0; have h01 := hre 0 1
    dsimp [jacMat] at h00 h01 ⊢
    rw [h00, h01]; simp only [Complex.ofReal_re]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, matApp, Matrix.of_apply, Complex.ofReal_add, Complex.ofReal_mul]
    have h10 := hre 1 0; have h11 := hre 1 1
    dsimp [jacMat] at h10 h11 ⊢
    rw [h10, h11]; simp only [Complex.ofReal_re]; ring

lemma jacMat_real_of_preserves_real {f : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableAt ℂ f p)
    (hreal : ∀ u v : ℝ, |u| < r → |v| < r →
      (f (p.1 + (u : ℂ), p.2 + (v : ℂ))).1.im = 0 ∧ (f (p.1 + (u : ℂ), p.2 + (v : ℂ))).2.im = 0) :
    ∀ row col : Fin 2, (jacMat f p row col).im = 0 := by
  intro row col
  fin_cases col
  · have hpath : HasDerivAt (fun u : ℝ => f (p.1 + (u : ℂ), p.2)) (fderiv ℂ f p ((1 : ℂ), (0 : ℂ))) (0 : ℝ) := by
      have hinj : HasDerivAt (fun u : ℝ => (p.1 + (u : ℂ), p.2)) ((1 : ℂ), (0 : ℂ)) (0 : ℝ) := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add p.1).prodMk (hasDerivAt_const (0 : ℝ) p.2)
      have hfd : HasFDerivAt f ((fderiv ℂ f p).restrictScalars ℝ) (p.1 + ((0 : ℝ) : ℂ), p.2) := by
        simpa using hdiff.hasFDerivAt.restrictScalars ℝ
      exact hfd.comp_hasDerivAt (0 : ℝ) hinj
    fin_cases row
    · have him := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
      have h0 : HasDerivAt (fun u : ℝ => (f (p.1 + (u : ℂ), p.2)).1.im) 0 (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
          simpa using (hreal u 0 hu (by simpa using hr)).1)
      simpa [jacMat] using him.unique h0
    · have him := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
      have h0 : HasDerivAt (fun u : ℝ => (f (p.1 + (u : ℂ), p.2)).2.im) 0 (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
          simpa using (hreal u 0 hu (by simpa using hr)).2)
      simpa [jacMat] using him.unique h0
  · have hpath : HasDerivAt (fun v : ℝ => f (p.1, p.2 + (v : ℂ))) (fderiv ℂ f p ((0 : ℂ), (1 : ℂ))) (0 : ℝ) := by
      have hinj : HasDerivAt (fun v : ℝ => (p.1, p.2 + (v : ℂ))) ((0 : ℂ), (1 : ℂ)) (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) p.1).prodMk ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add p.2)
      have hfd : HasFDerivAt f ((fderiv ℂ f p).restrictScalars ℝ) (p.1, p.2 + ((0 : ℝ) : ℂ)) := by
        simpa using hdiff.hasFDerivAt.restrictScalars ℝ
      exact hfd.comp_hasDerivAt (0 : ℝ) hinj
    fin_cases row
    · have him := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
      have h0 : HasDerivAt (fun v : ℝ => (f (p.1, p.2 + (v : ℂ))).1.im) 0 (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with v hv
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
          simpa using (hreal 0 v (by simpa using hr) hv).1)
      simpa [jacMat] using him.unique h0
    · have him := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
      have h0 : HasDerivAt (fun v : ℝ => (f (p.1, p.2 + (v : ℂ))).2.im) 0 (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with v hv
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
          simpa using (hreal 0 v (by simpa using hr) hv).2)
      simpa [jacMat] using him.unique h0

end SmallParameterStandardMap.ReturnGeom.R02
