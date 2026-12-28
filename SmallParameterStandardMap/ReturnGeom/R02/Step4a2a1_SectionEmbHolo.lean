module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4a1b_DelayExpAndDeriv
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# `R02` Stage 4a2a1: Physical Section Embedding `sectionEmb`, Holomorphy, Measurability, and Jacobian

Builds on `Step4a1b_DelayExpAndDeriv` to define the lifted return map `sectionLiftStep = delayMap ∘ kickMap`
and the physical section chart embedding `sectionEmb : Bool → ℝ × ℝ → Torus`:
1. `sectionEmb_add_one`: global `1`-periodicity in `x`.
2. `realProdMatCLM`, `realProdMatCLM_det`, and `hasFDerivAt_realPart_of_holo`: complex-to-real
   Fréchet derivative and Jacobian determinant conversion.
3. `sectionEmbHoloUnshifted_diff_det_real` and `sectionEmbHoloUnshifted_real_diff_det`: holomorphy,
   exact complex Jacobian determinant `aOfK K * h * b_k`, and real-axis preservation.
4. `sectionEmb_and_jacMat_measurable`: unconditional Borel measurability of `sectionEmb` and
   `sectionEmbJacMat` on all of `ℝ × ℝ`.
5. `sectionEmbTurn_hasFDerivAt_det`: real Fréchet derivative of `sectionEmbTurn` on `Ioo 0 1 × { |b_k w| < r_E }`
   with exact constant determinant `aOfK K * h * b_k / (4 π²)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Core definitions and `1`-periodicity -/

/-- Holomorphic lifted one-step section map `(T ∘ W)_i(x, w)`. -/
noncomputable def sectionLiftStep (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  delayMap pack ρ₂_s loc K b_k i (kickMap pack ρ₂_s loc K (sheetSign i) b_k p)

/-- Unshifted holomorphic physical section chart `(x, w) ↦ slowToRad (Ψ_{depIdx} (depUV (t₀ + h(x - 1/2), b w)))`. -/
noncomputable def sectionEmbHoloUnshifted (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  let h := Splitting.R01.hSaddle K
  let sgn := sheetSign i
  let t₀ := symCrossingTime pack ρ₂_s loc K sgn
  let t := (t₀ : ℂ) + (h : ℂ) * (p.1 - 1 / 2)
  let u := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (t, (b_k : ℂ) * p.2)
  slowToRad K (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u)

/-- Real radian-coordinate section chart (reduced modulo `ℤ` in `x` into `[0, 1)`). -/
noncomputable def sectionEmbRaw (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x_red : ℝ := p.1 - (⌊p.1⌋ : ℝ)
  let z := sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i ((x_red : ℂ), (p.2 : ℂ))
  (z.1.re, z.2.re)

/-- Real turn-coordinate section chart `sectionEmbRaw / (2π)`. -/
noncomputable def sectionEmbTurn (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  let z := sectionEmbRaw pack ρ₂_s loc K b_k i p
  (z.1 / (2 * Real.pi), z.2 / (2 * Real.pi))

/-- Physical two-sheet section embedding `(x, w) ↦ Torus` (cut off outside `|b_k * w| < r_E`
for unconditional Borel measurability on `ℝ × ℝ`). -/
noncomputable def sectionEmb (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℝ × ℝ) : Torus :=
  if |b_k * p.2| < loc.r_E then
    SmallParameterStandardMap.radianToTorus (sectionEmbRaw pack ρ₂_s loc K b_k i p)
  else (0, 0)

/-- Real `2 × 2` radian Jacobian matrix of `sectionEmbRaw` at `(x_red, w)`. -/
noncomputable def sectionEmbJacMat (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if |b_k * p.2| < loc.r_E then
    let x_red : ℝ := p.1 - (⌊p.1⌋ : ℝ)
    let J := jacMat (sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i) ((x_red : ℂ), (p.2 : ℂ))
    !![(J 0 0).re, (J 0 1).re; (J 1 0).re, (J 1 1).re]
  else 1

lemma sectionEmbRaw_add_one (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (x w : ℝ) :
    sectionEmbRaw pack ρ₂_s loc K b_k i (x + 1, w) = sectionEmbRaw pack ρ₂_s loc K b_k i (x, w) := by
  unfold sectionEmbRaw
  have hfl : ⌊x + 1⌋ = ⌊x⌋ + 1 := Int.floor_add_one x
  have hred : x + 1 - (⌊x + 1⌋ : ℝ) = x - (⌊x⌋ : ℝ) := by rw [hfl]; push_cast; ring
  dsimp only; rw [hred]

lemma sectionEmb_add_one (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k : ℝ) (i : Bool) (x w : ℝ) :
    sectionEmb pack ρ₂_s loc K b_k i (x + 1, w) = sectionEmb pack ρ₂_s loc K b_k i (x, w) := by
  unfold sectionEmb; dsimp only; rw [sectionEmbRaw_add_one]

/-! ## 2. Real-part Fréchet derivative and Jacobian determinant of holomorphic maps -/

/-- Real `2 × 2` matrix as a continuous `ℝ`-linear endomorphism of `ℝ × ℝ`. -/
noncomputable def realProdMatCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((M 0 0 • LinearMap.fst ℝ ℝ ℝ + M 0 1 • LinearMap.snd ℝ ℝ ℝ).prod
      (M 1 0 • LinearMap.fst ℝ ℝ ℝ + M 1 1 • LinearMap.snd ℝ ℝ ℝ))

@[simp] lemma realProdMatCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    realProdMatCLM M v = (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := by
  simp [realProdMatCLM, smul_eq_mul]

lemma realProdMatCLM_det (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (realProdMatCLM M).det = M.det := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
  have hconj : e.toLinearMap.comp ((realProdMatCLM M).toLinearMap.comp e.symm.toLinearMap) =
      Matrix.toLin' M := by
    ext v i
    fin_cases i <;> simp [e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [ContinuousLinearMap.det, ← LinearMap.det_conj (realProdMatCLM M).toLinearMap e]
  change (e.toLinearMap.comp ((realProdMatCLM M).toLinearMap.comp e.symm.toLinearMap)).det = M.det
  rw [hconj, LinearMap.det_toLin']

/-- Complex differentiability plus real-axis invariance implies real Fréchet differentiability
with Jacobian matrix given by the real parts of `jacMat`. -/
lemma hasFDerivAt_realPart_of_holo {f : ℂ × ℂ → ℂ × ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f ((x : ℂ), (y : ℂ)))
    (hreal : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y),
      (f ((p.1 : ℂ), (p.2 : ℂ))).1.im = 0 ∧ (f ((p.1 : ℂ), (p.2 : ℂ))).2.im = 0) :
    let J := jacMat f ((x : ℂ), (y : ℂ))
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![(J 0 0).re, (J 0 1).re; (J 1 0).re, (J 1 1).re]
    HasFDerivAt (fun p : ℝ × ℝ => ((f ((p.1 : ℂ), (p.2 : ℂ))).1.re, (f ((p.1 : ℂ), (p.2 : ℂ))).2.re))
      (realProdMatCLM M) (x, y) ∧
    (∀ i j : Fin 2, (J i j).im = 0) ∧
    M.det = J.det.re := by
  set J := jacMat f ((x : ℂ), (y : ℂ))
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![(J 0 0).re, (J 0 1).re; (J 1 0).re, (J 1 1).re]
  let emb : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let proj : (ℂ × ℂ) →L[ℝ] (ℝ × ℝ) :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hfd_c : HasFDerivAt (fun p : ℝ × ℝ => f ((p.1 : ℂ), (p.2 : ℂ)))
      (((fderiv ℂ f ((x : ℂ), (y : ℂ))).restrictScalars ℝ).comp emb) (x, y) :=
    (hf.hasFDerivAt.restrictScalars ℝ).comp (x, y) emb.hasFDerivAt
  have hfd_r : HasFDerivAt (fun p : ℝ × ℝ => ((f ((p.1 : ℂ), (p.2 : ℂ))).1.re, (f ((p.1 : ℂ), (p.2 : ℂ))).2.re))
      (proj.comp (((fderiv ℂ f ((x : ℂ), (y : ℂ))).restrictScalars ℝ).comp emb)) (x, y) :=
    proj.hasFDerivAt.comp (x, y) hfd_c
  have hlin_eq : proj.comp (((fderiv ℂ f ((x : ℂ), (y : ℂ))).restrictScalars ℝ).comp emb) =
      realProdMatCLM M := by
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    have huv : ((u : ℂ), (v : ℂ)) = (u : ℂ) • ((1 : ℂ), (0 : ℂ)) + (v : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    have h1 : fderiv ℂ f ((x : ℂ), (y : ℂ)) ((u : ℂ), (v : ℂ)) =
        (u : ℂ) • fderiv ℂ f ((x : ℂ), (y : ℂ)) (1, 0) + (v : ℂ) • fderiv ℂ f ((x : ℂ), (y : ℂ)) (0, 1) := by
      rw [huv, map_add, map_smul, map_smul]
    apply Prod.ext
    · change (fderiv ℂ f ((x : ℂ), (y : ℂ)) ((u : ℂ), (v : ℂ))).1.re = M 0 0 * u + M 0 1 * v
      rw [h1]; simp [M, J, jacMat, mul_comm]
    · change (fderiv ℂ f ((x : ℂ), (y : ℂ)) ((u : ℂ), (v : ℂ))).2.re = M 1 0 * u + M 1 1 * v
      rw [h1]; simp [M, J, jacMat, mul_comm]
  rw [hlin_eq] at hfd_r
  obtain ⟨δ, hδ, hδ_real⟩ := Metric.eventually_nhds_iff.mp hreal
  have hJ_im : ∀ i j : Fin 2, (J i j).im = 0 := by
    have hcol0 : ((fderiv ℂ f ((x : ℂ), (y : ℂ)) (1, 0)).1.im = 0) ∧
        ((fderiv ℂ f ((x : ℂ), (y : ℂ)) (1, 0)).2.im = 0) := by
      have h1 : HasDerivAt (fun t : ℂ => (f (t, (y : ℂ))).1) (J 0 0) (x : ℂ) :=
        (((hf.hasFDerivAt.comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).prodMk (hasDerivAt_const _ (y : ℂ))).hasFDerivAt).fst).hasDerivAt).congr_deriv
          (by simp [J, jacMat, ContinuousLinearMap.comp_apply])
      have h2 : HasDerivAt (fun t : ℂ => (f (t, (y : ℂ))).2) (J 1 0) (x : ℂ) :=
        (((hf.hasFDerivAt.comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).prodMk (hasDerivAt_const _ (y : ℂ))).hasFDerivAt).snd).hasDerivAt).congr_deriv
          (by simp [J, jacMat, ContinuousLinearMap.comp_apply])
      have hr : ∀ t : ℝ, |t - x| < δ → (f ((t : ℂ), (y : ℂ))).1.im = 0 ∧ (f ((t : ℂ), (y : ℂ))).2.im = 0 := fun t ht =>
        hδ_real (show dist (t, y) (x, y) < δ by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact ht)
      exact ⟨(hasDerivAt_re_and_im_zero_of_real hδ h1 (fun t ht => (hr t ht).1)).2,
             (hasDerivAt_re_and_im_zero_of_real hδ h2 (fun t ht => (hr t ht).2)).2⟩
    have hcol1 : ((fderiv ℂ f ((x : ℂ), (y : ℂ)) (0, 1)).1.im = 0) ∧
        ((fderiv ℂ f ((x : ℂ), (y : ℂ)) (0, 1)).2.im = 0) := by
      have h1 : HasDerivAt (fun s : ℂ => (f ((x : ℂ), s)).1) (J 0 1) (y : ℂ) :=
        (((hf.hasFDerivAt.comp (y : ℂ) ((hasDerivAt_const _ (x : ℂ)).prodMk (hasDerivAt_id' (y : ℂ))).hasFDerivAt).fst).hasDerivAt).congr_deriv
          (by simp [J, jacMat, ContinuousLinearMap.comp_apply])
      have h2 : HasDerivAt (fun s : ℂ => (f ((x : ℂ), s)).2) (J 1 1) (y : ℂ) :=
        (((hf.hasFDerivAt.comp (y : ℂ) ((hasDerivAt_const _ (x : ℂ)).prodMk (hasDerivAt_id' (y : ℂ))).hasFDerivAt).snd).hasDerivAt).congr_deriv
          (by simp [J, jacMat, ContinuousLinearMap.comp_apply])
      have hr : ∀ s : ℝ, |s - y| < δ → (f ((x : ℂ), (s : ℂ))).1.im = 0 ∧ (f ((x : ℂ), (s : ℂ))).2.im = 0 := fun s hs =>
        hδ_real (show dist (x, s) (x, y) < δ by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hs)
      exact ⟨(hasDerivAt_re_and_im_zero_of_real hδ h1 (fun s hs => (hr s hs).1)).2,
             (hasDerivAt_re_and_im_zero_of_real hδ h2 (fun s hs => (hr s hs).2)).2⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [J, jacMat, hcol0.1, hcol0.2, hcol1.1, hcol1.2]
  have hdet : M.det = J.det.re := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.sub_re, Complex.mul_re, hJ_im 0 0, hJ_im 0 1, hJ_im 1 0, hJ_im 1 1, mul_zero, sub_zero]
  exact ⟨hfd_r, hJ_im, hdet⟩

/-! ## 3. Holomorphy, exact determinant, measurability, and real Fréchet derivative of `sectionEmb` -/

lemma depUV_real_im (pack : SaddleChartsPack) {K sgn d t e : ℝ}
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (he : |e| ≤ pack.RA / 32) :
    (depUV (pack.A_can K) (pack.I_of_E K) sgn d ((t : ℂ), (e : ℂ))).1.im = 0 ∧
    (depUV (pack.A_can K) (pack.I_of_E K) sgn d ((t : ℂ), (e : ℂ))).2.im = 0 := by
  have hI_im : (pack.I_of_E K (e : ℂ)).im = 0 := pack.I_real hK0 hKK₀ e (by linarith [pack.hRA])
  have hI_eq : pack.I_of_E K (e : ℂ) = ((pack.I_of_E K (e : ℂ)).re : ℂ) := Complex.ext rfl (by simpa using hI_im)
  have hI_le : |(pack.I_of_E K (e : ℂ)).re| ≤ pack.RA := by
    have h1 := (Complex.abs_re_le_norm _).trans (pack.I_inv hK0 hKK₀ (e : ℂ)
      (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [pack.hRA]))).2.1
    rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith [pack.hRA]
  have hA_im : (pack.A_can K (pack.I_of_E K (e : ℂ))).im = 0 := by
    rw [hI_eq]; exact pack.A_real hK0 hKK₀ _ hI_le
  have hA_eq : pack.A_can K (pack.I_of_E K (e : ℂ)) = ((pack.A_can K (pack.I_of_E K (e : ℂ))).re : ℂ) :=
    Complex.ext rfl (by simpa using hA_im)
  unfold depUV; dsimp only
  rw [hA_eq, hI_eq]
  constructor
  · have h1 : (sgn : ℂ) * (d : ℂ) * Complex.exp ((t : ℂ) * ((pack.A_can K ((pack.I_of_E K (e : ℂ)).re : ℂ)).re : ℂ)) =
        ((sgn * d * Real.exp (t * (pack.A_can K ((pack.I_of_E K (e : ℂ)).re : ℂ)).re) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.ofReal_im]
  · have h2 : (sgn : ℂ) * (((pack.I_of_E K (e : ℂ)).re : ℂ) / (d : ℂ)) *
        Complex.exp (-((t : ℂ) * ((pack.A_can K ((pack.I_of_E K (e : ℂ)).re : ℂ)).re : ℂ))) =
        ((sgn * ((pack.I_of_E K (e : ℂ)).re / d) *
          Real.exp (-(t * (pack.A_can K ((pack.I_of_E K (e : ℂ)).re : ℂ)).re)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h2, Complex.ofReal_im]

/-- Complex differentiability, exact determinant `aOfK K * h * b_k`, and realness of `sectionEmbHoloUnshifted`
on the open set where `z₀.1.im` lies in `(-4, 4)`. -/
theorem sectionEmbHoloUnshifted_diff_det_real {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {K b_k : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (i : Bool) (ht₀ : |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4)
    {p : ℂ × ℂ} (hpre : |p.1.re - 1 / 2| < 2)
    (hpim : |p.1.im| < ρ₂_s / Splitting.R01.hSaddle K)
    (hpw : ‖(b_k : ℂ) * p.2‖ < loc.r_E)
    (hz0_im : |(psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx (sheetSign i))
      (depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i) loc.d
        ((symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ) +
          (Splitting.R01.hSaddle K : ℂ) * (p.1 - 1 / 2), (b_k : ℂ) * p.2))).1.im| < 4) :
    let h := Splitting.R01.hSaddle K
    let E := sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i
    DifferentiableAt ℂ E p ∧
    (jacMat E p).det = ((aOfK K * h * b_k : ℝ) : ℂ) ∧
    (p.1.im = 0 → p.2.im = 0 → (E p).1.im = 0 ∧ (E p).2.im = 0) := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  set h := Splitting.R01.hSaddle K
  set sgn := sheetSign i
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases i <;> simp [sgn, sheetSign]
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h1 | h1 <;> rw [h1] <;> norm_num
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  let L_in : ℂ × ℂ → ℂ × ℂ := fun q => ((t₀ : ℂ) + (h : ℂ) * (q.1 - 1 / 2), (b_k : ℂ) * q.2)
  set t_p : ℂ := (L_in p).1
  set e_p : ℂ := (L_in p).2
  have htp_re : |t_p.re| < 3 := by
    have h1 : t_p.re = t₀ + h * (p.1.re - 1 / 2) := by simp [t_p, L_in, Complex.mul_re, Complex.sub_re]
    rw [h1]; exact (abs_add_le _ _).trans_lt (by rw [abs_mul, abs_of_pos hh0]; nlinarith [ht₀, hpre, hh14])
  have htp_im : |t_p.im| < ρ₂_s := by
    have h1 : t_p.im = h * p.1.im := by simp [t_p, L_in, Complex.mul_im, Complex.sub_im]
    rw [h1, abs_mul, abs_of_pos hh0]; exact (lt_div_iff₀' hh0).mp hpim
  have hloc_p := loc.hloc hK0 hKK' sgn hsgn (t_p, e_p) htp_re htp_im hpw
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (t_p, e_p)
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
  have hLin_fd : HasFDerivAt L_in
      (((h : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((b_k : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) p := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => (t₀ : ℂ) + (h : ℂ) * (q.1 - 1 / 2))
        ((h : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) p := by
      have ha := ((hasFDerivAt_fst (𝕜 := ℂ) (p := p)).sub_const (1 / 2 : ℂ)).const_mul (h : ℂ)
      simpa using ha.const_add (t₀ : ℂ)
    exact h1.prodMk ((hasFDerivAt_snd (𝕜 := ℂ) (p := p)).const_mul (b_k : ℂ))
  have hLin_det : (jacMat L_in p).det = (h : ℂ) * (b_k : ℂ) := by
    rw [jacMat, hLin_fd.fderiv, Matrix.det_fin_two]; simp
  have he_16 : e_p ∈ ball (0 : ℂ) (pack.RA / 16) :=
    mem_ball_zero_iff.mpr (hpw.trans_le (loc.hrE_le.trans (by linarith [pack.hRA])))
  have hI_in := (pack.I_inv hK0 hKK₀ e_p (mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp he_16]))).1
  have hI_RA : pack.I_of_E K e_p ∈ ball (0 : ℂ) pack.RA :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hI_in).trans_lt (by linarith [pack.hRA]))
  have hA_ne : pack.A_can K (pack.I_of_E K e_p) ≠ 0 := by
    have hbd := pack.A_bd hK0 hKK₀ _ hI_RA
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hbd; linarith
  have hdep_dd := depUV_hasFDerivAt_and_det hsgn2 loc.hd_pos.ne'
    ((pack.A_diff hK0 hKK₀).differentiableAt (isOpen_ball.mem_nhds hI_RA))
    (pack.I_der hK0 hKK₀ e_p he_16) hA_ne (t := t_p)
  have hu_ρ₂ : u_dep ∈ ball (0 : ℂ × ℂ) pack.ρ₂ :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hloc_p.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂])))
  have hΨ_dd := pack.Ψ_diff_det hK0 hKK₀ (depIdx sgn) u_dep hu_ρ₂
  have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK'.trans loc.hK₀'_inv5
  have hto_dd := slowToRad_differentiableAt_and_det (ρ := 4) (z := z₀) (by norm_num)
    (by rw [mem_strip]; linarith) (by norm_num; exact hKinv5)
  let g1 := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ∘ L_in
  let g2 := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘ g1
  have hg1_d : DifferentiableAt ℂ g1 p := hdep_dd.1.comp p hLin_fd.differentiableAt
  have hg2_d : DifferentiableAt ℂ g2 p := hΨ_dd.1.comp p hg1_d
  have hE_eq : sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i = slowToRad K ∘ g2 := rfl
  refine ⟨by rw [hE_eq]; exact hto_dd.1.comp p hg2_d, ?_, ?_⟩
  · rw [hE_eq, jacMat_comp (g := slowToRad K) (f := g2) hto_dd.1 hg2_d,
      jacMat_comp (g := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)) (f := g1) hΨ_dd.1 hg1_d,
      jacMat_comp (g := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d) (f := L_in) hdep_dd.1 hLin_fd.differentiableAt,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    change (jacMat (slowToRad K) z₀).det * ((jacMat (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)) u_dep).det *
      ((jacMat (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d) (t_p, e_p)).det * (jacMat L_in p).det)) = _
    rw [hto_dd.2, hΨ_dd.2, hdep_dd.2, hLin_det]; push_cast; ring
  · intro hp1 hp2
    have htp_eq : t_p = (t_p.re : ℂ) := Complex.ext rfl (by simp [t_p, L_in, hp1])
    have hep_eq : e_p = (e_p.re : ℂ) := Complex.ext rfl (by simp [e_p, L_in, hp2])
    have he_abs : |e_p.re| ≤ pack.RA / 32 := by
      have h1 : |e_p.re| = ‖e_p‖ := by rw [hep_eq, Complex.norm_real, Real.norm_eq_abs]; simp
      rw [h1]; exact hpw.le.trans loc.hrE_le
    have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 := by
      dsimp only [u_dep]; rw [htp_eq, hep_eq]; exact depUV_real_im pack hK0 hKK₀ he_abs
    have hu_eq : u_dep = ((u_dep.1.re : ℂ), (u_dep.2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl (by simpa using hu_im.1)) (Complex.ext rfl (by simpa using hu_im.2))
    have hu_abs : |u_dep.1.re| < pack.ρ₂ ∧ |u_dep.2.re| < pack.ρ₂ := by
      have hn : ‖u_dep‖ < pack.ρ₂ := mem_ball_zero_iff.mp hu_ρ₂
      rw [Prod.norm_def] at hn
      exact ⟨(Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hn),
             (Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hn)⟩
    have hz_im : z₀.1.im = 0 ∧ z₀.2.im = 0 := by
      dsimp only [z₀]; rw [hu_eq]; exact pack.Ψ_real hK0 hKK₀ (depIdx sgn) _ _ hu_abs.1 hu_abs.2
    have hz_eq : z₀ = ((z₀.1.re : ℂ), (z₀.2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl (by simpa using hz_im.1)) (Complex.ext rfl (by simpa using hz_im.2))
    have hKs1 : |K| ≤ kMaxSlow 1 :=
      (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
    change (slowToRad K z₀).1.im = 0 ∧ (slowToRad K z₀).2.im = 0
    rw [hz_eq]; exact slowToRad_real_im hKs1

lemma sectionEmbHoloUnshifted_real_diff_det {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {K b_k : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (i : Bool) (ht₀ : |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4)
    {x w : ℝ} (hx : |x - 1 / 2| < 2) (hw : |b_k * w| < loc.r_E) :
    let h := Splitting.R01.hSaddle K
    let E := sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i
    DifferentiableAt ℂ E ((x : ℂ), (w : ℂ)) ∧
    (jacMat E ((x : ℂ), (w : ℂ))).det = ((aOfK K * h * b_k : ℝ) : ℂ) ∧
    (E ((x : ℂ), (w : ℂ))).1.im = 0 ∧ (E ((x : ℂ), (w : ℂ))).2.im = 0 := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  set sgn := sheetSign i
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases i <;> simp [sgn, sheetSign]
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set t_r : ℝ := t₀ + Splitting.R01.hSaddle K * (x - 1 / 2)
  have ht_eq : (t₀ : ℂ) + (Splitting.R01.hSaddle K : ℂ) * ((x : ℂ) - 1 / 2) = (t_r : ℂ) := by
    dsimp [t_r]; push_cast; ring
  have hw_eq : (b_k : ℂ) * (w : ℂ) = ((b_k * w : ℝ) : ℂ) := by push_cast; rfl
  have hbw_n : ‖(b_k : ℂ) * (w : ℂ)‖ < loc.r_E := by
    rw [hw_eq, Complex.norm_real, Real.norm_eq_abs]; exact hw
  have htp_re : |(t_r : ℂ).re| < 3 := by
    rw [Complex.ofReal_re]; exact (abs_add_le _ _).trans_lt (by rw [abs_mul, abs_of_pos hh0]; nlinarith [ht₀, hx, hh14])
  have hloc_p := loc.hloc hK0 hKK' sgn hsgn ((t_r : ℂ), ((b_k * w : ℝ) : ℂ)) htp_re (by simpa using hρ_pos) (by rwa [← hw_eq])
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t_r : ℂ), ((b_k * w : ℝ) : ℂ))
  have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 :=
    depUV_real_im pack hK0 hKK₀ (hw.le.trans loc.hrE_le) (sgn := sgn) (d := loc.d) (t := t_r)
  have hu_eq : u_dep = ((u_dep.1.re : ℂ), (u_dep.2.re : ℂ)) :=
    Prod.ext (Complex.ext rfl hu_im.1) (Complex.ext rfl hu_im.2)
  have hu_ρ₂ : ‖u_dep‖ < pack.ρ₂ :=
    (mem_ball_zero_iff.mp hloc_p.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
  rw [Prod.norm_def] at hu_ρ₂
  have hz_im0 : (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep).1.im = 0 := by
    rw [hu_eq]
    exact (pack.Ψ_real hK0 hKK₀ (depIdx sgn) _ _
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hu_ρ₂))
      ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hu_ρ₂))).1
  have hmain := sectionEmbHoloUnshifted_diff_det_real loc hK0 hKK' hh14 i ht₀
    (p := ((x : ℂ), (w : ℂ))) (by simpa using hx) (by simp; positivity) hbw_n
    (by rw [ht_eq, hw_eq]; change |(psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep).1.im| < 4
        rw [hz_im0, abs_zero]; norm_num)
  exact ⟨hmain.1, hmain.2.1, hmain.2.2 rfl rfl⟩

private lemma measurable_indicator_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {s : Set α} {f : α → β} (hs : IsOpen s) (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  refine measurable_of_restrict_of_restrict_compl hs.measurableSet ?_ ?_
  · have heq : s.domRestrict (s.indicator f) = fun x : s => f x.1 := by
      ext ⟨x, hx⟩; exact Set.indicator_of_mem hx f
    rw [heq]; exact (hf.comp_continuous continuous_subtypeVal fun x => x.2).measurable
  · have heq : sᶜ.domRestrict (s.indicator f) = fun _ => (0 : β) := by
      ext ⟨x, hx⟩; exact Set.indicator_of_notMem hx f
    rw [heq]; exact measurable_const

lemma sectionEmb_and_jacMat_measurable {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {K b_k : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (i : Bool) (ht₀ : |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4) :
    Measurable (sectionEmb pack ρ₂_s loc K b_k i) ∧
    Measurable (sectionEmbJacMat pack ρ₂_s loc K b_k i) := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  set E := sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i
  let Ω : Set (ℂ × ℂ) :=
    { p | |p.1.re - 1 / 2| < 2 ∧ |p.1.im| < ρ₂_s / Splitting.R01.hSaddle K ∧
          ‖(b_k : ℂ) * p.2‖ < loc.r_E ∧
          |(psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx (sheetSign i))
            (depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i) loc.d
              ((symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ) +
                (Splitting.R01.hSaddle K : ℂ) * (p.1 - 1 / 2), (b_k : ℂ) * p.2))).1.im| < 4 }
  have hΩ_diffOn : DifferentiableOn ℂ E Ω := fun p hp =>
    (sectionEmbHoloUnshifted_diff_det_real loc hK0 hKK' hh14 i ht₀ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).1.differentiableWithinAt
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have h1 : IsOpen { q : ℂ × ℂ | |q.1.re - 1 / 2| < 2 } :=
      isOpen_lt (continuous_abs.comp ((Complex.continuous_re.comp continuous_fst).sub continuous_const)) continuous_const
    have h2 : IsOpen { q : ℂ × ℂ | |q.1.im| < ρ₂_s / Splitting.R01.hSaddle K } :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const
    have h3 : IsOpen { q : ℂ × ℂ | ‖(b_k : ℂ) * q.2‖ < loc.r_E } :=
      isOpen_lt ((continuous_const.mul continuous_snd).norm) continuous_const
    have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
    have hsgn2 : (sheetSign i) ^ 2 = 1 := by rcases hsgn with h' | h' <;> rw [h'] <;> norm_num
    set t_p : ℂ := (symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ) + (Splitting.R01.hSaddle K : ℂ) * (p.1 - 1 / 2)
    set e_p : ℂ := (b_k : ℂ) * p.2
    have htp_re : |t_p.re| < 3 := by
      have h' : t_p.re = symCrossingTime pack ρ₂_s loc K (sheetSign i) + Splitting.R01.hSaddle K * (p.1.re - 1 / 2) := by
        simp [t_p, Complex.mul_re, Complex.sub_re]
      rw [h']; exact (abs_add_le _ _).trans_lt (by rw [abs_mul, abs_of_pos hh0]; nlinarith [ht₀, hp.1, hh14])
    have htp_im : |t_p.im| < ρ₂_s := by
      have h' : t_p.im = Splitting.R01.hSaddle K * p.1.im := by simp [t_p, Complex.mul_im, Complex.sub_im]
      rw [h', abs_mul, abs_of_pos hh0]; exact (lt_div_iff₀' hh0).mp hp.2.1
    have hloc_p := loc.hloc hK0 hKK' (sheetSign i) hsgn (t_p, e_p) htp_re htp_im hp.2.2.1
    have he_16 : e_p ∈ ball (0 : ℂ) (pack.RA / 16) :=
      mem_ball_zero_iff.mpr (hp.2.2.1.trans_le (loc.hrE_le.trans (by linarith [pack.hRA])))
    have hI_RA : pack.I_of_E K e_p ∈ ball (0 : ℂ) pack.RA :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (pack.I_inv hK0 hKK₀ e_p
        (mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp he_16]))).1).trans_lt (by linarith [pack.hRA]))
    have hA_ne : pack.A_can K (pack.I_of_E K e_p) ≠ 0 := by
      have hbd := pack.A_bd hK0 hKK₀ _ hI_RA; intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hbd; linarith
    have hdep_d := (depUV_hasFDerivAt_and_det hsgn2 loc.hd_pos.ne'
      ((pack.A_diff hK0 hKK₀).differentiableAt (isOpen_ball.mem_nhds hI_RA))
      (pack.I_der hK0 hKK₀ e_p he_16) hA_ne (t := t_p)).1
    have hu_ρ₂ : depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i) loc.d (t_p, e_p) ∈ ball (0 : ℂ × ℂ) pack.ρ₂ :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hloc_p.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂])))
    have hΨ_d := (pack.Ψ_diff_det hK0 hKK₀ (depIdx (sheetSign i)) _ hu_ρ₂).1
    have hLin_d : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
        ((symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ) + (Splitting.R01.hSaddle K : ℂ) * (q.1 - 1 / 2),
          (b_k : ℂ) * q.2)) p :=
      ((differentiableAt_const _).add ((differentiableAt_fst.sub (differentiableAt_const _)).const_mul _)).prodMk
        (differentiableAt_snd.const_mul _)
    have hz_d : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
        psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx (sheetSign i))
          (depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i) loc.d
            ((symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ) +
              (Splitting.R01.hSaddle K : ℂ) * (q.1 - 1 / 2), (b_k : ℂ) * q.2))) p :=
      hΨ_d.comp (g := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx (sheetSign i))) p
        (hdep_d.comp (g := depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i) loc.d) p hLin_d)
    have hz_cont : ContinuousAt (fun q : ℂ × ℂ =>
        |(psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx (sheetSign i))
          (depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i) loc.d
            ((symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ) +
              (Splitting.R01.hSaddle K : ℂ) * (q.1 - 1 / 2), (b_k : ℂ) * q.2))).1.im|) p :=
      (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)).continuousAt.comp hz_d.continuousAt
    have h4 : ∀ᶠ q in 𝓝 p, |(psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx (sheetSign i))
        (depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i) loc.d
          ((symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ) +
            (Splitting.R01.hSaddle K : ℂ) * (q.1 - 1 / 2), (b_k : ℂ) * q.2))).1.im| < 4 :=
      hz_cont.eventually (Iio_mem_nhds hp.2.2.2)
    filter_upwards [h1.mem_nhds hp.1, h2.mem_nhds hp.2.1, h3.mem_nhds hp.2.2.1, h4] with q q1 q2 q3 q4
    exact ⟨q1, q2, q3, q4⟩
  have hE_contOn : ContinuousOn E Ω := fun p hp =>
    (sectionEmbHoloUnshifted_diff_det_real loc hK0 hKK' hh14 i ht₀ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).1.continuousAt.continuousWithinAt
  let U_R : Set (ℝ × ℝ) := { p : ℝ × ℝ | |b_k * p.2| < loc.r_E }
  have hU_meas : MeasurableSet U_R :=
    (isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const).measurableSet
  let redC : ℝ × ℝ → ℂ × ℂ := fun p => (((p.1 - (⌊p.1⌋ : ℝ) : ℝ) : ℂ), (p.2 : ℂ))
  have hred_meas : Measurable redC :=
    (Complex.continuous_ofReal.measurable.comp (measurable_fst.sub
      ((measurable_of_countable ((↑) : ℤ → ℝ)).comp (Int.measurable_floor.comp measurable_fst)))).prodMk
      (Complex.continuous_ofReal.measurable.comp measurable_snd)
  have hred_mem : ∀ p ∈ U_R, redC p ∈ Ω := fun p hp => by
    have hre : |p.1 - (⌊p.1⌋ : ℝ) - 1 / 2| < 2 := by
      have h1 := Int.floor_le p.1; have h2 := Int.lt_floor_add_one p.1
      rw [abs_lt]; constructor <;> linarith
    have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
    set t_r : ℝ := symCrossingTime pack ρ₂_s loc K (sheetSign i) +
      Splitting.R01.hSaddle K * (p.1 - (⌊p.1⌋ : ℝ) - 1 / 2)
    have hbw_n : ‖(b_k : ℂ) * (p.2 : ℂ)‖ < loc.r_E := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hp
    have htp_re : |(t_r : ℂ).re| < 3 := by
      rw [Complex.ofReal_re]
      exact (abs_add_le _ _).trans_lt (by rw [abs_mul, abs_of_pos hh0]; nlinarith [ht₀, hre, hh14])
    have hloc_p := loc.hloc hK0 hKK' (sheetSign i) hsgn ((t_r : ℂ), ((b_k * p.2 : ℝ) : ℂ))
      htp_re (by simpa using hρ_pos) (by rw [Complex.ofReal_mul]; exact hbw_n)
    set u_dep := depUV (pack.A_can K) (pack.I_of_E K) (sheetSign i) loc.d ((t_r : ℂ), ((b_k * p.2 : ℝ) : ℂ))
    have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 :=
      depUV_real_im pack hK0 hKK₀ (hp.le.trans loc.hrE_le) (sgn := sheetSign i) (d := loc.d) (t := t_r)
    have hu_eq : u_dep = ((u_dep.1.re : ℂ), (u_dep.2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hu_im.1) (Complex.ext rfl hu_im.2)
    have hu_ρ₂ : ‖u_dep‖ < pack.ρ₂ :=
      (mem_ball_zero_iff.mp hloc_p.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
    rw [Prod.norm_def] at hu_ρ₂
    have hz_im0 : (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx (sheetSign i)) u_dep).1.im = 0 := by
      rw [hu_eq]
      exact (pack.Ψ_real hK0 hKK₀ (depIdx (sheetSign i)) _ _
        ((Complex.abs_re_le_norm _).trans_lt ((le_max_left _ _).trans_lt hu_ρ₂))
        ((Complex.abs_re_le_norm _).trans_lt ((le_max_right _ _).trans_lt hu_ρ₂))).1
    refine ⟨by simpa [redC] using hre, by simp [redC]; positivity, hbw_n, ?_⟩
    have hteq : (symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ) +
        (Splitting.R01.hSaddle K : ℂ) * ((redC p).1 - 1 / 2) = (t_r : ℂ) := by
      dsimp [redC, t_r]; push_cast; ring
    have hweq : (b_k : ℂ) * (redC p).2 = ((b_k * p.2 : ℝ) : ℂ) := by dsimp [redC]; push_cast; rfl
    rw [hteq, hweq]; change |(psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx (sheetSign i)) u_dep).1.im| < 4
    rw [hz_im0, abs_zero]; norm_num
  have htor_cont : Continuous SmallParameterStandardMap.radianToTorus :=
    (QuotientAddGroup.continuous_mk.comp (continuous_fst.div_const _)).prodMk
      (QuotientAddGroup.continuous_mk.comp (continuous_snd.div_const _))
  have hE_ind_meas : Measurable (Ω.indicator E) := measurable_indicator_of_continuousOn hΩ_open hE_contOn
  have hE_meas_on : Measurable (fun p : ℝ × ℝ => if p ∈ U_R then E (redC p) else (0, 0)) := by
    have h2 : Measurable (fun p => (Ω.indicator E) (redC p)) := hE_ind_meas.comp hred_meas
    have hfun : (fun p : ℝ × ℝ => if p ∈ U_R then E (redC p) else (0, 0)) =
        fun p => if p ∈ U_R then (Ω.indicator E) (redC p) else (0, 0) := by
      funext p; by_cases hp : p ∈ U_R
      · simp [hp, Set.indicator_of_mem (hred_mem p hp)]
      · simp [hp]
    rw [hfun]; exact Measurable.ite hU_meas h2 measurable_const
  have hdir_meas : ∀ v : ℂ × ℂ, Measurable (fun p : ℝ × ℝ => if p ∈ U_R then fderiv ℂ E (redC p) v else (0, 0)) := by
    intro v
    let seq : ℕ → ℝ × ℝ → ℂ × ℂ := fun n p =>
      if p ∈ U_R then (((n + 1 : ℕ) : ℂ)) •
        ((Ω.indicator E) (redC p + (((n + 1 : ℕ) : ℂ)⁻¹) • v) - (Ω.indicator E) (redC p)) else (0, 0)
    have hseq_m : ∀ n, Measurable (seq n) := fun n => by
      have ha : Measurable (fun p : ℝ × ℝ => redC p + (((n + 1 : ℕ) : ℂ)⁻¹) • v) := hred_meas.add measurable_const
      have hsub : Measurable (fun p : ℝ × ℝ =>
          (Ω.indicator E) (redC p + (((n + 1 : ℕ) : ℂ)⁻¹) • v) - (Ω.indicator E) (redC p)) :=
        (hE_ind_meas.comp ha).sub (hE_ind_meas.comp hred_meas)
      exact Measurable.ite hU_meas (hsub.const_smul (((n + 1 : ℕ) : ℂ))) measurable_const
    refine measurable_of_tendsto_metrizable hseq_m (tendsto_pi_nhds.mpr fun p => ?_)
    by_cases hp : p ∈ U_R
    · have hpΩ : redC p ∈ Ω := hred_mem p hp
      have hfd := (hΩ_diffOn (redC p) hpΩ).differentiableAt (hΩ_open.mem_nhds hpΩ) |>.hasFDerivAt
      have hlin : HasDerivAt (fun τ : ℂ => redC p + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (redC p)
      have hcomp : HasDerivAt (fun τ : ℂ => E (redC p + τ • v)) (fderiv ℂ E (redC p) v) 0 := by
        have h0 : redC p + (0 : ℂ) • v = redC p := by simp
        have hfd0 := hfd; rw [← h0] at hfd0
        exact (hfd0.comp_hasDerivAt (f := fun τ : ℂ => redC p + τ • v) (0 : ℂ) hlin).congr_deriv (by rw [h0])
      have hinv_t : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).comp hinv_t
      have hev_Ω : ∀ᶠ n : ℕ in atTop, redC p + (((n + 1 : ℕ) : ℂ)⁻¹) • v ∈ Ω := by
        have ht : Tendsto (fun n : ℕ => redC p + (((n + 1 : ℕ) : ℂ)⁻¹) • v) atTop (𝓝 (redC p)) := by
          simpa using tendsto_const_nhds.add ((hinv_t.mono_right nhdsWithin_le_nhds).smul_const v)
        exact ht.eventually (hΩ_open.mem_nhds hpΩ)
      simp only [hp, ↓reduceIte]
      refine hslope.congr' ?_
      filter_upwards [hev_Ω] with n hn
      simp only [Function.comp_apply, seq, hp, ↓reduceIte, Set.indicator_of_mem hn, Set.indicator_of_mem hpΩ,
        inv_inv, zero_smul, add_zero, zero_add]
    · simp only [seq, hp, ↓reduceIte]; exact tendsto_const_nhds
  constructor
  · have hproj_c : Continuous (fun z : ℂ × ℂ => SmallParameterStandardMap.radianToTorus (z.1.re, z.2.re)) :=
      htor_cont.comp ((Complex.continuous_re.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd))
    have hfun : sectionEmb pack ρ₂_s loc K b_k i =
        fun p => if p ∈ U_R then SmallParameterStandardMap.radianToTorus ((if p ∈ U_R then E (redC p) else (0, 0)).1.re,
          (if p ∈ U_R then E (redC p) else (0, 0)).2.re) else (0, 0) := by
      funext p; by_cases hp : |b_k * p.2| < loc.r_E <;>
        simp only [sectionEmb, sectionEmbRaw, U_R, mem_ofPred_eq, hp, ↓reduceIte, E, redC]
    rw [hfun]; exact Measurable.ite hU_meas (hproj_c.measurable.comp hE_meas_on) measurable_const
  · let mkMat : (ℂ × ℂ) × (ℂ × ℂ) → Matrix (Fin 2) (Fin 2) ℝ := fun q =>
      !![q.1.1.re, q.2.1.re; q.1.2.re, q.2.2.re]
    have hmk_cont : Continuous mkMat := by
      refine continuous_pi fun r => continuous_pi fun c => ?_
      fin_cases r <;> fin_cases c <;> dsimp [mkMat] <;> fun_prop
    have hpair_m := (hdir_meas (1, 0)).prodMk (hdir_meas (0, 1))
    have hfun : sectionEmbJacMat pack ρ₂_s loc K b_k i =
        fun p => if p ∈ U_R then mkMat ((if p ∈ U_R then fderiv ℂ E (redC p) (1, 0) else (0, 0)),
          (if p ∈ U_R then fderiv ℂ E (redC p) (0, 1) else (0, 0))) else 1 := by
      funext p; by_cases hp : |b_k * p.2| < loc.r_E <;>
        simp only [sectionEmbJacMat, U_R, mem_ofPred_eq, hp, ↓reduceIte, mkMat, jacMat, E, redC,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfun]; exact Measurable.ite hU_meas (hmk_cont.measurable.comp hpair_m) measurable_const

lemma sectionEmbTurn_hasFDerivAt_det {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {K b_k : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (i : Bool) (ht₀ : |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4)
    {x w : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hw : |b_k * w| < loc.r_E) :
    let h := Splitting.R01.hSaddle K
    let M := (2 * Real.pi)⁻¹ • sectionEmbJacMat pack ρ₂_s loc K b_k i (x, w)
    HasFDerivAt (sectionEmbTurn pack ρ₂_s loc K b_k i) (realProdMatCLM M) (x, w) ∧
    (realProdMatCLM M).det = aOfK K * h * b_k / (4 * Real.pi ^ 2) := by
  set E := sectionEmbHoloUnshifted pack ρ₂_s loc K b_k i
  have hU_open : IsOpen { p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ |b_k * p.2| < loc.r_E } :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const)
  have hreal_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, w),
      (E ((p.1 : ℂ), (p.2 : ℂ))).1.im = 0 ∧ (E ((p.1 : ℂ), (p.2 : ℂ))).2.im = 0 := by
    filter_upwards [hU_open.mem_nhds ⟨hx, hw⟩] with p hp
    have h1 := sectionEmbHoloUnshifted_real_diff_det hρ_pos loc hK0 hKK' hh14 i ht₀
      (x := p.1) (w := p.2) (by rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2]) hp.2
    exact ⟨h1.2.2.1, h1.2.2.2⟩
  have hholo := sectionEmbHoloUnshifted_real_diff_det hρ_pos loc hK0 hKK' hh14 i ht₀
    (x := x) (w := w) (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) hw
  obtain ⟨hfd_raw_unsh, _, hdet_raw⟩ := hasFDerivAt_realPart_of_holo hholo.1 hreal_ev
  have heq_ev : sectionEmbRaw pack ρ₂_s loc K b_k i =ᶠ[𝓝 (x, w)]
      (fun p : ℝ × ℝ => ((E ((p.1 : ℂ), (p.2 : ℂ))).1.re, (E ((p.1 : ℂ), (p.2 : ℂ))).2.re)) := by
    filter_upwards [hU_open.mem_nhds ⟨hx, hw⟩] with p hp
    have hfl : ⌊p.1⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hp.1.1.le, hp.1.2⟩
    simp [sectionEmbRaw, hfl, E]
  have hfd_raw := hfd_raw_unsh.congr_of_eventuallyEq heq_ev
  have hfl_x : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1.le, hx.2⟩
  have hJ_eq : sectionEmbJacMat pack ρ₂_s loc K b_k i (x, w) =
      !![(jacMat E ((x : ℂ), (w : ℂ)) 0 0).re, (jacMat E ((x : ℂ), (w : ℂ)) 0 1).re;
         (jacMat E ((x : ℂ), (w : ℂ)) 1 0).re, (jacMat E ((x : ℂ), (w : ℂ)) 1 1).re] := by
    unfold sectionEmbJacMat; dsimp only; simp only [hw, ↓reduceIte, hfl_x, Int.cast_zero, sub_zero, E]
  rw [← hJ_eq] at hfd_raw hdet_raw
  have hfd_turn : HasFDerivAt (sectionEmbTurn pack ρ₂_s loc K b_k i)
      ((2 * Real.pi)⁻¹ • realProdMatCLM (sectionEmbJacMat pack ρ₂_s loc K b_k i (x, w))) (x, w) := by
    have h1 := hfd_raw.const_smul (2 * Real.pi)⁻¹
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    ext <;> simp [sectionEmbTurn, div_eq_inv_mul]
  have hsmul_eq : (2 * Real.pi)⁻¹ • realProdMatCLM (sectionEmbJacMat pack ρ₂_s loc K b_k i (x, w)) =
      realProdMatCLM ((2 * Real.pi)⁻¹ • sectionEmbJacMat pack ρ₂_s loc K b_k i (x, w)) := by
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; ext <;> simp [mul_add, mul_assoc]
  rw [hsmul_eq] at hfd_turn
  refine ⟨hfd_turn, ?_⟩
  rw [realProdMatCLM_det, Matrix.det_smul, Fintype.card_fin, hdet_raw, hholo.2.1, Complex.ofReal_re]
  ring

end SmallParameterStandardMap.ReturnGeom.R02
