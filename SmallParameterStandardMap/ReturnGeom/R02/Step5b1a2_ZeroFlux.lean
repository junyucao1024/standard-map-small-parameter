module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b1a1_HoloPartialSymm
public import SmallParameterStandardMap.ReturnGeom.R02.Step4b2b_ReturnGerms
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# `R02` Stage 5b1a2: Exact Zero Flux for Holomorphic `det = 1` Kick and Delay Maps

Builds on `Step5b1a1_HoloPartialSymm` (`holo_partial_diff_and_symm`) to prove:
- `holo_det_one_flux_eq_const`: any holomorphic `det = 1` degree-1 real-preserving map on a
  horizontal strip has constant flux `∫₀¹ F₂ dF₁ - ∫₀¹ w dx` across all `C¹` degree-1 loops.
- `zero_flux_comp`, `zero_flux_affine_rescale`: zero flux is preserved by composition and by
  affine collar rescaling.
- `delayMap_zero_flux`, `kickMap_zero_flux_of_rev`: exact zero flux for the delay shear `T_i`
  and reversible kick map `W_i` (`R02` Sec 6, L237).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Leibniz differentiation of the vertical line integral `u ↦ ∫_{w₀}^v α₂(u, s) ds` -/

private lemma holo_flux_leibniz {F : ℂ × ℂ → ℂ × ℂ} {r a b w₀ : ℝ}
    (hr : 0 < r) (haw₀ : a < w₀) (hw₀b : w₀ < b)
    (hF_diff : DifferentiableOn ℂ F { p : ℂ × ℂ | |p.1.im| < r ∧ |p.2.im| < r ∧ a < p.2.re ∧ p.2.re < b })
    (hF_det : ∀ x w : ℝ, a < w → w < b → (jacMat F ((x : ℂ), (w : ℂ))).det = 1)
    (hF_real : ∀ x w : ℝ, a < w → w < b → (F ((x : ℂ), (w : ℂ))).1.im = 0 ∧ (F ((x : ℂ), (w : ℂ))).2.im = 0)
    (u v : ℝ) (hav : a < v) (hvb : v < b) :
    HasDerivAt
      (fun x' : ℝ => ∫ s in w₀..v, (F ((x' : ℂ), (s : ℂ))).2.re * (jacMat F ((x' : ℂ), (s : ℂ)) 0 1).re)
      (((F ((u : ℂ), (v : ℂ))).2.re * (jacMat F ((u : ℂ), (v : ℂ)) 0 0).re - v) -
        ((F ((u : ℂ), (w₀ : ℂ))).2.re * (jacMat F ((u : ℂ), (w₀ : ℂ)) 0 0).re - w₀)) u := by
  let Ω : Set (ℂ × ℂ) := { p : ℂ × ℂ | |p.1.im| < r ∧ |p.2.im| < r ∧ a < p.2.re ∧ p.2.re < b }
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const).inter
        ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
          (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)))
  have hmem : ∀ x' y' : ℝ, a < y' → y' < b → ((x' : ℂ), (y' : ℂ)) ∈ Ω := fun x' y' ha' hb' =>
    ⟨by simp [hr], by simp [hr], by simpa using ha', by simpa using hb'⟩
  let toC : ℝ × ℝ → ℂ × ℂ := fun p => ((p.1 : ℂ), (p.2 : ℂ))
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd)
  let F2r : ℝ → ℝ → ℝ := fun x' y' => (F ((x' : ℂ), (y' : ℂ))).2.re
  let J : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun row col x' y' => (jacMat F ((x' : ℂ), (y' : ℂ)) row col).re
  let α1 : ℝ → ℝ → ℝ := fun x' y' => F2r x' y' * J 0 0 x' y' - y'
  let α2 : ℝ → ℝ → ℝ := fun x' y' => F2r x' y' * J 0 1 x' y'
  have hJ_im : ∀ x' y' : ℝ, a < y' → y' < b → ∀ row col : Fin 2, (jacMat F ((x' : ℂ), (y' : ℂ)) row col).im = 0 := by
    intro x' y' ha' hb' row col
    have hδ : 0 < min r (min (y' - a) (b - y')) := lt_min hr (lt_min (by linarith) (by linarith))
    have hdiff := hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem x' y' ha' hb'))
    let G : ℂ × ℂ → ℂ × ℂ := fun ζ => F (((x' : ℂ), (y' : ℂ)) + ζ)
    have h0p : ((x' : ℂ), (y' : ℂ)) + ((0 : ℂ), (0 : ℂ)) = ((x' : ℂ), (y' : ℂ)) := by ext <;> simp
    have hG_diff : DifferentiableAt ℂ G ((0 : ℂ), (0 : ℂ)) :=
      (h0p.symm ▸ hdiff).comp ((0 : ℂ), (0 : ℂ))
        ((differentiableAt_const ((x' : ℂ), (y' : ℂ))).add differentiableAt_id :
          DifferentiableAt ℂ (fun ζ : ℂ × ℂ => ((x' : ℂ), (y' : ℂ)) + ζ) ((0 : ℂ), (0 : ℂ)))
    have hG_jac : jacMat G (0, 0) = jacMat F ((x' : ℂ), (y' : ℂ)) := by
      have hcomp := (h0p.symm ▸ hdiff.hasFDerivAt).comp ((0 : ℂ), (0 : ℂ))
        ((hasFDerivAt_const ((x' : ℂ), (y' : ℂ)) ((0 : ℂ), (0 : ℂ))).add (hasFDerivAt_id _))
      have h1 : HasFDerivAt G (fderiv ℂ F ((x' : ℂ), (y' : ℂ))) ((0 : ℂ), (0 : ℂ)) := by
        convert hcomp using 1
        · rfl
        · ext <;> simp [h0p]
      ext r' c'; unfold jacMat; rw [h1.fderiv]
    rw [← hG_jac]
    refine jacMat_real_of_preserves_real hδ hG_diff (fun du dv _ hdv => ?_) row col
    have hv' : a < y' + dv ∧ y' + dv < b := by
      have h1 := hdv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := hdv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
    have heq : ((x' : ℂ), (y' : ℂ)) + ((du : ℂ), (dv : ℂ)) = (((x' + du : ℝ) : ℂ), ((y' + dv : ℝ) : ℂ)) := by
      ext <;> simp
    simpa [G, heq] using hF_real (x' + du) (y' + dv) hv'.1 hv'.2
  have hF2_u : ∀ x' y' : ℝ, a < y' → y' < b → HasDerivAt (fun s => F2r s y') (J 1 0 x' y') x' := fun x' y' ha' hb' => by
    have hd := hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem x' y' ha' hb'))
    have hinj : HasFDerivAt (fun s : ℂ => (s, (y' : ℂ)))
        ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) (x' : ℂ) :=
      (hasFDerivAt_id (𝕜 := ℂ) (x' : ℂ)).prodMk (hasFDerivAt_const (y' : ℂ) (x' : ℂ))
    have h1 := ((hasFDerivAt_snd (𝕜 := ℂ)).comp (x' : ℂ) (hd.hasFDerivAt.comp (x' : ℂ) hinj)).hasDerivAt.comp_ofReal
    simpa [F2r, J, jacMat, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x' h1
  have hF2_v : ∀ x' y' : ℝ, a < y' → y' < b → HasDerivAt (fun s => F2r x' s) (J 1 1 x' y') y' := fun x' y' ha' hb' => by
    have hd := hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem x' y' ha' hb'))
    have hinj : HasFDerivAt (fun s : ℂ => ((x' : ℂ), s))
        ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) (y' : ℂ) :=
      (hasFDerivAt_const (x' : ℂ) (y' : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (y' : ℂ))
    have h1 := ((hasFDerivAt_snd (𝕜 := ℂ)).comp (y' : ℂ) (hd.hasFDerivAt.comp (y' : ℂ) hinj)).hasDerivAt.comp_ofReal
    simpa [F2r, J, jacMat, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt y' h1
  -- Auxiliary holomorphic map `G01(q) = (jacMat F q 0 1, 0)` gives `∂_x (J 0 1)` as a continuous holomorphic entry
  let G01 : ℂ × ℂ → ℂ × ℂ := fun q => (jacMat F q 0 1, 0)
  have hG01_diff : DifferentiableOn ℂ G01 Ω := fun q hq =>
    (((holo_partial_diff_and_symm hΩ_open hF_diff hq).1 0 1).prodMk (differentiableAt_const 0)).differentiableWithinAt
  have hG01_eq : ∀ x' y' : ℝ, a < y' → y' < b →
      jacMat G01 ((x' : ℂ), (y' : ℂ)) 0 0 = deriv (fun z : ℂ => jacMat F (z, (y' : ℂ)) 0 1) (x' : ℂ) := fun x' y' ha' hb' => by
    have hd := hG01_diff.differentiableAt (hΩ_open.mem_nhds (hmem x' y' ha' hb'))
    have hinj : HasFDerivAt (fun z : ℂ => (z, (y' : ℂ)))
        ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) (x' : ℂ) :=
      (hasFDerivAt_id (𝕜 := ℂ) (x' : ℂ)).prodMk (hasFDerivAt_const (y' : ℂ) (x' : ℂ))
    have h1 := ((hasFDerivAt_fst (𝕜 := ℂ)).comp (x' : ℂ) (hd.hasFDerivAt.comp (x' : ℂ) hinj)).hasDerivAt.deriv
    simpa [G01, jacMat, Function.comp_def] using h1.symm
  let D : ℝ → ℝ → ℝ := fun x' y' => J 1 0 x' y' * J 0 1 x' y' + F2r x' y' * (jacMat G01 ((x' : ℂ), (y' : ℂ)) 0 0).re
  have hcurl : ∀ x' y' : ℝ, a < y' → y' < b →
      HasDerivAt (fun s => α2 s y') (D x' y') x' ∧ HasDerivAt (fun s => α1 x' s) (D x' y') y' := by
    intro x' y' ha' hb'
    obtain ⟨hJd, hsymm⟩ := holo_partial_diff_and_symm hΩ_open hF_diff (hmem x' y' ha' hb')
    have hJ01_u : HasDerivAt (fun s => J 0 1 s y') (jacMat G01 ((x' : ℂ), (y' : ℂ)) 0 0).re x' := by
      have hinj : HasFDerivAt (fun z : ℂ => (z, (y' : ℂ)))
          ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) (x' : ℂ) :=
        (hasFDerivAt_id (𝕜 := ℂ) (x' : ℂ)).prodMk (hasFDerivAt_const (y' : ℂ) (x' : ℂ))
      have hd1 := ((hJd 0 1).hasFDerivAt.comp (x' : ℂ) hinj).hasDerivAt
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x' hd1.comp_ofReal
      rw [hG01_eq x' y' ha' hb']
      exact h2.congr_deriv (congrArg Complex.re hd1.deriv.symm)
    have hJ00_v : HasDerivAt (fun s => J 0 0 x' s) (jacMat G01 ((x' : ℂ), (y' : ℂ)) 0 0).re y' := by
      have hinj : HasFDerivAt (fun z : ℂ => ((x' : ℂ), z))
          ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) (y' : ℂ) :=
        (hasFDerivAt_const (x' : ℂ) (y' : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (y' : ℂ))
      have hd1 := ((hJd 0 0).hasFDerivAt.comp (y' : ℂ) hinj).hasDerivAt
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y' hd1.comp_ofReal
      rw [hG01_eq x' y' ha' hb', hsymm]
      exact h2.congr_deriv (congrArg Complex.re hd1.deriv.symm)
    have hdet_r : J 0 0 x' y' * J 1 1 x' y' - J 0 1 x' y' * J 1 0 x' y' = 1 := by
      have h1 := hF_det x' y' ha' hb'
      have hre : ∀ r' c' : Fin 2, jacMat F ((x' : ℂ), (y' : ℂ)) r' c' = (J r' c' x' y' : ℂ) := fun r' c' =>
        Complex.ext rfl (by simpa using hJ_im x' y' ha' hb' r' c')
      rw [Matrix.det_fin_two, hre 0 0, hre 1 1, hre 0 1, hre 1 0, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_one] at h1
      exact Complex.ofReal_injective h1
    refine ⟨(hF2_u x' y' ha' hb').mul hJ01_u, ?_⟩
    exact (((hF2_v x' y' ha' hb').mul hJ00_v).sub (hasDerivAt_id y')).congr_deriv (by dsimp [D]; linarith [hdet_r])
  -- Continuity of `α2` and `D` on `ℝ × (a, b)`
  have hα2_cont : ∀ x' y' : ℝ, a < y' → y' < b → ContinuousAt (fun p : ℝ × ℝ => α2 p.1 p.2) (x', y') := fun x' y' ha' hb' => by
    have hF_c := (hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem x' y' ha' hb'))).continuousAt
    have hJ_c := ((holo_partial_diff_and_symm hΩ_open hF_diff (hmem x' y' ha' hb')).1 0 1).continuousAt
    have hF2_c : ContinuousAt (fun p : ℝ × ℝ => (F (toC p)).2.re) (x', y') :=
      Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp (ContinuousAt.comp (f := toC) hF_c (htoC_cont.continuousAt (x := (x', y')))))
    have hJ01_c' : ContinuousAt (fun p : ℝ × ℝ => jacMat F (toC p) 0 1) (x', y') :=
      ContinuousAt.comp (g := fun q => jacMat F q 0 1) (f := toC) hJ_c (htoC_cont.continuousAt (x := (x', y')))
    have hJ01_c : ContinuousAt (fun p : ℝ × ℝ => (jacMat F (toC p) 0 1).re) (x', y') :=
      Complex.continuous_re.continuousAt.comp hJ01_c'
    exact hF2_c.mul hJ01_c
  have hD_cont : ∀ x' y' : ℝ, a < y' → y' < b → ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (x', y') := fun x' y' ha' hb' => by
    have hF_c := (hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem x' y' ha' hb'))).continuousAt
    have hJd := (holo_partial_diff_and_symm hΩ_open hF_diff (hmem x' y' ha' hb')).1
    have hG01_c := ((holo_partial_diff_and_symm hΩ_open hG01_diff (hmem x' y' ha' hb')).1 0 0).continuousAt
    exact ((Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := toC) (hJd 1 0).continuousAt (htoC_cont.continuousAt (x := (x', y'))))).mul
      (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := toC) (hJd 0 1).continuousAt (htoC_cont.continuousAt (x := (x', y')))))).add
      ((Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp (ContinuousAt.comp (f := toC) hF_c (htoC_cont.continuousAt (x := (x', y')))))).mul
        (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := toC) hG01_c (htoC_cont.continuousAt (x := (x', y'))))))
  set v_lo := min w₀ v
  set v_hi := max w₀ v
  have hv_sub : ∀ s ∈ Icc v_lo v_hi, a < s ∧ s < b := fun s hs =>
    ⟨lt_of_lt_of_le (lt_min haw₀ hav) hs.1, lt_of_le_of_lt hs.2 (max_lt hw₀b hvb)⟩
  have hD_on : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (closedBall u 1 ×ˢ Icc v_lo v_hi) := fun p hp =>
    (hD_cont p.1 p.2 (hv_sub p.2 hp.2).1 (hv_sub p.2 hp.2).2).continuousWithinAt
  obtain ⟨B, hB⟩ := ((isCompact_closedBall u 1).prod isCompact_Icc).exists_bound_of_continuousOn hD_on
  have hα2_line : ∀ x' : ℝ, ContinuousOn (fun s => α2 x' s) (Icc v_lo v_hi) := fun x' s hs =>
    ((hα2_cont x' s (hv_sub s hs).1 (hv_sub s hs).2).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hD_line : ContinuousOn (fun s => D u s) (Icc v_lo v_hi) := fun s hs =>
    ((hD_cont u s (hv_sub s hs).1 (hv_sub s hs).2).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun x' s => α2 x' s) (F' := fun x' s => D x' s) (bound := fun _ => max B 0)
    (s := ball u 1) (Metric.ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun x' => ((hα2_line x').mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hα2_line u).intervalIntegrable)
    ((hD_line.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun s hs x' hx' => (hB (x', s) ⟨ball_subset_closedBall hx', uIoc_subset_uIcc hs⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (ae_of_all _ fun s hs x' _ => (hcurl x' s (hv_sub s (uIoc_subset_uIcc hs)).1 (hv_sub s (uIoc_subset_uIcc hs)).2).1)
  have hftc : (∫ s in w₀..v, D u s) = α1 u v - α1 u w₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => (hcurl u s (hv_sub s hs).1 (hv_sub s hs).2).2) hD_line.intervalIntegrable
  rw [hftc] at hleib
  exact hleib.2

/-! ## 2. Constant flux on a horizontal strip for holomorphic `det = 1` degree-1 maps -/

/-- Any holomorphic `det = 1` degree-1 real-preserving map on a horizontal strip `a < Re w < b`
has constant flux `∫₀¹ F₂ dF₁ - ∫₀¹ w dx` across all `C¹` degree-1 loops in `ℝ × (a, b)`. -/
theorem holo_det_one_flux_eq_const {F : ℂ × ℂ → ℂ × ℂ} {r a b w₀ : ℝ}
    (hr : 0 < r) (haw₀ : a < w₀) (hw₀b : w₀ < b)
    (hF_diff : DifferentiableOn ℂ F { p : ℂ × ℂ | |p.1.im| < r ∧ |p.2.im| < r ∧ a < p.2.re ∧ p.2.re < b })
    (hF_det : ∀ x w : ℝ, a < w → w < b → (jacMat F ((x : ℂ), (w : ℂ))).det = 1)
    (hF_per : ∀ x w : ℝ, a < w → w < b → F (((x + 1 : ℝ) : ℂ), (w : ℂ)) = ((F ((x : ℂ), (w : ℂ))).1 + 1, (F ((x : ℂ), (w : ℂ))).2))
    (hF_real : ∀ x w : ℝ, a < w → w < b → (F ((x : ℂ), (w : ℂ))).1.im = 0 ∧ (F ((x : ℂ), (w : ℂ))).2.im = 0)
    (x w : ℝ → ℝ) (hx_d : Differentiable ℝ x) (hw_d : Differentiable ℝ w)
    (hx_c : Continuous (deriv x)) (hw_c : Continuous (deriv w))
    (hx_per : ∀ t, x (t + 1) = x t + 1) (hw_per : ∀ t, w (t + 1) = w t)
    (hw_in : ∀ t, a < w t ∧ w t < b) :
    (∫ t in (0 : ℝ)..(1 : ℝ), (F ((x t : ℂ), (w t : ℂ))).2.re *
        deriv (fun s => (F ((x s : ℂ), (w s : ℂ))).1.re) t) -
      (∫ t in (0 : ℝ)..(1 : ℝ), w t * deriv x t) =
      (∫ u in (0 : ℝ)..(1 : ℝ), (F ((u : ℂ), (w₀ : ℂ))).2.re * (jacMat F ((u : ℂ), (w₀ : ℂ)) 0 0).re) - w₀ := by
  let Ω : Set (ℂ × ℂ) := { p : ℂ × ℂ | |p.1.im| < r ∧ |p.2.im| < r ∧ a < p.2.re ∧ p.2.re < b }
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const).inter
        ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
          (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)))
  have hmem : ∀ u v : ℝ, a < v → v < b → ((u : ℂ), (v : ℂ)) ∈ Ω := fun u v hav hvb =>
    ⟨by simp [hr], by simp [hr], by simpa using hav, by simpa using hvb⟩
  let toC : ℝ × ℝ → ℂ × ℂ := fun p => ((p.1 : ℂ), (p.2 : ℂ))
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd)
  let F1r : ℝ → ℝ → ℝ := fun u v => (F ((u : ℂ), (v : ℂ))).1.re
  let F2r : ℝ → ℝ → ℝ := fun u v => (F ((u : ℂ), (v : ℂ))).2.re
  let J : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun row col u v => (jacMat F ((u : ℂ), (v : ℂ)) row col).re
  let α1 : ℝ → ℝ → ℝ := fun u v => F2r u v * J 0 0 u v - v
  let α2 : ℝ → ℝ → ℝ := fun u v => F2r u v * J 0 1 u v
  have hJ_im : ∀ u v : ℝ, a < v → v < b → ∀ row col : Fin 2, (jacMat F ((u : ℂ), (v : ℂ)) row col).im = 0 := by
    intro u v hav hvb row col
    have hδ : 0 < min r (min (v - a) (b - v)) := lt_min hr (lt_min (by linarith) (by linarith))
    have hdiff := hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem u v hav hvb))
    let G : ℂ × ℂ → ℂ × ℂ := fun ζ => F (((u : ℂ), (v : ℂ)) + ζ)
    have h0p : ((u : ℂ), (v : ℂ)) + ((0 : ℂ), (0 : ℂ)) = ((u : ℂ), (v : ℂ)) := by ext <;> simp
    have hG_diff : DifferentiableAt ℂ G ((0 : ℂ), (0 : ℂ)) :=
      (h0p.symm ▸ hdiff).comp ((0 : ℂ), (0 : ℂ))
        ((differentiableAt_const ((u : ℂ), (v : ℂ))).add differentiableAt_id :
          DifferentiableAt ℂ (fun ζ : ℂ × ℂ => ((u : ℂ), (v : ℂ)) + ζ) ((0 : ℂ), (0 : ℂ)))
    have hG_jac : jacMat G (0, 0) = jacMat F ((u : ℂ), (v : ℂ)) := by
      have hcomp := (h0p.symm ▸ hdiff.hasFDerivAt).comp ((0 : ℂ), (0 : ℂ))
        ((hasFDerivAt_const ((u : ℂ), (v : ℂ)) ((0 : ℂ), (0 : ℂ))).add (hasFDerivAt_id _))
      have h1 : HasFDerivAt G (fderiv ℂ F ((u : ℂ), (v : ℂ))) ((0 : ℂ), (0 : ℂ)) := by
        convert hcomp using 1
        · rfl
        · ext <;> simp [h0p]
      ext r' c'; unfold jacMat; rw [h1.fderiv]
    rw [← hG_jac]
    refine jacMat_real_of_preserves_real hδ hG_diff (fun du dv _ hdv => ?_) row col
    have hv' : a < v + dv ∧ v + dv < b := by
      have h1 := hdv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := hdv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
    have heq : ((u : ℂ), (v : ℂ)) + ((du : ℂ), (dv : ℂ)) = (((u + du : ℝ) : ℂ), ((v + dv : ℝ) : ℂ)) := by
      ext <;> simp
    simpa [G, heq] using hF_real (u + du) (v + dv) hv'.1 hv'.2
  have hF1_u : ∀ u v : ℝ, a < v → v < b → HasDerivAt (fun s => F1r s v) (J 0 0 u v) u := fun u v hav hvb => by
    have hd := hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem u v hav hvb))
    have hinj : HasFDerivAt (fun s : ℂ => (s, (v : ℂ)))
        ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) (u : ℂ) :=
      (hasFDerivAt_id (𝕜 := ℂ) (u : ℂ)).prodMk (hasFDerivAt_const (v : ℂ) (u : ℂ))
    have h1 := ((hasFDerivAt_fst (𝕜 := ℂ)).comp (u : ℂ) (hd.hasFDerivAt.comp (u : ℂ) hinj)).hasDerivAt.comp_ofReal
    simpa [F1r, J, jacMat, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h1
  have hF1_v : ∀ u v : ℝ, a < v → v < b → HasDerivAt (fun s => F1r u s) (J 0 1 u v) v := fun u v hav hvb => by
    have hd := hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem u v hav hvb))
    have hinj : HasFDerivAt (fun s : ℂ => ((u : ℂ), s))
        ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) (v : ℂ) :=
      (hasFDerivAt_const (u : ℂ) (v : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (v : ℂ))
    have h1 := ((hasFDerivAt_fst (𝕜 := ℂ)).comp (v : ℂ) (hd.hasFDerivAt.comp (v : ℂ) hinj)).hasDerivAt.comp_ofReal
    simpa [F1r, J, jacMat, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt v h1
  have hα1_cont : ∀ u v : ℝ, a < v → v < b → ContinuousAt (fun p : ℝ × ℝ => α1 p.1 p.2) (u, v) := fun u v hav hvb => by
    have hF_c := (hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem u v hav hvb))).continuousAt
    have hJ_c := ((holo_partial_diff_and_symm hΩ_open hF_diff (hmem u v hav hvb)).1 0 0).continuousAt
    exact ((Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp (ContinuousAt.comp (f := toC) hF_c (htoC_cont.continuousAt (x := (u, v)))))).mul
      (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := toC) hJ_c (htoC_cont.continuousAt (x := (u, v)))))).sub continuous_snd.continuousAt
  have hα2_cont : ∀ u v : ℝ, a < v → v < b → ContinuousAt (fun p : ℝ × ℝ => α2 p.1 p.2) (u, v) := fun u v hav hvb => by
    have hF_c := (hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem u v hav hvb))).continuousAt
    have hJ_c := ((holo_partial_diff_and_symm hΩ_open hF_diff (hmem u v hav hvb)).1 0 1).continuousAt
    have hF2_c : ContinuousAt (fun p : ℝ × ℝ => (F (toC p)).2.re) (u, v) :=
      Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp (ContinuousAt.comp (f := toC) hF_c (htoC_cont.continuousAt (x := (u, v)))))
    have hJ01_c' : ContinuousAt (fun p : ℝ × ℝ => jacMat F (toC p) 0 1) (u, v) :=
      ContinuousAt.comp (g := fun q => jacMat F q 0 1) (f := toC) hJ_c (htoC_cont.continuousAt (x := (u, v)))
    have hJ01_c : ContinuousAt (fun p : ℝ × ℝ => (jacMat F (toC p) 0 1).re) (u, v) :=
      Complex.continuous_re.continuousAt.comp hJ01_c'
    exact hF2_c.mul hJ01_c
  let c : ℝ := ∫ u in (0 : ℝ)..(1 : ℝ), α1 u w₀
  let Ψ : ℝ → ℝ → ℝ := fun u v => (∫ s in (0 : ℝ)..u, (α1 s w₀ - c)) + ∫ s in w₀..v, α2 u s
  -- Differentiate `t ↦ Ψ (x t) (w t)` along the `C¹` loop `(x, w)`
  have hΨ_t : ∀ t : ℝ, HasDerivAt (fun s => Ψ (x s) (w s))
      ((α1 (x t) (w t) - c) * deriv x t + α2 (x t) (w t) * deriv w t) t := fun t => by
    have hα1_w0_cont : Continuous (fun u : ℝ => α1 u w₀ - c) := continuous_iff_continuousAt.mpr fun u =>
      (ContinuousAt.comp (f := fun s : ℝ => (s, w₀)) (hα1_cont u w₀ haw₀ hw₀b)
        (continuous_id.prodMk continuous_const).continuousAt).sub continuousAt_const
    have hΨ1 : HasDerivAt (fun s => ∫ u in (0 : ℝ)..x s, (α1 u w₀ - c)) ((α1 (x t) w₀ - c) * deriv x t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hα1_w0_cont.intervalIntegrable 0 (x t))
        hα1_w0_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hα1_w0_cont.continuousAt).comp t (hx_d t).hasDerivAt
    have hΨ2 : HasDerivAt (fun s => ∫ v in w₀..w s, α2 (x s) v)
        ((α1 (x t) (w t) - α1 (x t) w₀) * deriv x t + α2 (x t) (w t) * deriv w t) t := by
      have hA : HasDerivAt (fun s => ∫ v in w₀..w t, α2 (x s) v)
          ((α1 (x t) (w t) - α1 (x t) w₀) * deriv x t) t :=
        (holo_flux_leibniz hr haw₀ hw₀b hF_diff hF_det hF_real (x t) (w t) (hw_in t).1 (hw_in t).2).comp t (hx_d t).hasDerivAt
      have hB : HasDerivAt (fun s => ∫ v in w t..w s, α2 (x s) v) (α2 (x t) (w t) * deriv w t) t := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hw_sl : Tendsto (fun s => (s - t)⁻¹ * (w s - w t)) (𝓝[≠] t) (𝓝 (deriv w t)) := by
          have heq : slope w t = fun s => (s - t)⁻¹ * (w s - w t) := funext fun s => by rw [slope_def_field, div_eq_inv_mul]
          rw [← heq]; exact hasDerivAt_iff_tendsto_slope.mp (hw_d t).hasDerivAt
        have hrem : Tendsto (fun s => (s - t)⁻¹ * ∫ v in w t..w s, (α2 (x s) v - α2 (x t) (w t))) (𝓝[≠] t) (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hε' : 0 < ε / (|deriv w t| + 2) := by positivity
          obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp (hα2_cont (x t) (w t) (hw_in t).1 (hw_in t).2) _ hε'
          have hx_nh : ∀ᶠ s in 𝓝[≠] t, |x s - x t| < δ := by
            have h1 : ∀ᶠ s in 𝓝 t, dist (x s) (x t) < δ := (hx_d t).continuousAt.tendsto.eventually (Metric.ball_mem_nhds (x t) hδ)
            exact (h1.filter_mono nhdsWithin_le_nhds).mono fun s hs => by rwa [Real.dist_eq] at hs
          have hw_nh : ∀ᶠ s in 𝓝[≠] t, |w s - w t| < δ := by
            have h1 : ∀ᶠ s in 𝓝 t, dist (w s) (w t) < δ := (hw_d t).continuousAt.tendsto.eventually (Metric.ball_mem_nhds (w t) hδ)
            exact (h1.filter_mono nhdsWithin_le_nhds).mono fun s hs => by rwa [Real.dist_eq] at hs
          have hsl_nh : ∀ᶠ s in 𝓝[≠] t, |(s - t)⁻¹ * (w s - w t)| < |deriv w t| + 1 := by
            filter_upwards [Metric.tendsto_nhds.mp hw_sl 1 zero_lt_one] with s hs
            rw [Real.dist_eq] at hs; linarith [(abs_sub_abs_le_abs_sub _ _).trans_lt hs]
          filter_upwards [hx_nh, hw_nh, hsl_nh] with s hxs hws hsl
          rw [Real.dist_eq, sub_zero, abs_mul, abs_inv]
          have hint : ‖∫ v in w t..w s, (α2 (x s) v - α2 (x t) (w t))‖ ≤ (ε / (|deriv w t| + 2)) * |w s - w t| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
            have hvw : |v - w t| < δ := by
              have h1 : v ∈ Icc (min (w t) (w s)) (max (w t) (w s)) := uIoc_subset_uIcc hv
              rcases le_total (w t) (w s) with hle | hle
              · rw [min_eq_left hle, max_eq_right hle] at h1
                rw [abs_of_nonneg (by linarith [h1.1])]; linarith [h1.2, (abs_lt.mp hws).2]
              · rw [min_eq_right hle, max_eq_left hle] at h1
                rw [abs_of_nonpos (by linarith [h1.2])]; linarith [h1.1, (abs_lt.mp hws).1]
            have hdist : dist (x s, v) (x t, w t) < δ := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hxs hvw
            exact (hδ_bd hdist).le
          rw [Real.norm_eq_abs] at hint
          have h1 : |s - t|⁻¹ * |∫ v in w t..w s, (α2 (x s) v - α2 (x t) (w t))| ≤
              (ε / (|deriv w t| + 2)) * (|s - t|⁻¹ * |w s - w t|) := by
            have := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (abs_nonneg (s - t)))
            linarith [show |s - t|⁻¹ * (ε / (|deriv w t| + 2) * |w s - w t|) =
              ε / (|deriv w t| + 2) * (|s - t|⁻¹ * |w s - w t|) by ring]
          have h2 : |s - t|⁻¹ * |w s - w t| < |deriv w t| + 1 := by rwa [← abs_inv, ← abs_mul]
          have h3 : (ε / (|deriv w t| + 2)) * (|s - t|⁻¹ * |w s - w t|) < (ε / (|deriv w t| + 2)) * (|deriv w t| + 2) :=
            mul_lt_mul_of_pos_left (by linarith) hε'
          rw [div_mul_cancel₀ _ (by positivity)] at h3
          exact h1.trans_lt h3
        have hmain : Tendsto (fun s => (s - t)⁻¹ * (w s - w t) * α2 (x t) (w t) +
            (s - t)⁻¹ * ∫ v in w t..w s, (α2 (x s) v - α2 (x t) (w t))) (𝓝[≠] t) (𝓝 (α2 (x t) (w t) * deriv w t)) := by
          simpa [mul_comm, add_zero] using (hw_sl.mul_const (α2 (x t) (w t))).add hrem
        refine hmain.congr' ?_
        have hopen_w : ∀ᶠ s in 𝓝[≠] t, a < w s ∧ w s < b :=
          nhdsWithin_le_nhds ((hw_d t).continuousAt.preimage_mem_nhds
            (((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)).mem_nhds (hw_in t)))
        filter_upwards [hopen_w] with s hs
        have hint_a : IntervalIntegrable (fun v => α2 (x s) v) volume (w t) (w s) :=
          ContinuousOn.intervalIntegrable fun v hv =>
            ((hα2_cont (x s) v (lt_of_lt_of_le (lt_min (hw_in t).1 hs.1) hv.1)
              (lt_of_le_of_lt hv.2 (max_lt (hw_in t).2 hs.2))).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
        rw [intervalIntegral.integral_sub hint_a intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
        simp only [slope_def_field, intervalIntegral.integral_same, sub_zero, div_eq_inv_mul]; ring
      refine (hA.add hB).congr_of_eventuallyEq ?_
      have hopen_w : ∀ᶠ s in 𝓝 t, a < w s ∧ w s < b :=
        ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)).mem_nhds (hw_in t) |>
          (hw_d t).continuousAt.preimage_mem_nhds
      filter_upwards [hopen_w] with s hs
      have hint1 : IntervalIntegrable (fun v => α2 (x s) v) volume w₀ (w t) :=
        ContinuousOn.intervalIntegrable fun v hv =>
          ((hα2_cont (x s) v (lt_of_lt_of_le (lt_min haw₀ (hw_in t).1) hv.1)
            (lt_of_le_of_lt hv.2 (max_lt hw₀b (hw_in t).2))).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
      have hint2 : IntervalIntegrable (fun v => α2 (x s) v) volume (w t) (w s) :=
        ContinuousOn.intervalIntegrable fun v hv =>
          ((hα2_cont (x s) v (lt_of_lt_of_le (lt_min (hw_in t).1 hs.1) hv.1)
            (lt_of_le_of_lt hv.2 (max_lt (hw_in t).2 hs.2))).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    exact (hΨ1.add hΨ2).congr_deriv (by ring)
  -- Periodicity `Ψ (u + 1) v = Ψ u v`
  have hF1_per : ∀ u v : ℝ, a < v → v < b → F1r (u + 1) v = F1r u v + 1 := fun u v hav hvb => by
    simpa [F1r] using congrArg (fun p : ℂ × ℂ => p.1.re) (hF_per u v hav hvb)
  have hF2_per : ∀ u v : ℝ, a < v → v < b → F2r (u + 1) v = F2r u v := fun u v hav hvb => by
    simpa [F2r] using congrArg (fun p : ℂ × ℂ => p.2.re) (hF_per u v hav hvb)
  have hJ00_per : ∀ u v : ℝ, a < v → v < b → J 0 0 (u + 1) v = J 0 0 u v := fun u v hav hvb => by
    have h1 : HasDerivAt (fun s => F1r (s + 1) v) (J 0 0 (u + 1) v) u := by
      simpa [Function.comp_def] using (hF1_u (u + 1) v hav hvb).comp u ((hasDerivAt_id u).add_const 1)
    have h2 : HasDerivAt (fun s => F1r s v + 1) (J 0 0 u v) u := (hF1_u u v hav hvb).add_const 1
    have heq : (fun s => F1r (s + 1) v) = fun s => F1r s v + 1 := funext fun s => hF1_per s v hav hvb
    rw [heq] at h1; exact h1.unique h2
  have hJ01_per : ∀ u v : ℝ, a < v → v < b → J 0 1 (u + 1) v = J 0 1 u v := fun u v hav hvb => by
    have heq : (fun s => F1r (u + 1) s) =ᶠ[𝓝 v] fun s => F1r u s + 1 := by
      filter_upwards [((isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_id continuous_const)).mem_nhds ⟨hav, hvb⟩] with s hs using hF1_per u s hs.1 hs.2
    exact ((hF1_v (u + 1) v hav hvb).congr_of_eventuallyEq heq.symm).unique ((hF1_v u v hav hvb).add_const 1)
  have hΨ_per : ∀ u v, a < v → v < b → Ψ (u + 1) v = Ψ u v := fun u v hav hvb => by
    dsimp [Ψ]
    have h2 : (∫ s in w₀..v, α2 (u + 1) s) = ∫ s in w₀..v, α2 u s :=
      intervalIntegral.integral_congr fun s hs => by
        have hs' : a < s ∧ s < b := ⟨lt_of_lt_of_le (lt_min haw₀ hav) hs.1, lt_of_le_of_lt hs.2 (max_lt hw₀b hvb)⟩
        dsimp [α2]; rw [hF2_per u s hs'.1 hs'.2, hJ01_per u s hs'.1 hs'.2]
    have hα1_w0_cont : Continuous (fun s : ℝ => α1 s w₀) := continuous_iff_continuousAt.mpr fun s =>
      ContinuousAt.comp (f := fun u : ℝ => (u, w₀)) (hα1_cont s w₀ haw₀ hw₀b)
        (continuous_id.prodMk continuous_const).continuousAt
    have hc_int : (∫ s in u..(u + 1), (α1 s w₀ - c)) = 0 := by
      have hper : Function.Periodic (fun s => α1 s w₀ - c) 1 := fun s => by
        dsimp [α1]; rw [hF2_per s w₀ haw₀ hw₀b, hJ00_per s w₀ haw₀ hw₀b]
      rw [hper.intervalIntegral_add_eq u 0, zero_add,
        intervalIntegral.integral_sub (hα1_w0_cont.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]; dsimp [c]; ring
    have hi_a : IntervalIntegrable (fun s => α1 s w₀ - c) volume 0 u := (hα1_w0_cont.sub continuous_const).intervalIntegrable 0 u
    have hi_b : IntervalIntegrable (fun s => α1 s w₀ - c) volume u (u + 1) := (hα1_w0_cont.sub continuous_const).intervalIntegrable u (u + 1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b, hc_int, add_zero, h2]
  -- Chain rule for `deriv (fun s => F1r (x s) (w s)) t`
  have hF1_t : ∀ t : ℝ, deriv (fun s => F1r (x s) (w s)) t =
      J 0 0 (x t) (w t) * deriv x t + J 0 1 (x t) (w t) * deriv w t := fun t => by
    have hdF := (hF_diff.differentiableAt (hΩ_open.mem_nhds (hmem (x t) (w t) (hw_in t).1 (hw_in t).2))).hasFDerivAt.restrictScalars ℝ
    have hcurve : HasDerivAt (fun s : ℝ => ((x s : ℂ), (w s : ℂ))) ((((deriv x t : ℝ) : ℂ), ((deriv w t : ℝ) : ℂ))) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx_d t).hasDerivAt).prodMk
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hw_d t).hasDerivAt)
    have hcomp1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t (hdF.comp_hasDerivAt t hcurve))
    have hcomp : HasDerivAt (fun s => F1r (x s) (w s))
        (((fderiv ℂ F ((x t : ℂ), (w t : ℂ))) (((deriv x t : ℝ) : ℂ), ((deriv w t : ℝ) : ℂ))).1.re) t := by
      simpa [F1r, Function.comp_def] using hcomp1
    have hmat := congrArg (fun p : ℂ × ℂ => p.1.re)
      (matAppC_jacMat (F := F) (p := ((x t : ℂ), (w t : ℂ))) (((deriv x t : ℝ) : ℂ), ((deriv w t : ℝ) : ℂ)))
    have hre00 : jacMat F ((x t : ℂ), (w t : ℂ)) 0 0 = (J 0 0 (x t) (w t) : ℂ) :=
      Complex.ext rfl (by simpa using hJ_im (x t) (w t) (hw_in t).1 (hw_in t).2 0 0)
    have hre01 : jacMat F ((x t : ℂ), (w t : ℂ)) 0 1 = (J 0 1 (x t) (w t) : ℂ) :=
      Complex.ext rfl (by simpa using hJ_im (x t) (w t) (hw_in t).1 (hw_in t).2 0 1)
    rw [hcomp.deriv, ← hmat, matAppC, hre00, hre01]; simp [Complex.mul_re]
  -- Integrate `d/dt Ψ(x t, w t)` from `0` to `1`
  have hcont_x : Continuous x := hx_d.continuous
  have hcont_w : Continuous w := hw_d.continuous
  have hc1 : Continuous (fun t => α1 (x t) (w t)) := continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp (f := fun s : ℝ => (x s, w s)) (hα1_cont (x t) (w t) (hw_in t).1 (hw_in t).2)
      (hcont_x.continuousAt.prodMk hcont_w.continuousAt)
  have hc2 : Continuous (fun t => α2 (x t) (w t)) := continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp (f := fun s : ℝ => (x s, w s)) (hα2_cont (x t) (w t) (hw_in t).1 (hw_in t).2)
      (hcont_x.continuousAt.prodMk hcont_w.continuousAt)
  have hint_main : IntervalIntegrable (fun t => (α1 (x t) (w t) - c) * deriv x t + α2 (x t) (w t) * deriv w t) volume 0 1 :=
    (((hc1.sub continuous_const).mul hx_c).add (hc2.mul hw_c)).intervalIntegrable 0 1
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΨ_t t) hint_main
  have hzero : Ψ (x 1) (w 1) - Ψ (x 0) (w 0) = 0 := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, hx_per 0, hw_per 0, hΨ_per (x 0) (w 0) (hw_in 0).1 (hw_in 0).2, sub_self]
  rw [hzero] at hftc0
  have hint_F : IntervalIntegrable (fun t => F2r (x t) (w t) * deriv (fun s => F1r (x s) (w s)) t) volume 0 1 := by
    have hc_prod : Continuous (fun t => α1 (x t) (w t) * deriv x t + w t * deriv x t + α2 (x t) (w t) * deriv w t) :=
      ((hc1.mul hx_c).add (hcont_w.mul hx_c)).add (hc2.mul hw_c)
    have heq : (fun t => F2r (x t) (w t) * deriv (fun s => F1r (x s) (w s)) t) =
        fun t => α1 (x t) (w t) * deriv x t + w t * deriv x t + α2 (x t) (w t) * deriv w t := by
      funext t; rw [hF1_t t]; dsimp [α1, α2]; ring
    rw [heq]; exact hc_prod.intervalIntegrable 0 1
  have hint_wx : IntervalIntegrable (fun t => w t * deriv x t) volume 0 1 := (hcont_w.mul hx_c).intervalIntegrable 0 1
  have hint_cx : IntervalIntegrable (fun t => c * deriv x t) volume 0 1 := (continuous_const.mul hx_c).intervalIntegrable 0 1
  have heq_int : (fun t => (α1 (x t) (w t) - c) * deriv x t + α2 (x t) (w t) * deriv w t) =
      fun t => F2r (x t) (w t) * deriv (fun s => F1r (x s) (w s)) t - w t * deriv x t - c * deriv x t := by
    funext t; rw [hF1_t t]; dsimp [α1, α2]; ring
  rw [heq_int, intervalIntegral.integral_sub (hint_F.sub hint_wx) hint_cx,
    intervalIntegral.integral_sub hint_F hint_wx, intervalIntegral.integral_const_mul] at hftc0
  have hdx1 : (∫ t in (0 : ℝ)..(1 : ℝ), deriv x t) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hx_d t).hasDerivAt) (hx_c.intervalIntegrable 0 1),
      show (1 : ℝ) = 0 + 1 by norm_num, hx_per 0]; ring
  rw [hdx1, mul_one] at hftc0
  have hc_val : c = (∫ u in (0 : ℝ)..(1 : ℝ), F2r u w₀ * J 0 0 u w₀) - w₀ := by
    dsimp [c, α1]
    have hc_f : Continuous (fun u : ℝ => F2r u w₀ * J 0 0 u w₀) := continuous_iff_continuousAt.mpr fun u =>
      ((ContinuousAt.comp (f := fun s : ℝ => (s, w₀)) (hα1_cont u w₀ haw₀ hw₀b)
        (continuous_id.prodMk continuous_const).continuousAt).add continuousAt_const).congr
        (Eventually.of_forall fun s => by dsimp [α1]; ring)
    rw [intervalIntegral.integral_sub (hc_f.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

/-! ## 3. Zero flux for `kickMap`, `delayMap`, compositions, and collar rescalings -/

/-- Zero flux is preserved under composition when the intermediate image is real-valued. -/
lemma zero_flux_comp {F₁ F₂ : ℂ × ℂ → ℂ × ℂ} {x w : ℝ → ℝ}
    (h1 : (∫ t in (0 : ℝ)..(1 : ℝ), (F₁ ((x t : ℂ), (w t : ℂ))).2.re *
        deriv (fun s => (F₁ ((x s : ℂ), (w s : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), w t * deriv x t)
    (h2 : (∫ t in (0 : ℝ)..(1 : ℝ), (F₂ (((F₁ ((x t : ℂ), (w t : ℂ))).1.re : ℂ),
          ((F₁ ((x t : ℂ), (w t : ℂ))).2.re : ℂ))).2.re *
        deriv (fun s => (F₂ (((F₁ ((x s : ℂ), (w s : ℂ))).1.re : ℂ),
          ((F₁ ((x s : ℂ), (w s : ℂ))).2.re : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), (F₁ ((x t : ℂ), (w t : ℂ))).2.re *
        deriv (fun s => (F₁ ((x s : ℂ), (w s : ℂ))).1.re) t)
    (hreal : ∀ t, (F₁ ((x t : ℂ), (w t : ℂ))).1.im = 0 ∧ (F₁ ((x t : ℂ), (w t : ℂ))).2.im = 0) :
    (∫ t in (0 : ℝ)..(1 : ℝ), (F₂ (F₁ ((x t : ℂ), (w t : ℂ)))).2.re *
        deriv (fun s => (F₂ (F₁ ((x s : ℂ), (w s : ℂ)))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), w t * deriv x t := by
  have heq : ∀ t, (((F₁ ((x t : ℂ), (w t : ℂ))).1.re : ℂ), ((F₁ ((x t : ℂ), (w t : ℂ))).2.re : ℂ)) =
      F₁ ((x t : ℂ), (w t : ℂ)) := fun t =>
    Prod.ext (Complex.ext rfl (by simpa using (hreal t).1.symm)) (Complex.ext rfl (by simpa using (hreal t).2.symm))
  simp_rw [heq] at h2
  exact h2.trans h1

/-- Zero flux is preserved under affine collar rescaling `(x, z) ↦ (F₁(x, a + b z) - m, (F₂(x, a + b z) - a) / b)`. -/
lemma zero_flux_affine_rescale {F : ℂ × ℂ → ℂ × ℂ} {a b m : ℝ} (hb : b ≠ 0)
    {x z : ℝ → ℝ} (hx_d : Differentiable ℝ x) (hx_c : Continuous (deriv x))
    (hx_per : ∀ t, x (t + 1) = x t + 1)
    (hF1_d : Differentiable ℝ (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re))
    (hF1_c : Continuous (deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re)))
    (hF1_per : ∀ t, (F ((x (t + 1) : ℂ), ((a + b * z (t + 1) : ℝ) : ℂ))).1.re =
      (F ((x t : ℂ), ((a + b * z t : ℝ) : ℂ))).1.re + 1)
    (hF2_c : Continuous (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).2.re))
    (hz_c : Continuous z)
    (hflux : (∫ t in (0 : ℝ)..(1 : ℝ), (F ((x t : ℂ), ((a + b * z t : ℝ) : ℂ))).2.re *
        deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), (a + b * z t) * deriv x t) :
    let G : ℂ × ℂ → ℂ × ℂ := fun p =>
      let q := F (p.1, (a : ℂ) + (b : ℂ) * p.2)
      (q.1 - (m : ℂ), (q.2 - (a : ℂ)) / (b : ℂ))
    (∫ t in (0 : ℝ)..(1 : ℝ), (G ((x t : ℂ), (z t : ℂ))).2.re *
        deriv (fun s => (G ((x s : ℂ), (z s : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), z t * deriv x t := by
  intro G
  have hG1_re : ∀ s, (G ((x s : ℂ), (z s : ℂ))).1.re = (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re - m := fun s => by
    dsimp [G]; push_cast; simp
  have hG2_re : ∀ s, (G ((x s : ℂ), (z s : ℂ))).2.re = ((F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).2.re - a) / b := fun s => by
    dsimp [G]; simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_add, Complex.ofReal_mul]
  have hG1_der : ∀ t, deriv (fun s => (G ((x s : ℂ), (z s : ℂ))).1.re) t =
      deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t := fun t => by
    have heq : (fun s => (G ((x s : ℂ), (z s : ℂ))).1.re) = fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re - m :=
      funext hG1_re
    rw [heq]; exact ((hF1_d t).hasDerivAt.sub_const m).deriv
  simp_rw [hG2_re, hG1_der]
  have hdx1 : (∫ t in (0 : ℝ)..(1 : ℝ), deriv x t) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hx_d t).hasDerivAt) (hx_c.intervalIntegrable 0 1),
      show (1 : ℝ) = 0 + 1 by norm_num, hx_per 0]; ring
  have hdF1 : (∫ t in (0 : ℝ)..(1 : ℝ), deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hF1_d t).hasDerivAt) (hF1_c.intervalIntegrable 0 1),
      show (1 : ℝ) = 0 + 1 by norm_num, hF1_per 0]; ring
  have hi_F2 : IntervalIntegrable (fun t => (F ((x t : ℂ), ((a + b * z t : ℝ) : ℂ))).2.re *
      deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t) volume 0 1 :=
    (hF2_c.mul hF1_c).intervalIntegrable 0 1
  have hi_aF1 : IntervalIntegrable (fun t => a * deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t) volume 0 1 :=
    (continuous_const.mul hF1_c).intervalIntegrable 0 1
  have hL : (∫ t in (0 : ℝ)..(1 : ℝ), ((F ((x t : ℂ), ((a + b * z t : ℝ) : ℂ))).2.re - a) / b *
      deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t) =
      ((∫ t in (0 : ℝ)..(1 : ℝ), (F ((x t : ℂ), ((a + b * z t : ℝ) : ℂ))).2.re *
        deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t) - a) / b := by
    have heq : (fun t => ((F ((x t : ℂ), ((a + b * z t : ℝ) : ℂ))).2.re - a) / b *
        deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t) =
        fun t => b⁻¹ * ((F ((x t : ℂ), ((a + b * z t : ℝ) : ℂ))).2.re *
          deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t -
          a * deriv (fun s => (F ((x s : ℂ), ((a + b * z s : ℝ) : ℂ))).1.re) t) := by funext t; ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi_F2 hi_aF1,
      intervalIntegral.integral_const_mul, hdF1, mul_one, div_eq_inv_mul]
  have hi_ax : IntervalIntegrable (fun t => a * deriv x t) volume 0 1 := (continuous_const.mul hx_c).intervalIntegrable 0 1
  have hi_bzx : IntervalIntegrable (fun t => b * (z t * deriv x t)) volume 0 1 :=
    (continuous_const.mul (hz_c.mul hx_c)).intervalIntegrable 0 1
  have hR : (∫ t in (0 : ℝ)..(1 : ℝ), (a + b * z t) * deriv x t) =
      a + b * ∫ t in (0 : ℝ)..(1 : ℝ), z t * deriv x t := by
    have heq : (fun t => (a + b * z t) * deriv x t) = fun t => a * deriv x t + b * (z t * deriv x t) := by
      funext t; ring
    rw [heq, intervalIntegral.integral_add hi_ax hi_bzx,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hdx1, mul_one]
  rw [hL, hflux, hR]; field_simp [hb]; ring

/-- Delay shear `(x, w) ↦ (x + P(w), w)` has exact zero flux on every constant-sign `C¹` loop. -/
theorem delayMap_zero_flux {P : ℂ → ℂ} {a b : ℝ}
    (hP_diff : ∀ w : ℝ, a < w → w < b → DifferentiableAt ℂ P (w : ℂ))
    (hP_der_cont : ContinuousOn (fun w : ℝ => (deriv P (w : ℂ)).re) (Ioo a b))
    (x w : ℝ → ℝ) (hx_d : Differentiable ℝ x) (hw_d : Differentiable ℝ w)
    (hx_c : Continuous (deriv x)) (hw_c : Continuous (deriv w))
    (hw_per : ∀ t, w (t + 1) = w t) (hw_in : ∀ t, a < w t ∧ w t < b) :
    let T : ℂ × ℂ → ℂ × ℂ := fun p => (p.1 + P p.2, p.2)
    (∫ t in (0 : ℝ)..(1 : ℝ), (T ((x t : ℂ), (w t : ℂ))).2.re *
        deriv (fun s => (T ((x s : ℂ), (w s : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), w t * deriv x t := by
  intro T
  have hPr_hd : ∀ v : ℝ, a < v → v < b → HasDerivAt (fun u : ℝ => (P (u : ℂ)).re) (deriv P (v : ℂ)).re v :=
    fun v hav hvb => Complex.reCLM.hasFDerivAt.comp_hasDerivAt v (hP_diff v hav hvb).hasDerivAt.comp_ofReal
  have hT1_d : ∀ t, deriv (fun s => (T ((x s : ℂ), (w s : ℂ))).1.re) t =
      deriv x t + (deriv P (w t : ℂ)).re * deriv w t := fun t => by
    have h1 : HasDerivAt (fun s => x s + (P (w s : ℂ)).re) (deriv x t + (deriv P (w t : ℂ)).re * deriv w t) t :=
      (hx_d t).hasDerivAt.add ((hPr_hd (w t) (hw_in t).1 (hw_in t).2).comp t (hw_d t).hasDerivAt)
    have heq : (fun s => (T ((x s : ℂ), (w s : ℂ))).1.re) = fun s => x s + (P (w s : ℂ)).re := by
      funext s; simp [T]
    rw [heq]; exact h1.deriv
  have hT2_re : ∀ t, (T ((x t : ℂ), (w t : ℂ))).2.re = w t := fun t => by simp [T]
  simp_rw [hT2_re, hT1_d, mul_add]
  have hw_cont : Continuous w := hw_d.continuous
  have hP'_cont : Continuous (fun t => (deriv P (w t : ℂ)).re) :=
    hP_der_cont.comp_continuous hw_cont fun t => hw_in t
  have hi1 : IntervalIntegrable (fun t => w t * deriv x t) volume 0 1 := (hw_cont.mul hx_c).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => w t * ((deriv P (w t : ℂ)).re * deriv w t)) volume 0 1 :=
    (hw_cont.mul (hP'_cont.mul hw_c)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2]
  let Q : ℝ → ℝ := fun v => ∫ u in (w 0)..v, u * (deriv P (u : ℂ)).re
  have hQ_hd : ∀ t : ℝ, HasDerivAt (fun s => Q (w s)) (w t * ((deriv P (w t : ℂ)).re * deriv w t)) t := fun t => by
    have hsub : uIcc (w 0) (w t) ⊆ Ioo a b := fun u hu =>
      ⟨lt_of_lt_of_le (lt_min (hw_in 0).1 (hw_in t).1) hu.1, lt_of_le_of_lt hu.2 (max_lt (hw_in 0).2 (hw_in t).2)⟩
    have hc_prod : ContinuousOn (fun u : ℝ => u * (deriv P (u : ℂ)).re) (Ioo a b) :=
      continuousOn_id.mul hP_der_cont
    have hq : HasDerivAt Q (w t * (deriv P (w t : ℂ)).re) (w t) :=
      intervalIntegral.integral_hasDerivAt_right
        ((hc_prod.mono hsub).intervalIntegrable)
        (hc_prod.stronglyMeasurableAtFilter isOpen_Ioo (w t) (hw_in t))
        (hc_prod.continuousAt (isOpen_Ioo.mem_nhds (hw_in t)))
    exact (hq.comp t (hw_d t).hasDerivAt).congr_deriv (by ring)
  have hzero : (∫ t in (0 : ℝ)..(1 : ℝ), w t * ((deriv P (w t : ℂ)).re * deriv w t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hQ_hd t) hi2,
      show (1 : ℝ) = 0 + 1 by norm_num, hw_per 0, sub_self]
  rw [hzero, add_zero]

/-- Reversibility `revDiag (W (revDiag (W p))) = p` forces zero flux for `W` on any symmetric
strip `|w| < W_max`. -/
theorem kickMap_zero_flux_of_rev {W : ℂ × ℂ → ℂ × ℂ} {r W_max : ℝ}
    (hr : 0 < r) (hWmax : 0 < W_max)
    (hW_diff : DifferentiableOn ℂ W { p : ℂ × ℂ | |p.1.im| < r ∧ |p.2.im| < r ∧ -W_max < p.2.re ∧ p.2.re < W_max })
    (hW_det : ∀ x w : ℝ, |w| < W_max → (jacMat W ((x : ℂ), (w : ℂ))).det = 1)
    (hW_per : ∀ x w : ℝ, |w| < W_max → W (((x + 1 : ℝ) : ℂ), (w : ℂ)) = ((W ((x : ℂ), (w : ℂ))).1 + 1, (W ((x : ℂ), (w : ℂ))).2))
    (hW_real : ∀ x w : ℝ, |w| < W_max → (W ((x : ℂ), (w : ℂ))).1.im = 0 ∧ (W ((x : ℂ), (w : ℂ))).2.im = 0)
    (hW_zero_in : ∀ u : ℝ, |(W ((u : ℂ), (0 : ℂ))).2.re| < W_max)
    (hW_rev : ∀ u : ℝ, revDiag (W (revDiag (W ((u : ℂ), (0 : ℂ))))) = ((u : ℂ), (0 : ℂ)))
    (x w : ℝ → ℝ) (hx_d : Differentiable ℝ x) (hw_d : Differentiable ℝ w)
    (hx_c : Continuous (deriv x)) (hw_c : Continuous (deriv w))
    (hx_per : ∀ t, x (t + 1) = x t + 1) (hw_per : ∀ t, w (t + 1) = w t)
    (hw_in : ∀ t, |w t| < W_max) :
    (∫ t in (0 : ℝ)..(1 : ℝ), (W ((x t : ℂ), (w t : ℂ))).2.re *
        deriv (fun s => (W ((x s : ℂ), (w s : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), w t * deriv x t := by
  let Ω : Set (ℂ × ℂ) := { p : ℂ × ℂ | |p.1.im| < r ∧ |p.2.im| < r ∧ -W_max < p.2.re ∧ p.2.re < W_max }
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const).inter
        ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
          (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)))
  have hmem0 : ∀ u : ℝ, ((u : ℂ), (0 : ℂ)) ∈ Ω := fun u =>
    ⟨by simp [hr], by simp [hr], by simp [neg_lt_zero.mpr hWmax], by simp [hWmax]⟩
  have hflux_eq := holo_det_one_flux_eq_const hr (a := -W_max) (b := W_max) (w₀ := 0)
    (by linarith) hWmax hW_diff
    (fun u v ha hb => hW_det u v (abs_lt.mpr ⟨ha, hb⟩))
    (fun u v ha hb => hW_per u v (abs_lt.mpr ⟨ha, hb⟩))
    (fun u v ha hb => hW_real u v (abs_lt.mpr ⟨ha, hb⟩))
  let x₂ : ℝ → ℝ := fun t => -(W (((1 - t : ℝ) : ℂ), (0 : ℂ))).1.re
  let w₂ : ℝ → ℝ := fun t => (W (((1 - t : ℝ) : ℂ), (0 : ℂ))).2.re
  have hW0_hd : ∀ u : ℝ,
      HasDerivAt (fun s : ℝ => (W ((s : ℂ), (0 : ℂ))).1.re) (jacMat W ((u : ℂ), (0 : ℂ)) 0 0).re u ∧
      HasDerivAt (fun s : ℝ => (W ((s : ℂ), (0 : ℂ))).2.re) (jacMat W ((u : ℂ), (0 : ℂ)) 1 0).re u := fun u => by
    have hd := hW_diff.differentiableAt (hΩ_open.mem_nhds (hmem0 u))
    have hinj : HasFDerivAt (fun s : ℂ => (s, (0 : ℂ)))
        ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) (u : ℂ) :=
      (hasFDerivAt_id (𝕜 := ℂ) (u : ℂ)).prodMk (hasFDerivAt_const (0 : ℂ) (u : ℂ))
    have hcomp := hd.hasFDerivAt.comp (u : ℂ) hinj
    have h1 := ((hasFDerivAt_fst (𝕜 := ℂ)).comp (u : ℂ) hcomp).hasDerivAt.comp_ofReal
    have h2 := ((hasFDerivAt_snd (𝕜 := ℂ)).comp (u : ℂ) hcomp).hasDerivAt.comp_ofReal
    exact ⟨by simpa [jacMat, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h1,
      by simpa [jacMat, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h2⟩
  have hx₂_hd : ∀ t : ℝ, HasDerivAt x₂ (jacMat W (((1 - t : ℝ) : ℂ), (0 : ℂ)) 0 0).re t := fun t => by
    have h1 := ((hW0_hd (1 - t)).1.comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).neg
    exact h1.congr_deriv (by ring)
  have hw₂_hd : ∀ t : ℝ, HasDerivAt w₂ (-(jacMat W (((1 - t : ℝ) : ℂ), (0 : ℂ)) 1 0).re) t := fun t => by
    have h1 := (hW0_hd (1 - t)).2.comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    exact h1.congr_deriv (by ring)
  let toLine : ℝ → ℂ × ℂ := fun t => (((1 - t : ℝ) : ℂ), (0 : ℂ))
  have htoLine_cont : Continuous toLine :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).prodMk continuous_const
  have hx₂_c : Continuous (deriv x₂) := by
    have heq : deriv x₂ = fun t => (jacMat W (toLine t) 0 0).re := funext fun t => (hx₂_hd t).deriv
    rw [heq]; refine continuous_iff_continuousAt.mpr fun t => ?_
    have hc := ((holo_partial_diff_and_symm hΩ_open hW_diff (hmem0 (1 - t))).1 0 0).continuousAt
    exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := toLine) hc htoLine_cont.continuousAt)
  have hw₂_c : Continuous (deriv w₂) := by
    have heq : deriv w₂ = fun t => -(jacMat W (toLine t) 1 0).re := funext fun t => (hw₂_hd t).deriv
    rw [heq]; refine continuous_iff_continuousAt.mpr fun t => ?_
    have hc := ((holo_partial_diff_and_symm hΩ_open hW_diff (hmem0 (1 - t))).1 1 0).continuousAt
    exact (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := toLine) hc htoLine_cont.continuousAt)).neg
  have hx₂_per : ∀ t, x₂ (t + 1) = x₂ t + 1 := fun t => by
    have h := congrArg (fun p : ℂ × ℂ => p.1.re) (hW_per (-(t : ℝ)) 0 (by simpa using hWmax))
    have h1 : (-(t : ℝ)) + 1 = 1 - t := by ring
    have h2 : 1 - (t + 1) = -(t : ℝ) := by ring
    dsimp [x₂]; rw [h2]; rw [h1, Complex.ofReal_zero] at h; simp only [Complex.add_re, Complex.one_re] at h; linarith
  have hw₂_per : ∀ t, w₂ (t + 1) = w₂ t := fun t => by
    have h := congrArg (fun p : ℂ × ℂ => p.2.re) (hW_per (-(t : ℝ)) 0 (by simpa using hWmax))
    have h1 : (-(t : ℝ)) + 1 = 1 - t := by ring
    have h2 : 1 - (t + 1) = -(t : ℝ) := by ring
    dsimp [w₂]; rw [h2]; rw [h1, Complex.ofReal_zero] at h; exact h.symm
  have hW_γ₂ : ∀ t, W ((x₂ t : ℂ), (w₂ t : ℂ)) = (((t - 1 : ℝ) : ℂ), (0 : ℂ)) := fun t => by
    have hreal0 := hW_real (1 - t) 0 (by simpa using hWmax)
    simp only [Complex.ofReal_zero, Complex.ofReal_sub, Complex.ofReal_one] at hreal0
    have hpt : ((x₂ t : ℂ), (w₂ t : ℂ)) = revDiag (W (((1 - t : ℝ) : ℂ), (0 : ℂ))) := by
      dsimp [x₂, w₂, revDiag]
      refine Prod.ext (Complex.ext (by simp) (by simp [hreal0.1])) (Complex.ext (by simp) (by simp [hreal0.2]))
    rw [hpt]
    have h1 := congrArg revDiag (hW_rev (1 - t))
    rw [revDiag_invol] at h1; rw [h1]; dsimp [revDiag]; ext <;> simp
  have hfl2 := hflux_eq x₂ w₂ (fun t => (hx₂_hd t).differentiableAt) (fun t => (hw₂_hd t).differentiableAt)
    hx₂_c hw₂_c hx₂_per hw₂_per (fun t => abs_lt.mp (hW_zero_in (1 - t)))
  have hleft2 : (∫ t in (0 : ℝ)..(1 : ℝ), (W ((x₂ t : ℂ), (w₂ t : ℂ))).2.re *
      deriv (fun s => (W ((x₂ s : ℂ), (w₂ s : ℂ))).1.re) t) = 0 := by
    simp_rw [hW_γ₂]; simp
  have hsub2 : (∫ t in (0 : ℝ)..(1 : ℝ), w₂ t * deriv x₂ t) =
      ∫ u in (0 : ℝ)..(1 : ℝ), (W ((u : ℂ), (0 : ℂ))).2.re * (jacMat W ((u : ℂ), (0 : ℂ)) 0 0).re := by
    have heq : (fun t => w₂ t * deriv x₂ t) =
        fun t => (W (((1 - t : ℝ) : ℂ), (0 : ℂ))).2.re * (jacMat W (((1 - t : ℝ) : ℂ), (0 : ℂ)) 0 0).re :=
      funext fun t => by rw [(hx₂_hd t).deriv]
    rw [heq]
    simpa using intervalIntegral.integral_comp_sub_left
      (fun u => (W ((u : ℂ), (0 : ℂ))).2.re * (jacMat W ((u : ℂ), (0 : ℂ)) 0 0).re) (1 : ℝ) (a := 0) (b := 1)
  rw [hleft2, hsub2, zero_sub, sub_zero] at hfl2
  simp only [Complex.ofReal_zero] at hfl2
  have hc0 : (∫ u in (0 : ℝ)..(1 : ℝ), (W ((u : ℂ), (0 : ℂ))).2.re * (jacMat W ((u : ℂ), (0 : ℂ)) 0 0).re) = 0 := by
    linarith
  have hfl := hflux_eq x w hx_d hw_d hx_c hw_c hx_per hw_per (fun t => abs_lt.mp (hw_in t))
  simp only [Complex.ofReal_zero] at hfl
  rw [hc0, sub_zero] at hfl
  linarith

end SmallParameterStandardMap.ReturnGeom.R02
