/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units

@[expose] public section

/-!
# From separate holomorphy on a bidisk to real analyticity

Fix a circle of radius `r` inside the given disk. Work in the Banach algebra of
continuous functions on this circle. The Cauchy kernel `w ↦ (w - z)⁻¹` depends
analytically on `z` in the algebra norm, since it is the inverse of an affine
function taking values in the units.

Integration against the boundary values of `f` in the first variable defines a
bounded linear operator on this algebra. Apply it to the first Cauchy kernel,
multiply by the second kernel and integrate again. This gives a jointly analytic
function of both variables. Two applications of the one-variable Cauchy formula
identify it with `f` on the smaller open bidisk.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open Metric Set Filter Topology
open scoped Classical Real

namespace JointAnalytic

variable {r R M : ℝ}

/-- The contour used in each of the two Cauchy formulas. -/
private abbrev Boundary (r : ℝ) := ↥(sphere (0 : ℂ) r)

/-- The norm on the contour algebra is the supremum norm. -/
private abbrev Contour (r : ℝ) := C(Boundary r, ℂ)

private lemma norm_boundary (w : Boundary r) : ‖(w : ℂ)‖ = r := by
  simpa only [mem_sphere, dist_zero_right] using w.property

/-! ## Normalized integration as a bounded linear functional -/

/-- The circle integral API expects a function on the ambient plane.
Only the values on the contour will be used. -/
private def extend (g : Contour r) (w : ℂ) : ℂ :=
  if hw : w ∈ sphere (0 : ℂ) r then g ⟨w, hw⟩ else 0

private lemma extend_apply (g : Contour r) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) r) :
    extend g w = g ⟨w, hw⟩ :=
  dite_eq_left hw

private lemma extend_add (g h : Contour r) :
    extend (g + h) = fun w => extend g w + extend h w := by
  funext w
  by_cases hw : w ∈ sphere (0 : ℂ) r
  · rw [extend_apply _ hw, extend_apply _ hw, extend_apply _ hw]
    rfl
  · simp only [extend, hw, ↓reduceDIte, add_zero]

private lemma extend_smul (a : ℂ) (g : Contour r) :
    extend (a • g) = fun w => a • extend g w := by
  funext w
  by_cases hw : w ∈ sphere (0 : ℂ) r
  · rw [extend_apply _ hw, extend_apply _ hw]
    rfl
  · simp only [extend, hw, ↓reduceDIte, smul_zero]

private lemma circleIntegrable_extend (hr : 0 ≤ r) (g : Contour r) :
    CircleIntegrable (extend g) 0 r := by
  apply ContinuousOn.circleIntegrable hr
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (sphere (0 : ℂ) r).domRestrict (extend g) = g :=
    funext fun w => extend_apply g w.property
  rw [heq]
  exact g.continuous

/-- Circle integration with the factor `1 / (2πi)` included. -/
private def integralLinear (hr : 0 ≤ r) : Contour r →ₗ[ℂ] ℂ where
  toFun g := (2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), extend g w
  map_add' g h := by
    rw [extend_add, circleIntegral.integral_add (circleIntegrable_extend hr g)
      (circleIntegrable_extend hr h), smul_add]
  map_smul' a g := by
    rw [extend_smul, circleIntegral.integral_smul, RingHom.id_apply, smul_comm]

private lemma integral_bound (hr : 0 ≤ r) (g : Contour r) :
    ‖integralLinear hr g‖ ≤ r * ‖g‖ := by
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr ?_
  intro w hw
  rw [extend_apply g hw]
  exact g.norm_coe_le_norm _

private def integral (hr : 0 ≤ r) : Contour r →L[ℂ] ℂ :=
  (integralLinear hr).mkContinuous r (integral_bound hr)

/-- One can use any ambient integrand with the given boundary values. -/
private lemma integral_eq (hr : 0 ≤ r) {g : Contour r} {f : ℂ → ℂ}
    (hf : ∀ w : Boundary r, g w = f w) :
    integral hr g = (2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), f w := by
  change (2 * π * Complex.I : ℂ)⁻¹ • (∮ w in C(0, r), extend g w) = _
  refine congrArg ((2 * π * Complex.I : ℂ)⁻¹ • ·) (circleIntegral.integral_congr hr ?_)
  intro w hw
  exact (extend_apply g hw).trans (hf ⟨w, hw⟩)

/-! ## Analytic dependence of the Cauchy kernel in the supremum norm -/

/-- The denominator in the contour algebra has affine dependence on `z`. -/
private def denominator (r : ℝ) (z : ℂ) : Contour r :=
  (⟨Subtype.val, continuous_subtypeVal⟩ : Contour r) - z • (1 : Contour r)

private lemma denominator_apply (z : ℂ) (w : Boundary r) :
    denominator r z w = (w : ℂ) - z := by
  rw [denominator, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one]
  rfl

private lemma denominator_unit {z : ℂ} (hz : ‖z‖ < r) :
    IsUnit (denominator r z) := by
  apply (denominator r z).isUnit_iff_forall_ne_zero.mpr
  intro w
  rw [denominator_apply]
  exact sub_ne_zero.mpr fun h => hz.ne ((congrArg norm h).symm.trans (norm_boundary w))

/-- Inversion is taken in the algebra of continuous functions on the contour. -/
private def kernel (r : ℝ) (z : ℂ) : Contour r := Ring.inverse (denominator r z)

private lemma kernel_apply {z : ℂ} (hz : ‖z‖ < r) (w : Boundary r) :
    kernel r z w = ((w : ℂ) - z)⁻¹ := by
  have h := congrArg (fun g : Contour r => g w)
    (Ring.mul_inverse_cancel _ (denominator_unit hz))
  change denominator r z w * kernel r z w = 1 at h
  rw [denominator_apply] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

private lemma analyticAt_kernel {z : ℂ} (hz : ‖z‖ < r) :
    AnalyticAt ℂ (kernel r) z := by
  have hden : AnalyticAt ℂ (denominator r) z :=
    analyticAt_const.sub (analyticAt_id.fun_smul analyticAt_const)
  exact (analyticOnNhd_inverse (𝕜 := ℂ) _ (denominator_unit hz)).comp hden

/-- Cauchy's integral formula expressed using the kernel in the contour algebra. -/
private lemma reproduce (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ < r)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (closedBall 0 r))
    {g : Contour r} (hg : ∀ w : Boundary r, g w = f w) :
    integral hr (kernel r z * g) = f z := by
  have hc : DiffContOnCl ℂ f (ball 0 r) :=
    (hd.mono closure_ball_subset_closedBall).diffContOnCl
  have hm : z ∈ ball (0 : ℂ) r := by rwa [mem_ball, dist_zero_right]
  refine (integral_eq hr (f := fun w => (w - z)⁻¹ • f w) ?_).trans
    (hc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hm)
  intro w
  rw [ContinuousMap.mul_apply, kernel_apply hz, hg, smul_eq_mul]

/-! ## A bounded operator from the boundary values on two circles

For each fixed second coordinate `v`, multiply the first-variable slice by a
weight `k` and integrate in the first variable. The result is continuous in `v`
because the slices depend continuously on `v` in the supremum norm. -/

private def integrateSlices (hr : 0 ≤ r) (F : C(Boundary r, Contour r))
    (k : Contour r) : Contour r where
  toFun v := integral hr (k * F v)
  continuous_toFun := (integral hr).continuous.comp (continuous_const.mul F.continuous)

private def slicesLinear (hr : 0 ≤ r) (F : C(Boundary r, Contour r)) :
    Contour r →ₗ[ℂ] Contour r where
  toFun := integrateSlices hr F
  map_add' k l := by
    apply ContinuousMap.ext
    intro v
    change integral hr ((k + l) * F v) = integral hr (k * F v) + integral hr (l * F v)
    rw [add_mul, map_add]
  map_smul' a k := by
    apply ContinuousMap.ext
    intro v
    change integral hr ((a • k) * F v) = a • integral hr (k * F v)
    rw [smul_mul_assoc, map_smul]

/-- The contour functional has norm at most `r`. A uniform bound on all slices
thus gives a single operator bound, independent of the second coordinate. -/
private lemma slices_bound (hr : 0 ≤ r) (F : C(Boundary r, Contour r))
    (hM : 0 ≤ M) (hF : ∀ v, ‖F v‖ ≤ M) (k : Contour r) :
    ‖slicesLinear hr F k‖ ≤ r * M * ‖k‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hr hM) (norm_nonneg _))).mpr ?_
  intro v
  change ‖integralLinear hr (k * F v)‖ ≤ _
  calc
    ‖integralLinear hr (k * F v)‖ ≤ r * ‖k * F v‖ := integral_bound hr _
    _ ≤ r * (‖k‖ * ‖F v‖) := mul_le_mul_of_nonneg_left (norm_mul_le k (F v)) hr
    _ ≤ r * (‖k‖ * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF v) (norm_nonneg k)) hr
    _ = r * M * ‖k‖ := by rw [mul_comm ‖k‖, mul_assoc]

private def slicesOperator (hr : 0 ≤ r) (F : C(Boundary r, Contour r))
    (hM : 0 ≤ M) (hF : ∀ v, ‖F v‖ ≤ M) :
    Contour r →L[ℂ] Contour r :=
  (slicesLinear hr F).mkContinuous (r * M) (slices_bound hr F hM hF)

private lemma slicesOperator_apply (hr : 0 ≤ r) (F : C(Boundary r, Contour r))
    (hM : 0 ≤ M) (hF : ∀ v, ‖F v‖ ≤ M) (k : Contour r) (v : Boundary r) :
    slicesOperator hr F hM hF k v = integral hr (k * F v) := rfl

/-! ## The joint analytic expression -/

/-- In the product norm a ball is a bidisk with the same radius in both variables. -/
private lemma mem_bidisk {z : ℂ × ℂ} :
    z ∈ ball (0 : ℂ × ℂ) r ↔ ‖z.1‖ < r ∧ ‖z.2‖ < r := by
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]

/-- The operator can be kept fixed while both poles of the kernels vary. -/
private def extension (hr : 0 ≤ r) (T : Contour r →L[ℂ] Contour r) (z : ℂ × ℂ) : ℂ :=
  integral hr (kernel r z.2 * T (kernel r z.1))

private lemma analytic_extension (hr : 0 ≤ r) (T : Contour r →L[ℂ] Contour r) :
    AnalyticOnNhd ℂ (extension hr T) (ball (0 : ℂ × ℂ) r) := by
  intro z hz
  obtain ⟨hx, hy⟩ := mem_bidisk.mp hz
  have hkx : AnalyticAt ℂ (fun p : ℂ × ℂ => kernel r p.1) z :=
    (analyticAt_kernel hx).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z)
  have hky : AnalyticAt ℂ (fun p : ℂ × ℂ => kernel r p.2) z :=
    (analyticAt_kernel hy).comp ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z)
  have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => T (kernel r p.1)) z :=
    (T.analyticAt _).comp hkx
  exact ((integral hr).analyticAt _).comp (hky.fun_mul hs)

/-! ## Restricting the given function to a smaller pair of circles -/

variable {f : ℂ × ℂ → ℂ}

private lemma boundary_lt (hrR : r < R) (w : Boundary r) : ‖(w : ℂ)‖ < R :=
  (norm_boundary w).trans_lt hrR

private lemma boundary_pair_mem (hrR : r < R) (u v : Boundary r) :
    ((u : ℂ), (v : ℂ)) ∈ ball (0 : ℂ × ℂ) R :=
  mem_bidisk.mpr ⟨boundary_lt hrR u, boundary_lt hrR v⟩

/-- Put the second variable first so that `curry` yields the family of
first-variable slices as a continuous map into the contour algebra. -/
private def boundarySections (hrR : r < R) (hcont : ContinuousOn f (ball 0 R)) :
    C(Boundary r, Contour r) :=
  let ι : Boundary r × Boundary r → ℂ × ℂ := fun p => (p.2, p.1)
  have hι : Continuous ι := (continuous_subtypeVal.comp continuous_snd).prodMk
    (continuous_subtypeVal.comp continuous_fst)
  let F : C(Boundary r × Boundary r, ℂ) :=
    ⟨f ∘ ι, hcont.comp_continuous hι (fun p => boundary_pair_mem hrR p.2 p.1)⟩
  F.curry

private lemma boundarySections_apply (hrR : r < R) (hcont : ContinuousOn f (ball 0 R))
    (v u : Boundary r) : boundarySections hrR hcont v u = f (u, v) := rfl

private lemma boundarySections_bound (hrR : r < R) (hcont : ContinuousOn f (ball 0 R))
    (hM : 0 ≤ M) (hbd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖f z‖ ≤ M) (v : Boundary r) :
    ‖boundarySections hrR hcont v‖ ≤ M := by
  refine (ContinuousMap.norm_le _ hM).mpr fun u => ?_
  rw [boundarySections_apply]
  exact hbd _ (boundary_pair_mem hrR u v)

/-- After applying the first kernel we recover an entire boundary trace
`v ↦ f (x, v)` on the second circle. -/
private lemma recover_first (hr : 0 ≤ r) (hrR : r < R)
    (hcont : ContinuousOn f (ball 0 R))
    (hx : ∀ y : ℂ, ‖y‖ < R → DifferentiableOn ℂ (fun x => f (x, y)) (ball 0 R))
    (hM : 0 ≤ M) (hF : ∀ v, ‖boundarySections hrR hcont v‖ ≤ M)
    {x : ℂ} (hxr : ‖x‖ < r) (v : Boundary r) :
    slicesOperator hr (boundarySections hrR hcont) hM hF (kernel r x) v = f (x, v) := by
  rw [slicesOperator_apply]
  have hd : DifferentiableOn ℂ (fun u => f (u, v)) (closedBall 0 r) :=
    (hx v (boundary_lt hrR v)).mono (closedBall_subset_ball hrR)
  exact reproduce hr hxr hd (boundarySections_apply hrR hcont v)

/-- The second Cauchy formula recovers `f` throughout the smaller bidisk. -/
private lemma extension_eqOn (hr : 0 ≤ r) (hrR : r < R)
    (hcont : ContinuousOn f (ball 0 R))
    (hx : ∀ y : ℂ, ‖y‖ < R → DifferentiableOn ℂ (fun x => f (x, y)) (ball 0 R))
    (hy : ∀ x : ℂ, ‖x‖ < R → DifferentiableOn ℂ (fun y => f (x, y)) (ball 0 R))
    (hM : 0 ≤ M) (hF : ∀ v, ‖boundarySections hrR hcont v‖ ≤ M) :
    EqOn (extension hr (slicesOperator hr (boundarySections hrR hcont) hM hF)) f
      (ball (0 : ℂ × ℂ) r) := by
  intro z hz
  obtain ⟨hxr, hyr⟩ := mem_bidisk.mp hz
  have hd : DifferentiableOn ℂ (fun v => f (z.1, v)) (closedBall 0 r) :=
    (hy z.1 (hxr.trans hrR)).mono (closedBall_subset_ball hrR)
  exact reproduce hr hyr hd (recover_first hr hrR hcont hx hM hF hxr)

private lemma analytic_inner (hr : 0 ≤ r) (hrR : r < R) (hM : 0 ≤ M)
    (hbd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖f z‖ ≤ M) (hcont : ContinuousOn f (ball 0 R))
    (hx : ∀ y : ℂ, ‖y‖ < R → DifferentiableOn ℂ (fun x => f (x, y)) (ball 0 R))
    (hy : ∀ x : ℂ, ‖x‖ < R → DifferentiableOn ℂ (fun y => f (x, y)) (ball 0 R)) :
    AnalyticOnNhd ℂ f (ball 0 r) := by
  have hF := boundarySections_bound hrR hcont hM hbd
  have heq := extension_eqOn hr hrR hcont hx hy hM hF
  exact (analyticOnNhd_congr isOpen_ball heq).mp (analytic_extension hr _)

end JointAnalytic

/-! ## Joint analyticity and restriction to real inputs -/

/-- Bounded continuous functions that are holomorphic on every horizontal
and vertical slice are jointly complex analytic on the entire open bidisk. -/
theorem analyticOnNhd_complex_of_bidisk {R M : ℝ} {f : ℂ × ℂ → ℂ}
    (hR : 0 < R)
    (hbd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖f z‖ ≤ M)
    (hcont : ContinuousOn f (ball 0 R))
    (hx : ∀ y : ℂ, ‖y‖ < R → DifferentiableOn ℂ (fun x => f (x, y)) (ball 0 R))
    (hy : ∀ x : ℂ, ‖x‖ < R → DifferentiableOn ℂ (fun y => f (x, y)) (ball 0 R)) :
    AnalyticOnNhd ℂ f (ball 0 R) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbd 0 (mem_ball_self hR))
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  obtain ⟨r, hzr, hrR⟩ := exists_between hz
  have hr := (norm_nonneg z).trans hzr.le
  have hsmall : z ∈ ball (0 : ℂ × ℂ) r := by rwa [mem_ball, dist_zero_right]
  exact JointAnalytic.analytic_inner hr hrR hM hbd hcont hx hy z hsmall

namespace JointAnalytic

/-- The componentwise real inclusion preserves the product norm. -/
private def realPlane : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma norm_realPlane (z : ℝ × ℝ) : ‖realPlane z‖ = ‖z‖ := by
  change ‖((z.1 : ℂ), (z.2 : ℂ))‖ = ‖z‖
  simp only [Prod.norm_def, Complex.norm_real]

/-- Restrict scalars, precompose with the real plane, and take the real part. -/
lemma real_part {R : ℝ} {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 R)) :
    AnalyticOnNhd ℝ (fun z : ℝ × ℝ => (f (z.1, z.2)).re) (ball 0 R) := by
  intro z hz
  have hmem : realPlane z ∈ ball (0 : ℂ × ℂ) R := by
    rwa [mem_ball, dist_zero_right, norm_realPlane, ← dist_zero_right, ← mem_ball]
  have ht : AnalyticAt ℝ (fun w => f (realPlane w)) z :=
    (hf _ hmem).restrictScalars.comp (realPlane.analyticAt z)
  exact (Complex.reCLM.analyticAt _).comp ht

end JointAnalytic

/-- Real analyticity of the real part of a separately holomorphic, continuous,
bounded scalar function on the bidisk. The radius is unchanged. -/
theorem analyticOnNhd_real_of_bidisk {R M : ℝ} {f : ℂ × ℂ → ℂ}
    (hR : 0 < R)
    (hbd : ∀ z ∈ Metric.ball (0 : ℂ × ℂ) R, ‖f z‖ ≤ M)
    (hcont : ContinuousOn f (Metric.ball 0 R))
    (hx : ∀ y : ℂ, ‖y‖ < R → DifferentiableOn ℂ (fun x => f (x, y)) (Metric.ball 0 R))
    (hy : ∀ x : ℂ, ‖x‖ < R → DifferentiableOn ℂ (fun y => f (x, y)) (Metric.ball 0 R)) :
    AnalyticOnNhd ℝ (fun z : ℝ × ℝ => (f (z.1, z.2)).re) (Metric.ball 0 R) :=
  JointAnalytic.real_part (analyticOnNhd_complex_of_bidisk hR hbd hcont hx hy)

/-- The two-component version applies directly to a pair of interpolated coordinates. -/
theorem analyticOnNhd_real_of_bidisk_C2 {R M : ℝ} {f : ℂ × ℂ → ℂ × ℂ}
    (hR : 0 < R)
    (hbd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖f z‖ ≤ M)
    (hcont : ContinuousOn f (ball 0 R))
    (hx : ∀ y : ℂ, ‖y‖ < R → DifferentiableOn ℂ (fun x => f (x, y)) (ball 0 R))
    (hy : ∀ x : ℂ, ‖x‖ < R → DifferentiableOn ℂ (fun y => f (x, y)) (ball 0 R)) :
    AnalyticOnNhd ℝ (fun z : ℝ × ℝ => ((f (z.1, z.2)).1.re, (f (z.1, z.2)).2.re))
      (ball 0 R) := by
  have hfst : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖(f z).1‖ ≤ M := by
    intro z hz
    exact (norm_fst_le (f z)).trans (hbd z hz)
  have hsnd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖(f z).2‖ ≤ M := by
    intro z hz
    exact (norm_snd_le (f z)).trans (hbd z hz)
  have h₁ := analyticOnNhd_real_of_bidisk (f := fun z => (f z).1)
    hR hfst hcont.fst (fun y h => (hx y h).fst) (fun x h => (hy x h).fst)
  have h₂ := analyticOnNhd_real_of_bidisk (f := fun z => (f z).2)
    hR hsnd hcont.snd (fun y h => (hx y h).snd) (fun x h => (hy x h).snd)
  exact fun z hz => (h₁ z hz).prod (h₂ z hz)

end SmallParameterStandardMap.Rigidity.R11
