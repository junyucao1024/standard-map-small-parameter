/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.ArcCharts.Crossings
public import SmallParameterStandardMap.Rigidity.R11.Step3a1a_DensityDiffAndLifts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # Preparing two transverse families of analytic arcs for bidisk interpolation -/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.ArcCharts

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-!
Choose a density point and use the two velocities as a fixed real frame. The
centers are taken in a square of radius `r ^ 2`. The disk used to represent the
arcs is much larger, of radius proportional to `r`. Thus a quadratic Taylor
remainder on the disk is comparable to the width of the square of centers.

The parameters on the two real slices are the indices of the output arrays.
They range over compact sets of length at least one. The area estimate is made
on their product, before passing to the affine image in the original plane.
-/

variable {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {R L M : ℝ}
variable {p : ℝ × ℝ} {r : ℝ}

/-- Density controls the complementary part of a small closed ball. -/
private lemma density_compl (hE : IsCompact E) (h : IsDensityPoint E p) :
    Tendsto (fun d : ℝ =>
      volume (closedBall p d \ (E ∩ closedBall p d)) / volume (closedBall p d))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  have h₀ : volume (closedBall p d) ≠ 0 := by
    rw [volume_closedBall_prod p hd.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfin := (isCompact_closedBall p d).measure_lt_top (μ := volume)
  have hsmall := ne_top_of_le_ne_top hfin.ne (measure_mono (inter_subset_right (s := E)))
  rw [measure_sdiff inter_subset_right (hE.measurableSet.inter measurableSet_closedBall).nullMeasurableSet
    hsmall, ENNReal.sub_div (fun _ _ => h₀), ENNReal.div_self h₀ hfin.ne]

namespace Frame

/-- Area cost of the inverse linear part of the chart. -/
private def invArea (A : Frame) :=
  ENNReal.ofReal |LinearMap.det (A.symm : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)|

/-- Normalize the area of a physical set by the area of an enclosing square.
The factor on the right is independent of the dilation `s`. -/
private lemma volume_preimage (A : Frame) (p : ℝ × ℝ) {s D : ℝ}
    (hs : 0 < s) (hD : 0 < D) (B : Set (ℝ × ℝ)) :
    volume ((fun q => A.point p (s • q)) ⁻¹' B) =
      A.invArea * ENNReal.ofReal ((2 * D) ^ 2) *
      (volume B / volume (closedBall p (D * s))) := by
  have heq : ((fun q => A.point p (s • q)) ⁻¹' B) =
      A ⁻¹' ((fun x : ℝ × ℝ => s • x) ⁻¹' ((fun y => p + y) ⁻¹' B)) := by
    ext q
    simp only [mem_preimage, point, map_smul]
  have hv : volume (closedBall p (D * s)) =
      ENNReal.ofReal ((2 * D) ^ 2) * ENNReal.ofReal (s ^ 2) := by
    rw [volume_closedBall_prod p (mul_pos hD hs).le, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hvol : volume (closedBall p (D * s)) ≠ 0 := by
    rw [volume_closedBall_prod p (mul_pos hD hs).le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hf := (isCompact_closedBall p (D * s)).measure_lt_top (μ := volume)
  have hscale : (ENNReal.ofReal (s ^ 2))⁻¹ * volume B =
      ENNReal.ofReal ((2 * D) ^ 2) * (volume B / volume (closedBall p (D * s))) := by
    let a := volume (closedBall p (D * s))
    have he : (ENNReal.ofReal (s ^ 2))⁻¹ * a = ENNReal.ofReal ((2 * D) ^ 2) := by
      unfold a
      rw [hv, mul_left_comm,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs)).ne'
          ENNReal.ofReal_ne_top, mul_one]
    calc
      _ = (ENNReal.ofReal (s ^ 2))⁻¹ * (a * (volume B / a)) := by
        rw [ENNReal.mul_div_cancel hvol hf.ne]
      _ = _ := by rw [← mul_assoc, he]
  letI : Module.Free ℝ ℝ := Module.Free.self ℝ
  rw [heq, Measure.addHaar_preimage_continuousLinearEquiv, Measure.addHaar_preimage_smul _ hs.ne',
    measure_preimage_add, Module.finrank_prod, Module.finrank_self, one_add_one_eq_two,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs)), ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hs),
    hscale, ← mul_assoc]
  rfl

/-- Uniformly small area loss in any fixed frame, in the square where
crossings will occur. The side lengths are proportional to `r ^ 2`. -/
theorem eventually_dense (A : Frame) (hE : IsCompact E) (h : IsDensityPoint E p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume {q : ℝ × ℝ | ‖q‖ ≤ 2 ∧ A.point p (r ^ 2 • q) ∉ E} ≤ 1 / 2048 := by
  let D := 1 + 2 * ‖A.toContinuousLinearMap‖
  have hD : 0 < D := by unfold D; positivity
  have hscale : Tendsto (fun r : ℝ => D * r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hr => mul_pos hD (sq_pos_of_pos hr)⟩
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := D)).mul (hid.pow 2)
  have ht := (density_compl hE h).comp hscale
  have hf : A.invArea * ENNReal.ofReal ((2 * D) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have ht' := ENNReal.Tendsto.const_mul ht (Or.inr hf)
  rw [mul_zero] at ht'
  filter_upwards [self_mem_nhdsWithin,
    ht'.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 / 2048 from ENNReal.div_pos one_ne_zero (by finiteness)))] with r hr hrat
  change 0 < r at hr
  let B := closedBall p (D * r ^ 2) \ (E ∩ closedBall p (D * r ^ 2))
  have hsub : {q : ℝ × ℝ | ‖q‖ ≤ 2 ∧ A.point p (r ^ 2 • q) ∉ E} ⊆
      (fun q => A.point p (r ^ 2 • q)) ⁻¹' B := by
    intro q hq
    refine ⟨?_, fun hmem => hq.2 hmem.1⟩
    change p + A (r ^ 2 • q) ∈ closedBall p (D * r ^ 2)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm]
    have hnorm : ‖A q‖ ≤ ‖A.toContinuousLinearMap‖ * ‖q‖ := A.toContinuousLinearMap.le_opNorm _
    have hle := mul_le_mul_of_nonneg_left hq.1 (norm_nonneg A.toContinuousLinearMap)
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith only [hnorm, hle]) (sq_nonneg _)
  refine (measure_mono hsub).trans ?_
  rw [A.volume_preimage p (sq_pos_of_pos hr) hD B]
  exact le_of_lt hrat

end Frame


private lemma length_unit_interval : volume (Icc (-1 : ℝ) 1) = 2 := by
  rw [Real.volume_Icc]
  norm_num

/-- A horizontal line in the unit square missing at most one unit of length. -/
private lemma exists_level {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hvol : volume S ≤ 1 / 2048) :
    ∃ c ∈ Icc (-1 : ℝ) 1, volume ((fun a => (a, c)) ⁻¹' S) ≤ 1 := by
  by_contra! h
  have hbig : 2 ≤ volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]
    calc
      (2 : ℝ≥0∞) = ∫⁻ _ in Icc (-1 : ℝ) 1, (1 : ℝ≥0∞) ∂volume := by
        rw [setLIntegral_one, length_unit_interval]
      _ ≤ ∫⁻ c in Icc (-1 : ℝ) 1, volume ((fun a => (a, c)) ⁻¹' S) ∂volume :=
        setLIntegral_mono' measurableSet_Icc (fun c hc => (h c hc).le)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hsmall : (1 : ℝ≥0∞) / 2048 < 2 := by
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    norm_num
  exact (not_lt_of_ge (hbig.trans hvol)) hsmall

/-- Take all centers in the selected slice. Closedness supplies compactness,
so there is no additional loss in the length of the index set. -/
lemma slice_of_dense {S : Set (ℝ × ℝ)} (hS : IsClosed S) (r : ℝ)
    (hd : volume {q : ℝ × ℝ | ‖q‖ ≤ 2 ∧ r ^ 2 • q ∉ S} ≤ 1 / 2048) :
    Nonempty (Slice S r) := by
  let W := {q : ℝ × ℝ | ‖q‖ ≤ 2 ∧ r ^ 2 • q ∉ S}
  have hm : MeasurableSet W := by
    have hc : Continuous (fun q : ℝ × ℝ => r ^ 2 • q) := by fun_prop
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (hc.measurable hS.measurableSet).compl
  obtain ⟨c, hc, hsmall⟩ := exists_level hm hd
  let A := Icc (-1 : ℝ) 1 ∩ (fun a => r ^ 2 • (a, c)) ⁻¹' S
  have hA : IsCompact A := isCompact_Icc.inter_right (hS.preimage (by fun_prop))
  have hsub : Icc (-1 : ℝ) 1 ⊆ A ∪ ((fun a => (a, c)) ⁻¹' W) := by
    intro a ha
    by_cases hmem : r ^ 2 • (a, c) ∈ S
    · exact Or.inl ⟨ha, hmem⟩
    · refine Or.inr ⟨?_, hmem⟩
      change ‖(a, c)‖ ≤ 2
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (max_le (abs_le.mpr ha) (abs_le.mpr hc)).trans (by norm_num)
  refine ⟨⟨A, c, abs_le.mpr hc, hA, inter_subset_left, ?_, fun _ ha => ha.2⟩⟩
  have hle := (measure_mono (μ := volume) hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hsmall))
  rw [length_unit_interval] at hle
  by_contra! hbad
  have hlt := ENNReal.add_lt_add_right ENNReal.one_ne_top hbad
  rw [one_add_one_eq_two] at hlt
  exact not_lt_of_ge hle hlt

/-- The two graph families use the same translated frame at all radii.
The statement also records the horizontal and vertical slices of the
chosen centers in that frame. -/
theorem prepare_with_frame (hE : IsCompact E) (hpos : 0 < volume E) (hΘ : Continuous Θ)
    (hR : 0 < R) (hL : 0 < L) (F G : Family E Θ R L M)
    (hdet : ∀ z ∈ E, det2 (F.vel z) (G.vel z) ≠ 0) :
    ∃ (p : ℝ × ℝ) (A : Frame) (C : ℝ), p ∈ E ∧ IsDensityPoint E p ∧
      A (0, 1) = F.vel p ∧ A (1, 0) = G.vel p ∧ 0 < C ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ P : Prepared E Θ r C M,
        (∀ q, P.T q = A.point p (r • q)) ∧
        P.G.OnSlice E P.T ∧ P.H.OnSlice E (fun q => P.T q.swap) := by
  have : NeZero (volume.restrict E) := ⟨fun he => hpos.ne' (Measure.restrict_eq_zero.mp he)⟩
  obtain ⟨p, hp, hd⟩ := ((ae_restrict_mem hE.measurableSet).and (ae_isDensityPoint E)).exists
  obtain ⟨A, hA, hA'⟩ := Frame.exists_aligned (hdet p hp)
  obtain ⟨D, hD, hflat⟩ := Family.chart_flat hR hL A hp hA
  obtain ⟨D', hD', hflat'⟩ := Family.chart_flat hR hL A.flip hp hA'
  let C := max (1 + 4 * D) (1 + 4 * D')
  have hC : 0 < C := (show 0 < 1 + 4 * D by positivity).trans_le (le_max_left _ _)
  refine ⟨p, A, C, hp, hd, hA, hA', hC, ?_⟩
  filter_upwards [hflat, hflat', A.eventually_dense hE hd, A.flip.eventually_dense hE hd]
    with r hf hg hd₁ hd₂
  obtain ⟨S⟩ := slice_of_dense (hE.isClosed.preimage (A.continuous_point p)) r hd₁
  obtain ⟨U⟩ := slice_of_dense (hE.isClosed.preimage (A.flip.continuous_point p)) r hd₂
  obtain ⟨V, hv, hv'⟩ := Family.chart_graphs hf hD (show 1 + 4 * D ≤ C from le_max_left _ _) S
  obtain ⟨W, hw, hw'⟩ := Family.chart_graphs hg hD' (show 1 + 4 * D' ≤ C from le_max_right _ _) U
  have hmiss : volume {q : ℝ × ℝ | ‖q‖ ≤ 2 ∧ A.chart p hf.pos (r • q) ∉ E} ≤ 1 / 2048 := by
    simp only [Frame.chart_dilate]
    exact hd₁
  obtain ⟨P, heq, hvP, hwP⟩ := prepared_of_graphs hE hΘ (A.chart p hf.pos)
    (A.chart_continuous p hf.pos) hf.pos hf.small hv hw hv' hw' hmiss
  refine ⟨P, fun q => ?_, ?_, ?_⟩
  · rw [heq, Frame.chart_apply]
  · rw [heq]
    exact hvP
  · rw [heq]
    exact hwP

/-- Analytic preparation of the two transverse families. -/
theorem prepare : Preparation := by
  intro E Θ R L M hE hpos hΘ hR hL F G hdet
  obtain ⟨_, _, C, _, _, _, _, hC, h⟩ := prepare_with_frame hE hpos hΘ hR hL F G hdet
  exact ⟨C, hC, h.mono fun _ hr => ⟨hr.choose⟩⟩

namespace GraphFamily

/-- The differentiability fields of a graph family give holomorphy on the
full open disk. -/
lemma g_analytic {C : ℝ} (G : GraphFamily r C M) {a : ℝ} (ha : a ∈ G.A) :
    AnalyticOnNhd ℂ (G.g a) (ball 0 2) :=
  (G.g_diff a ha).analyticOnNhd isOpen_ball

lemma u_analytic {C : ℝ} (G : GraphFamily r C M) {a : ℝ} (ha : a ∈ G.A) :
    AnalyticOnNhd ℂ (G.u a) (ball 0 2) :=
  (G.u_diff a ha).analyticOnNhd isOpen_ball

/-- The slope inequality also gives a pointwise derivative estimate. -/
lemma deriv_le {C : ℝ} (G : GraphFamily r C M) {a : ℝ} (ha : a ∈ G.A)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 2) : ‖deriv (G.g a) z‖ ≤ 1 / 4 := by
  apply norm_deriv_le_of_lip' (by norm_num)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact G.slope a ha w hw z hz

end GraphFamily

/-- In the original width variable `ℓ`, the centers of the first family are
`p + A (ℓ • (a,c))` and those of the second are `p + A (ℓ • (d,b))`. The
rescaling of the analytic graphs uses `√ℓ` in the same fixed frame. -/
theorem prepare_width (hE : IsCompact E) (hpos : 0 < volume E) (hΘ : Continuous Θ)
    (hR : 0 < R) (hL : 0 < L) (F G : Family E Θ R L M)
    (hdet : ∀ z ∈ E, det2 (F.vel z) (G.vel z) ≠ 0) :
    ∃ (p : ℝ × ℝ) (A : Frame) (C : ℝ), p ∈ E ∧ IsDensityPoint E p ∧ 0 < C ∧
      ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∃ (P : Prepared E Θ (Real.sqrt ℓ) C M) (c d : ℝ),
        |c| ≤ 1 ∧ |d| ≤ 1 ∧
        (∀ q, P.T q = p + A (Real.sqrt ℓ • q)) ∧
        (∀ a ∈ P.G.A, p + A (ℓ • (a, c)) ∈ E ∧
          P.G.g a ↑(Real.sqrt ℓ * c) = ↑(Real.sqrt ℓ * a)) ∧
        (∀ b ∈ P.H.A, p + A (ℓ • (d, b)) ∈ E ∧
          P.H.g b ↑(Real.sqrt ℓ * d) = ↑(Real.sqrt ℓ * b)) := by
  obtain ⟨p, A, C, hp, hd, _, _, hC, h⟩ := prepare_with_frame hE hpos hΘ hR hL F G hdet
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hℓ => Real.sqrt_pos.mpr hℓ⟩
    simpa using (Real.continuous_sqrt.continuousWithinAt
      (x := 0) (s := Ioi (0 : ℝ))).tendsto
  refine ⟨p, A, C, hp, hd, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsqrt.eventually h] with ℓ hℓ hP
  change 0 < ℓ at hℓ
  obtain ⟨P, hT, ⟨c, hc, hG⟩, d, hd, hH⟩ := hP
  have he (q : ℝ × ℝ) : P.T (Real.sqrt ℓ • q) = p + A (ℓ • q) := by
    rw [hT, smul_smul, Real.mul_self_sqrt hℓ.le]
    rfl
  refine ⟨P, c, d, hc, hd, hT, ?_, ?_⟩
  · intro a ha
    rw [← he]
    exact (hG a ha).symm
  · intro b hb
    rw [← he]
    exact (hH b hb).symm

end SmallParameterStandardMap.Rigidity.R11.ArcCharts
