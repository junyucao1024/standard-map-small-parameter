module

public import SmallParameterStandardMap.Convergence.R27.Step0_CurveData

@[expose] public section

namespace SmallParameterStandardMap

open MeasureTheory Filter Topology Set Metric Polynomial ProbabilityTheory
open scoped ENNReal BigOperators Matrix NNReal

namespace R27

/-! ### Sub-step 3.2b-2: Approximate derivative combinators, uniform past-regularity bin M-test,
analytic `V^*` forward series, and `variable_scale_rigidity_test` (`R27` Proof L74–102) -/

/-- Ordinary differentiability at `x` implies approximate differentiability at `x`. -/
lemma HasDerivAt.hasApproxDerivAt_of_real {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) :
    HasApproxDerivAt f d x := by
  intro ε hε
  have hsmall : ∀ᶠ s in 𝓝 x, |f s - f x - d * (s - x)| ≤ ε * |s - x| := by
    filter_upwards [hf.isLittleO.bound hε] with s hs
    simpa [Real.norm_eq_abs, mul_comm] using hs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hsmall
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hδ_pos))]
    with r (hr : 0 < r) hr_lt
  have hempty : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d * (t - x)| } = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun t ht => ?_
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1.1, ht.1.2]
    exact not_lt_of_ge (hδ hdist) ht.2
  rw [hempty, measure_empty, ENNReal.toReal_zero, zero_div]

lemma HasApproxDerivAt.hasApproxLinearExpAt {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasApproxDerivAt f d x) : HasApproxLinearExpAt f x :=
  ⟨f x, d, hf⟩

lemma HasApproxDerivAt.add_fn {f g : ℝ → ℝ} {df dg x : ℝ}
    (hf : HasApproxDerivAt f df x) (hg : HasApproxDerivAt g dg x) :
    HasApproxDerivAt (fun t => f t + g t) (df + dg) x := by
  intro ε hε
  have hsum := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    let Bf := { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |f t - f x - df * (t - x)| }
    let Bg := { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |g t - g x - dg * (t - x)| }
    have hfin_f : volume Bf ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1)
    have hfin_g : volume Bg ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1)
    rw [← add_div, ← ENNReal.toReal_add hfin_f hfin_g]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_g⟩) ?_
    refine (measure_mono fun t ht => ?_).trans (measure_union_le Bf Bg)
    by_contra hnot
    have hnf : |f t - f x - df * (t - x)| ≤ (ε / 2) * |t - x| :=
      not_lt.mp fun h => hnot (Or.inl ⟨ht.1, h⟩)
    have hng : |g t - g x - dg * (t - x)| ≤ (ε / 2) * |t - x| :=
      not_lt.mp fun h => hnot (Or.inr ⟨ht.1, h⟩)
    have htri : |(f t + g t) - (f x + g x) - (df + dg) * (t - x)| ≤ ε * |t - x| := by
      calc |(f t + g t) - (f x + g x) - (df + dg) * (t - x)|
          = |(f t - f x - df * (t - x)) + (g t - g x - dg * (t - x))| := by ring_nf
        _ ≤ |f t - f x - df * (t - x)| + |g t - g x - dg * (t - x)| := abs_add_le _ _
        _ ≤ (ε / 2) * |t - x| + (ε / 2) * |t - x| := add_le_add hnf hng
        _ = ε * |t - x| := by ring
    exact not_lt_of_ge htri ht.2

lemma HasApproxDerivAt.const_mul_fn {f : ℝ → ℝ} {df x : ℝ} (c : ℝ)
    (hf : HasApproxDerivAt f df x) :
    HasApproxDerivAt (fun t => c * f t) (c * df) x := by
  by_cases hc : c = 0
  · subst hc
    simpa [zero_mul] using
      HasDerivAt.hasApproxDerivAt_of_real (hasDerivAt_const x (0 : ℝ))
  · intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine squeeze_zero' ?_ ?_ (hf (ε / |c|) (div_pos hε hc_pos))
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_nonneg ENNReal.toReal_nonneg (by linarith)
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono fun _ h => h.1))
        (measure_mono fun t ht => ⟨ht.1, ?_⟩)
      have h1 : c * f t - c * f x - c * df * (t - x) = c * (f t - f x - df * (t - x)) := by ring
      have h2 := ht.2
      rw [h1, abs_mul] at h2
      have h3 := (div_lt_iff₀' hc_pos).mpr h2
      rwa [div_mul_eq_mul_div]

lemma HasApproxDerivAt.sub_fn {f g : ℝ → ℝ} {df dg x : ℝ}
    (hf : HasApproxDerivAt f df x) (hg : HasApproxDerivAt g dg x) :
    HasApproxDerivAt (fun t => f t - g t) (df - dg) x := by
  have h := HasApproxDerivAt.add_fn hf (HasApproxDerivAt.const_mul_fn (-1) hg)
  simpa only [sub_eq_add_neg, neg_one_mul] using h

lemma HasApproxDerivAt.mul_fn {f g : ℝ → ℝ} {df dg x : ℝ}
    (hf : HasApproxDerivAt f df x) (hg : HasApproxDerivAt g dg x) :
    HasApproxDerivAt (fun t => f t * g t) (df * g x + f x * dg) x := by
  intro ε hε
  let D_fg : ℝ := |g x| + |f x| + 1
  have hD_pos : 0 < D_fg := by dsimp [D_fg]; positivity
  let η : ℝ := min 1 (ε / (3 * D_fg))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_D : η * D_fg ≤ ε / 3 := by
    calc η * D_fg ≤ (ε / (3 * D_fg)) * D_fg :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le
      _ = ε / 3 := by field_simp [hD_pos.ne']
  let M : ℝ := (|df| + 1) * (|dg| + 1)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hsum := (hf η hη_pos).add (hg η hη_pos)
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos hε (by positivity : 0 < 3 * M)))]
      with r (hr : 0 < r) hr_lt
    let Bf := { t ∈ Icc (x - r) (x + r) | η * |t - x| < |f t - f x - df * (t - x)| }
    let Bg := { t ∈ Icc (x - r) (x + r) | η * |t - x| < |g t - g x - dg * (t - x)| }
    have hfin_f : volume Bf ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1)
    have hfin_g : volume Bg ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1)
    rw [← add_div, ← ENNReal.toReal_add hfin_f hfin_g]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_g⟩) ?_
    refine (measure_mono fun t ht => ?_).trans (measure_union_le Bf Bg)
    by_contra hnot
    have hnf : |f t - f x - df * (t - x)| ≤ η * |t - x| :=
      not_lt.mp fun h => hnot (Or.inl ⟨ht.1, h⟩)
    have hng : |g t - g x - dg * (t - x)| ≤ η * |t - x| :=
      not_lt.mp fun h => hnot (Or.inr ⟨ht.1, h⟩)
    have htr_le : |t - x| ≤ r := by
      rw [abs_le]; constructor <;> linarith [ht.1.1, ht.1.2]
    have hdf_le : |f t - f x| ≤ (|df| + 1) * |t - x| := by
      calc |f t - f x| = |(f t - f x - df * (t - x)) + df * (t - x)| := by ring_nf
        _ ≤ |f t - f x - df * (t - x)| + |df * (t - x)| := abs_add_le _ _
        _ ≤ η * |t - x| + |df| * |t - x| := by rw [abs_mul]; linarith
        _ ≤ 1 * |t - x| + |df| * |t - x| :=
            add_le_add (mul_le_mul_of_nonneg_right hη_le1 (abs_nonneg _)) le_rfl
        _ = (|df| + 1) * |t - x| := by ring
    have hdg_le : |g t - g x| ≤ (|dg| + 1) * |t - x| := by
      calc |g t - g x| = |(g t - g x - dg * (t - x)) + dg * (t - x)| := by ring_nf
        _ ≤ |g t - g x - dg * (t - x)| + |dg * (t - x)| := abs_add_le _ _
        _ ≤ η * |t - x| + |dg| * |t - x| := by rw [abs_mul]; linarith
        _ ≤ 1 * |t - x| + |dg| * |t - x| :=
            add_le_add (mul_le_mul_of_nonneg_right hη_le1 (abs_nonneg _)) le_rfl
        _ = (|dg| + 1) * |t - x| := by ring
    have hMr : M * r ≤ ε / 3 := by
      have hm := (lt_div_iff₀ (by positivity : 0 < 3 * M)).mp hr_lt
      linarith
    have hprod_le : |(f t - f x) * (g t - g x)| ≤ (ε / 3) * |t - x| := by
      rw [abs_mul]
      calc |f t - f x| * |g t - g x|
          ≤ ((|df| + 1) * |t - x|) * ((|dg| + 1) * |t - x|) :=
            mul_le_mul hdf_le hdg_le (abs_nonneg _) (by positivity)
        _ = (M * |t - x|) * |t - x| := by dsimp [M]; ring
        _ ≤ (M * r) * |t - x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr_le hM_pos.le) (abs_nonneg _)
        _ ≤ (ε / 3) * |t - x| := mul_le_mul_of_nonneg_right hMr (abs_nonneg _)
    have h1_le : |(f t - f x - df * (t - x)) * g x| ≤ (ε / 3) * |t - x| := by
      rw [abs_mul]
      have hgD : |g x| ≤ D_fg := by dsimp [D_fg]; linarith [abs_nonneg (f x)]
      calc |f t - f x - df * (t - x)| * |g x|
          ≤ (η * |t - x|) * D_fg :=
            mul_le_mul hnf hgD (abs_nonneg _) (mul_nonneg hη_pos.le (abs_nonneg _))
        _ = (η * D_fg) * |t - x| := by ring
        _ ≤ (ε / 3) * |t - x| := mul_le_mul_of_nonneg_right hη_D (abs_nonneg _)
    have h2_le : |f x * (g t - g x - dg * (t - x))| ≤ (ε / 3) * |t - x| := by
      rw [abs_mul]
      have hfD : |f x| ≤ D_fg := by dsimp [D_fg]; linarith [abs_nonneg (g x)]
      calc |f x| * |g t - g x - dg * (t - x)|
          ≤ D_fg * (η * |t - x|) :=
            mul_le_mul hfD hng (abs_nonneg _) hD_pos.le
        _ = (η * D_fg) * |t - x| := by ring
        _ ≤ (ε / 3) * |t - x| := mul_le_mul_of_nonneg_right hη_D (abs_nonneg _)
    have htot : |f t * g t - f x * g x - (df * g x + f x * dg) * (t - x)| ≤ ε * |t - x| := by
      calc |f t * g t - f x * g x - (df * g x + f x * dg) * (t - x)|
          = |((f t - f x - df * (t - x)) * g x + f x * (g t - g x - dg * (t - x))) +
              (f t - f x) * (g t - g x)| := by ring_nf
        _ ≤ |(f t - f x - df * (t - x)) * g x + f x * (g t - g x - dg * (t - x))| +
              |(f t - f x) * (g t - g x)| := abs_add_le _ _
        _ ≤ |((f t - f x - df * (t - x)) * g x)| + |f x * (g t - g x - dg * (t - x))| +
              |(f t - f x) * (g t - g x)| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (ε / 3) * |t - x| + (ε / 3) * |t - x| + (ε / 3) * |t - x| :=
            add_le_add (add_le_add h1_le h2_le) hprod_le
        _ = ε * |t - x| := by ring
    exact not_lt_of_ge htot ht.2

lemma HasApproxLinearExpAt.add_fn {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasApproxLinearExpAt f x) (hg : HasApproxLinearExpAt g x) :
    HasApproxLinearExpAt (fun t => f t + g t) x := by
  rcases hf with ⟨c₀, c₁, hf'⟩
  rcases hg with ⟨d₀, d₁, hg'⟩
  refine ⟨c₀ + d₀, c₁ + d₁, fun ε hε => ?_⟩
  have hsum := (hf' (ε / 2) (half_pos hε)).add (hg' (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    let Bf := { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |f t - c₀ - c₁ * (t - x)| }
    let Bg := { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |g t - d₀ - d₁ * (t - x)| }
    have hfin_f : volume Bf ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1)
    have hfin_g : volume Bg ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1)
    rw [← add_div, ← ENNReal.toReal_add hfin_f hfin_g]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_g⟩) ?_
    refine (measure_mono fun t ht => ?_).trans (measure_union_le Bf Bg)
    by_contra hnot
    have hnf : |f t - c₀ - c₁ * (t - x)| ≤ (ε / 2) * |t - x| :=
      not_lt.mp fun h => hnot (Or.inl ⟨ht.1, h⟩)
    have hng : |g t - d₀ - d₁ * (t - x)| ≤ (ε / 2) * |t - x| :=
      not_lt.mp fun h => hnot (Or.inr ⟨ht.1, h⟩)
    have htri : |(f t + g t) - (c₀ + d₀) - (c₁ + d₁) * (t - x)| ≤ ε * |t - x| := by
      calc |(f t + g t) - (c₀ + d₀) - (c₁ + d₁) * (t - x)|
          = |(f t - c₀ - c₁ * (t - x)) + (g t - d₀ - d₁ * (t - x))| := by ring_nf
        _ ≤ |f t - c₀ - c₁ * (t - x)| + |g t - d₀ - d₁ * (t - x)| := abs_add_le _ _
        _ ≤ (ε / 2) * |t - x| + (ε / 2) * |t - x| := add_le_add hnf hng
        _ = ε * |t - x| := by ring
    exact not_lt_of_ge htri ht.2

lemma HasApproxLinearExpAt.const_mul_fn {f : ℝ → ℝ} {x : ℝ} (c : ℝ)
    (hf : HasApproxLinearExpAt f x) :
    HasApproxLinearExpAt (fun t => c * f t) x := by
  rcases hf with ⟨c₀, c₁, hf'⟩
  by_cases hc : c = 0
  · subst hc
    simpa [zero_mul] using
      HasApproxDerivAt.hasApproxLinearExpAt
        (HasDerivAt.hasApproxDerivAt_of_real (hasDerivAt_const x (0 : ℝ)))
  · refine ⟨c * c₀, c * c₁, fun ε hε => ?_⟩
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine squeeze_zero' ?_ ?_ (hf' (ε / |c|) (div_pos hε hc_pos))
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_nonneg ENNReal.toReal_nonneg (by linarith)
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      refine ENNReal.toReal_mono
        (ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono fun _ h => h.1))
        (measure_mono fun t ht => ⟨ht.1, ?_⟩)
      have h1 : c * f t - c * c₀ - c * c₁ * (t - x) = c * (f t - c₀ - c₁ * (t - x)) := by ring
      have h2 := ht.2
      rw [h1, abs_mul] at h2
      have h3 := (div_lt_iff₀' hc_pos).mpr h2
      rwa [div_mul_eq_mul_div]

lemma hasApproxDerivAt_of_eq_on_density_one {f g : ℝ → ℝ} {d x : ℝ} {E : Set ℝ}
    (hx_E : x ∈ E) (hEq : ∀ s ∈ E, g s = f s)
    (hdens : Tendsto (fun r : ℝ => (volume (Icc (x - r) (x + r) \ E)).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 0))
    (hf : HasApproxDerivAt f d x) :
    HasApproxDerivAt g d x := by
  intro ε hε
  have hsum := (hf ε hε).add hdens
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    let Bf := { s ∈ Icc (x - r) (x + r) | ε * |s - x| < |f s - f x - d * (s - x)| }
    let Be := Icc (x - r) (x + r) \ E
    have hfin_f : volume Bf ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1)
    have hfin_e : volume Be ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono Set.sdiff_subset)
    rw [← add_div, ← ENNReal.toReal_add hfin_f hfin_e]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_e⟩) ?_
    refine (measure_mono fun s hs => ?_).trans (measure_union_le Bf Be)
    by_cases hsE : s ∈ E
    · refine Or.inl ⟨hs.1, ?_⟩
      have h2 := hs.2
      rwa [hEq s hsE, hEq x hx_E] at h2
    · exact Or.inr ⟨hs.1, hsE⟩

lemma hasApproxLinearExpAt_of_eq_on_density_one {f g : ℝ → ℝ} {x : ℝ} {E : Set ℝ}
    (hEq : ∀ s ∈ E, g s = f s)
    (hdens : Tendsto (fun r : ℝ => (volume (Icc (x - r) (x + r) \ E)).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 0))
    (hf : HasApproxLinearExpAt f x) :
    HasApproxLinearExpAt g x := by
  rcases hf with ⟨c₀, c₁, hf'⟩
  refine ⟨c₀, c₁, fun ε hε => ?_⟩
  have hsum := (hf' ε hε).add hdens
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    let Bf := { s ∈ Icc (x - r) (x + r) | ε * |s - x| < |f s - c₀ - c₁ * (s - x)| }
    let Be := Icc (x - r) (x + r) \ E
    have hfin_f : volume Bf ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1)
    have hfin_e : volume Be ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono Set.sdiff_subset)
    rw [← add_div, ← ENNReal.toReal_add hfin_f hfin_e]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_e⟩) ?_
    refine (measure_mono fun s hs => ?_).trans (measure_union_le Bf Be)
    by_cases hsE : s ∈ E
    · refine Or.inl ⟨hs.1, ?_⟩
      have h2 := hs.2
      rwa [hEq s hsE] at h2
    · exact Or.inr ⟨hs.1, hsE⟩

/-- **Weierstrass M-test for `HasApproxDerivAt` on a density-1 bin `E_bin` (`R27` Proof L93–94)**:
if `t ∈ E_bin` has density `1` in `E_bin`, each `f l` has `HasApproxDerivAt (f l) (d_term l) t`,
and `|f l x - f l t| ≤ u l * |x - t|` on `E_bin` with `Summable u`, then `Summable d_term` and
`HasApproxDerivAt (fun x => ∑' l, f l x) (∑' l, d_term l) t`. -/
theorem hasApproxDerivAt_tsum_of_lipschitz_majorant
    {E_bin : Set ℝ} {t : ℝ} {f : ℕ → ℝ → ℝ} {d_term u : ℕ → ℝ}
    (_ht_E : t ∈ E_bin)
    (hdens : Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ E_bin)).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 0))
    (_hu_nn : ∀ l, 0 ≤ u l) (hu_sum : Summable u)
    (hf_der : ∀ l, HasApproxDerivAt (f l) (d_term l) t)
    (hf_lip : ∀ l, ∀ x ∈ E_bin, |f l x - f l t| ≤ u l * |x - t|)
    (hf_sum : ∀ x ∈ E_bin, Summable (fun l => f l x)) :
    Summable d_term ∧ HasApproxDerivAt (fun x => ∑' l : ℕ, f l x) (∑' l : ℕ, d_term l) t := by
  have hd_le : ∀ l : ℕ, |d_term l| ≤ u l := by
    intro l
    by_contra hgt
    have hη_pos : 0 < (|d_term l| - u l) / 2 := by linarith [not_le.mp hgt]
    set η := (|d_term l| - u l) / 2
    have hev1 := hdens.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hev2 := (hf_der l η hη_pos).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hpos_r : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr_pos, hr1, hr2⟩ := (hpos_r.and (hev1.and hev2)).exists
    set I_r := Icc (t - r) (t + r)
    let B₁ := I_r \ E_bin
    let B₂ := { x ∈ I_r | η * |x - t| < |f l x - f l t - d_term l * (x - t)| }
    let G_r := (I_r ∩ E_bin) \ (B₂ ∪ {t})
    have hGr_ne : volume G_r ≠ 0 := by
      intro h0
      have hcov : I_r ⊆ G_r ∪ B₁ ∪ B₂ ∪ {t} := by
        intro x hx
        by_cases hxE : x ∈ E_bin
        · by_cases hxB2 : x ∈ B₂
          · exact Or.inl (Or.inr hxB2)
          · by_cases hxt : x = t
            · exact Or.inr hxt
            · exact Or.inl (Or.inl (Or.inl ⟨⟨hx, hxE⟩, fun hu => hu.elim hxB2 hxt⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx, hxE⟩))
      have hle : volume I_r ≤ volume G_r + volume B₁ + volume B₂ + volume ({t} : Set ℝ) := by
        calc volume I_r ≤ volume (G_r ∪ B₁ ∪ B₂) + volume ({t} : Set ℝ) :=
              (measure_mono hcov).trans (measure_union_le _ _)
          _ ≤ (volume (G_r ∪ B₁) + volume B₂) + volume ({t} : Set ℝ) :=
              add_le_add (measure_union_le _ _) le_rfl
          _ ≤ (volume G_r + volume B₁ + volume B₂) + volume ({t} : Set ℝ) :=
              add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      rw [h0, zero_add, Real.volume_singleton, add_zero] at hle
      have hf1 : volume B₁ ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono Set.sdiff_subset)
      have hf2 : volume B₂ ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono fun _ h => h.1)
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hle
      rw [ENNReal.toReal_add hf1 hf2] at htr
      have hIr : (volume I_r).toReal = 2 * r := by
        dsimp [I_r]; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      rw [hIr] at htr
      have h2r_ne : 2 * r ≠ 0 := by linarith
      have hm1 := mul_lt_mul_of_pos_right hr1 (by linarith : 0 < 2 * r)
      have hm2 := mul_lt_mul_of_pos_right hr2 (by linarith : 0 < 2 * r)
      rw [div_mul_cancel₀ _ h2r_ne] at hm1 hm2
      linarith
    obtain ⟨x, ⟨⟨hx_Ir, hx_E⟩, hx_not⟩⟩ := nonempty_of_measure_ne_zero hGr_ne
    have hxt_ne : x - t ≠ 0 := sub_ne_zero.mpr fun h => hx_not (Or.inr h)
    have hxt_pos : 0 < |x - t| := abs_pos.mpr hxt_ne
    have hrem_le : |f l x - f l t - d_term l * (x - t)| ≤ η * |x - t| :=
      not_lt.mp fun h => hx_not (Or.inl ⟨hx_Ir, h⟩)
    have hlip_x := hf_lip l x hx_E
    have htri : |d_term l| * |x - t| ≤ (u l + η) * |x - t| := by
      calc |d_term l| * |x - t| = |d_term l * (x - t)| := (abs_mul _ _).symm
        _ = |(f l x - f l t) - (f l x - f l t - d_term l * (x - t))| := by ring_nf
        _ ≤ |f l x - f l t| + |f l x - f l t - d_term l * (x - t)| := abs_sub _ _
        _ ≤ u l * |x - t| + η * |x - t| := add_le_add hlip_x hrem_le
        _ = (u l + η) * |x - t| := by ring
    have hd_le_uη := le_of_mul_le_mul_right htri hxt_pos
    dsimp [η] at hd_le_uη
    linarith
  have hd_sum : Summable d_term :=
    Summable.of_norm_bounded hu_sum fun l => by rw [Real.norm_eq_abs]; exact hd_le l
  refine ⟨hd_sum, fun ε hε => ?_⟩
  have htail_tend : Tendsto (fun N : ℕ => ∑' i : ℕ, u (i + N)) atTop (𝓝 0) := by
    have hrew : (fun N : ℕ => ∑' i : ℕ, u (i + N)) =
        (fun N : ℕ => (∑' i : ℕ, u i) - ∑ i ∈ Finset.range N, u i) := by
      funext N
      linarith [hu_sum.sum_add_tsum_nat_add N]
    rw [hrew]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' i : ℕ, u i)).sub hu_sum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN_lt⟩ := (htail_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  change ∑' i : ℕ, u (i + N) < ε / 4 at hN_lt
  let S_N : ℝ → ℝ := fun x => ∑ l ∈ Finset.range N, f l x
  let D_N : ℝ := ∑ l ∈ Finset.range N, d_term l
  have hSN_der : HasApproxDerivAt S_N D_N t := by
    dsimp [S_N, D_N]
    clear hN_lt
    induction N with
    | zero =>
        simpa using HasDerivAt.hasApproxDerivAt_of_real (hasDerivAt_const t (0 : ℝ))
    | succ m ih =>
        have hrew_fn : (fun x => ∑ l ∈ Finset.range (m + 1), f l x) =
            (fun x => (∑ l ∈ Finset.range m, f l x) + f m x) := by
          funext x; exact Finset.sum_range_succ _ m
        rw [hrew_fn, Finset.sum_range_succ]
        exact HasApproxDerivAt.add_fn ih (hf_der m)
  have hsum_lim := (hSN_der (ε / 2) (half_pos hε)).add hdens
  rw [add_zero] at hsum_lim
  refine squeeze_zero' ?_ ?_ hsum_lim
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    let BS := { x ∈ Icc (t - r) (t + r) | (ε / 2) * |x - t| < |S_N x - S_N t - D_N * (x - t)| }
    let BE := Icc (t - r) (t + r) \ E_bin
    have hfin_S : volume BS ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono fun _ h => h.1)
    have hfin_E : volume BE ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
        (measure_mono Set.sdiff_subset)
    rw [← add_div, ← ENNReal.toReal_add hfin_S hfin_E]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_S, hfin_E⟩) ?_
    refine (measure_mono fun x hx => ?_).trans (measure_union_le BS BE)
    by_cases hxE : x ∈ E_bin
    · refine Or.inl ⟨hx.1, ?_⟩
      by_contra hle_S
      have hS_bd : |S_N x - S_N t - D_N * (x - t)| ≤ (ε / 2) * |x - t| := not_lt.mp hle_S
      have hsplit_x := (hf_sum x hxE).sum_add_tsum_nat_add N
      have hsplit_t := (hf_sum t _ht_E).sum_add_tsum_nat_add N
      have hsplit_d := hd_sum.sum_add_tsum_nat_add N
      have hu_tail : Summable (fun i : ℕ => u (i + N)) :=
        (summable_nat_add_iff N).mpr hu_sum
      have hfx_tail : Summable (fun i : ℕ => f (i + N) x) :=
        (summable_nat_add_iff N).mpr (hf_sum x hxE)
      have hft_tail : Summable (fun i : ℕ => f (i + N) t) :=
        (summable_nat_add_iff N).mpr (hf_sum t _ht_E)
      have hdiff_tail_le : |(∑' i : ℕ, f (i + N) x) - (∑' i : ℕ, f (i + N) t)| ≤
          (∑' i : ℕ, u (i + N)) * |x - t| := by
        rw [← (hfx_tail.hasSum.sub hft_tail.hasSum).tsum_eq]
        have hm := hu_tail.mul_right |x - t|
        calc |∑' i : ℕ, (f (i + N) x - f (i + N) t)|
            = ‖∑' i : ℕ, (f (i + N) x - f (i + N) t)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' i : ℕ, u (i + N) * |x - t| :=
              tsum_of_norm_bounded hm.hasSum fun i => by
                rw [Real.norm_eq_abs]; exact hf_lip (i + N) x hxE
          _ = (∑' i : ℕ, u (i + N)) * |x - t| := tsum_mul_right
      have hd_tail_le : |(∑' i : ℕ, d_term (i + N)) * (x - t)| ≤
          (∑' i : ℕ, u (i + N)) * |x - t| := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        exact tsum_of_norm_bounded hu_tail.hasSum fun i => by
          rw [Real.norm_eq_abs]; exact hd_le (i + N)
      have htot_eq : (∑' l : ℕ, f l x) - (∑' l : ℕ, f l t) - (∑' l : ℕ, d_term l) * (x - t) =
          (S_N x - S_N t - D_N * (x - t)) +
            ((∑' i : ℕ, f (i + N) x) - (∑' i : ℕ, f (i + N) t)) -
            (∑' i : ℕ, d_term (i + N)) * (x - t) := by
        dsimp [S_N, D_N]
        linarith [hsplit_x, hsplit_t, congrArg (· * (x - t)) hsplit_d]
      have htot_le : |(∑' l : ℕ, f l x) - (∑' l : ℕ, f l t) - (∑' l : ℕ, d_term l) * (x - t)| ≤
          ε * |x - t| := by
        rw [htot_eq]
        calc |(S_N x - S_N t - D_N * (x - t)) +
                ((∑' i : ℕ, f (i + N) x) - (∑' i : ℕ, f (i + N) t)) -
                (∑' i : ℕ, d_term (i + N)) * (x - t)|
            ≤ |(S_N x - S_N t - D_N * (x - t)) +
                ((∑' i : ℕ, f (i + N) x) - (∑' i : ℕ, f (i + N) t))| +
              |(∑' i : ℕ, d_term (i + N)) * (x - t)| := abs_sub _ _
          _ ≤ |S_N x - S_N t - D_N * (x - t)| +
              |(∑' i : ℕ, f (i + N) x) - (∑' i : ℕ, f (i + N) t)| +
              |(∑' i : ℕ, d_term (i + N)) * (x - t)| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ (ε / 2) * |x - t| + (∑' i : ℕ, u (i + N)) * |x - t| +
              (∑' i : ℕ, u (i + N)) * |x - t| :=
            add_le_add (add_le_add hS_bd hdiff_tail_le) hd_tail_le
          _ ≤ (ε / 2) * |x - t| + (ε / 4) * |x - t| + (ε / 4) * |x - t| :=
            add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hN_lt.le (abs_nonneg _)))
              (mul_le_mul_of_nonneg_right hN_lt.le (abs_nonneg _))
          _ = ε * |x - t| := by ring
      exact not_lt_of_ge htot_le hx.2
    · exact Or.inr ⟨hx.1, hxE⟩

/-! ### Schedule lift/torus past & forward orbit identities -/

private def idxOfInt (d : SineSchedule) (j : ℤ) : Fin d.period :=
  ⟨(j % (d.period : ℤ)).toNat, by
    have hp : (0 : ℤ) < (d.period : ℤ) := Nat.cast_pos.mpr d.period_pos
    have hnn := Int.emod_nonneg j hp.ne'
    have hlt := Int.emod_lt_of_pos j hp
    omega⟩

private lemma scheduleEntry_eq_of_mod_period (d : SineSchedule) (j₁ j₂ : ℤ)
    (hmod : j₁ % (d.period : ℤ) = j₂ % (d.period : ℤ)) :
    d.entry j₁.natAbs = d.entry j₂.natAbs := by
  cases d with
  | constant => rfl
  | alternating γ =>
      dsimp [SineSchedule.period] at hmod
      dsimp [SineSchedule.entry]
      have h2 : j₁.natAbs % 2 = j₂.natAbs % 2 := by omega
      rw [h2]

private lemma idxOfInt_entry (d : SineSchedule) (j : ℤ) :
    d.entry (idxOfInt d j).val = d.entry j.natAbs := by
  have h1 : (((idxOfInt d j).val : ℤ) % (d.period : ℤ)) = j % (d.period : ℤ) := by
    cases d <;> dsimp [idxOfInt, SineSchedule.period] <;> omega
  simpa using scheduleEntry_eq_of_mod_period d ((idxOfInt d j).val : ℤ) j h1

private lemma idxOfInt_fin (d : SineSchedule) (i₀ : Fin d.period) :
    idxOfInt d (i₀.val : ℤ) = i₀ := by
  ext
  have hi := i₀.isLt
  cases d <;> dsimp [idxOfInt, SineSchedule.period] at hi ⊢ <;> omega

private lemma scheduleLiftInv_scheduleLift (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) :
    scheduleLiftInv A d j (scheduleLift A d j w) = w := by
  ext <;> simp [scheduleLiftInv, scheduleLift]

private lemma scheduleLift_scheduleLiftInv (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) :
    scheduleLift A d j (scheduleLiftInv A d j w) = w := by
  ext <;> simp [scheduleLiftInv, scheduleLift]

private lemma canonicalCurve_past_eq {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ E Y : ℝ × ℝ} {d₀ : ℝ} (C : CanonicalStableCurve A d i₀ z₀ E Y d₀)
    (l : ℕ) (x : ℝ) :
    scheduleLiftPast A d i₀ l (C.Γ 0 x) = C.Γ (-(l : ℤ)) x := by
  induction l with
  | zero => simp [scheduleLiftPast]
  | succ k ih =>
      have hstep : scheduleLiftPast A d i₀ (k + 1) (C.Γ 0 x) =
          scheduleLiftInv A d (i₀ - ((k + 1 : ℕ) : ℤ)) (scheduleLiftPast A d i₀ k (C.Γ 0 x)) := rfl
      rw [hstep, ih]
      have htr := C.transport (-((k + 1 : ℕ) : ℤ)) x
      have hidx1 : (-((k + 1 : ℕ) : ℤ)) + 1 = -(k : ℤ) := by omega
      have hidx2 : i₀ + (-((k + 1 : ℕ) : ℤ)) = i₀ - ((k + 1 : ℕ) : ℤ) := by omega
      rw [hidx1, hidx2] at htr
      rw [htr, scheduleLiftInv_scheduleLift]

private lemma canonicalCurve_twoSidedOrb_negSucc_eq {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ E Y : ℝ × ℝ} {d₀ : ℝ} (C : CanonicalStableCurve A d i₀ z₀ E Y d₀)
    (k : ℕ) (x : ℝ) :
    scheduleTwoSidedOrb A d i₀ (C.Γ 0 x) (-((k + 1 : ℕ) : ℤ)) = C.Γ (-((k + 1 : ℕ) : ℤ)) x := by
  have hc : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
  rw [hc]
  exact canonicalCurve_past_eq C (k + 1) x

private lemma scheduleMap_idxOfInt_radianLiftProj (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) :
    scheduleMap A d (idxOfInt d j, radianLiftProj w) =
      (idxOfInt d (j + 1), radianLiftProj (scheduleLift A d j w)) := by
  have hidx : (⟨((idxOfInt d j).val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period) =
      idxOfInt d (j + 1) := by
    ext
    cases d <;> dsimp [idxOfInt, SineSchedule.period] <;> omega
  have hentry := idxOfInt_entry d j
  have hsin : sineRad (w.1 : RadianCircle) = Real.sin w.1 := rfl
  unfold scheduleMap scheduleLift radianLiftProj
  dsimp only
  rw [hidx, hentry, hsin]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have hrew : 2 * w.1 + A * d.entry j.natAbs * Real.sin w.1 - w.2 =
      w.1 + w.1 - w.2 + A * d.entry j.natAbs * Real.sin w.1 := by ring
  rw [hrew]
  push_cast
  rfl

private lemma scheduleInvMap_idxOfInt_radianLiftProj (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) :
    scheduleInvMap A d (idxOfInt d j, radianLiftProj w) =
      (idxOfInt d (j - 1), radianLiftProj (scheduleLiftInv A d (j - 1) w)) := by
  have h1 := scheduleMap_idxOfInt_radianLiftProj A d (j - 1) (scheduleLiftInv A d (j - 1) w)
  have hj : j - 1 + 1 = j := by omega
  rw [hj, scheduleLift_scheduleLiftInv] at h1
  have h2 := congrArg (scheduleInvMap A d) h1
  rw [scheduleInvMap_scheduleMap] at h2
  exact h2.symm

private lemma scheduleInvMap_iter_radianLiftProj (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) (w : ℝ × ℝ) (l : ℕ) :
    (scheduleInvMap A d)^[l] (i₀, radianLiftProj w) =
      (idxOfInt d ((i₀.val : ℤ) - (l : ℤ)),
       radianLiftProj (scheduleLiftPast A d (i₀.val : ℤ) l w)) := by
  induction l with
  | zero =>
      simp [scheduleLiftPast, idxOfInt_fin]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, scheduleInvMap_idxOfInt_radianLiftProj]
      have hj : (i₀.val : ℤ) - (k : ℤ) - 1 = (i₀.val : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
      rw [hj]
      rfl

private lemma scheduleDerivMat_idxOfInt_radianLiftProj (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) :
    scheduleDerivMat A d (idxOfInt d j, radianLiftProj w) = scheduleLiftDeriv A d j w := by
  unfold scheduleDerivMat scheduleLiftDeriv radianLiftProj
  dsimp only
  rw [idxOfInt_entry d j]
  rfl

private lemma scheduleVecPast_eq_cocycleBwd (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) (w v₀ : ℝ × ℝ) (l : ℕ) :
    scheduleVecPast A d (i₀.val : ℤ) w v₀ l =
      matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
        (i₀, radianLiftProj w) l) v₀ := by
  induction l with
  | zero =>
      simp [scheduleVecPast, cocycleProdGen, matApp_one_eq]
  | succ k ih =>
      have hc : (i₀.val : ℤ) + (-((k + 1 : ℕ) : ℤ)) = (i₀.val : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
      have hneg : (-((k + 1 : ℕ) : ℤ)) = Int.negSucc k := rfl
      change matApp (scheduleLiftDeriv A d ((i₀.val : ℤ) + (-((k + 1 : ℕ) : ℤ)))
        (scheduleTwoSidedOrb A d (i₀.val : ℤ) w (-((k + 1 : ℕ) : ℤ))))⁻¹
        (scheduleVecPast A d (i₀.val : ℤ) w v₀ k) =
        matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[k] (i₀, radianLiftProj w)) *
          cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (i₀, radianLiftProj w) k) v₀
      rw [ih, matApp_mul_eq]
      congr 1
      unfold scheduleInvDerivMat
      rw [← Function.iterate_succ_apply' (scheduleInvMap A d) k (i₀, radianLiftProj w),
        scheduleInvMap_iter_radianLiftProj, scheduleDerivMat_idxOfInt_radianLiftProj, hc, hneg]
      rfl

private lemma scheduleMap_iter_radianLiftProj (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) (w : ℝ × ℝ) (n : ℕ) :
    (scheduleMap A d)^[n] (i₀, radianLiftProj w) =
      (idxOfInt d ((i₀.val : ℤ) + (n : ℤ)),
       radianLiftProj (scheduleLiftIter A d (i₀.val : ℤ) n w)) := by
  induction n with
  | zero =>
      simp [scheduleLiftIter, idxOfInt_fin]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, scheduleMap_idxOfInt_radianLiftProj]
      have hj : (i₀.val : ℤ) + (k : ℤ) + 1 = (i₀.val : ℤ) + ((k + 1 : ℕ) : ℤ) := by omega
      rw [hj]
      rfl

private lemma cocycleFwd_eq_scheduleLiftDerivIter (A : ℝ) (d : SineSchedule)
    (i₀ : Fin d.period) (w : ℝ × ℝ) (n : ℕ) :
    cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i₀, radianLiftProj w) n =
      scheduleLiftDerivIter A d (i₀.val : ℤ) n w := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change scheduleDerivMat A d ((scheduleMap A d)^[k] (i₀, radianLiftProj w)) *
        cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (i₀, radianLiftProj w) k =
        scheduleLiftDeriv A d ((i₀.val : ℤ) + (k : ℤ))
          (scheduleLiftIter A d (i₀.val : ℤ) k w) *
        scheduleLiftDerivIter A d (i₀.val : ℤ) k w
      rw [ih, scheduleMap_iter_radianLiftProj, scheduleDerivMat_idxOfInt_radianLiftProj]

/-- Forward analytic series `S_fwd(x) = ∑_{j ≥ 0} det2 (b(Γ_j(x)), Γ_{j+1}'(x))` (`R27` Proof L99–102):
real-analytic on `Ioo (-R - 1) (R + 1)` for every `R > 0`, and equal to `-det2 (V_star (z_c t)) (y_fn t)`
at every regular argument `t`. -/
lemma fwd_V_star_series_analytic_and_eq {d : SineSchedule} {R A : ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hR23 : RegularProfilesProp) (hR : 0 < R) (hA : 0 < A) (hB : B.det ≠ 0)
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ₀ : ℝ}
    (hreg₀ : IsScheduleRegular A d z E Y χ₀) (hbr₀ : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val (canonicalRadianLift z.2) E Y B.det)
    {V_star : Fin d.period × RadianTorus → ℝ × ℝ}
    (hV_rec : ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
      IsScheduleRegular A d w E_w Y_w χ_w →
      V_star (scheduleMap A d w) =
        matApp (scheduleDerivMat A d w) (V_star w) +
          (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
        norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
        norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ))) :
    let S_fwd : ℝ → ℝ := fun x => ∑' j : ℕ,
      det2 (A * d.entry (z.1.val + j) * Real.sin (C.Γ (j : ℤ) x).1, 0)
        (deriv (C.Γ ((j + 1 : ℕ) : ℤ)) x)
    AnalyticOnNhd ℝ S_fwd (Ioo (-R - 1) (R + 1)) ∧
    (∀ (t : ℝ) (e_t : ℝ × ℝ) (χ_t : ℝ),
      IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) e_t (deriv (C.Γ 0) t) χ_t →
      S_fwd t = -det2 (V_star (z.1, radianLiftProj (C.Γ 0 t))) (deriv (C.Γ 0) t)) := by
  intro S_fwd
  let z₀ := canonicalRadianLift z.2
  have hz₀_proj : radianLiftProj z₀ = z.2 := radianLiftProj_canonicalRadianLift z.2
  have hreg_z₀ : IsScheduleRegular A d (z.1, radianLiftProj z₀) E Y χ₀ := by
    rwa [hz₀_proj, Prod.mk.eta]
  let D := mkRegularOrbitData hB hbr₀ hreg_z₀
  have hCD : ∀ (i : ℤ) (s : ℝ), C.Γ i s = D.Γ i s := by
    intro i s
    rw [← (borelGamma_eq_of_regular hR23 hA hB hbr₀ hreg_z₀).2 C i s]
    unfold borelGamma
    rw [(borelGamma_eq_of_regular hR23 hA hB hbr₀ hreg_z₀).1 i (s : ℂ)]
    rfl
  refine ⟨?_, ?_⟩
  · -- Part 1: Real-analyticity of `S_fwd` on `Ioo (-R - 1) (R + 1)` via holomorphic disk series
    let h_C : ℕ → ℂ → ℂ × ℂ := fun j w =>
      (((A * d.entry (z.1.val + j) : ℝ) : ℂ) * Complex.sin (D.Γ_C (j : ℤ) w).1 *
        (deriv (D.Γ_C ((j + 1 : ℕ) : ℤ)) w).2, 0)
    have hh_entire : ∀ j : ℕ, Differentiable ℂ (h_C j) := by
      intro j
      have hΓj := D.differentiable_Γ_C (j : ℤ)
      have hΓj1_an : AnalyticOnNhd ℂ (D.Γ_C ((j + 1 : ℕ) : ℤ)) Set.univ :=
        (D.differentiable_Γ_C ((j + 1 : ℕ) : ℤ)).differentiableOn.analyticOnNhd isOpen_univ
      have hder_j1 : Differentiable ℂ (deriv (D.Γ_C ((j + 1 : ℕ) : ℤ))) :=
        fun w => (hΓj1_an.deriv w trivial).differentiableAt
      have hfst_Γ : Differentiable ℂ (fun w => (D.Γ_C (j : ℤ) w).1) :=
        fun w => ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiableAt.comp w (hΓj w))
      have hsnd_der : Differentiable ℂ (fun w => (deriv (D.Γ_C ((j + 1 : ℕ) : ℤ)) w).2) :=
        fun w => ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiableAt.comp w (hder_j1 w))
      have hsin_j : Differentiable ℂ (fun w => Complex.sin (D.Γ_C (j : ℤ) w).1) :=
        Complex.differentiable_sin.comp hfst_Γ
      exact (((differentiable_const _).mul hsin_j).mul hsnd_der).prodMk (differentiable_const 0)
    set R_big : ℝ := R + 3
    have hRb2 : 2 ≤ R_big := by dsimp [R_big]; linarith
    set m_big : ℕ := ⌈R_big⌉₊
    set N₀ : ℕ := D.radAnchor m_big
    let K_max : ℝ := |A| * (|d.entry 0| + |d.entry 1| + 1) + 1
    have hK_entry : ∀ j : ℕ, |A * d.entry (z.1.val + j)| ≤ K_max := by
      intro j
      rw [abs_mul]
      have h1 : |d.entry (z.1.val + j)| ≤ |d.entry 0| + |d.entry 1| + 1 := by
        cases d with
        | constant =>
            simp [SineSchedule.entry]
        | alternating γ =>
            dsimp [SineSchedule.entry]
            split_ifs <;> simp <;> linarith [abs_nonneg γ]
      calc |A| * |d.entry (z.1.val + j)|
          ≤ |A| * (|d.entry 0| + |d.entry 1| + 1) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
        _ ≤ K_max := by dsimp [K_max]; linarith
    have hsin_im_le : ∀ w : ℂ, |w.im| ≤ 1 → ‖Complex.sin w‖ ≤ Real.exp 1 := by
      intro w hw
      rw [abs_le] at hw
      rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have hn1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp 1 := by
        rw [Complex.norm_exp]
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
        exact Real.exp_le_exp.mpr (by linarith)
      have hn2 : ‖Complex.exp (-(w * Complex.I))‖ ≤ Real.exp 1 := by
        rw [Complex.norm_exp]
        simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_sub, neg_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      calc ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ / 2
          ≤ (‖Complex.exp (-(w * Complex.I))‖ + ‖Complex.exp (w * Complex.I)‖) / 2 := by
            rw [neg_mul]; exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
        _ ≤ (Real.exp 1 + Real.exp 1) / 2 := by linarith
        _ = Real.exp 1 := by ring
    let C_tail : ℝ := K_max * Real.exp 1 * (D.opConst + D.K₀)
    let u_tail : ℕ → ℝ := fun m =>
      C_tail * Real.exp (-(99 / 100 : ℝ) * D.χ * (m : ℝ))
    have hu_sum : Summable u_tail := by
      have h0 : 0 < (99 / 100 : ℝ) * D.χ := by linarith [D.χ_pos]
      have hrew : u_tail = fun m : ℕ =>
          C_tail * (Real.exp (-((99 / 100 : ℝ) * D.χ))) ^ m := by
        funext m
        dsimp [u_tail]
        rw [← Real.exp_natCast_mul]
        congr 2; ring
      rw [hrew]
      exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C_tail
    have h1_le_mbig : (1 : ℝ) ≤ (m_big : ℝ) + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) m_big]
    have htail_bd : ∀ m : ℕ, ∀ w ∈ ball (0 : ℂ) (R + 1), ‖h_C (N₀ + m) w‖ ≤ u_tail m := by
      intro m w hw
      have hw_big : w ∈ ball (0 : ℂ) (R_big - 1) := by
        rw [mem_ball, dist_zero_right] at hw ⊢
        dsimp [R_big]; linarith
      have hw_m : w ∈ ball (0 : ℂ) ((m_big : ℝ) + 2) := by
        rw [mem_ball, dist_zero_right] at hw ⊢
        have hc : R_big ≤ (m_big : ℝ) := Nat.le_ceil R_big
        dsimp [R_big] at hc; linarith
      have hn_anc : D.radAnchor m_big ≤ N₀ + m := Nat.le_add_right N₀ m
      have hcut_m : D.cutoff ((m_big : ℝ) + 2) h1_le_mbig ≤ N₀ + m :=
        le_trans (D.cutoff_le_radAnchor m_big) hn_anc
      have hΓ_eq : D.Γ_C ((N₀ + m : ℕ) : ℤ) w =
          SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2 (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit
            D.K_seq D.z₀ (N₀ + m)) + D.Z_lim (N₀ + m) w := by
        rw [D.Γ_C_eq_anchorCurve m_big ((N₀ + m : ℕ) : ℤ) hw_m]
        exact D.anchorCurve_nat_ge h1_le_mbig (D.cutoff_le_radAnchor m_big) hn_anc hw_m
      have hZ_le1 : ‖D.Z_lim (N₀ + m) w‖ ≤ 1 :=
        ((D.norm_Z_lim_le h1_le_mbig hcut_m hw_m).trans
          (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖w‖))).trans
          (D.exp_neg_mu_le_one _)
      have him_le1 : |(D.Γ_C ((N₀ + m : ℕ) : ℤ) w).1.im| ≤ 1 := by
        rw [hΓ_eq]
        have him0 : (SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2
            (SmallParameterStandardMap.Rigidity.CanonicalCurve.sineOrbit D.K_seq D.z₀ (N₀ + m))).1.im = 0 := by
          simp [SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2]
        simp only [Prod.fst_add, Complex.add_im, him0, zero_add]
        have hfst_le : ‖(D.Z_lim (N₀ + m) w).1‖ ≤ ‖D.Z_lim (N₀ + m) w‖ := by
          rw [Prod.norm_def]; exact le_max_left _ _
        exact (Complex.abs_im_le_norm _).trans (hfst_le.trans hZ_le1)
      have hsin_bd := hsin_im_le _ him_le1
      have hn1_anc : D.radAnchor ⌈R_big⌉₊ ≤ N₀ + m + 1 :=
        le_trans hn_anc (Nat.le_succ _)
      have hder_sub := D.norm_deriv_Γ_C_sub_Y_le hRb2 hn1_anc hw_big
      have hY_le : ‖SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2 (D.Y_seq (N₀ + m + 1))‖ ≤
          D.K₀ * Real.exp (-(99 / 100 : ℝ) * D.χ * ((N₀ + m + 1 : ℕ) : ℝ)) := by
        have heuc := D.Y_seq_le (N₀ + m + 1)
        have htoC : ‖SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2 (D.Y_seq (N₀ + m + 1))‖ ≤
            SmallParameterStandardMap.Rigidity.CanonicalCurve.eucNorm2 (D.Y_seq (N₀ + m + 1)) := by
          rw [Prod.norm_def]
          dsimp only [SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2,
            SmallParameterStandardMap.Rigidity.CanonicalCurve.eucNorm2]
          simp only [Complex.norm_real, Real.norm_eq_abs]
          refine max_le ?_ ?_
          · rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith)
          · rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith)
        have hexp_eq : (-D.χ + D.eps) * ((N₀ + m + 1 : ℕ) : ℝ) =
            -(99 / 100 : ℝ) * D.χ * ((N₀ + m + 1 : ℕ) : ℝ) := by
          dsimp [SmallParameterStandardMap.Rigidity.CanonicalCurve.RegularOrbitData.eps]; ring
        rw [hexp_eq] at heuc
        exact htoC.trans heuc
      have hder_bd : ‖(deriv (D.Γ_C ((N₀ + m + 1 : ℕ) : ℤ)) w).2‖ ≤
          (D.opConst + D.K₀) * Real.exp (-(99 / 100 : ℝ) * D.χ * (m : ℝ)) := by
        have h1 : ‖deriv (D.Γ_C ((N₀ + m + 1 : ℕ) : ℤ)) w‖ ≤
            D.opConst * Real.exp (-(194 / 100 : ℝ) * D.χ * ((N₀ + m + 1 : ℕ) : ℝ)) +
              D.K₀ * Real.exp (-(99 / 100 : ℝ) * D.χ * ((N₀ + m + 1 : ℕ) : ℝ)) := by
          calc ‖deriv (D.Γ_C ((N₀ + m + 1 : ℕ) : ℤ)) w‖
              = ‖(deriv (D.Γ_C ((N₀ + m + 1 : ℕ) : ℤ)) w -
                    SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2 (D.Y_seq (N₀ + m + 1))) +
                  SmallParameterStandardMap.Rigidity.CanonicalCurve.toC2 (D.Y_seq (N₀ + m + 1))‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
            _ ≤ _ := add_le_add hder_sub hY_le
        have he1 : Real.exp (-(194 / 100 : ℝ) * D.χ * ((N₀ + m + 1 : ℕ) : ℝ)) ≤
            Real.exp (-(99 / 100 : ℝ) * D.χ * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hle_m : (m : ℝ) ≤ ((N₀ + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ N₀ + m + 1)
          nlinarith [D.χ_pos]
        have he2 : Real.exp (-(99 / 100 : ℝ) * D.χ * ((N₀ + m + 1 : ℕ) : ℝ)) ≤
            Real.exp (-(99 / 100 : ℝ) * D.χ * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hle_m : (m : ℝ) ≤ ((N₀ + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ N₀ + m + 1)
          nlinarith [D.χ_pos]
        have h2 : 0 ≤ D.opConst := by
          have h0 := hder_sub.trans' (norm_nonneg _)
          exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
        have hK0 : 0 ≤ D.K₀ := le_trans zero_le_one D.one_le_K₀
        have hsnd_le : ‖(deriv (D.Γ_C ((N₀ + m + 1 : ℕ) : ℤ)) w).2‖ ≤
            ‖deriv (D.Γ_C ((N₀ + m + 1 : ℕ) : ℤ)) w‖ := by
          rw [Prod.norm_def]; exact le_max_right _ _
        calc ‖(deriv (D.Γ_C ((N₀ + m + 1 : ℕ) : ℤ)) w).2‖
            ≤ ‖deriv (D.Γ_C ((N₀ + m + 1 : ℕ) : ℤ)) w‖ := hsnd_le
          _ ≤ (D.opConst + D.K₀) * Real.exp (-(99 / 100 : ℝ) * D.χ * (m : ℝ)) := by
              nlinarith [mul_le_mul_of_nonneg_left he1 h2, mul_le_mul_of_nonneg_left he2 hK0]
      rw [Prod.norm_def]
      dsimp only [h_C, u_tail, C_tail]
      rw [norm_zero, max_eq_left (norm_nonneg _), norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hK_nn : 0 ≤ K_max := le_trans (abs_nonneg _) (hK_entry 0)
      calc |A * d.entry (z.1.val + (N₀ + m))| *
              ‖Complex.sin (D.Γ_C ((N₀ + m : ℕ) : ℤ) w).1‖ *
              ‖(deriv (D.Γ_C ((N₀ + m + 1 : ℕ) : ℤ)) w).2‖
          ≤ (K_max * Real.exp 1) *
              ((D.opConst + D.K₀) * Real.exp (-(99 / 100 : ℝ) * D.χ * (m : ℝ))) := by
            refine mul_le_mul
              (mul_le_mul (hK_entry (N₀ + m)) hsin_bd (norm_nonneg _) hK_nn)
              hder_bd (norm_nonneg _) (mul_nonneg hK_nn (Real.exp_nonneg _))
        _ = _ := by ring
    have hR1_pos : 0 < R + 1 := by linarith
    have htail_diff := (SmallParameterStandardMap.Rigidity.CanonicalCurve.differentiableOn_ball_tsum
      hR1_pos (fun m => (hh_entire (N₀ + m)).differentiableOn) hu_sum htail_bd).1
    let F_C : ℂ → ℂ := fun w =>
      ((∑ j ∈ Finset.range N₀, h_C j w) + ∑' m : ℕ, h_C (N₀ + m) w).1
    have hFC_an : AnalyticOnNhd ℂ F_C (ball (0 : ℂ) (R + 1)) := by
      have hpre : DifferentiableOn ℂ (fun w => ∑ j ∈ Finset.range N₀, h_C j w)
          (ball (0 : ℂ) (R + 1)) := by
        intro w _
        exact (DifferentiableAt.fun_sum fun j _ => hh_entire j w).differentiableWithinAt
      have hsum_d : DifferentiableOn ℂ
          (fun w => (∑ j ∈ Finset.range N₀, h_C j w) + ∑' m : ℕ, h_C (N₀ + m) w)
          (ball (0 : ℂ) (R + 1)) := hpre.add htail_diff
      exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiableOn.comp hsum_d
        (Set.mapsTo_univ _ _)).analyticOnNhd isOpen_ball
    -- Show `S_fwd x = (F_C (x : ℂ)).re` for all `x ∈ Ioo (-R - 1) (R + 1)`!
    intro x hx
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], hx.2⟩
    have hFC_x : AnalyticAt ℝ (fun s : ℝ => (F_C (s : ℂ)).re) x :=
      (Complex.reCLM.analyticAt _).comp
        ((hFC_an (x : ℂ) hx_ball).restrictScalars.comp (Complex.ofRealCLM.analyticAt x))
    refine hFC_x.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    have hs_ball : (s : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hs.1], hs.2⟩
    have hh_sum_s : Summable (fun j : ℕ => h_C j (s : ℂ)) := by
      rw [← summable_nat_add_iff N₀]
      exact Summable.of_norm_bounded hu_sum fun m => by
        simpa only [Nat.add_comm m N₀] using htail_bd m (s : ℂ) hs_ball
    have hsplit_C : (∑ j ∈ Finset.range N₀, h_C j (s : ℂ)) +
        (∑' m : ℕ, h_C (N₀ + m) (s : ℂ)) = ∑' j : ℕ, h_C j (s : ℂ) := by
      have hcomm : (fun m : ℕ => h_C (N₀ + m) (s : ℂ)) =
          (fun m : ℕ => h_C (m + N₀) (s : ℂ)) := by
        funext m; rw [Nat.add_comm]
      rw [hcomm]
      exact hh_sum_s.sum_add_tsum_nat_add N₀
    dsimp only [F_C, S_fwd]
    rw [hsplit_C]
    let hclm : (ℂ × ℂ) →L[ℝ] ℝ :=
      Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
    have htsum_re : ((∑' j : ℕ, h_C j (s : ℂ)).1).re =
        ∑' j : ℕ, ((h_C j (s : ℂ)).1).re :=
      (hclm.hasSum hh_sum_s.hasSum).tsum_eq.symm
    rw [htsum_re]
    congr 1
    funext j
    have hΓ_re : (D.Γ_C (j : ℤ) (s : ℂ)).1 = ((C.Γ (j : ℤ) s).1 : ℂ) := by
      rw [hCD (j : ℤ) s]
      have him := (D.Γ_C_im_zero (j : ℤ) s).1
      apply Complex.ext
      · rfl
      · simpa using him
    have hder_re : ((deriv (D.Γ_C ((j + 1 : ℕ) : ℤ)) (s : ℂ)).2).re =
        (deriv (C.Γ ((j + 1 : ℕ) : ℤ)) s).2 := by
      have hfun : C.Γ ((j + 1 : ℕ) : ℤ) = D.Γ ((j + 1 : ℕ) : ℤ) :=
        funext (hCD ((j + 1 : ℕ) : ℤ))
      rw [hfun, D.deriv_Γ_eq_re2 ((j + 1 : ℕ) : ℤ) s]
      rfl
    dsimp only [h_C]
    rw [hΓ_re, ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hder_re]
    simp [det2]
  · -- Part 2: `S_fwd t = -det2 (V_star (z_c t)) (deriv (C.Γ 0) t)` at regular `t`
    intro t e_t χ_t hreg_t
    let z_t : Fin d.period × RadianTorus := (z.1, radianLiftProj (C.Γ 0 t))
    let Y_t : ℝ × ℝ := deriv (C.Γ 0) t
    obtain ⟨C_v, hCv⟩ := (hV_rec z_t e_t Y_t χ_t hreg_t).2 (χ_t / 3) (by linarith [hreg_t.1])
    have hreg_fwd : ∀ j : ℕ,
        IsScheduleRegular A d ((scheduleMap A d)^[j] z_t)
          (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z_t j) e_t)
          (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z_t j) Y_t) χ_t := by
      intro j
      induction j with
      | zero => simpa [cocycleProdGen, matApp_one_eq] using hreg_t
      | succ k ih =>
          rcases ih with ⟨hχ, hdet, hEf, hYf, hEb, hYb⟩
          let w_k := (scheduleMap A d)^[k] z_t
          let M_k := scheduleDerivMat A d w_k
          let E_k := matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z_t k) e_t
          let Y_k := matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z_t k) Y_t
          have hpush : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ),
              det2 (matApp M u) (matApp M v) = M.det * det2 u v := fun M u v => by
            rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
          have hdet1 : det2 (matApp M_k E_k) (matApp M_k Y_k) ≠ 0 := by
            rw [hpush, scheduleDerivMat_det, one_mul]; exact hdet
          have hcoc_f : ∀ (v : ℝ × ℝ) (n : ℕ),
              matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleMap A d w_k) n)
                (matApp M_k v) =
              matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) w_k (n + 1)) v := by
            intro v n
            induction n with
            | zero =>
                change matApp 1 (matApp M_k v) = matApp (M_k * 1) v
                rw [matApp_one_eq, Matrix.mul_one]
            | succ m ihm =>
                change matApp (scheduleDerivMat A d ((scheduleMap A d)^[m] (scheduleMap A d w_k)) * _) _ =
                  matApp (scheduleDerivMat A d ((scheduleMap A d)^[m + 1] w_k) * _) _
                rw [matApp_mul_eq, ihm, Function.iterate_succ_apply, ← matApp_mul_eq]
          have hcoc_b : ∀ (v : ℝ × ℝ) (n : ℕ),
              matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
                (scheduleMap A d w_k) (n + 1)) (matApp M_k v) =
              matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) w_k n) v := by
            intro v n
            induction n with
            | zero =>
                change matApp (scheduleInvDerivMat A d (scheduleMap A d w_k) * 1) (matApp M_k v) =
                  matApp 1 v
                rw [Matrix.mul_one, scheduleInvDerivMat_scheduleMap, ← matApp_mul_eq]
                have hu : IsUnit M_k.det := by rw [scheduleDerivMat_det]; exact isUnit_one
                rw [Matrix.nonsing_inv_mul _ hu]
            | succ m ihm =>
                change matApp (scheduleInvDerivMat A d
                  ((scheduleInvMap A d)^[m + 1] (scheduleMap A d w_k)) * _) (matApp M_k v) =
                  matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[m] w_k) * _) v
                rw [matApp_mul_eq, ihm, Function.iterate_succ_apply,
                  scheduleInvMap_scheduleMap, ← matApp_mul_eq]
          have hshift_lim : ∀ {g : ℕ → ℝ} {L : ℝ},
              Tendsto (fun n : ℕ => g n / (n : ℝ)) atTop (𝓝 L) →
              Tendsto (fun n : ℕ => g (n + 1) / (n : ℝ)) atTop (𝓝 L) := by
            intro g L hg
            have h1 := hg.comp (tendsto_add_atTop_nat 1)
            have hrat : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
              have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
                tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
              rw [add_zero] at h0
              refine h0.congr' ?_
              filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
              have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp
            have hm := h1.mul hrat
            rw [mul_one] at hm
            refine hm.congr' ?_
            filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
            have hne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
            dsimp only [Function.comp_apply]
            field_simp
          have hshift_back : ∀ {g : ℕ → ℝ} {L : ℝ},
              Tendsto (fun n : ℕ => g (n + 1) / (n : ℝ)) atTop (𝓝 L) →
              Tendsto (fun n : ℕ => g n / (n : ℝ)) atTop (𝓝 L) := by
            intro g L hg
            have hrat : Tendsto (fun n : ℕ => ((n : ℝ)) / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
              have h0 : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ)))
                  atTop (𝓝 (1 - 0)) :=
                tendsto_const_nhds.sub
                  ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp
                    (tendsto_add_atTop_nat 1))
              rw [sub_zero] at h0
              refine h0.congr fun n => ?_
              have hne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
              push_cast; field_simp; ring
            have hm := hg.mul hrat
            rw [mul_one] at hm
            have hcomp := hm.comp (tendsto_sub_atTop_nat 1)
            refine hcomp.congr' ?_
            filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
            dsimp only [Function.comp_apply]
            have hsub : n - 1 + 1 = n := by omega
            have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hne2 : (((n - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hsub]
            field_simp
          rw [Function.iterate_succ_apply']
          change IsScheduleRegular A d (scheduleMap A d w_k) (matApp (M_k * _) e_t)
            (matApp (M_k * _) Y_t) χ_t
          rw [matApp_mul_eq, matApp_mul_eq]
          refine ⟨hχ, hdet1, ?_, ?_, ?_, ?_⟩
          · exact (hshift_lim hEf).congr fun n => by rw [hcoc_f E_k n]
          · exact (hshift_lim hYf).congr fun n => by rw [hcoc_f Y_k n]
          · exact hshift_back (hEb.congr fun n => by rw [← hcoc_b E_k n])
          · exact hshift_back (hYb.congr fun n => by rw [← hcoc_b Y_k n])
    -- Identify each `j`-th term with `det2 (V_star (z_f (j + 1))) (Y_f (j + 1)) - det2 (V_star (z_f j)) (Y_f j)`!
    let z_f : ℕ → Fin d.period × RadianTorus := fun j => (scheduleMap A d)^[j] z_t
    let Y_f : ℕ → ℝ × ℝ := fun j =>
      matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z_t j) Y_t
    have hΓ_iter : ∀ j : ℕ, C.Γ (j : ℤ) t = scheduleLiftIter A d z.1.val j (C.Γ 0 t) := by
      intro j
      induction j with
      | zero => rfl
      | succ k ih =>
          have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
          rw [hc, C.transport (k : ℤ) t, ih]
          rfl
    have hder_iter : ∀ j : ℕ, deriv (C.Γ (j : ℤ)) t = Y_f j := by
      intro j
      dsimp [Y_f, z_t]
      rw [cocycleFwd_eq_scheduleLiftDerivIter]
      induction j with
      | zero => simp [scheduleLiftDerivIter, matApp_one_eq, Y_t]
      | succ k ih =>
          have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
          have hd_k : HasDerivAt (C.Γ (k : ℤ)) (deriv (C.Γ (k : ℤ)) t) t :=
            (C.analytic (k : ℤ) t trivial).differentiableAt.hasDerivAt
          have hd_1 : HasDerivAt (fun s => (C.Γ (k : ℤ) s).1) (deriv (C.Γ (k : ℤ)) t).1 t :=
            hd_k.fst
          have hd_2 : HasDerivAt (fun s => (C.Γ (k : ℤ) s).2) (deriv (C.Γ (k : ℤ)) t).2 t :=
            hd_k.snd
          have hd_sin : HasDerivAt (fun s => Real.sin (C.Γ (k : ℤ) s).1)
              (Real.cos (C.Γ (k : ℤ) t).1 * (deriv (C.Γ (k : ℤ)) t).1) t :=
            hd_1.sin
          have hd_fst : HasDerivAt
              (fun s => 2 * (C.Γ (k : ℤ) s).1 +
                A * d.entry (z.1.val + (k : ℤ)).natAbs * Real.sin (C.Γ (k : ℤ) s).1 -
                (C.Γ (k : ℤ) s).2)
              (2 * (deriv (C.Γ (k : ℤ)) t).1 +
                A * d.entry (z.1.val + (k : ℤ)).natAbs *
                  (Real.cos (C.Γ (k : ℤ) t).1 * (deriv (C.Γ (k : ℤ)) t).1) -
                (deriv (C.Γ (k : ℤ)) t).2) t :=
            ((hd_1.const_mul 2).add (hd_sin.const_mul _)).sub hd_2
          have hfn : C.Γ ((k + 1 : ℕ) : ℤ) =
              (fun s => (2 * (C.Γ (k : ℤ) s).1 +
                A * d.entry (z.1.val + (k : ℤ)).natAbs * Real.sin (C.Γ (k : ℤ) s).1 -
                (C.Γ (k : ℤ) s).2, (C.Γ (k : ℤ) s).1)) := by
            funext s; rw [hc, C.transport (k : ℤ) s]; rfl
          have hval_eq : matApp (scheduleLiftDeriv A d (z.1.val + (k : ℤ)) (C.Γ (k : ℤ) t))
              (deriv (C.Γ (k : ℤ)) t) =
              (2 * (deriv (C.Γ (k : ℤ)) t).1 +
                A * d.entry (z.1.val + (k : ℤ)).natAbs *
                  (Real.cos (C.Γ (k : ℤ) t).1 * (deriv (C.Γ (k : ℤ)) t).1) -
                (deriv (C.Γ (k : ℤ)) t).2, (deriv (C.Γ (k : ℤ)) t).1) := by
            ext <;> simp [scheduleLiftDeriv, matApp]
            ring
          have hd_step : HasDerivAt (C.Γ ((k + 1 : ℕ) : ℤ))
              (matApp (scheduleLiftDeriv A d (z.1.val + (k : ℤ)) (C.Γ (k : ℤ) t))
                (deriv (C.Γ (k : ℤ)) t)) t := by
            rw [hfn, hval_eq]
            exact hd_fst.prodMk hd_1
          rw [hd_step.deriv, ih, hΓ_iter k]
          dsimp [scheduleLiftDerivIter]
          rw [matApp_mul_eq]
    have hterm_eq : ∀ j : ℕ,
        det2 (A * d.entry (z.1.val + j) * Real.sin (C.Γ (j : ℤ) t).1, 0)
          (deriv (C.Γ ((j + 1 : ℕ) : ℤ)) t) =
        det2 (V_star (z_f (j + 1))) (Y_f (j + 1)) - det2 (V_star (z_f j)) (Y_f j) := by
      intro j
      have hv := (hV_rec (z_f j) _ _ χ_t (hreg_fwd j)).1
      have hz1 : z_f (j + 1) = scheduleMap A d (z_f j) := Function.iterate_succ_apply' _ j z_t
      have hY1 : Y_f (j + 1) = matApp (scheduleDerivMat A d (z_f j)) (Y_f j) := by
        dsimp [Y_f, z_f]; rw [← matApp_mul_eq]; rfl
      have hpush : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ),
          det2 (matApp M u) (matApp M v) = M.det * det2 u v := fun M u v => by
        rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
      have hstep_v : det2 (A * d.entry (z_f j).1.val * sineRad (z_f j).2.1, 0) (Y_f (j + 1)) =
          det2 (V_star (z_f (j + 1))) (Y_f (j + 1)) - det2 (V_star (z_f j)) (Y_f j) := by
        rw [hz1, hv, hY1]
        have hadd : det2 (matApp (scheduleDerivMat A d (z_f j)) (V_star (z_f j)) +
            (A * d.entry (z_f j).1.val * sineRad (z_f j).2.1, 0))
            (matApp (scheduleDerivMat A d (z_f j)) (Y_f j)) =
            det2 (matApp (scheduleDerivMat A d (z_f j)) (V_star (z_f j)))
              (matApp (scheduleDerivMat A d (z_f j)) (Y_f j)) +
            det2 (A * d.entry (z_f j).1.val * sineRad (z_f j).2.1, 0)
              (matApp (scheduleDerivMat A d (z_f j)) (Y_f j)) := by
          simp [det2]; ring
        rw [hadd, hpush, scheduleDerivMat_det, one_mul]
        ring
      rw [← hstep_v, hder_iter (j + 1)]
      congr 2
      have hzf_eq : z_f j = (idxOfInt d ((z.1.val : ℤ) + (j : ℤ)),
          radianLiftProj (C.Γ (j : ℤ) t)) := by
        dsimp [z_f, z_t]
        rw [scheduleMap_iter_radianLiftProj, hΓ_iter j]
      rw [hzf_eq]
      dsimp only [radianLiftProj]
      have hentry := idxOfInt_entry d ((z.1.val : ℤ) + (j : ℤ))
      have hnat : ((z.1.val : ℤ) + (j : ℤ)).natAbs = z.1.val + j := by omega
      rw [hentry, hnat]
      rfl
    have hfwd_decay : Tendsto (fun N : ℕ => det2 (V_star (z_f N)) (Y_f N)) atTop (𝓝 0) := by
      have hY_lt := hreg_t.2.2.2.1.eventually (gt_mem_nhds (by linarith [hreg_t.1] : -(2 * χ_t / 3) > -χ_t))
      have hbd : ∀ᶠ N : ℕ in atTop,
          |det2 (V_star (z_f N)) (Y_f N)| ≤ (2 * max C_v 0) * Real.exp (-(χ_t / 3) * (N : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℕ), hY_lt] with N hN hYN
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hYn_le : norm2 (Y_f N) ≤ Real.exp (-(2 * χ_t / 3) * (N : ℝ)) := by
          by_cases h0 : norm2 (Y_f N) = 0
          · rw [h0]; exact Real.exp_nonneg _
          · have hpos : 0 < norm2 (Y_f N) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
            rw [← Real.exp_log hpos]
            exact Real.exp_le_exp.mpr ((div_lt_iff₀ hN_pos).mp hYN).le
        have hVn_le : norm2 (V_star (z_f N)) ≤ max C_v 0 * Real.exp ((χ_t / 3) * (N : ℝ)) :=
          ((hCv N).1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
        calc |det2 (V_star (z_f N)) (Y_f N)|
            ≤ 2 * norm2 (V_star (z_f N)) * norm2 (Y_f N) :=
              SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _
          _ ≤ 2 * (max C_v 0 * Real.exp ((χ_t / 3) * (N : ℝ))) *
                Real.exp (-(2 * χ_t / 3) * (N : ℝ)) := by
              have h1 := mul_le_mul hVn_le hYn_le (Real.sqrt_nonneg _)
                (mul_nonneg (le_max_right _ _) (Real.exp_nonneg _))
              nlinarith
          _ = (2 * max C_v 0) * (Real.exp ((χ_t / 3) * (N : ℝ)) *
                Real.exp (-(2 * χ_t / 3) * (N : ℝ))) := by ring
          _ = (2 * max C_v 0) * Real.exp (-(χ_t / 3) * (N : ℝ)) := by
              rw [← Real.exp_add]; congr 2; ring
      have hexp0 : Tendsto (fun N : ℕ => (2 * max C_v 0) * Real.exp (-(χ_t / 3) * (N : ℝ)))
          atTop (𝓝 0) := by
        simpa using (SmallParameterStandardMap.Rigidity.CanonicalCurve.tendsto_exp_neg_mul_nat
          (c := χ_t / 3) (by linarith [hreg_t.1])).const_mul (2 * max C_v 0)
      exact squeeze_zero_norm' hbd hexp0
    have hhas : HasSum (fun j : ℕ =>
        det2 (A * d.entry (z.1.val + j) * Real.sin (C.Γ (j : ℤ) t).1, 0)
          (deriv (C.Γ ((j + 1 : ℕ) : ℤ)) t))
        (-det2 (V_star z_t) Y_t) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · have htel : ∀ N : ℕ,
            (∑ j ∈ Finset.range N,
              det2 (A * d.entry (z.1.val + j) * Real.sin (C.Γ (j : ℤ) t).1, 0)
                (deriv (C.Γ ((j + 1 : ℕ) : ℤ)) t)) =
            det2 (V_star (z_f N)) (Y_f N) - det2 (V_star z_t) Y_t := by
          intro N
          induction N with
          | zero => simp [z_f, Y_f, cocycleProdGen, matApp_one_eq]
          | succ m ih => rw [Finset.sum_range_succ, ih, hterm_eq m]; ring
        simp_rw [htel]
        simpa only [zero_sub] using hfwd_decay.sub_const (det2 (V_star z_t) Y_t)
      · have hY_lt := hreg_t.2.2.2.1.eventually (gt_mem_nhds (by linarith [hreg_t.1] : -(χ_t / 2) > -χ_t))
        rw [Filter.eventually_atTop] at hY_lt
        obtain ⟨N₁, hN₁⟩ := hY_lt
        rw [← summable_nat_add_iff (max N₁ 1)]
        let K_b : ℝ := |A| * (|d.entry 0| + |d.entry 1| + 1) + 1
        refine Summable.of_norm_bounded
          (g := fun m : ℕ => (2 * K_b) * Real.exp (-(χ_t / 2) * (((m + max N₁ 1 : ℕ) : ℝ)))) ?_ ?_
        · have hrew : (fun m : ℕ => (2 * K_b) * Real.exp (-(χ_t / 2) * (((m + max N₁ 1 : ℕ) : ℝ)))) =
              (fun m : ℕ => ((2 * K_b) * Real.exp (-(χ_t / 2) * ((max N₁ 1 : ℕ) : ℝ))) *
                (Real.exp (-(χ_t / 2))) ^ m) := by
            funext m
            rw [← Real.exp_natCast_mul]
            push_cast
            rw [mul_assoc (2 * K_b), ← Real.exp_add]
            congr 2; ring
          rw [hrew]
          exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
            (Real.exp_lt_one_iff.mpr (by linarith [hreg_t.1]))).mul_left _
        · intro m
          set j := m + max N₁ 1
          have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hYj1_lt := hN₁ (j + 1) (by omega)
          have hY_le : norm2 (Y_f (j + 1)) ≤ Real.exp (-(χ_t / 2) * (j : ℝ)) := by
            by_cases h0 : norm2 (Y_f (j + 1)) = 0
            · rw [h0]; exact Real.exp_nonneg _
            · have hpos : 0 < norm2 (Y_f (j + 1)) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
              rw [← Real.exp_log hpos]
              apply Real.exp_le_exp.mpr
              have h1 := ((div_lt_iff₀ hj_pos).mp hYj1_lt).le
              have hj_le : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
              dsimp only [Y_f, z_t, Y_t]
              nlinarith [hreg_t.1]
          have hb_le : norm2 (A * d.entry (z.1.val + j) * Real.sin (C.Γ (j : ℤ) t).1, (0 : ℝ)) ≤ K_b := by
            unfold norm2 normSq2
            dsimp only
            rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_mul, abs_mul]
            have hsin1 : |Real.sin (C.Γ (j : ℤ) t).1| ≤ 1 := Real.abs_sin_le_one _
            have hKb : |A| * |d.entry (z.1.val + j)| ≤ K_b := by
              have h1 : |d.entry (z.1.val + j)| ≤ |d.entry 0| + |d.entry 1| + 1 := by
                cases d with
                | constant => simp [SineSchedule.entry]
                | alternating γ =>
                    dsimp [SineSchedule.entry]
                    split_ifs <;> simp <;> linarith [abs_nonneg γ]
              calc |A| * |d.entry (z.1.val + j)|
                  ≤ |A| * (|d.entry 0| + |d.entry 1| + 1) :=
                    mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
                _ ≤ K_b := by dsimp [K_b]; linarith
            calc |A| * |d.entry (z.1.val + j)| * |Real.sin (C.Γ (j : ℤ) t).1|
                ≤ K_b * 1 := mul_le_mul hKb hsin1 (abs_nonneg _) (by dsimp [K_b]; positivity)
              _ = K_b := mul_one K_b
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, hder_iter (j + 1)]
          calc |det2 (A * d.entry (z.1.val + j) * Real.sin (C.Γ (j : ℤ) t).1, 0) (Y_f (j + 1))|
              ≤ 2 * norm2 (A * d.entry (z.1.val + j) * Real.sin (C.Γ (j : ℤ) t).1, 0) *
                  norm2 (Y_f (j + 1)) :=
                SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _
            _ ≤ 2 * K_b * Real.exp (-(χ_t / 2) * (j : ℝ)) := by
                have hm := mul_le_mul hb_le hY_le (Real.sqrt_nonneg _) (by dsimp [K_b]; positivity)
                nlinarith
    exact hhas.tsum_eq

/-! ### Euclidean `norm2` helpers, Cramer backward transfer, 4 past estimates, and
`variable_scale_rigidity_test` (`R27` Proof L74–102) -/

private lemma norm2_zero_eq : norm2 (0 : ℝ × ℝ) = 0 := by
  simp [norm2, normSq2]

private lemma abs_fst_le_norm2 (u : ℝ × ℝ) : |u.1| ≤ norm2 u := by
  unfold norm2 normSq2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma abs_snd_le_norm2 (u : ℝ × ℝ) : |u.2| ≤ norm2 u := by
  unfold norm2 normSq2
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma norm2_le_abs_add_abs (u : ℝ × ℝ) : norm2 u ≤ |u.1| + |u.2| := by
  unfold norm2 normSq2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : |u.1| ^ 2 = u.1 ^ 2 := sq_abs u.1
  have h2 : |u.2| ^ 2 = u.2 ^ 2 := sq_abs u.2
  nlinarith [abs_nonneg u.1, abs_nonneg u.2]

private lemma norm2_smul_eq (c : ℝ) (u : ℝ × ℝ) : norm2 (c • u) = |c| * norm2 u := by
  unfold norm2 normSq2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hsq : (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm2_add_le (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have hnn : 0 ≤ norm2 u + norm2 v := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold norm2 normSq2
  refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
  have hu_sq : Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hv_sq : Real.sqrt (v.1 ^ 2 + v.2 ^ 2) ^ 2 = v.1 ^ 2 + v.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hcs : u.1 * v.1 + u.2 * v.2 ≤
      Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    by_cases hneg : u.1 * v.1 + u.2 * v.2 ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  calc (u + v).1 ^ 2 + (u + v).2 ^ 2
      = (u.1 ^ 2 + u.2 ^ 2) + (v.1 ^ 2 + v.2 ^ 2) + 2 * (u.1 * v.1 + u.2 * v.2) := by
        simp; ring
    _ ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ^ 2 + Real.sqrt (v.1 ^ 2 + v.2 ^ 2) ^ 2 +
          2 * (Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.sqrt (v.1 ^ 2 + v.2 ^ 2)) := by
        rw [hu_sq, hv_sq]; linarith
    _ = (Real.sqrt (u.1 ^ 2 + u.2 ^ 2) + Real.sqrt (v.1 ^ 2 + v.2 ^ 2)) ^ 2 := by ring

private lemma norm2_neg_eq (u : ℝ × ℝ) : norm2 (-u) = norm2 u := by
  simpa using norm2_smul_eq (-1) u

private lemma norm2_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    norm2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm2_zero_eq]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (norm2_add_le _ _).trans (add_le_add le_rfl ih)

private lemma geom_exp_sum_le {c : ℝ} (hc : 0 < c) (l : ℕ) :
    (∑ j ∈ Finset.range l, Real.exp (c * (j : ℝ))) ≤
      (Real.exp c - 1)⁻¹ * Real.exp (c * (l : ℝ)) := by
  have hec_gt1 : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
  have hec_ne1 : Real.exp c ≠ 1 := hec_gt1.ne'
  have hsub_pos : 0 < Real.exp c - 1 := by linarith
  have hrew : (∑ j ∈ Finset.range l, Real.exp (c * (j : ℝ))) =
      ∑ j ∈ Finset.range l, (Real.exp c) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_natCast_mul, mul_comm]
  rw [hrew, geom_sum_eq hec_ne1]
  have hpow : (Real.exp c) ^ l = Real.exp (c * (l : ℝ)) := by
    rw [← Real.exp_natCast_mul, mul_comm]
  rw [hpow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hsub_pos.le)

private lemma sin_quad_rem_le (a b : ℝ) :
    |Real.sin b - Real.sin a - Real.cos a * (b - a)| ≤ |b - a| ^ 2 := by
  let φ : ℝ → ℝ := fun s => Real.sin s - Real.sin a - Real.cos a * (s - a)
  have hφ_a : φ a = 0 := by simp [φ]
  have hφ_der : ∀ s : ℝ, HasDerivAt φ (Real.cos s - Real.cos a) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => Real.sin x - Real.sin a) (Real.cos s) s :=
      (Real.hasDerivAt_sin s).sub_const (Real.sin a)
    have hid : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
    have h2 : HasDerivAt (fun x : ℝ => Real.cos a * (x - a)) (Real.cos a) s := by
      have h2' : HasDerivAt (fun x : ℝ => Real.cos a * (x - a)) (Real.cos a * 1) s :=
        (hid.sub_const a).const_mul (Real.cos a)
      rwa [mul_one] at h2'
    exact h1.sub h2
  have hcos_lip : ∀ s ∈ Set.uIcc a b, ‖deriv φ s‖ ≤ |b - a| := by
    intro s hs
    rw [(hφ_der s).deriv, Real.norm_eq_abs]
    have h1 : |Real.cos s - Real.cos a| ≤ |s - a| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul s a
    have h2 : |s - a| ≤ |b - a| := by
      rw [Set.mem_uIcc] at hs
      rw [abs_le]
      rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have hab : 0 ≤ b - a := by linarith
        rw [abs_of_nonneg hab]; constructor <;> linarith
      · have hab : b - a ≤ 0 := by linarith
        rw [abs_of_nonpos hab]; constructor <;> linarith
    exact h1.trans h2
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hφ_der s).differentiableAt) hcos_lip (convex_uIcc a b)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hφ_a, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← sq] at hmvt
  exact hmvt

private lemma analytic_lipschitz_and_bound_on_Icc {α β α₁ β₁ : ℝ} {g : ℝ → ℝ}
    (hsub : Icc α₁ β₁ ⊆ Ioo α β) (_hα₁β₁ : α₁ ≤ β₁)
    (hg : AnalyticOnNhd ℝ g (Ioo α β)) :
    ∃ M_g L_g : ℝ, 1 ≤ M_g ∧ 1 ≤ L_g ∧
      (∀ x ∈ Icc α₁ β₁, |g x| ≤ M_g) ∧
      (∀ x ∈ Icc α₁ β₁, ∀ y ∈ Icc α₁ β₁, |g x - g y| ≤ L_g * |x - y|) := by
  have hg_cont : ContinuousOn g (Icc α₁ β₁) := hg.continuousOn.mono hsub
  have hd_cont : ContinuousOn (deriv g) (Icc α₁ β₁) := (hg.deriv).continuousOn.mono hsub
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  refine ⟨max M₀ 1, max L₀ 1, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro x hx
    have hx_bd : |g x| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ x hx
    exact hx_bd.trans (le_max_left _ _)
  · intro x hx y hy
    have hdiff : ∀ s ∈ Icc α₁ β₁, DifferentiableAt ℝ g s :=
      fun s hs => (hg s (hsub hs)).differentiableAt
    have hbd : ∀ s ∈ Icc α₁ β₁, ‖deriv g s‖ ≤ max L₀ 1 :=
      fun s hs => (hL₀ s hs).trans (le_max_left _ _)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd (convex_Icc α₁ β₁) hy hx
    simpa only [Real.norm_eq_abs] using hmvt

private lemma cramer_basis_decomp {d₀ : ℝ} {e y : ℝ × ℝ}
    (hbr : d₀ * det2 e y = 1) (v : ℝ × ℝ) :
    (d₀ * det2 v y) • e + (d₀ * det2 e v) • y = v := by
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    unfold det2 at hbr ⊢
    linear_combination v.1 * hbr
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    unfold det2 at hbr ⊢
    linear_combination v.2 * hbr

private lemma frameComp_det2_self_eq_one {B : Matrix (Fin 2) (Fin 2) ℝ} {y : ℝ × ℝ}
    (hB : B.det ≠ 0) (hy : y ≠ 0) :
    B.det * det2 (frameComp B y) y = 1 := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  let w := matApp B y
  have hw_ne : w ≠ 0 := by
    intro h0
    have hm : matApp (B⁻¹ * B) y = matApp B⁻¹ w := matApp_mul_eq _ _ _
    rw [Matrix.nonsing_inv_mul B hu, matApp_one_eq, h0] at hm
    apply hy; rw [hm]; simp [matApp]
  have hnsq_pos : 0 < normSq2 w := by
    unfold normSq2
    by_cases h1 : w.1 = 0
    · have h2 : w.2 ≠ 0 := fun h2 => hw_ne (Prod.ext h1 h2)
      linarith [sq_pos_of_ne_zero h2, sq_nonneg w.1]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg w.2]
  have hy_eq : y = matApp B⁻¹ w := by
    dsimp [w]; rw [← matApp_mul_eq, Matrix.nonsing_inv_mul B hu, matApp_one_eq]
  have hpush : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u₁ u₂ : ℝ × ℝ),
      det2 (matApp M u₁) (matApp M u₂) = M.det * det2 u₁ u₂ := fun M u₁ u₂ => by
    rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
  have heuc_det : det2 (eucComp w) w = 1 := by
    have hne := hnsq_pos.ne'
    calc det2 (eucComp w) w
        = normSq2 w * (normSq2 w)⁻¹ := by unfold det2 eucComp normSq2; ring
      _ = 1 := mul_inv_cancel₀ hne
  unfold frameComp
  change B.det * det2 (matApp B⁻¹ (eucComp w)) y = 1
  conv_lhs => rw [hy_eq]
  rw [hpush, heuc_det, mul_one, ← Matrix.det_mul, Matrix.mul_nonsing_inv B hu, Matrix.det_one]

private lemma scalar_matrix_of_det2_basis_zero {u v : ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (huv : det2 u v ≠ 0)
    (h_vv : det2 v (matApp M v) = 0)
    (h_uv : det2 u (matApp M v) + det2 v (matApp M u) = 0)
    (h_uu : det2 u (matApp M u) = 0) :
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  have hspan : ∀ α β : ℝ, det2 (α • u + β • v) (matApp M (α • u + β • v)) = 0 := by
    intro α β
    have hlin : det2 (α • u + β • v) (matApp M (α • u + β • v)) =
        α ^ 2 * det2 u (matApp M u) +
          α * β * (det2 u (matApp M v) + det2 v (matApp M u)) +
          β ^ 2 * det2 v (matApp M v) := by
      simp only [det2, matApp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [hlin, h_uu, h_uv, h_vv]
    ring
  have hall : ∀ w : ℝ × ℝ, det2 w (matApp M w) = 0 := by
    intro w
    set d := det2 u v
    have hw_comb : d • w = (det2 w v) • u + (det2 u w) • v := by
      ext <;> simp [det2, d] <;> ring
    have hd_sq : d ^ 2 * det2 w (matApp M w) = det2 (d • w) (matApp M (d • w)) := by
      simp [det2, matApp]; ring
    have h0 : d ^ 2 * det2 w (matApp M w) = 0 := by
      rw [hd_sq, hw_comb]; exact hspan _ _
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 huv)
  have h10 : M 1 0 = 0 := by
    have h := hall (1, 0)
    simpa [det2, matApp] using h
  have h01 : M 0 1 = 0 := by
    have h := hall (0, 1)
    dsimp [det2, matApp] at h
    linarith
  have hdiag : M 0 0 = M 1 1 := by
    have h := hall (1, 1)
    dsimp [det2, matApp] at h
    linarith
  exact ⟨h01, h10, hdiag⟩

private lemma scheduleLiftDeriv_inv_eq (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d j z)⁻¹ =
      !![(0 : ℝ), 1; -1, 2 + A * d.entry j.natAbs * Real.cos z.1] := by
  have hdet : (scheduleLiftDeriv A d j z).det = 1 := by
    simp [scheduleLiftDeriv, Matrix.det_fin_two]
  rw [matrix_fin2_inv_eq, hdet, inv_one, one_smul]
  ext u v
  fin_cases u <;> fin_cases v <;> simp [scheduleLiftDeriv]

/-- Finite-term approximate differentiability of `x ↦ scheduleSecantTerm A d i₀ (C.Γ 0 x) (e_fn x) (V_bar x) (a_fn x) k`
at any `t ∈ Ioo α β` where `HasApproxDerivAt c_fn (c_dag t) t` (`R27` Proof L93). -/
private lemma exists_hasApproxDerivAt_secantTerm {A : ℝ} {d : SineSchedule} {i₀ : ℤ}
    {z₀ E Y : ℝ × ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E Y B.det)
    {D₀_fn y_fn V_bar : ℝ → ℝ × ℝ} {c_fn a_fn : ℝ → ℝ} {α β t c_dag_t : ℝ}
    (ht : t ∈ Ioo α β)
    (hD₀_ana : AnalyticOnNhd ℝ D₀_fn Set.univ)
    (hy_ana : AnalyticOnNhd ℝ y_fn Set.univ)
    (hV_ana : AnalyticOnNhd ℝ V_bar (Ioo α β))
    (ha_ana : AnalyticOnNhd ℝ a_fn (Ioo α β))
    (hc_der : HasApproxDerivAt c_fn c_dag_t t)
    (k : ℕ) :
    ∃ d_k : ℝ, HasApproxDerivAt (fun x =>
      scheduleSecantTerm A d i₀ (C.Γ 0 x) (D₀_fn x + (c_fn x) • y_fn x) (V_bar x) (a_fn x) k)
      d_k t := by
  -- Helper 1: for any `u : ℝ → ℝ × ℝ` differentiable at `t`, `x ↦ scheduleVecPast A d i₀ (C.Γ 0 x) (u x) l`
  -- is differentiable at `t`, and `scheduleVecPast` is linear in its vector input!
  have hvec_lin : ∀ (l : ℕ) (x : ℝ) (u v : ℝ × ℝ) (c : ℝ),
      scheduleVecPast A d i₀ (C.Γ 0 x) (u + c • v) l =
        scheduleVecPast A d i₀ (C.Γ 0 x) u l + c • scheduleVecPast A d i₀ (C.Γ 0 x) v l := by
    intro l
    induction l with
    | zero => intro x u v c; rfl
    | succ m ih =>
        intro x u v c
        have hstep : ∀ w : ℝ × ℝ,
            scheduleVecPast A d i₀ (C.Γ 0 x) w (m + 1) =
              matApp (scheduleLiftDeriv A d (i₀ + (-((m + 1 : ℕ) : ℤ)))
                (scheduleTwoSidedOrb A d i₀ (C.Γ 0 x) (-((m + 1 : ℕ) : ℤ))))⁻¹
                (scheduleVecPast A d i₀ (C.Γ 0 x) w m) := fun _ => rfl
        rw [hstep, hstep, hstep, ih]
        ext <;> simp [matApp] <;> ring
  have hcos_diff : ∀ m : ℕ,
      DifferentiableAt ℝ (fun x => Real.cos (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1) t := fun m => by
    have hΓ := (C.analytic (-((m + 1 : ℕ) : ℤ)) t trivial).differentiableAt
    exact (Real.differentiableAt_cos).comp t hΓ.fst
  have hsin_diff : ∀ m : ℕ,
      DifferentiableAt ℝ (fun x => Real.sin (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1) t := fun m => by
    have hΓ := (C.analytic (-((m + 1 : ℕ) : ℤ)) t trivial).differentiableAt
    exact (Real.differentiableAt_sin).comp t hΓ.fst
  have hvec_diff : ∀ (u : ℝ → ℝ × ℝ), DifferentiableAt ℝ u t →
      ∀ l : ℕ, DifferentiableAt ℝ (fun x => scheduleVecPast A d i₀ (C.Γ 0 x) (u x) l) t := by
    intro u hu l
    induction l with
    | zero => exact hu
    | succ m ih =>
        have hrew : (fun x => scheduleVecPast A d i₀ (C.Γ 0 x) (u x) (m + 1)) =
            (fun x =>
              let prev := scheduleVecPast A d i₀ (C.Γ 0 x) (u x) m
              let c_m := 2 + A * d.entry (i₀ + (-((m + 1 : ℕ) : ℤ))).natAbs *
                Real.cos (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1
              (prev.2, -prev.1 + c_m * prev.2)) := by
          funext x
          change matApp (scheduleLiftDeriv A d (i₀ + (-((m + 1 : ℕ) : ℤ)))
            (scheduleTwoSidedOrb A d i₀ (C.Γ 0 x) (-((m + 1 : ℕ) : ℤ))))⁻¹ _ = _
          rw [canonicalCurve_twoSidedOrb_negSucc_eq, scheduleLiftDeriv_inv_eq]
          ext <;> simp [matApp]
        rw [hrew]
        have hcm : DifferentiableAt ℝ (fun x =>
            2 + A * d.entry (i₀ + (-((m + 1 : ℕ) : ℤ))).natAbs *
              Real.cos (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1) t :=
          (differentiableAt_const 2).add ((hcos_diff m).const_mul _)
        exact ih.snd.prodMk (ih.fst.neg.add (hcm.mul ih.snd))
  have hvar_diff : ∀ l : ℕ,
      DifferentiableAt ℝ (fun x => scheduleVarPast A d i₀ (C.Γ 0 x) (V_bar x) (a_fn x) l) t := by
    intro l
    induction l with
    | zero => exact (hV_ana t ht).differentiableAt
    | succ m ih =>
        have hrew : (fun x => scheduleVarPast A d i₀ (C.Γ 0 x) (V_bar x) (a_fn x) (m + 1)) =
            (fun x =>
              let prev := scheduleVarPast A d i₀ (C.Γ 0 x) (V_bar x) (a_fn x) m
              let K_m := A * d.entry (i₀ + (-((m + 1 : ℕ) : ℤ))).natAbs
              let b1 := a_fn x * K_m * Real.sin (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1
              let c_m := 2 + K_m * Real.cos (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1
              (prev.2, -(prev.1 - b1) + c_m * prev.2)) := by
          funext x
          change matApp (scheduleLiftDeriv A d (i₀ + (-((m + 1 : ℕ) : ℤ)))
            (scheduleTwoSidedOrb A d i₀ (C.Γ 0 x) (-((m + 1 : ℕ) : ℤ))))⁻¹ _ = _
          rw [canonicalCurve_twoSidedOrb_negSucc_eq, scheduleLiftDeriv_inv_eq]
          ext <;> (simp only [matApp, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_sub, Prod.snd_sub]; ring)
        rw [hrew]
        have ha_d := (ha_ana t ht).differentiableAt
        have hb1 : DifferentiableAt ℝ (fun x =>
            a_fn x * (A * d.entry (i₀ + (-((m + 1 : ℕ) : ℤ))).natAbs) *
              Real.sin (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1) t :=
          (ha_d.mul_const _).mul (hsin_diff m)
        have hcm : DifferentiableAt ℝ (fun x =>
            2 + (A * d.entry (i₀ + (-((m + 1 : ℕ) : ℤ))).natAbs) *
              Real.cos (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1) t :=
          (differentiableAt_const 2).add ((hcos_diff m).const_mul _)
        have h1 : DifferentiableAt ℝ (fun x =>
            -((scheduleVarPast A d i₀ (C.Γ 0 x) (V_bar x) (a_fn x) m).1 -
              a_fn x * (A * d.entry (i₀ + (-((m + 1 : ℕ) : ℤ))).natAbs) *
                Real.sin (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1) +
            (2 + (A * d.entry (i₀ + (-((m + 1 : ℕ) : ℤ))).natAbs) *
              Real.cos (C.Γ (-((m + 1 : ℕ) : ℤ)) x).1) *
              (scheduleVarPast A d i₀ (C.Γ 0 x) (V_bar x) (a_fn x) m).2) t :=
          (ih.fst.sub hb1).neg.add (hcm.mul ih.snd)
        exact ih.snd.prodMk h1
  -- Express `scheduleSecantTerm` at index `k` as `-K_k * p₁(x) * p₂(x) * p₃(x)` where `p₁, p₂` have
  -- `HasApproxDerivAt` at `t` and `p₃` is `DifferentiableAt ℝ · t`!
  let K_k : ℝ := A * d.entry (i₀ + (-((k + 1 : ℕ) : ℤ))).natAbs
  let P_D : ℕ → ℝ → ℝ × ℝ := fun l x => scheduleVecPast A d i₀ (C.Γ 0 x) (D₀_fn x) l
  let P_y : ℕ → ℝ → ℝ × ℝ := fun l x => scheduleVecPast A d i₀ (C.Γ 0 x) (y_fn x) l
  let p₁ : ℝ → ℝ := fun x => (P_D k x).2 + c_fn x * (P_y k x).2
  let p₂ : ℝ → ℝ := fun x => (P_D (k + 1) x).1 + c_fn x * (P_y (k + 1) x).1
  let p₃ : ℝ → ℝ := fun x =>
    -Real.sin (C.Γ (-((k + 1 : ℕ) : ℤ)) x).1 *
        (scheduleVarPast A d i₀ (C.Γ 0 x) (V_bar x) (a_fn x) (k + 1)).1 +
      a_fn x * Real.cos (C.Γ (-((k + 1 : ℕ) : ℤ)) x).1
  have hp1_der : ∃ d1 : ℝ, HasApproxDerivAt p₁ d1 t := by
    have hdD := ((hvec_diff D₀_fn (hD₀_ana t trivial).differentiableAt k).snd).hasDerivAt
    have hdy := ((hvec_diff y_fn (hy_ana t trivial).differentiableAt k).snd).hasDerivAt
    exact ⟨_, HasApproxDerivAt.add_fn (HasDerivAt.hasApproxDerivAt_of_real hdD)
      (HasApproxDerivAt.mul_fn hc_der (HasDerivAt.hasApproxDerivAt_of_real hdy))⟩
  have hp2_der : ∃ d2 : ℝ, HasApproxDerivAt p₂ d2 t := by
    have hdD := ((hvec_diff D₀_fn (hD₀_ana t trivial).differentiableAt (k + 1)).fst).hasDerivAt
    have hdy := ((hvec_diff y_fn (hy_ana t trivial).differentiableAt (k + 1)).fst).hasDerivAt
    exact ⟨_, HasApproxDerivAt.add_fn (HasDerivAt.hasApproxDerivAt_of_real hdD)
      (HasApproxDerivAt.mul_fn hc_der (HasDerivAt.hasApproxDerivAt_of_real hdy))⟩
  have hp3_der : ∃ d3 : ℝ, HasApproxDerivAt p₃ d3 t := by
    have hd3 : DifferentiableAt ℝ p₃ t :=
      ((hsin_diff k).neg.mul (hvar_diff (k + 1)).fst).add
        ((ha_ana t ht).differentiableAt.mul (hcos_diff k))
    exact ⟨_, HasDerivAt.hasApproxDerivAt_of_real hd3.hasDerivAt⟩
  obtain ⟨d1, hd1⟩ := hp1_der
  obtain ⟨d2, hd2⟩ := hp2_der
  obtain ⟨d3, hd3⟩ := hp3_der
  have hprod := HasApproxDerivAt.const_mul_fn (-K_k)
    (HasApproxDerivAt.mul_fn (HasApproxDerivAt.mul_fn hd1 hd2) hd3)
  have hrew : (fun x => scheduleSecantTerm A d i₀ (C.Γ 0 x)
      (D₀_fn x + (c_fn x) • y_fn x) (V_bar x) (a_fn x) k) =
      (fun x => (-K_k) * ((p₁ x * p₂ x) * p₃ x)) := by
    funext x
    unfold scheduleSecantTerm scheduleLiftDeriv2
    dsimp only
    rw [canonicalCurve_twoSidedOrb_negSucc_eq, hvec_lin k, hvec_lin (k + 1)]
    dsimp only [p₁, p₂, p₃, P_D, P_y, K_k, det2]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hrew]
  exact ⟨_, hprod⟩

private noncomputable def curvePastMinv (A : ℝ) (d : SineSchedule) (z_idx : ℕ)
    {Y₀ e₀ Y : ℝ × ℝ} {detB : ℝ} (C : CanonicalStableCurve A d z_idx Y₀ e₀ Y detB)
    (x : ℝ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (scheduleLiftDeriv A d ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ))) (C.Γ (-((j + 1 : ℕ) : ℤ)) x))⁻¹

private noncomputable def curvePastTransfer (A : ℝ) (d : SineSchedule) (z_idx : ℕ)
    {Y₀ e₀ Y : ℝ × ℝ} {detB : ℝ} (C : CanonicalStableCurve A d z_idx Y₀ e₀ Y detB)
    (e_fn : ℝ → ℝ × ℝ) (x : ℝ) (j l : ℕ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (detB * det2 v (scheduleVecPast A d z_idx (C.Γ 0 x) (deriv (C.Γ 0) x) j)) •
      scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x) l +
    (detB * det2 (scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x) j) v) •
      scheduleVecPast A d z_idx (C.Γ 0 x) (deriv (C.Γ 0) x) l

private lemma curvePastMinv_e_step {A : ℝ} {d : SineSchedule} {z_idx : ℕ}
    {Y₀ e₀ Y : ℝ × ℝ} {detB : ℝ} (C : CanonicalStableCurve A d z_idx Y₀ e₀ Y detB)
    (e_fn : ℝ → ℝ × ℝ) (x : ℝ) (j : ℕ) :
    scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x) (j + 1) =
      matApp (curvePastMinv A d z_idx C x j)
        (scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x) j) := by
  dsimp [curvePastMinv]
  change matApp (scheduleLiftDeriv A d ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ)))
    (scheduleTwoSidedOrb A d z_idx (C.Γ 0 x) (-((j + 1 : ℕ) : ℤ))))⁻¹ _ = _
  rw [canonicalCurve_twoSidedOrb_negSucc_eq]
  have hc : (-((j + 1 : ℕ) : ℤ)) = -((j : ℤ) + 1) := by push_cast; ring
  rw [hc]

private lemma curvePastMinv_det {A : ℝ} {d : SineSchedule} {z_idx : ℕ}
    {Y₀ e₀ Y : ℝ × ℝ} {detB : ℝ} (C : CanonicalStableCurve A d z_idx Y₀ e₀ Y detB)
    (x : ℝ) (j : ℕ) :
    (curvePastMinv A d z_idx C x j).det = 1 := by
  dsimp [curvePastMinv]
  rw [scheduleLiftDeriv_inv_eq]
  simp [Matrix.det_fin_two]

private lemma det2_matApp_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring

private lemma curvePastTransfer_self {A : ℝ} {d : SineSchedule} {z_idx : ℕ}
    {Y₀ e₀ Y : ℝ × ℝ} {detB : ℝ} (C : CanonicalStableCurve A d z_idx Y₀ e₀ Y detB)
    {e_fn : ℝ → ℝ × ℝ} {x : ℝ}
    (hbr : detB * det2 (e_fn x) (deriv (C.Γ 0) x) = 1) (j : ℕ) (v : ℝ × ℝ) :
    curvePastTransfer A d z_idx C e_fn x j j v = v := by
  have hbr_j : detB * det2 (scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x) j)
      (scheduleVecPast A d z_idx (C.Γ 0 x) (deriv (C.Γ 0) x) j) = 1 := by
    induction j with
    | zero => exact hbr
    | succ m ih =>
        rw [curvePastMinv_e_step C e_fn x m, curvePastMinv_e_step C (deriv (C.Γ 0)) x m,
          det2_matApp_eq, curvePastMinv_det, one_mul, ih]
  exact cramer_basis_decomp hbr_j v

private lemma curvePastTransfer_duhamel {A : ℝ} {d : SineSchedule} {z_idx : ℕ}
    {Y₀ e₀ Y : ℝ × ℝ} {detB : ℝ} (C : CanonicalStableCurve A d z_idx Y₀ e₀ Y detB)
    {e_fn : ℝ → ℝ × ℝ} {x : ℝ}
    (hbr : detB * det2 (e_fn x) (deriv (C.Γ 0) x) = 1)
    (δ r : ℕ → ℝ × ℝ)
    (hrec : ∀ j : ℕ, δ (j + 1) = matApp (curvePastMinv A d z_idx C x j) (δ j) + r j)
    (l : ℕ) :
    δ l = curvePastTransfer A d z_idx C e_fn x 0 l (δ 0) +
      ∑ j ∈ Finset.range l, curvePastTransfer A d z_idx C e_fn x (j + 1) l (r j) := by
  have htr_step : ∀ (j m : ℕ) (v : ℝ × ℝ),
      matApp (curvePastMinv A d z_idx C x m) (curvePastTransfer A d z_idx C e_fn x j m v) =
        curvePastTransfer A d z_idx C e_fn x j (m + 1) v := by
    intro j m v
    dsimp only [curvePastTransfer]
    rw [curvePastMinv_e_step C e_fn x m, curvePastMinv_e_step C (deriv (C.Γ 0)) x m]
    ext <;> (simp only [matApp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring)
  induction l with
  | zero => simp [curvePastTransfer_self C hbr 0]
  | succ m ih =>
      rw [hrec m, ih]
      have hlin_sum : ∀ s : Finset ℕ, ∀ g : ℕ → ℝ × ℝ,
          matApp (curvePastMinv A d z_idx C x m) (∑ j ∈ s, g j) =
            ∑ j ∈ s, matApp (curvePastMinv A d z_idx C x m) (g j) := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp [matApp]
        | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihs]
            ext <;> (simp only [matApp, Prod.fst_add, Prod.snd_add]; ring)
      have hlin_add : ∀ u₁ u₂ : ℝ × ℝ,
          matApp (curvePastMinv A d z_idx C x m) (u₁ + u₂) =
            matApp (curvePastMinv A d z_idx C x m) u₁ +
              matApp (curvePastMinv A d z_idx C x m) u₂ := by
        intro u₁ u₂
        ext <;> (simp only [matApp, Prod.fst_add, Prod.snd_add]; ring)
      rw [hlin_add, htr_step, hlin_sum]
      have hsum_step : (∑ j ∈ Finset.range m,
          matApp (curvePastMinv A d z_idx C x m)
            (curvePastTransfer A d z_idx C e_fn x (j + 1) m (r j))) =
          ∑ j ∈ Finset.range m, curvePastTransfer A d z_idx C e_fn x (j + 1) (m + 1) (r j) :=
        Finset.sum_congr rfl fun j _ => htr_step (j + 1) m (r j)
      rw [hsum_step, Finset.sum_range_succ, curvePastTransfer_self C hbr (m + 1) (r m), add_assoc]

private lemma curvePastTransfer_norm2_le {A η C₀ : ℝ} {d : SineSchedule} {z_idx : ℕ}
    {Y₀ e₀ Y : ℝ × ℝ} {detB : ℝ} (C : CanonicalStableCurve A d z_idx Y₀ e₀ Y detB)
    {e_fn : ℝ → ℝ × ℝ} {x : ℝ} (hη : 0 < η) (hC₀ : 1 ≤ C₀)
    (he_bd : ∀ m : ℕ, norm2 (scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x) m) ≤
      C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (m : ℝ)))
    (hy_bd : ∀ m : ℕ, norm2 (scheduleVecPast A d z_idx (C.Γ 0 x) (deriv (C.Γ 0) x) m) ≤
      C₀ * Real.exp ((1002 / 1000 : ℝ) * η * (m : ℝ)))
    {j l : ℕ} (hjl : j ≤ l) (v : ℝ × ℝ) :
    norm2 (curvePastTransfer A d z_idx C e_fn x j l v) ≤
      (4 * |detB| * C₀ ^ 2 + 1) *
        Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
          (3 / 1000 : ℝ) * (j : ℝ))) * norm2 v := by
  let e_past : ℕ → ℝ × ℝ := scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x)
  let y_past : ℕ → ℝ × ℝ := scheduleVecPast A d z_idx (C.Γ 0 x) (deriv (C.Γ 0) x)
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀]
  have hjl_R : (j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hjl
  have h2det_nn : 0 ≤ 2 * |detB| * C₀ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg detB)) (sq_nonneg C₀)
  have h1 : norm2 ((detB * det2 v (y_past j)) • e_past l) ≤
      (2 * |detB| * C₀ ^ 2) *
        Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
          (3 / 1000 : ℝ) * (j : ℝ))) * norm2 v := by
    rw [norm2_smul_eq, abs_mul]
    have hd1 : |det2 v (y_past j)| ≤
        2 * norm2 v * (C₀ * Real.exp ((1002 / 1000 : ℝ) * η * (j : ℝ))) :=
      (SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _).trans
        (mul_le_mul_of_nonneg_left (hy_bd j)
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    have he1 := he_bd l
    have hexp_le : Real.exp ((1002 / 1000 : ℝ) * η * (j : ℝ)) *
        Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) ≤
        Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
          (3 / 1000 : ℝ) * (j : ℝ))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsub_nn : 0 ≤ η * ((l : ℝ) - (j : ℝ)) :=
        mul_nonneg hη.le (sub_nonneg.mpr hjl_R)
      linarith only [hsub_nn]
    calc (|detB| * |det2 v (y_past j)|) * norm2 (e_past l)
        ≤ (|detB| * (2 * norm2 v * (C₀ * Real.exp ((1002 / 1000 : ℝ) * η * (j : ℝ))))) *
            (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)) he1
            (Real.sqrt_nonneg _)
            (mul_nonneg (abs_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
                (mul_nonneg hC₀_pos.le (Real.exp_nonneg _))))
      _ = (2 * |detB| * C₀ ^ 2 * norm2 v) *
            (Real.exp ((1002 / 1000 : ℝ) * η * (j : ℝ)) *
              Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ))) := by ring
      _ ≤ (2 * |detB| * C₀ ^ 2 * norm2 v) *
            Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
              (3 / 1000 : ℝ) * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg h2det_nn (Real.sqrt_nonneg _))
      _ = _ := by ring
  have h2 : norm2 ((detB * det2 (e_past j) v) • y_past l) ≤
      (2 * |detB| * C₀ ^ 2) *
        Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
          (3 / 1000 : ℝ) * (j : ℝ))) * norm2 v := by
    rw [norm2_smul_eq, abs_mul]
    have hd2 : |det2 (e_past j) v| ≤
        2 * (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (j : ℝ))) * norm2 v :=
      (SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (he_bd j) (by norm_num)) (Real.sqrt_nonneg _))
    have hy1 := hy_bd l
    have hexp_eq : Real.exp (-(999 / 1000 : ℝ) * η * (j : ℝ)) *
        Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) =
        Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
          (3 / 1000 : ℝ) * (j : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (|detB| * |det2 (e_past j) v|) * norm2 (y_past l)
        ≤ (|detB| * (2 * (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (j : ℝ))) * norm2 v)) *
            (C₀ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)) hy1
            (Real.sqrt_nonneg _)
            (mul_nonneg (abs_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num)
                (mul_nonneg hC₀_pos.le (Real.exp_nonneg _))) (Real.sqrt_nonneg _)))
      _ = (2 * |detB| * C₀ ^ 2 * norm2 v) *
            (Real.exp (-(999 / 1000 : ℝ) * η * (j : ℝ)) *
              Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) := by ring
      _ = _ := by rw [hexp_eq]; ring
  calc norm2 (curvePastTransfer A d z_idx C e_fn x j l v)
      ≤ norm2 ((detB * det2 v (y_past j)) • e_past l) +
          norm2 ((detB * det2 (e_past j) v) • y_past l) := norm2_add_le _ _
    _ ≤ (4 * |detB| * C₀ ^ 2) *
          Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
            (3 / 1000 : ℝ) * (j : ℝ))) * norm2 v := by linarith only [h1, h2]
    _ ≤ (4 * |detB| * C₀ ^ 2 + 1) *
          Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
            (3 / 1000 : ℝ) * (j : ℝ))) * norm2 v :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
            (Real.sqrt_nonneg _)

/-- **Past `sin` / `cos` difference estimate on `E_bin` (`R27` Proof L87–88, Estimate 1)**:
along the canonical curve `C`, past phase differences satisfy
`|sin (Γ_{-(l+1)}(x).1) - sin (Γ_{-(l+1)}(t).1)| ≤ C_trig * |x - t| * exp(1.02 η l)`
and similarly for `cos`, for all `x ∈ E_bin` and all `l : ℕ`. -/
private lemma past_trig_diff_on_bin {A α β α₁ β₁ η C₀ : ℝ} {d : SineSchedule} {z_idx : ℕ}
    {Y₀ e₀ Y : ℝ × ℝ} {detB : ℝ}
    (C : CanonicalStableCurve A d z_idx Y₀ e₀ Y detB)
    (hη : 0 < η) (hC₀ : 1 ≤ C₀)
    (hIcc_Ioo : Icc α₁ β₁ ⊆ Ioo α β) (hα₁β₁ : α₁ ≤ β₁)
    {e_fn : ℝ → ℝ × ℝ} {E_bin : Set ℝ} {t : ℝ}
    (hE_sub : E_bin ⊆ Icc α₁ β₁) (ht_E : t ∈ E_bin)
    (hbr_t : detB * det2 (e_fn t) (deriv (C.Γ 0) t) = 1)
    (he_t : ∀ m : ℕ, norm2 (scheduleVecPast A d z_idx (C.Γ 0 t) (e_fn t) m) ≤
      C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (m : ℝ)))
    (hy_t : ∀ m : ℕ, norm2 (scheduleVecPast A d z_idx (C.Γ 0 t) (deriv (C.Γ 0) t) m) ≤
      C₀ * Real.exp ((1002 / 1000 : ℝ) * η * (m : ℝ))) :
    ∃ K_max C_trig : ℝ, 0 < K_max ∧ 0 < C_trig ∧
      (∀ m : ℤ, |A * d.entry m.natAbs| ≤ K_max) ∧
      ∀ x ∈ E_bin, ∀ l : ℕ,
        |Real.sin (C.Γ (-((l + 1 : ℕ) : ℤ)) x).1 - Real.sin (C.Γ (-((l + 1 : ℕ) : ℤ)) t).1| ≤
          C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) ∧
        |Real.cos (C.Γ (-((l + 1 : ℕ) : ℤ)) x).1 - Real.cos (C.Γ (-((l + 1 : ℕ) : ℤ)) t).1| ≤
          C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) := by
  have ht_Icc : t ∈ Icc α₁ β₁ := hE_sub ht_E
  let z_p : ℝ → ℕ → ℝ × ℝ := fun x l => C.Γ (-(l : ℤ)) x
  let C_tr : ℝ := 4 * |detB| * C₀ ^ 2 + 1
  have hCtr_pos : 0 < C_tr := by
    dsimp [C_tr]
    have hnn : 0 ≤ 4 * |detB| * C₀ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg detB)) (sq_nonneg C₀)
    linarith only [hnn]
  have htr_t : ∀ {j l : ℕ}, j ≤ l → ∀ v : ℝ × ℝ,
      norm2 (curvePastTransfer A d z_idx C e_fn t j l v) ≤
        C_tr * Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
          (3 / 1000 : ℝ) * (j : ℝ))) * norm2 v :=
    fun hjl v => curvePastTransfer_norm2_le C hη hC₀ he_t hy_t hjl v
  let K_max : ℝ := |A| * (|d.entry 0| + |d.entry 1| + 1) + 1
  have hKmax_pos : 0 < K_max := by
    dsimp [K_max]
    have hnn : 0 ≤ |A| * (|d.entry 0| + |d.entry 1| + 1) :=
      mul_nonneg (abs_nonneg A) (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one)
    linarith only [hnn]
  have hK_entry_int : ∀ m : ℤ, |A * d.entry m.natAbs| ≤ K_max := fun m => by
    rw [abs_mul]
    have h1 : |d.entry m.natAbs| ≤ |d.entry 0| + |d.entry 1| + 1 := by
      cases d with
      | constant => simp [SineSchedule.entry]
      | alternating γ' =>
          dsimp [SineSchedule.entry]
          split_ifs <;> simp <;> linarith [abs_nonneg γ']
    calc |A| * |d.entry m.natAbs|
        ≤ |A| * (|d.entry 0| + |d.entry 1| + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
      _ ≤ K_max := le_add_of_nonneg_right zero_le_one
  have hΓ1_ana : AnalyticOnNhd ℝ (fun s => (C.Γ 0 s).1) (Ioo α β) := fun s _ =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := C.Γ 0) (C.analytic 0 s trivial)
  have hΓ2_ana : AnalyticOnNhd ℝ (fun s => (C.Γ 0 s).2) (Ioo α β) := fun s _ =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := C.Γ 0) (C.analytic 0 s trivial)
  obtain ⟨_, L_Γ1, _, hLΓ1_ge1, _, hΓ1_lip⟩ :=
    analytic_lipschitz_and_bound_on_Icc hIcc_Ioo hα₁β₁ hΓ1_ana
  obtain ⟨_, L_Γ2, _, hLΓ2_ge1, _, hΓ2_lip⟩ :=
    analytic_lipschitz_and_bound_on_Icc hIcc_Ioo hα₁β₁ hΓ2_ana
  let L_Γ : ℝ := L_Γ1 + L_Γ2
  have hΓ0_lip : ∀ x ∈ E_bin, norm2 (z_p x 0 - z_p t 0) ≤ L_Γ * |x - t| := fun x hx => by
    calc norm2 (C.Γ 0 x - C.Γ 0 t)
        ≤ |(C.Γ 0 x).1 - (C.Γ 0 t).1| + |(C.Γ 0 x).2 - (C.Γ 0 t).2| := norm2_le_abs_add_abs _
      _ ≤ L_Γ1 * |x - t| + L_Γ2 * |x - t| :=
          add_le_add (hΓ1_lip x (hE_sub hx) t ht_Icc) (hΓ2_lip x (hE_sub hx) t ht_Icc)
      _ = L_Γ * |x - t| := (add_mul _ _ _).symm
  let C_lin : ℝ := C_tr * L_Γ + 1
  have hLΓ_pos : 0 < L_Γ := by dsimp [L_Γ]; linarith only [hLΓ1_ge1, hLΓ2_ge1]
  have hClin_ge1 : 1 ≤ C_lin := by
    exact le_add_of_nonneg_left (mul_pos hCtr_pos hLΓ_pos).le
  have hClin_pos : 0 < C_lin := zero_lt_one.trans_le hClin_ge1
  let Q_quad : ℝ := 4 * C_tr * K_max * C_lin ^ 2 * Real.exp ((3 / 1000 : ℝ) * η) *
    (Real.exp ((1005 / 1000 : ℝ) * η) - 1)⁻¹ + 1
  have hQ_pos : 0 < Q_quad := by
    have hexp_gt1 : 1 < Real.exp ((1005 / 1000 : ℝ) * η) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hη])
    have hsub_pos : 0 < Real.exp ((1005 / 1000 : ℝ) * η) - 1 := by linarith only [hexp_gt1]
    dsimp [Q_quad]
    positivity
  let δ₀ : ℝ := C_lin / Q_quad
  have hδ₀_pos : 0 < δ₀ := div_pos hClin_pos hQ_pos
  have hz_step_rec : ∀ (x : ℝ) (j : ℕ),
      z_p x (j + 1) - z_p t (j + 1) =
        matApp (curvePastMinv A d z_idx C t j) (z_p x j - z_p t j) +
          (0, A * d.entry ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs *
            (Real.sin (z_p x j).2 - Real.sin (z_p t j).2 -
              Real.cos (z_p t j).2 * ((z_p x j).2 - (z_p t j).2))) := by
    intro x j
    have hz_inv : ∀ s : ℝ, z_p s (j + 1) =
        scheduleLiftInv A d ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ))) (z_p s j) := by
      intro s
      change C.Γ (-((j + 1 : ℕ) : ℤ)) s =
        scheduleLiftInv A d ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ))) (C.Γ (-(j : ℤ)) s)
      rw [← canonicalCurve_past_eq C (j + 1) s, ← canonicalCurve_past_eq C j s]
      have hidx : (z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ)) =
          (z_idx : ℤ) - ((j + 1 : ℕ) : ℤ) := by omega
      rw [hidx]
      rfl
    have hzp1_fst : (z_p t (j + 1)).1 = (z_p t j).2 := by
      rw [hz_inv t]; rfl
    have hminv_eq : curvePastMinv A d z_idx C t j =
        (scheduleLiftDeriv A d ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ))) (z_p t (j + 1)))⁻¹ := rfl
    rw [hminv_eq]
    generalize (z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ)) = m_j at hz_inv ⊢
    rw [scheduleLiftDeriv_inv_eq, hzp1_fst, hz_inv x, hz_inv t]
    ext <;> (simp only [scheduleLiftInv, matApp, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]; ring)
  have hz_small_range : ∀ x ∈ E_bin, ∀ l : ℕ,
      |x - t| * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) ≤ δ₀ →
      norm2 (z_p x l - z_p t l) ≤
        2 * C_lin * |x - t| * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) := by
    intro x hx l
    induction l using Nat.strong_induction_on with
    | ind l ih =>
        intro hsmall_l
        set Δ := |x - t|
        have hΔ_nn : 0 ≤ Δ := abs_nonneg _
        let r_z : ℕ → ℝ × ℝ := fun j =>
          (0, A * d.entry ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs *
            (Real.sin (z_p x j).2 - Real.sin (z_p t j).2 -
              Real.cos (z_p t j).2 * ((z_p x j).2 - (z_p t j).2)))
        have hduh := curvePastTransfer_duhamel C hbr_t (fun m => z_p x m - z_p t m) r_z
          (hz_step_rec x) l
        rw [hduh]
        have hlin_bd : norm2 (curvePastTransfer A d z_idx C e_fn t 0 l (z_p x 0 - z_p t 0)) ≤
            C_lin * Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) := by
          calc norm2 (curvePastTransfer A d z_idx C e_fn t 0 l (z_p x 0 - z_p t 0))
              ≤ C_tr * Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (0 : ℕ)) +
                  (3 / 1000 : ℝ) * (0 : ℕ))) * norm2 (z_p x 0 - z_p t 0) :=
                htr_t (Nat.zero_le l) _
            _ ≤ C_tr * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) * (L_Γ * Δ) := by
                have heq : η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (0 : ℕ)) +
                    (3 / 1000 : ℝ) * (0 : ℕ)) = (1002 / 1000 : ℝ) * η * (l : ℝ) := by
                  push_cast; ring
                rw [heq]
                exact mul_le_mul_of_nonneg_left (hΓ0_lip x hx)
                  (mul_nonneg hCtr_pos.le (Real.exp_nonneg _))
            _ = (C_tr * L_Γ) * Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) := by ac_rfl
            _ ≤ C_lin * Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hΔ_nn)
                  (Real.exp_nonneg _)
        have hquad_bd : norm2 (∑ j ∈ Finset.range l,
            curvePastTransfer A d z_idx C e_fn t (j + 1) l (r_z j)) ≤
            C_lin * Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) := by
          have hterm_j : ∀ j ∈ Finset.range l,
              norm2 (curvePastTransfer A d z_idx C e_fn t (j + 1) l (r_z j)) ≤
                (4 * C_tr * K_max * C_lin ^ 2 * Real.exp ((3 / 1000 : ℝ) * η) * Δ ^ 2 *
                  Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) *
                Real.exp ((1005 / 1000 : ℝ) * η * (j : ℝ)) := by
            intro j hj
            have hjl : j < l := Finset.mem_range.mp hj
            have hj1_le : j + 1 ≤ l := hjl
            have hsmall_j : Δ * Real.exp ((102 / 100 : ℝ) * η * (j : ℝ)) ≤ δ₀ := by
              refine le_trans ?_ hsmall_l
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hΔ_nn
              have hjl_R : (j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hjl.le
              exact mul_le_mul_of_nonneg_left hjl_R (by positivity)
            have hih_j := ih j hjl hsmall_j
            have hrz_bd : norm2 (r_z j) ≤
                (4 * K_max * C_lin ^ 2 * Δ ^ 2) *
                  Real.exp ((2004 / 1000 : ℝ) * η * (j : ℝ)) := by
              unfold norm2 normSq2
              dsimp only [r_z]
              rw [sq (0 : ℝ), mul_zero, zero_add, Real.sqrt_sq_eq_abs, abs_mul]
              have hsin_q := sin_quad_rem_le (z_p t j).2 (z_p x j).2
              have hsnd_le : |(z_p x j).2 - (z_p t j).2| ≤ norm2 (z_p x j - z_p t j) :=
                abs_snd_le_norm2 (z_p x j - z_p t j)
              have hsq_le : |(z_p x j).2 - (z_p t j).2| ^ 2 ≤
                  (2 * C_lin * Δ * Real.exp ((1002 / 1000 : ℝ) * η * (j : ℝ))) ^ 2 := by
                rw [sq, sq]
                exact mul_self_le_mul_self (abs_nonneg _) (hsnd_le.trans hih_j)
              have hexp_sq : (Real.exp ((1002 / 1000 : ℝ) * η * (j : ℝ))) ^ 2 =
                  Real.exp ((2004 / 1000 : ℝ) * η * (j : ℝ)) := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              calc |A * d.entry ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs| *
                      |Real.sin (z_p x j).2 - Real.sin (z_p t j).2 -
                        Real.cos (z_p t j).2 * ((z_p x j).2 - (z_p t j).2)|
                  ≤ K_max * (2 * C_lin * Δ * Real.exp ((1002 / 1000 : ℝ) * η * (j : ℝ))) ^ 2 :=
                    mul_le_mul (hK_entry_int _) (hsin_q.trans hsq_le) (abs_nonneg _) hKmax_pos.le
                _ = (4 * K_max * C_lin ^ 2 * Δ ^ 2) *
                      (Real.exp ((1002 / 1000 : ℝ) * η * (j : ℝ))) ^ 2 := by
                    rw [mul_pow, mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
                    ac_rfl
                _ = _ := by rw [hexp_sq]
            have htr_j := htr_t hj1_le (r_z j)
            have hexp_comb : Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
                (3 / 1000 : ℝ) * ((j + 1 : ℕ) : ℝ))) *
                Real.exp ((2004 / 1000 : ℝ) * η * (j : ℝ)) ≤
                Real.exp ((3 / 1000 : ℝ) * η) *
                  Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) *
                  Real.exp ((1005 / 1000 : ℝ) * η * (j : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              push_cast
              linarith only [hη]
            calc norm2 (curvePastTransfer A d z_idx C e_fn t (j + 1) l (r_z j))
                ≤ C_tr * Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
                    (3 / 1000 : ℝ) * ((j + 1 : ℕ) : ℝ))) *
                  ((4 * K_max * C_lin ^ 2 * Δ ^ 2) *
                    Real.exp ((2004 / 1000 : ℝ) * η * (j : ℝ))) :=
                  htr_j.trans (mul_le_mul_of_nonneg_left hrz_bd
                    (mul_nonneg hCtr_pos.le (Real.exp_nonneg _)))
              _ = (4 * C_tr * K_max * C_lin ^ 2 * Δ ^ 2) *
                    (Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
                        (3 / 1000 : ℝ) * ((j + 1 : ℕ) : ℝ))) *
                      Real.exp ((2004 / 1000 : ℝ) * η * (j : ℝ))) := by ac_rfl
              _ ≤ (4 * C_tr * K_max * C_lin ^ 2 * Δ ^ 2) *
                    (Real.exp ((3 / 1000 : ℝ) * η) *
                      Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) *
                      Real.exp ((1005 / 1000 : ℝ) * η * (j : ℝ))) :=
                  mul_le_mul_of_nonneg_left hexp_comb
                    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCtr_pos.le)
                      hKmax_pos.le) (sq_nonneg C_lin)) (sq_nonneg Δ))
              _ = _ := by ac_rfl
          have hgeom := geom_exp_sum_le (c := (1005 / 1000 : ℝ) * η) (by positivity) l
          have hexp_102 : Real.exp ((1005 / 1000 : ℝ) * η * (l : ℝ)) ≤
              Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hηl : 0 ≤ η * (l : ℝ) := by positivity
            linarith only [hηl]
          have hQ_small : Q_quad * (Δ * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ))) ≤ C_lin := by
            calc Q_quad * (Δ * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)))
                ≤ Q_quad * δ₀ := mul_le_mul_of_nonneg_left hsmall_l hQ_pos.le
              _ = C_lin := by dsimp [δ₀]; exact mul_div_cancel₀ _ hQ_pos.ne'
          have hcoef_q_nn : 0 ≤ 4 * C_tr * K_max * C_lin ^ 2 * Real.exp ((3 / 1000 : ℝ) * η) *
              Δ ^ 2 * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (by norm_num) hCtr_pos.le) hKmax_pos.le) (sq_nonneg C_lin)) (Real.exp_nonneg _))
              (sq_nonneg Δ)) (Real.exp_nonneg _)
          calc norm2 (∑ j ∈ Finset.range l, curvePastTransfer A d z_idx C e_fn t (j + 1) l (r_z j))
              ≤ ∑ j ∈ Finset.range l,
                  norm2 (curvePastTransfer A d z_idx C e_fn t (j + 1) l (r_z j)) :=
                norm2_finset_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range l,
                  (4 * C_tr * K_max * C_lin ^ 2 * Real.exp ((3 / 1000 : ℝ) * η) * Δ ^ 2 *
                    Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) *
                  Real.exp ((1005 / 1000 : ℝ) * η * (j : ℝ)) :=
                Finset.sum_le_sum hterm_j
            _ = (4 * C_tr * K_max * C_lin ^ 2 * Real.exp ((3 / 1000 : ℝ) * η) * Δ ^ 2 *
                  Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) *
                ∑ j ∈ Finset.range l, Real.exp ((1005 / 1000 : ℝ) * η * (j : ℝ)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (4 * C_tr * K_max * C_lin ^ 2 * Real.exp ((3 / 1000 : ℝ) * η) * Δ ^ 2 *
                  Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) *
                ((Real.exp ((1005 / 1000 : ℝ) * η) - 1)⁻¹ *
                  Real.exp (((1005 / 1000 : ℝ) * η) * (l : ℝ))) :=
                mul_le_mul_of_nonneg_left hgeom hcoef_q_nn
            _ ≤ Q_quad * (Δ * Real.exp ((1005 / 1000 : ℝ) * η * (l : ℝ))) *
                  (Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) := by
                have hQ_ge : 4 * C_tr * K_max * C_lin ^ 2 * Real.exp ((3 / 1000 : ℝ) * η) *
                    (Real.exp ((1005 / 1000 : ℝ) * η) - 1)⁻¹ ≤ Q_quad := by
                  exact le_add_of_nonneg_right zero_le_one
                have h1 : (4 * C_tr * K_max * C_lin ^ 2 * Real.exp ((3 / 1000 : ℝ) * η) * Δ ^ 2 *
                    Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) *
                    ((Real.exp ((1005 / 1000 : ℝ) * η) - 1)⁻¹ *
                      Real.exp (((1005 / 1000 : ℝ) * η) * (l : ℝ))) =
                    (4 * C_tr * K_max * C_lin ^ 2 * Real.exp ((3 / 1000 : ℝ) * η) *
                      (Real.exp ((1005 / 1000 : ℝ) * η) - 1)⁻¹) *
                    (Δ * Real.exp ((1005 / 1000 : ℝ) * η * (l : ℝ)) *
                      (Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)))) := by
                  rw [sq Δ]
                  ac_rfl
                rw [h1, mul_assoc Q_quad]
                exact mul_le_mul_of_nonneg_right hQ_ge
                  (mul_nonneg (mul_nonneg hΔ_nn (Real.exp_nonneg _))
                    (mul_nonneg hΔ_nn (Real.exp_nonneg _)))
            _ ≤ Q_quad * (Δ * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ))) *
                  (Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hexp_102 hΔ_nn) hQ_pos.le)
                  (mul_nonneg hΔ_nn (Real.exp_nonneg _))
            _ ≤ C_lin * (Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) :=
                mul_le_mul_of_nonneg_right hQ_small (mul_nonneg hΔ_nn (Real.exp_nonneg _))
            _ = C_lin * Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) := (mul_assoc _ _ _).symm
        calc norm2 (curvePastTransfer A d z_idx C e_fn t 0 l (z_p x 0 - z_p t 0) +
                ∑ j ∈ Finset.range l, curvePastTransfer A d z_idx C e_fn t (j + 1) l (r_z j))
            ≤ norm2 (curvePastTransfer A d z_idx C e_fn t 0 l (z_p x 0 - z_p t 0)) +
                norm2 (∑ j ∈ Finset.range l,
                  curvePastTransfer A d z_idx C e_fn t (j + 1) l (r_z j)) :=
              norm2_add_le _ _
          _ ≤ 2 * C_lin * Δ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) := by
              rw [two_mul, add_mul, add_mul]
              exact add_le_add hlin_bd hquad_bd
  let C_trig : ℝ := (2 * C_lin + 2 / δ₀ + 1) * Real.exp ((102 / 100 : ℝ) * η)
  refine ⟨K_max, C_trig, hKmax_pos, by dsimp [C_trig]; positivity, hK_entry_int, ?_⟩
  intro x hx l
  have hexp_shift : Real.exp ((102 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) =
      Real.exp ((102 / 100 : ℝ) * η) * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm, Real.exp_add]
  by_cases hsm : |x - t| * Real.exp ((102 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) ≤ δ₀
  · have hbd := hz_small_range x hx (l + 1) hsm
    have hfst : |(z_p x (l + 1)).1 - (z_p t (l + 1)).1| ≤
        (2 * C_lin * Real.exp ((102 / 100 : ℝ) * η)) * |x - t| *
          Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) := by
      have hexp_le : Real.exp ((1002 / 1000 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) ≤
          Real.exp ((102 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by
          have h1 : 0 ≤ η * ((l + 1 : ℕ) : ℝ) := by positivity
          linarith only [h1])
      calc |(z_p x (l + 1)).1 - (z_p t (l + 1)).1|
          ≤ norm2 (z_p x (l + 1) - z_p t (l + 1)) :=
            abs_fst_le_norm2 (z_p x (l + 1) - z_p t (l + 1))
        _ ≤ 2 * C_lin * |x - t| * Real.exp ((102 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) :=
            hbd.trans (mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (mul_nonneg (by norm_num) hClin_pos.le) (abs_nonneg _)))
        _ = _ := by rw [hexp_shift]; ac_rfl
    have hle_C : 2 * C_lin * Real.exp ((102 / 100 : ℝ) * η) ≤ C_trig := by
      dsimp [C_trig]
      exact mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (div_pos (by norm_num : (0 : ℝ) < 2) hδ₀_pos).le).trans
          (le_add_of_nonneg_right zero_le_one)) (Real.exp_nonneg _)
    have hsin_l : |Real.sin (z_p x (l + 1)).1 - Real.sin (z_p t (l + 1)).1| ≤
        |(z_p x (l + 1)).1 - (z_p t (l + 1)).1| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul
        (z_p x (l + 1)).1 (z_p t (l + 1)).1
    have hcos_l : |Real.cos (z_p x (l + 1)).1 - Real.cos (z_p t (l + 1)).1| ≤
        |(z_p x (l + 1)).1 - (z_p t (l + 1)).1| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul
        (z_p x (l + 1)).1 (z_p t (l + 1)).1
    have hrhs : (2 * C_lin * Real.exp ((102 / 100 : ℝ) * η)) * |x - t| *
        Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) ≤
        C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_C (abs_nonneg _))
        (Real.exp_nonneg _)
    exact ⟨(hsin_l.trans hfst).trans hrhs, (hcos_l.trans hfst).trans hrhs⟩
  · have hgt : δ₀ < |x - t| * Real.exp ((102 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) :=
      not_le.mp hsm
    have h2_le : 2 ≤ C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) := by
      have h1 : 2 ≤ (2 / δ₀) * (|x - t| * Real.exp ((102 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ))) := by
        have hm := mul_le_mul_of_nonneg_left hgt.le
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ₀_pos.le)
        rwa [div_mul_cancel₀ (2 : ℝ) hδ₀_pos.ne'] at hm
      rw [hexp_shift] at h1
      have hle_C : (2 / δ₀) * Real.exp ((102 / 100 : ℝ) * η) ≤ C_trig := by
        dsimp [C_trig]
        exact mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_left (mul_nonneg (by norm_num) hClin_pos.le)).trans
            (le_add_of_nonneg_right zero_le_one)) (Real.exp_nonneg _)
      calc 2 ≤ ((2 / δ₀) * Real.exp ((102 / 100 : ℝ) * η)) *
              (|x - t| * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ))) := by
                rw [mul_assoc, mul_left_comm (Real.exp _)]
                exact h1
        _ ≤ C_trig * (|x - t| * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ))) :=
            mul_le_mul_of_nonneg_right hle_C (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
        _ = _ := (mul_assoc _ _ _).symm
    have hs2 : |Real.sin (z_p x (l + 1)).1 - Real.sin (z_p t (l + 1)).1| ≤ 2 := by
      have h1 := Real.abs_sin_le_one (z_p x (l + 1)).1
      have h2 := Real.abs_sin_le_one (z_p t (l + 1)).1
      linarith [abs_sub (Real.sin (z_p x (l + 1)).1) (Real.sin (z_p t (l + 1)).1)]
    have hc2 : |Real.cos (z_p x (l + 1)).1 - Real.cos (z_p t (l + 1)).1| ≤ 2 := by
      have h1 := Real.abs_cos_le_one (z_p x (l + 1)).1
      have h2 := Real.abs_cos_le_one (z_p t (l + 1)).1
      linarith [abs_sub (Real.cos (z_p x (l + 1)).1) (Real.cos (z_p t (l + 1)).1)]
    exact ⟨hs2.trans h2_le, hc2.trans h2_le⟩
/-- **Past `e_{-l}` difference estimate on `E_bin` (`R27` Proof L89–92, Estimate 2)**:
by split forward/backward projection into the `1`-bracket basis `(e_{-l}(x), y_{-l}(x))`,
`norm2 (e_{-l}(x) - e_{-l}(t)) ≤ C_e * |x - t| * exp(0.05 η l)` for all `x ∈ E_bin` and `l : ℕ`. -/
private lemma past_e_diff_on_bin {A η C₀ K_max C_trig L_e0 : ℝ} {d : SineSchedule} {z_idx : ℕ}
    {Y₀ e₀ Y : ℝ × ℝ} {detB : ℝ}
    (C : CanonicalStableCurve A d z_idx Y₀ e₀ Y detB)
    (hη : 0 < η) (hC₀ : 1 ≤ C₀) (hKmax_pos : 0 < K_max) (hCtrig_pos : 0 < C_trig)
    (hLe0 : 1 ≤ L_e0)
    (hK_entry_int : ∀ m : ℤ, |A * d.entry m.natAbs| ≤ K_max)
    {e_fn : ℝ → ℝ × ℝ} {E_bin : Set ℝ} {t : ℝ} (ht_E : t ∈ E_bin)
    (he0_lip : ∀ x ∈ E_bin, norm2 (e_fn x - e_fn t) ≤ L_e0 * |x - t|)
    (hbr_E : ∀ x ∈ E_bin, detB * det2 (e_fn x) (deriv (C.Γ 0) x) = 1)
    (he_E : ∀ x ∈ E_bin, ∀ l : ℕ, norm2 (scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x) l) ≤
      C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)))
    (hy_E : ∀ x ∈ E_bin, ∀ l : ℕ, norm2 (scheduleVecPast A d z_idx (C.Γ 0 x) (deriv (C.Γ 0) x) l) ≤
      C₀ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)))
    (htrig_cos : ∀ x ∈ E_bin, ∀ j : ℕ,
      |Real.cos (C.Γ (-((j + 1 : ℕ) : ℤ)) x).1 - Real.cos (C.Γ (-((j + 1 : ℕ) : ℤ)) t).1| ≤
        C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (j : ℝ))) :
    ∃ C_e : ℝ, 0 < C_e ∧
      ∀ x ∈ E_bin, ∀ l : ℕ,
        norm2 (scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x) l -
          scheduleVecPast A d z_idx (C.Γ 0 t) (e_fn t) l) ≤
          C_e * |x - t| * Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) := by
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀]
  let z_p : ℝ → ℕ → ℝ × ℝ := fun x l => C.Γ (-(l : ℤ)) x
  let e_past : ℝ → ℕ → ℝ × ℝ := fun x l => scheduleVecPast A d z_idx (C.Γ 0 x) (e_fn x) l
  let y_past : ℝ → ℕ → ℝ × ℝ := fun x l =>
    scheduleVecPast A d z_idx (C.Γ 0 x) (deriv (C.Γ 0) x) l
  let M_inv : ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := curvePastMinv A d z_idx C
  have he_step : ∀ (x : ℝ) (j : ℕ), e_past x (j + 1) = matApp (M_inv x j) (e_past x j) :=
    fun x j => curvePastMinv_e_step C e_fn x j
  have hy_step : ∀ (x : ℝ) (j : ℕ), y_past x (j + 1) = matApp (M_inv x j) (y_past x j) :=
    fun x j => curvePastMinv_e_step C (deriv (C.Γ 0)) x j
  have hse_rec : ∀ (x : ℝ) (j : ℕ),
      (e_past x (j + 1) - e_past t (j + 1)) =
        matApp (M_inv x j) (e_past x j - e_past t j) +
          matApp (M_inv x j - M_inv t j) (e_past t j) := by
    intro x j
    rw [he_step x j, he_step t j]
    ext <;> (simp only [matApp, Matrix.sub_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]; ring)
  obtain ⟨C_se, hCse_pos, hse_norm⟩ : ∃ C_se : ℝ, 0 < C_se ∧
      ∀ x ∈ E_bin, ∀ j : ℕ,
        norm2 (matApp (M_inv x j - M_inv t j) (e_past t j)) ≤
          C_se * |x - t| * Real.exp ((21 / 1000 : ℝ) * η * (j : ℝ)) := by
    let C_se : ℝ := K_max * C_trig * C₀
    refine ⟨C_se, mul_pos (mul_pos hKmax_pos hCtrig_pos) hC₀_pos, ?_⟩
    intro x hx j
    have hmat_diff : matApp (M_inv x j - M_inv t j) (e_past t j) =
        (0, A * d.entry ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs *
          (Real.cos (z_p x (j + 1)).1 - Real.cos (z_p t (j + 1)).1) * (e_past t j).2) := by
      dsimp [M_inv, curvePastMinv, z_p]
      rw [scheduleLiftDeriv_inv_eq, scheduleLiftDeriv_inv_eq]
      ext <;> (simp only [matApp, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)
    rw [hmat_diff]
    unfold norm2 normSq2
    dsimp only
    rw [sq (0 : ℝ), mul_zero, zero_add, Real.sqrt_sq_eq_abs, abs_mul, abs_mul]
    have hcos_j := htrig_cos x hx j
    have het_j : |(e_past t j).2| ≤ C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (j : ℝ)) :=
      (abs_snd_le_norm2 (e_past t j)).trans (he_E t ht_E j)
    have hexp_eq : Real.exp ((102 / 100 : ℝ) * η * (j : ℝ)) *
        Real.exp (-(999 / 1000 : ℝ) * η * (j : ℝ)) =
        Real.exp ((21 / 1000 : ℝ) * η * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |A * d.entry ((z_idx : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs| *
            |Real.cos (z_p x (j + 1)).1 - Real.cos (z_p t (j + 1)).1| * |(e_past t j).2|
        ≤ (K_max * (C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (j : ℝ)))) *
            (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (j : ℝ))) :=
          mul_le_mul
            (mul_le_mul (hK_entry_int _) hcos_j (abs_nonneg _) hKmax_pos.le)
            het_j (abs_nonneg _)
            (mul_nonneg hKmax_pos.le
              (mul_nonneg (mul_nonneg hCtrig_pos.le (abs_nonneg _)) (Real.exp_nonneg _)))
      _ = (C_se * |x - t|) * (Real.exp ((102 / 100 : ℝ) * η * (j : ℝ)) *
            Real.exp (-(999 / 1000 : ℝ) * η * (j : ℝ))) := by dsimp [C_se]; ring
      _ = _ := by rw [hexp_eq]
  have hden1_pos : 0 < Real.exp ((1023 / 1000 : ℝ) * η) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (by linarith only [hη] : 0 < (1023 / 1000 : ℝ) * η)]
  have hden2_pos : 0 < 1 - Real.exp (-(978 / 1000 : ℝ) * η) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith only [hη] : -(978 / 1000 : ℝ) * η < 0)]
  have hLp_nn : 0 ≤ L_e0 := by linarith only [hLe0]
  have hcoef_a0_nn : 0 ≤ 2 * |detB| * L_e0 * C₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hLp_nn) hC₀_pos.le
  have hcoef_as_nn : 0 ≤ 2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) *
      (Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (abs_nonneg _)) hCse_pos.le) hC₀_pos.le) (Real.exp_nonneg _))
      (inv_nonneg.mpr hden1_pos.le)
  have hcoef1_nn : 0 ≤ 2 * |detB| * L_e0 * C₀ +
      2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) *
        (Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹ :=
    add_nonneg hcoef_a0_nn hcoef_as_nn
  have hcoef2_nn : 0 ≤ 2 * |detB| * C_se * C₀ *
      (1 - Real.exp (-(978 / 1000 : ℝ) * η))⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hCse_pos.le)
      hC₀_pos.le) (inv_nonneg.mpr hden2_pos.le)
  let C_e : ℝ := C₀ * (2 * |detB| * L_e0 * C₀ +
    2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) *
      (Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹ +
    2 * |detB| * C_se * C₀ * (1 - Real.exp (-(978 / 1000 : ℝ) * η))⁻¹) + 1
  have hCe_pos : 0 < C_e := by
    dsimp [C_e]
    linarith [mul_nonneg hC₀_pos.le (add_nonneg hcoef1_nn hcoef2_nn)]
  refine ⟨C_e, hCe_pos, ?_⟩
  intro x hx l
  set Δ := |x - t|
  have hΔ_nn : 0 ≤ Δ := abs_nonneg _
  let s_e : ℕ → ℝ × ℝ := fun j => matApp (M_inv x j - M_inv t j) (e_past t j)
  let α_e : ℕ → ℝ := fun m => detB * det2 (e_past x m - e_past t m) (y_past x m)
  let β_e : ℕ → ℝ := fun m => detB * det2 (e_past x m) (e_past x m - e_past t m)
  have hα_step : ∀ j : ℕ, α_e (j + 1) = α_e j + detB * det2 (s_e j) (y_past x (j + 1)) := by
    intro j
    dsimp only [α_e]
    have hadd : det2 (matApp (M_inv x j) (e_past x j - e_past t j) + s_e j)
        (matApp (M_inv x j) (y_past x j)) =
        det2 (matApp (M_inv x j) (e_past x j - e_past t j))
          (matApp (M_inv x j) (y_past x j)) +
        det2 (s_e j) (matApp (M_inv x j) (y_past x j)) := by
      simp only [det2, Prod.fst_add, Prod.snd_add]; ring
    rw [hse_rec x j, hy_step x j, hadd, det2_matApp_eq, curvePastMinv_det, one_mul]; ring
  have hβ_step : ∀ j : ℕ, β_e (j + 1) = β_e j + detB * det2 (e_past x (j + 1)) (s_e j) := by
    intro j
    dsimp only [β_e]
    have hadd : det2 (matApp (M_inv x j) (e_past x j))
        (matApp (M_inv x j) (e_past x j - e_past t j) + s_e j) =
        det2 (matApp (M_inv x j) (e_past x j))
          (matApp (M_inv x j) (e_past x j - e_past t j)) +
        det2 (matApp (M_inv x j) (e_past x j)) (s_e j) := by
      simp only [det2, Prod.fst_add, Prod.snd_add]; ring
    rw [hse_rec x j, he_step x j, hadd, det2_matApp_eq, curvePastMinv_det, one_mul]; ring
  have hα_tel : α_e l = α_e 0 + ∑ j ∈ Finset.range l, detB * det2 (s_e j) (y_past x (j + 1)) := by
    induction l with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, ← add_assoc, ← ihm, hα_step m]
  have hα_bd : |α_e l| ≤
      (2 * |detB| * L_e0 * C₀ +
        2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) *
          (Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹) *
        Δ * Real.exp ((1023 / 1000 : ℝ) * η * (l : ℝ)) := by
    have hα0 : |α_e 0| ≤
        (2 * |detB| * L_e0 * C₀) * Δ *
          Real.exp ((1023 / 1000 : ℝ) * η * (l : ℝ)) := by
      dsimp [α_e]
      rw [abs_mul]
      have hd0 : |det2 (e_past x 0 - e_past t 0) (y_past x 0)| ≤
          2 * (L_e0 * Δ) * C₀ := by
        have hy0 : norm2 (y_past x 0) ≤ C₀ := by
          simpa using hy_E x hx 0
        calc |det2 (e_past x 0 - e_past t 0) (y_past x 0)|
            ≤ 2 * norm2 (e_past x 0 - e_past t 0) * norm2 (y_past x 0) :=
              SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _
          _ ≤ 2 * (L_e0 * Δ) * C₀ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (he0_lip x hx) (by norm_num))
                hy0 (Real.sqrt_nonneg _)
                (mul_nonneg (by norm_num) (mul_nonneg hLp_nn hΔ_nn))
      have h1_le_exp : (1 : ℝ) ≤ Real.exp ((1023 / 1000 : ℝ) * η * (l : ℝ)) :=
        Real.one_le_exp (by positivity)
      calc |detB| * |det2 (e_past x 0 - e_past t 0) (y_past x 0)|
          ≤ (|detB| * (2 * (L_e0 * Δ) * C₀)) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hd0 (abs_nonneg _)
        _ ≤ (|detB| * (2 * (L_e0 * Δ) * C₀)) *
              Real.exp ((1023 / 1000 : ℝ) * η * (l : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_le_exp
              (mul_nonneg (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hLp_nn hΔ_nn)) hC₀_pos.le))
        _ = _ := by ring
    have hα_sum : |∑ j ∈ Finset.range l, detB * det2 (s_e j) (y_past x (j + 1))| ≤
        (2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) *
          (Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹) * Δ *
          Real.exp ((1023 / 1000 : ℝ) * η * (l : ℝ)) := by
      have hterm : ∀ j ∈ Finset.range l,
          |detB * det2 (s_e j) (y_past x (j + 1))| ≤
            (2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) * Δ) *
              Real.exp (((1023 / 1000 : ℝ) * η) * (j : ℝ)) := by
        intro j _
        rw [abs_mul]
        have hd_j : |det2 (s_e j) (y_past x (j + 1))| ≤
            2 * (C_se * Δ * Real.exp ((21 / 1000 : ℝ) * η * (j : ℝ))) *
              (C₀ * Real.exp ((1002 / 1000 : ℝ) * η * ((j + 1 : ℕ) : ℝ))) :=
          (SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left (hse_norm x hx j) (by norm_num))
              (hy_E x hx (j + 1)) (Real.sqrt_nonneg _)
              (mul_nonneg (by norm_num)
                (mul_nonneg (mul_nonneg hCse_pos.le hΔ_nn) (Real.exp_nonneg _))))
        have hexp_eq : Real.exp ((21 / 1000 : ℝ) * η * (j : ℝ)) *
            Real.exp ((1002 / 1000 : ℝ) * η * ((j + 1 : ℕ) : ℝ)) =
            Real.exp ((1002 / 1000 : ℝ) * η) *
              Real.exp (((1023 / 1000 : ℝ) * η) * (j : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; push_cast; congr 1; ring
        calc |detB| * |det2 (s_e j) (y_past x (j + 1))|
            ≤ |detB| * (2 * (C_se * Δ * Real.exp ((21 / 1000 : ℝ) * η * (j : ℝ))) *
                (C₀ * Real.exp ((1002 / 1000 : ℝ) * η * ((j + 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left hd_j (abs_nonneg _)
          _ = (2 * |detB| * C_se * C₀ * Δ) *
                (Real.exp ((21 / 1000 : ℝ) * η * (j : ℝ)) *
                  Real.exp ((1002 / 1000 : ℝ) * η * ((j + 1 : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hexp_eq]; ring
      have hgeom := geom_exp_sum_le (c := (1023 / 1000 : ℝ) * η) (by positivity) l
      calc |∑ j ∈ Finset.range l, detB * det2 (s_e j) (y_past x (j + 1))|
          ≤ ∑ j ∈ Finset.range l, |detB * det2 (s_e j) (y_past x (j + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range l,
              (2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) * Δ) *
                Real.exp (((1023 / 1000 : ℝ) * η) * (j : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) * Δ) *
              ∑ j ∈ Finset.range l, Real.exp (((1023 / 1000 : ℝ) * η) * (j : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) * Δ) *
              ((Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹ *
                Real.exp (((1023 / 1000 : ℝ) * η) * (l : ℝ))) :=
            mul_le_mul_of_nonneg_left hgeom
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                (mul_nonneg (by norm_num) (abs_nonneg _)) hCse_pos.le) hC₀_pos.le)
                (Real.exp_nonneg _)) hΔ_nn)
        _ = _ := by ring
    rw [hα_tel]
    calc |α_e 0 + ∑ j ∈ Finset.range l, detB * det2 (s_e j) (y_past x (j + 1))|
        ≤ |α_e 0| + |∑ j ∈ Finset.range l, detB * det2 (s_e j) (y_past x (j + 1))| :=
          abs_add_le _ _
      _ ≤ _ := by linarith only [hα0, hα_sum]
  have hβ_bd : |β_e l| ≤
      (2 * |detB| * C_se * C₀ * (1 - Real.exp (-(978 / 1000 : ℝ) * η))⁻¹) *
        Δ * Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ)) := by
    have hβ_tel_K : ∀ K : ℕ,
        β_e (l + K) - β_e l =
          ∑ m ∈ Finset.range K, detB * det2 (e_past x (l + m + 1)) (s_e (l + m)) := by
      intro K
      induction K with
      | zero => simp
      | succ m ihm =>
          rw [Finset.sum_range_succ, ← ihm]
          have hstep := hβ_step (l + m)
          have hidx : l + (m + 1) = l + m + 1 := by omega
          rw [hidx]
          linarith only [hstep]
    set r_β := Real.exp (-(978 / 1000 : ℝ) * η)
    have hrβ_nn : 0 ≤ r_β := Real.exp_nonneg _
    have hrβ_lt1 : r_β < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hη])
    have hβ_K_le : ∀ K : ℕ, |β_e l| ≤
        |β_e (l + K)| +
          (2 * |detB| * C_se * C₀ * (1 - r_β)⁻¹) * Δ *
            Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ)) := by
      intro K
      have hsum_K : |∑ m ∈ Finset.range K, detB * det2 (e_past x (l + m + 1)) (s_e (l + m))| ≤
          (2 * |detB| * C_se * C₀ * (1 - r_β)⁻¹) * Δ *
            Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ)) := by
        have hterm : ∀ m ∈ Finset.range K,
            |detB * det2 (e_past x (l + m + 1)) (s_e (l + m))| ≤
              (2 * |detB| * C_se * C₀ * Δ * Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ))) *
                r_β ^ m := by
          intro m _
          rw [abs_mul]
          have hd_m : |det2 (e_past x (l + m + 1)) (s_e (l + m))| ≤
              2 * (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * ((l + m + 1 : ℕ) : ℝ))) *
                (C_se * Δ * Real.exp ((21 / 1000 : ℝ) * η * ((l + m : ℕ) : ℝ))) :=
            (SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _).trans
              (mul_le_mul
                (mul_le_mul_of_nonneg_left (he_E x hx (l + m + 1)) (by norm_num))
                (hse_norm x hx (l + m)) (Real.sqrt_nonneg _)
                (mul_nonneg (by norm_num) (mul_nonneg hC₀_pos.le (Real.exp_nonneg _))))
          have hexp_le : Real.exp (-(999 / 1000 : ℝ) * η * ((l + m + 1 : ℕ) : ℝ)) *
              Real.exp ((21 / 1000 : ℝ) * η * ((l + m : ℕ) : ℝ)) ≤
              Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ)) * r_β ^ m := by
            dsimp [r_β]
            rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            push_cast
            linarith only [hη]
          calc |detB| * |det2 (e_past x (l + m + 1)) (s_e (l + m))|
              ≤ |detB| * (2 * (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * ((l + m + 1 : ℕ) : ℝ))) *
                  (C_se * Δ * Real.exp ((21 / 1000 : ℝ) * η * ((l + m : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_left hd_m (abs_nonneg _)
            _ = (2 * |detB| * C_se * C₀ * Δ) *
                  (Real.exp (-(999 / 1000 : ℝ) * η * ((l + m + 1 : ℕ) : ℝ)) *
                    Real.exp ((21 / 1000 : ℝ) * η * ((l + m : ℕ) : ℝ))) := by ring
            _ ≤ (2 * |detB| * C_se * C₀ * Δ) *
                  (Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ)) * r_β ^ m) :=
                mul_le_mul_of_nonneg_left hexp_le
                  (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
                    hCse_pos.le) hC₀_pos.le) hΔ_nn)
            _ = _ := by ring
        have hgeom_K : ∑ m ∈ Finset.range K, r_β ^ m ≤ (1 - r_β)⁻¹ := by
          have hsub_pos : 0 < 1 - r_β := by linarith only [hrβ_lt1]
          have htel : ∀ M : ℕ, (1 - r_β) * ∑ m ∈ Finset.range M, r_β ^ m = 1 - r_β ^ M := by
            intro M
            induction M with
            | zero => simp
            | succ n ihn =>
                rw [Finset.sum_range_succ, mul_add, ihn]
                ring
          have hle1 : (1 - r_β) * ∑ m ∈ Finset.range K, r_β ^ m ≤ 1 := by
            rw [htel K]
            linarith [pow_nonneg hrβ_nn K]
          calc ∑ m ∈ Finset.range K, r_β ^ m
              = (1 - r_β)⁻¹ * ((1 - r_β) * ∑ m ∈ Finset.range K, r_β ^ m) := by
                rw [← mul_assoc, inv_mul_cancel₀ hsub_pos.ne', one_mul]
            _ ≤ (1 - r_β)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hsub_pos.le)
            _ = (1 - r_β)⁻¹ := mul_one _
        calc |∑ m ∈ Finset.range K, detB * det2 (e_past x (l + m + 1)) (s_e (l + m))|
            ≤ ∑ m ∈ Finset.range K, |detB * det2 (e_past x (l + m + 1)) (s_e (l + m))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.range K,
                (2 * |detB| * C_se * C₀ * Δ * Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ))) *
                  r_β ^ m :=
              Finset.sum_le_sum hterm
          _ = (2 * |detB| * C_se * C₀ * Δ * Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ))) *
                ∑ m ∈ Finset.range K, r_β ^ m :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * |detB| * C_se * C₀ * Δ * Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ))) *
                (1 - r_β)⁻¹ :=
              mul_le_mul_of_nonneg_left hgeom_K
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                  (mul_nonneg (by norm_num) (abs_nonneg _)) hCse_pos.le) hC₀_pos.le) hΔ_nn)
                  (Real.exp_nonneg _))
          _ = _ := by ring
      have h1 : β_e l = β_e (l + K) -
          ∑ m ∈ Finset.range K, detB * det2 (e_past x (l + m + 1)) (s_e (l + m)) := by
        linarith only [hβ_tel_K K]
      rw [h1]
      exact (abs_sub _ _).trans (add_le_add le_rfl hsum_K)
    have hβ_tend0 : Tendsto (fun K : ℕ => |β_e (l + K)|) atTop (𝓝 0) := by
      have hbd_K : ∀ K : ℕ, |β_e (l + K)| ≤
          (4 * |detB| * C₀ ^ 2) * Real.exp (-(999 / 1000 : ℝ) * η * (K : ℝ)) := by
        intro K
        dsimp [β_e]
        rw [abs_mul]
        have hdiff_n : norm2 (e_past x (l + K) - e_past t (l + K)) ≤
            2 * C₀ * Real.exp (-(999 / 1000 : ℝ) * η * ((l + K : ℕ) : ℝ)) := by
          have hsub_eq : e_past x (l + K) - e_past t (l + K) =
              e_past x (l + K) + (-e_past t (l + K)) := sub_eq_add_neg _ _
          rw [hsub_eq]
          calc norm2 (e_past x (l + K) + (-e_past t (l + K)))
              ≤ norm2 (e_past x (l + K)) + norm2 (-e_past t (l + K)) := norm2_add_le _ _
            _ = norm2 (e_past x (l + K)) + norm2 (e_past t (l + K)) := by rw [norm2_neg_eq]
            _ ≤ _ := by linarith only [he_E x hx (l + K), he_E t ht_E (l + K)]
        have hd_K : |det2 (e_past x (l + K)) (e_past x (l + K) - e_past t (l + K))| ≤
            4 * C₀ ^ 2 * Real.exp (-(999 / 1000 : ℝ) * η * (K : ℝ)) := by
          have hexp_K : Real.exp (-(999 / 1000 : ℝ) * η * ((l + K : ℕ) : ℝ)) *
              Real.exp (-(999 / 1000 : ℝ) * η * ((l + K : ℕ) : ℝ)) ≤
              Real.exp (-(999 / 1000 : ℝ) * η * (K : ℝ)) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; push_cast
            have h1 : 0 ≤ η * (l : ℝ) := by positivity
            have h2 : 0 ≤ η * (K : ℝ) := by positivity
            linarith only [h1, h2]
          calc |det2 (e_past x (l + K)) (e_past x (l + K) - e_past t (l + K))|
              ≤ 2 * norm2 (e_past x (l + K)) * norm2 (e_past x (l + K) - e_past t (l + K)) :=
                SmallParameterStandardMap.Rigidity.CanonicalCurve.abs_det2R_le _ _
            _ ≤ 2 * (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * ((l + K : ℕ) : ℝ))) *
                  (2 * C₀ * Real.exp (-(999 / 1000 : ℝ) * η * ((l + K : ℕ) : ℝ))) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (he_E x hx (l + K)) (by norm_num))
                  hdiff_n (Real.sqrt_nonneg _)
                  (mul_nonneg (by norm_num) (mul_nonneg hC₀_pos.le (Real.exp_nonneg _)))
            _ = (4 * C₀ ^ 2) * (Real.exp (-(999 / 1000 : ℝ) * η * ((l + K : ℕ) : ℝ)) *
                  Real.exp (-(999 / 1000 : ℝ) * η * ((l + K : ℕ) : ℝ))) := by ring
            _ ≤ (4 * C₀ ^ 2) * Real.exp (-(999 / 1000 : ℝ) * η * (K : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_K
                  (mul_nonneg (by norm_num) (sq_nonneg C₀))
            _ = _ := by ring
        calc |detB| * |det2 (e_past x (l + K)) (e_past x (l + K) - e_past t (l + K))|
            ≤ |detB| * (4 * C₀ ^ 2 * Real.exp (-(999 / 1000 : ℝ) * η * (K : ℝ))) :=
              mul_le_mul_of_nonneg_left hd_K (abs_nonneg _)
          _ = _ := by ring
      have hexp0 : Tendsto (fun K : ℕ =>
          (4 * |detB| * C₀ ^ 2) * Real.exp (-(999 / 1000 : ℝ) * η * (K : ℝ))) atTop (𝓝 0) := by
        simpa using (SmallParameterStandardMap.Rigidity.CanonicalCurve.tendsto_exp_neg_mul_nat
          (c := (999 / 1000 : ℝ) * η) (by positivity)).const_mul (4 * |detB| * C₀ ^ 2)
      exact squeeze_zero (fun _ => abs_nonneg _) hbd_K hexp0
    have hrhs_tend := hβ_tend0.add_const
      ((2 * |detB| * C_se * C₀ * (1 - r_β)⁻¹) * Δ * Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ)))
    rw [zero_add] at hrhs_tend
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend
      (Eventually.of_forall hβ_K_le)
  have hdecomp_l : e_past x l - e_past t l = (α_e l) • e_past x l + (β_e l) • y_past x l :=
    (curvePastTransfer_self C (hbr_E x hx) l (e_past x l - e_past t l)).symm
  rw [hdecomp_l]
  have h1_proj : norm2 ((α_e l) • e_past x l) ≤
      C₀ * (2 * |detB| * L_e0 * C₀ +
        2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) *
          (Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹) *
        Δ * Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) := by
    rw [norm2_smul_eq]
    have hexp_le : Real.exp ((1023 / 1000 : ℝ) * η * (l : ℝ)) *
        Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) ≤
        Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ η * (l : ℝ) := by positivity
      linarith only [h1]
    calc |α_e l| * norm2 (e_past x l)
        ≤ ((2 * |detB| * L_e0 * C₀ +
              2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) *
                (Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹) *
            Δ * Real.exp ((1023 / 1000 : ℝ) * η * (l : ℝ))) *
          (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ))) :=
          mul_le_mul hα_bd (he_E x hx l) (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg hcoef1_nn hΔ_nn) (Real.exp_nonneg _))
      _ = (C₀ * (2 * |detB| * L_e0 * C₀ +
              2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) *
                (Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹) * Δ) *
            (Real.exp ((1023 / 1000 : ℝ) * η * (l : ℝ)) *
              Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ))) := by ring
      _ ≤ (C₀ * (2 * |detB| * L_e0 * C₀ +
              2 * |detB| * C_se * C₀ * Real.exp ((1002 / 1000 : ℝ) * η) *
                (Real.exp ((1023 / 1000 : ℝ) * η) - 1)⁻¹) * Δ) *
            Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg (mul_nonneg hC₀_pos.le hcoef1_nn) hΔ_nn)
      _ = _ := by ring
  have h2_proj : norm2 ((β_e l) • y_past x l) ≤
      C₀ * (2 * |detB| * C_se * C₀ * (1 - Real.exp (-(978 / 1000 : ℝ) * η))⁻¹) *
        Δ * Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) := by
    rw [norm2_smul_eq]
    have hexp_le : Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ)) *
        Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) ≤
        Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ η * (l : ℝ) := by positivity
      linarith only [h1]
    calc |β_e l| * norm2 (y_past x l)
        ≤ ((2 * |detB| * C_se * C₀ * (1 - Real.exp (-(978 / 1000 : ℝ) * η))⁻¹) *
            Δ * Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ))) *
          (C₀ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) :=
          mul_le_mul hβ_bd (hy_E x hx l) (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg hcoef2_nn hΔ_nn) (Real.exp_nonneg _))
      _ = (C₀ * (2 * |detB| * C_se * C₀ * (1 - Real.exp (-(978 / 1000 : ℝ) * η))⁻¹) * Δ) *
            (Real.exp (-(978 / 1000 : ℝ) * η * (l : ℝ)) *
              Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) := by ring
      _ ≤ (C₀ * (2 * |detB| * C_se * C₀ * (1 - Real.exp (-(978 / 1000 : ℝ) * η))⁻¹) * Δ) *
            Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg (mul_nonneg hC₀_pos.le hcoef2_nn) hΔ_nn)
      _ = _ := by ring
  calc norm2 ((α_e l) • e_past x l + (β_e l) • y_past x l)
      ≤ norm2 ((α_e l) • e_past x l) + norm2 ((β_e l) • y_past x l) := norm2_add_le _ _
    _ ≤ (C_e - 1) * Δ * Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) := by
        dsimp [C_e]; linarith only [h1_proj, h2_proj]
    _ ≤ C_e * Δ * Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hΔ_nn) (Real.exp_nonneg _)

/-- **Past `V_{-l}` subexponential & difference estimates on `E_bin` (`R27` Proof L84–92, Estimate 3)**:
at the basepoint `t` (where the `y`-component of `V_bar t - a_fn t • V_star (z_c t)` is killed by `ξ`),
`norm2 (V_{-l}(t)) ≤ C_Vt * exp(0.001 η l)`, and for all `x ∈ E_bin`,
`norm2 (V_{-l}(x) - V_{-l}(t)) ≤ C_V * |x - t| * exp(1.05 η l)`. -/
private lemma past_V_diff_on_bin {γ : ℝ} {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ)
    {A α β α₁ β₁ η C₀ K_max C_trig : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hC₀ : 1 ≤ C₀)
    (hKmax_pos : 0 < K_max) (hCtrig_pos : 0 < C_trig)
    (hIcc_Ioo : Icc α₁ β₁ ⊆ Ioo α β) (hα₁β₁ : α₁ ≤ β₁)
    (hK_entry_int : ∀ m : ℤ, |A * d.entry m.natAbs| ≤ K_max)
    {z_idx : Fin d.period} {Y₀ e₀ Y : ℝ × ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.det ≠ 0)
    (C : CanonicalStableCurve A d z_idx.val Y₀ e₀ Y B.det)
    {V_star : Fin d.period × RadianTorus → ℝ × ℝ}
    (hV_rec : ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
      IsScheduleRegular A d w E_w Y_w χ_w →
      V_star (scheduleMap A d w) =
        matApp (scheduleDerivMat A d w) (V_star w) +
          (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
        norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
        norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)))
    {e_fn V_fn : ℝ → ℝ × ℝ} {a_fn : ℝ → ℝ}
    (hV_ana : AnalyticOnNhd ℝ V_fn (Ioo α β))
    (ha_ana : AnalyticOnNhd ℝ a_fn (Ioo α β))
    (hy_ana : AnalyticOnNhd ℝ (deriv (C.Γ 0)) Set.univ)
    {E_bin : Set ℝ} {t χ_t : ℝ} (hE_sub : E_bin ⊆ Icc α₁ β₁) (ht_E : t ∈ E_bin)
    (hreg_t : IsScheduleRegular A d (z_idx, radianLiftProj (C.Γ 0 t))
      (e_fn t) (deriv (C.Γ 0) t) χ_t)
    (hbr_E : ∀ x ∈ E_bin, B.det * det2 (e_fn x) (deriv (C.Γ 0) x) = 1)
    (he_E : ∀ x ∈ E_bin, ∀ l : ℕ, norm2 (scheduleVecPast A d z_idx.val (C.Γ 0 x) (e_fn x) l) ≤
      C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)))
    (hy_E : ∀ x ∈ E_bin, ∀ l : ℕ,
      norm2 (scheduleVecPast A d z_idx.val (C.Γ 0 x) (deriv (C.Γ 0) x) l) ≤
        C₀ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)))
    (htrig_diff : ∀ x ∈ E_bin, ∀ l : ℕ,
      |Real.sin (C.Γ (-((l + 1 : ℕ) : ℤ)) x).1 - Real.sin (C.Γ (-((l + 1 : ℕ) : ℤ)) t).1| ≤
        C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) ∧
      |Real.cos (C.Γ (-((l + 1 : ℕ) : ℤ)) x).1 - Real.cos (C.Γ (-((l + 1 : ℕ) : ℤ)) t).1| ≤
        C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ))) :
    let ξ : ℝ := B.det * det2 (e_fn t)
      (V_fn t - (a_fn t) • V_star (z_idx, radianLiftProj (C.Γ 0 t)))
    let V_bar : ℝ → ℝ × ℝ := fun x => V_fn x - ξ • deriv (C.Γ 0) x
    ∃ C_Vt C_V M_a L_a : ℝ, 0 < C_Vt ∧ 0 < C_V ∧ 0 < M_a ∧ 0 < L_a ∧
      (∀ s ∈ Icc α₁ β₁, |a_fn s| ≤ M_a) ∧
      (∀ s₁ ∈ Icc α₁ β₁, ∀ s₂ ∈ Icc α₁ β₁, |a_fn s₁ - a_fn s₂| ≤ L_a * |s₁ - s₂|) ∧
      (∀ l : ℕ, norm2 (scheduleVarPast A d z_idx.val (C.Γ 0 t) (V_bar t) (a_fn t) l) ≤
        C_Vt * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ))) ∧
      ∀ x ∈ E_bin, ∀ l : ℕ,
        norm2 (scheduleVarPast A d z_idx.val (C.Γ 0 x) (V_bar x) (a_fn x) l -
          scheduleVarPast A d z_idx.val (C.Γ 0 t) (V_bar t) (a_fn t) l) ≤
          C_V * |x - t| * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
  intro ξ V_bar
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀]
  have ht_Icc : t ∈ Icc α₁ β₁ := hE_sub ht_E
  have hbr_t : B.det * det2 (e_fn t) (deriv (C.Γ 0) t) = 1 := hbr_E t ht_E
  let y_fn : ℝ → ℝ × ℝ := deriv (C.Γ 0)
  let z_p : ℝ → ℕ → ℝ × ℝ := fun x l => C.Γ (-(l : ℤ)) x
  let e_past : ℝ → ℕ → ℝ × ℝ := fun x l => scheduleVecPast A d z_idx.val (C.Γ 0 x) (e_fn x) l
  let V_past : ℝ → ℕ → ℝ × ℝ := fun x l =>
    scheduleVarPast A d z_idx.val (C.Γ 0 x) (V_bar x) (a_fn x) l
  let M_inv : ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := curvePastMinv A d z_idx.val C
  have hVbar_ana : AnalyticOnNhd ℝ V_bar (Ioo α β) := fun s hs =>
    (hV_ana s hs).sub ((analyticAt_const (v := ξ)).smul (hy_ana s trivial))
  let C_tr : ℝ := 4 * |B.det| * C₀ ^ 2 + 1
  have hCtr_pos : 0 < C_tr := by
    dsimp [C_tr]
    have hnn : 0 ≤ 4 * |B.det| * C₀ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg C₀)
    linarith only [hnn]
  have htr_le : ∀ x ∈ E_bin, ∀ {j l : ℕ}, j ≤ l → ∀ v : ℝ × ℝ,
      norm2 (curvePastTransfer A d z_idx.val C e_fn x j l v) ≤
        C_tr * Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (j : ℝ)) +
          (3 / 1000 : ℝ) * (j : ℝ))) * norm2 v :=
    fun x hx _ _ hjl v => curvePastTransfer_norm2_le C hη hC₀ (he_E x hx) (hy_E x hx) hjl v
  let z_ct : Fin d.period × RadianTorus := (z_idx, radianLiftProj (C.Γ 0 t))
  let μ₀ : ℝ := B.det * det2 (V_fn t - (a_fn t) • V_star z_ct) (y_fn t)
  have hreg_bwd : ∀ m : ℕ, ∃ E_m Y_m : ℝ × ℝ,
      B.det * det2 E_m Y_m = 1 ∧
      IsScheduleRegular A d ((scheduleInvMap A d)^[m] z_ct) E_m Y_m χ_t := by
    intro m
    induction m with
    | zero => exact ⟨e_fn t, y_fn t, hbr_t, hreg_t⟩
    | succ r ihr =>
        obtain ⟨E_r, Y_r, hbr_r, hreg_r⟩ := ihr
        let X_r : LabeledCrossing γ :=
          { label :=
              { schedule := d
                valid_schedule := hd
                scale := A
                scale_pos := hA
                multiplier := B.det
                multiplier_ne_zero := hB }
            point := (scheduleInvMap A d)^[r] z_ct
            E := E_r
            Y := Y_r
            bracket_one := hbr_r }
        have hs := isScheduleRegular_stepBwd (X := X_r) hreg_r
        have hbr_s : B.det * det2 X_r.stepBwd.E X_r.stepBwd.Y = 1 := X_r.stepBwd.bracket_one
        change IsScheduleRegular A d (scheduleInvMap A d ((scheduleInvMap A d)^[r] z_ct))
          X_r.stepBwd.E X_r.stepBwd.Y χ_t at hs
        rw [← Function.iterate_succ_apply' (scheduleInvMap A d) r z_ct] at hs
        exact ⟨X_r.stepBwd.E, X_r.stepBwd.Y, hbr_s, hs⟩
  have hVt_decomp : ∀ l : ℕ,
      V_past t l = (a_fn t) • V_star ((scheduleInvMap A d)^[l] z_ct) + μ₀ • e_past t l := by
    intro l
    induction l with
    | zero =>
        dsimp [V_past, scheduleVarPast, e_past, scheduleVecPast, V_bar, μ₀, ξ]
        have hcram := cramer_basis_decomp hbr_t (V_fn t - (a_fn t) • V_star z_ct)
        have hc1 := congrArg Prod.fst hcram
        have hc2 := congrArg Prod.snd hcram
        ext
        · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at hc1 ⊢
          linarith only [hc1]
        · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at hc2 ⊢
          linarith only [hc2]
    | succ k ih =>
        obtain ⟨E_bk1, Y_bk1, _, hreg_bk1⟩ := hreg_bwd (k + 1)
        have hv_rec := (hV_rec ((scheduleInvMap A d)^[k + 1] z_ct) E_bk1 Y_bk1 χ_t hreg_bk1).1
        have hmap_inv : scheduleMap A d ((scheduleInvMap A d)^[k + 1] z_ct) =
            (scheduleInvMap A d)^[k] z_ct := by
          rw [Function.iterate_succ_apply', scheduleMap_scheduleInvMap]
        rw [hmap_inv] at hv_rec
        have hzb_lift : (scheduleInvMap A d)^[k + 1] z_ct =
            (idxOfInt d ((z_idx.val : ℤ) - ((k + 1 : ℕ) : ℤ)),
              radianLiftProj (z_p t (k + 1))) := by
          dsimp only [z_ct, z_p]
          rw [scheduleInvMap_iter_radianLiftProj, canonicalCurve_past_eq]
        have hM_eq : scheduleDerivMat A d ((scheduleInvMap A d)^[k + 1] z_ct) =
            scheduleLiftDeriv A d ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))) (z_p t (k + 1)) := by
          rw [hzb_lift, scheduleDerivMat_idxOfInt_radianLiftProj]
          have hc : (z_idx.val : ℤ) - ((k + 1 : ℕ) : ℤ) =
              (z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ)) := by omega
          rw [hc]
        have hb_eq : (A * d.entry (((scheduleInvMap A d)^[k + 1] z_ct).1.val) *
            sineRad (((scheduleInvMap A d)^[k + 1] z_ct).2.1), (0 : ℝ)) =
            (A * d.entry ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))).natAbs *
              Real.sin (z_p t (k + 1)).1, 0) := by
          rw [hzb_lift]
          dsimp only [radianLiftProj]
          rw [idxOfInt_entry]
          have hc : ((z_idx.val : ℤ) - ((k + 1 : ℕ) : ℤ)).natAbs =
              ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))).natAbs := by omega
          rw [hc]
          rfl
        rw [hM_eq, hb_eq] at hv_rec
        have hstep_V : V_past t (k + 1) =
            matApp (M_inv t k)
              (V_past t k - (a_fn t * A * d.entry ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))).natAbs *
                Real.sin (z_p t (k + 1)).1, 0)) := by
          dsimp [V_past, M_inv, curvePastMinv, z_p]
          change matApp (scheduleLiftDeriv A d ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ)))
            (scheduleTwoSidedOrb A d z_idx.val (C.Γ 0 t) (-((k + 1 : ℕ) : ℤ))))⁻¹ _ = _
          rw [canonicalCurve_twoSidedOrb_negSucc_eq]
          rfl
        rw [hstep_V, ih, hv_rec]
        have hMinv_M : M_inv t k *
            scheduleLiftDeriv A d ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))) (z_p t (k + 1)) = 1 := by
          dsimp [M_inv, curvePastMinv, z_p]
          have hu : IsUnit (scheduleLiftDeriv A d
              ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))) (C.Γ (-((k + 1 : ℕ) : ℤ)) t)).det := by
            simp [scheduleLiftDeriv, Matrix.det_fin_two]
          exact Matrix.nonsing_inv_mul _ hu
        have hsub_lin : ((a_fn t) •
            (matApp (scheduleLiftDeriv A d ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))) (z_p t (k + 1)))
              (V_star ((scheduleInvMap A d)^[k + 1] z_ct)) +
              (A * d.entry ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))).natAbs *
                Real.sin (z_p t (k + 1)).1, 0)) +
            μ₀ • e_past t k) -
            (a_fn t * A * d.entry ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))).natAbs *
              Real.sin (z_p t (k + 1)).1, 0) =
            (a_fn t) • matApp
              (scheduleLiftDeriv A d ((z_idx.val : ℤ) + (-((k + 1 : ℕ) : ℤ))) (z_p t (k + 1)))
              (V_star ((scheduleInvMap A d)^[k + 1] z_ct)) +
              μ₀ • e_past t k := by
          ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        rw [hsub_lin]
        have hlin_mat : ∀ (c₁ c₂ : ℝ) (u₁ u₂ : ℝ × ℝ),
            matApp (M_inv t k) (c₁ • u₁ + c₂ • u₂) =
              c₁ • matApp (M_inv t k) u₁ + c₂ • matApp (M_inv t k) u₂ := by
          intro c₁ c₂ u₁ u₂
          ext <;> (simp only [matApp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]; ring)
        rw [hlin_mat, ← matApp_mul_eq, hMinv_M, matApp_one_eq, ← curvePastMinv_e_step C e_fn t k]
  obtain ⟨C_v0, hCv0⟩ := (hV_rec z_ct (e_fn t) (y_fn t) χ_t hreg_t).2
    ((1 / 1000 : ℝ) * η) (by positivity)
  obtain ⟨C_Vt, hCVt_pos, hVt_bd⟩ : ∃ C_Vt : ℝ, 0 < C_Vt ∧
      ∀ l : ℕ, norm2 (V_past t l) ≤ C_Vt * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) := by
    let C_Vt : ℝ := |a_fn t| * max C_v0 1 + |μ₀| * C₀ + 1
    have hCVt_ge1 : 1 ≤ C_Vt := by
      dsimp [C_Vt]
      have h1 : 0 ≤ |a_fn t| * max C_v0 1 :=
        mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_right _ _))
      have h2 : 0 ≤ |μ₀| * C₀ := mul_nonneg (abs_nonneg _) hC₀_pos.le
      linarith only [h1, h2]
    refine ⟨C_Vt, by linarith only [hCVt_ge1], ?_⟩
    intro l
    rw [hVt_decomp l]
    have h1 : norm2 ((a_fn t) • V_star ((scheduleInvMap A d)^[l] z_ct)) ≤
        (|a_fn t| * max C_v0 1) * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) := by
      rw [norm2_smul_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact ((hCv0 l).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    have h2 : norm2 (μ₀ • e_past t l) ≤
        (|μ₀| * C₀) * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) := by
      rw [norm2_smul_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (he_E t ht_E l).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_pos.le)
      have hηl : 0 ≤ η * (l : ℝ) := by positivity
      linarith only [hηl]
    calc norm2 ((a_fn t) • V_star ((scheduleInvMap A d)^[l] z_ct) + μ₀ • e_past t l)
        ≤ norm2 ((a_fn t) • V_star ((scheduleInvMap A d)^[l] z_ct)) +
            norm2 (μ₀ • e_past t l) := norm2_add_le _ _
      _ ≤ (C_Vt - 1) * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) := by
          dsimp [C_Vt]; linarith only [h1, h2]
      _ ≤ C_Vt * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  have hVb1_ana : AnalyticOnNhd ℝ (fun s => (V_bar s).1) (Ioo α β) := fun s hs =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := V_bar) (hVbar_ana s hs)
  have hVb2_ana : AnalyticOnNhd ℝ (fun s => (V_bar s).2) (Ioo α β) := fun s hs =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := V_bar) (hVbar_ana s hs)
  obtain ⟨_, L_Vb1, _, hLVb1_ge1, _, hVb1_lip⟩ :=
    analytic_lipschitz_and_bound_on_Icc hIcc_Ioo hα₁β₁ hVb1_ana
  obtain ⟨_, L_Vb2, _, hLVb2_ge1, _, hVb2_lip⟩ :=
    analytic_lipschitz_and_bound_on_Icc hIcc_Ioo hα₁β₁ hVb2_ana
  obtain ⟨M_a, L_a, hMa_ge1, hLa_ge1, ha_bd, ha_lip⟩ :=
    analytic_lipschitz_and_bound_on_Icc hIcc_Ioo hα₁β₁ ha_ana
  have hMa_pos : 0 < M_a := by linarith only [hMa_ge1]
  have hLa_pos : 0 < L_a := by linarith only [hLa_ge1]
  let L_Vb : ℝ := L_Vb1 + L_Vb2
  have hLVb_pos : 0 < L_Vb := by dsimp [L_Vb]; linarith only [hLVb1_ge1, hLVb2_ge1]
  have hVb_lip : ∀ x ∈ E_bin, norm2 (V_past x 0 - V_past t 0) ≤ L_Vb * |x - t| := fun x hx => by
    calc norm2 (V_bar x - V_bar t)
        ≤ |(V_bar x).1 - (V_bar t).1| + |(V_bar x).2 - (V_bar t).2| := norm2_le_abs_add_abs _
      _ ≤ L_Vb1 * |x - t| + L_Vb2 * |x - t| :=
          add_le_add (hVb1_lip x (hE_sub hx) t ht_Icc) (hVb2_lip x (hE_sub hx) t ht_Icc)
      _ = L_Vb * |x - t| := by dsimp [L_Vb]; ring
  let b_p : ℝ → ℕ → ℝ × ℝ := fun x j =>
    (a_fn x * A * d.entry ((z_idx.val : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs *
      Real.sin (z_p x (j + 1)).1, 0)
  have hV_step_all : ∀ (x : ℝ) (j : ℕ),
      V_past x (j + 1) = matApp (M_inv x j) (V_past x j - b_p x j) := by
    intro x j
    dsimp [V_past, M_inv, curvePastMinv, z_p, b_p]
    change matApp (scheduleLiftDeriv A d ((z_idx.val : ℤ) + (-((j + 1 : ℕ) : ℤ)))
      (scheduleTwoSidedOrb A d z_idx.val (C.Γ 0 x) (-((j + 1 : ℕ) : ℤ))))⁻¹ _ = _
    rw [canonicalCurve_twoSidedOrb_negSucc_eq]
    rfl
  let s_V : ℝ → ℕ → ℝ × ℝ := fun x j =>
    -(matApp (M_inv x j) (b_p x j - b_p t j)) +
      matApp (M_inv x j - M_inv t j) (V_past t j - b_p t j)
  have hsV_rec : ∀ (x : ℝ) (j : ℕ),
      V_past x (j + 1) - V_past t (j + 1) =
        matApp (M_inv x j) (V_past x j - V_past t j) + s_V x j := by
    intro x j
    rw [hV_step_all x j, hV_step_all t j]
    dsimp [s_V]
    ext <;> (simp only [matApp, Matrix.sub_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring)
  obtain ⟨C_sV, hCsV_pos, hsV_norm⟩ : ∃ C_sV : ℝ, 0 < C_sV ∧
      ∀ x ∈ E_bin, ∀ j : ℕ,
        norm2 (s_V x j) ≤ C_sV * |x - t| * Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) := by
    let C_sV : ℝ := K_max * (L_a + M_a * C_trig) + K_max * C_trig * (C_Vt + M_a * K_max)
    refine ⟨C_sV, by dsimp [C_sV]; positivity, ?_⟩
    intro x hx j
    have h1_eq : -(matApp (M_inv x j) (b_p x j - b_p t j)) = (0, (b_p x j).1 - (b_p t j).1) := by
      dsimp [M_inv, curvePastMinv, b_p]
      rw [scheduleLiftDeriv_inv_eq]
      ext <;> simp [matApp]
    have h2_eq : matApp (M_inv x j - M_inv t j) (V_past t j - b_p t j) =
        (0, A * d.entry ((z_idx.val : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs *
          (Real.cos (z_p x (j + 1)).1 - Real.cos (z_p t (j + 1)).1) * (V_past t j).2) := by
      dsimp [M_inv, curvePastMinv, z_p, b_p]
      rw [scheduleLiftDeriv_inv_eq, scheduleLiftDeriv_inv_eq]
      ext <;> (simp only [matApp, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_sub, Prod.snd_sub, sub_zero]; ring)
    have h1_bd : norm2 (-(matApp (M_inv x j) (b_p x j - b_p t j))) ≤
        (K_max * (L_a + M_a * C_trig)) * |x - t| *
          Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) := by
      rw [h1_eq]
      unfold norm2 normSq2
      dsimp only [b_p]
      rw [sq (0 : ℝ), mul_zero, zero_add, Real.sqrt_sq_eq_abs]
      have hfactor : a_fn x * A * d.entry ((z_idx.val : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs *
            Real.sin (z_p x (j + 1)).1 -
          a_fn t * A * d.entry ((z_idx.val : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs *
            Real.sin (z_p t (j + 1)).1 =
          (A * d.entry ((z_idx.val : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs) *
            ((a_fn x - a_fn t) * Real.sin (z_p x (j + 1)).1 +
              a_fn t * (Real.sin (z_p x (j + 1)).1 - Real.sin (z_p t (j + 1)).1)) := by ring
      rw [hfactor, abs_mul]
      have hinner : |(a_fn x - a_fn t) * Real.sin (z_p x (j + 1)).1 +
            a_fn t * (Real.sin (z_p x (j + 1)).1 - Real.sin (z_p t (j + 1)).1)| ≤
          (L_a + M_a * C_trig) * |x - t| *
            Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) := by
        have ha1 : |(a_fn x - a_fn t) * Real.sin (z_p x (j + 1)).1| ≤
            L_a * |x - t| * Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) := by
          rw [abs_mul]
          have hexp1 : (1 : ℝ) ≤ Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) :=
            Real.one_le_exp (by positivity)
          calc |a_fn x - a_fn t| * |Real.sin (z_p x (j + 1)).1|
              ≤ (L_a * |x - t|) * 1 :=
                mul_le_mul (ha_lip x (hE_sub hx) t ht_Icc) (Real.abs_sin_le_one _)
                  (abs_nonneg _) (mul_nonneg hLa_pos.le (abs_nonneg _))
            _ ≤ (L_a * |x - t|) * Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hLa_pos.le (abs_nonneg _))
        have ha2 : |a_fn t * (Real.sin (z_p x (j + 1)).1 - Real.sin (z_p t (j + 1)).1)| ≤
            (M_a * C_trig) * |x - t| * Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) := by
          rw [abs_mul]
          have hexp_le : Real.exp ((102 / 100 : ℝ) * η * (j : ℝ)) ≤
              Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) :=
            Real.exp_le_exp.mpr (by
              have h1 : 0 ≤ η * (j : ℝ) := by positivity
              linarith only [h1])
          calc |a_fn t| * |Real.sin (z_p x (j + 1)).1 - Real.sin (z_p t (j + 1)).1|
              ≤ M_a * (C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (j : ℝ))) :=
                mul_le_mul (ha_bd t ht_Icc) (htrig_diff x hx j).1 (abs_nonneg _) hMa_pos.le
            _ ≤ M_a * (C_trig * |x - t| * Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hCtrig_pos.le (abs_nonneg _)))
                  hMa_pos.le
            _ = _ := by ring
        exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
      calc |A * d.entry ((z_idx.val : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs| *
              |(a_fn x - a_fn t) * Real.sin (z_p x (j + 1)).1 +
                a_fn t * (Real.sin (z_p x (j + 1)).1 - Real.sin (z_p t (j + 1)).1)|
          ≤ K_max * ((L_a + M_a * C_trig) * |x - t| *
              Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ))) :=
            mul_le_mul (hK_entry_int _) hinner (abs_nonneg _) hKmax_pos.le
        _ = _ := by ring
    have h2_bd : norm2 (matApp (M_inv x j - M_inv t j) (V_past t j - b_p t j)) ≤
        (K_max * C_trig * (C_Vt + M_a * K_max)) * |x - t| *
          Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) := by
      rw [h2_eq]
      unfold norm2 normSq2
      dsimp only
      rw [sq (0 : ℝ), mul_zero, zero_add, Real.sqrt_sq_eq_abs, abs_mul, abs_mul]
      have hVt_j : |(V_past t j).2| ≤
          (C_Vt + M_a * K_max) * Real.exp ((1 / 1000 : ℝ) * η * (j : ℝ)) := by
        refine ((abs_snd_le_norm2 (V_past t j)).trans (hVt_bd j)).trans ?_
        have hmk : 0 ≤ M_a * K_max := mul_nonneg hMa_pos.le hKmax_pos.le
        exact mul_le_mul_of_nonneg_right (by linarith only [hmk]) (Real.exp_nonneg _)
      have hexp_eq : Real.exp ((102 / 100 : ℝ) * η * (j : ℝ)) *
          Real.exp ((1 / 1000 : ℝ) * η * (j : ℝ)) =
          Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc |A * d.entry ((z_idx.val : ℤ) + (-((j + 1 : ℕ) : ℤ))).natAbs| *
              |Real.cos (z_p x (j + 1)).1 - Real.cos (z_p t (j + 1)).1| * |(V_past t j).2|
          ≤ (K_max * (C_trig * |x - t| * Real.exp ((102 / 100 : ℝ) * η * (j : ℝ)))) *
              ((C_Vt + M_a * K_max) * Real.exp ((1 / 1000 : ℝ) * η * (j : ℝ))) :=
            mul_le_mul
              (mul_le_mul (hK_entry_int _) (htrig_diff x hx j).2 (abs_nonneg _) hKmax_pos.le)
              hVt_j (abs_nonneg _)
              (mul_nonneg hKmax_pos.le
                (mul_nonneg (mul_nonneg hCtrig_pos.le (abs_nonneg _)) (Real.exp_nonneg _)))
        _ = (K_max * C_trig * (C_Vt + M_a * K_max) * |x - t|) *
              (Real.exp ((102 / 100 : ℝ) * η * (j : ℝ)) *
                Real.exp ((1 / 1000 : ℝ) * η * (j : ℝ))) := by ring
        _ = _ := by rw [hexp_eq]
    calc norm2 (s_V x j)
        ≤ norm2 (-(matApp (M_inv x j) (b_p x j - b_p t j))) +
            norm2 (matApp (M_inv x j - M_inv t j) (V_past t j - b_p t j)) := norm2_add_le _ _
      _ ≤ C_sV * |x - t| * Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) := by
          dsimp [C_sV]; linarith only [h1_bd, h2_bd]
  let C_V : ℝ := C_tr * L_Vb + C_tr * C_sV * Real.exp ((3 / 1000 : ℝ) * η) *
    (Real.exp ((22 / 1000 : ℝ) * η) - 1)⁻¹ + 1
  have hden22_pos : 0 < Real.exp ((22 / 1000 : ℝ) * η) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (by linarith only [hη] : 0 < (22 / 1000 : ℝ) * η)]
  have hCV_pos : 0 < C_V := by dsimp [C_V]; positivity
  refine ⟨C_Vt, C_V, M_a, L_a, hCVt_pos, hCV_pos, hMa_pos, hLa_pos, ha_bd, ha_lip, hVt_bd, ?_⟩
  intro x hx l
  set Δ := |x - t|
  have hΔ_nn : 0 ≤ Δ := abs_nonneg _
  have hduh := curvePastTransfer_duhamel C (hbr_E x hx)
    (fun m => V_past x m - V_past t m) (s_V x) (hsV_rec x) l
  rw [hduh]
  have h0_bd : norm2 (curvePastTransfer A d z_idx.val C e_fn x 0 l (V_past x 0 - V_past t 0)) ≤
      (C_tr * L_Vb) * Δ * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
    have hexp_le : Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (0 : ℕ)) +
        (3 / 1000 : ℝ) * (0 : ℕ))) ≤ Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
      apply Real.exp_le_exp.mpr; push_cast
      have h1 : 0 ≤ η * (l : ℝ) := by positivity
      linarith only [h1]
    calc norm2 (curvePastTransfer A d z_idx.val C e_fn x 0 l (V_past x 0 - V_past t 0))
        ≤ C_tr * Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - (0 : ℕ)) +
            (3 / 1000 : ℝ) * (0 : ℕ))) * norm2 (V_past x 0 - V_past t 0) :=
          htr_le x hx (Nat.zero_le l) _
      _ ≤ C_tr * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) * (L_Vb * Δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hCtr_pos.le)
            (hVb_lip x hx) (Real.sqrt_nonneg _)
            (mul_nonneg hCtr_pos.le (Real.exp_nonneg _))
      _ = _ := by ring
  have hsum_bd : norm2 (∑ j ∈ Finset.range l,
      curvePastTransfer A d z_idx.val C e_fn x (j + 1) l (s_V x j)) ≤
      (C_tr * C_sV * Real.exp ((3 / 1000 : ℝ) * η) *
        (Real.exp ((22 / 1000 : ℝ) * η) - 1)⁻¹) * Δ *
        Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
    have hterm : ∀ j ∈ Finset.range l,
        norm2 (curvePastTransfer A d z_idx.val C e_fn x (j + 1) l (s_V x j)) ≤
          (C_tr * C_sV * Real.exp ((3 / 1000 : ℝ) * η) * Δ *
            Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) *
          Real.exp (((22 / 1000 : ℝ) * η) * (j : ℝ)) := by
      intro j hj
      have hj1_le : j + 1 ≤ l := Finset.mem_range.mp hj
      have hexp_le : Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
          (3 / 1000 : ℝ) * ((j + 1 : ℕ) : ℝ))) *
          Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ)) ≤
          Real.exp ((3 / 1000 : ℝ) * η) * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) *
            Real.exp (((22 / 1000 : ℝ) * η) * (j : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr; push_cast; linarith only [hη]
      calc norm2 (curvePastTransfer A d z_idx.val C e_fn x (j + 1) l (s_V x j))
          ≤ C_tr * Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
              (3 / 1000 : ℝ) * ((j + 1 : ℕ) : ℝ))) *
            (C_sV * Δ * Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ))) :=
            (htr_le x hx hj1_le _).trans
              (mul_le_mul_of_nonneg_left (hsV_norm x hx j)
                (mul_nonneg hCtr_pos.le (Real.exp_nonneg _)))
        _ = (C_tr * C_sV * Δ) *
              (Real.exp (η * ((1002 / 1000 : ℝ) * ((l : ℝ) - ((j + 1 : ℕ) : ℝ)) +
                  (3 / 1000 : ℝ) * ((j + 1 : ℕ) : ℝ))) *
                Real.exp ((1021 / 1000 : ℝ) * η * (j : ℝ))) := by ring
        _ ≤ (C_tr * C_sV * Δ) *
              (Real.exp ((3 / 1000 : ℝ) * η) * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) *
                Real.exp (((22 / 1000 : ℝ) * η) * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (mul_nonneg hCtr_pos.le hCsV_pos.le) hΔ_nn)
        _ = _ := by ring
    have hgeom := geom_exp_sum_le (c := (22 / 1000 : ℝ) * η) (by positivity) l
    have hexp_105 : Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) *
        Real.exp (((22 / 1000 : ℝ) * η) * (l : ℝ)) ≤
        Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ η * (l : ℝ) := by positivity
      linarith only [h1]
    calc norm2 (∑ j ∈ Finset.range l,
            curvePastTransfer A d z_idx.val C e_fn x (j + 1) l (s_V x j))
        ≤ ∑ j ∈ Finset.range l,
            norm2 (curvePastTransfer A d z_idx.val C e_fn x (j + 1) l (s_V x j)) :=
          norm2_finset_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range l,
            (C_tr * C_sV * Real.exp ((3 / 1000 : ℝ) * η) * Δ *
              Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) *
            Real.exp (((22 / 1000 : ℝ) * η) * (j : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (C_tr * C_sV * Real.exp ((3 / 1000 : ℝ) * η) * Δ *
            Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) *
          ∑ j ∈ Finset.range l, Real.exp (((22 / 1000 : ℝ) * η) * (j : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_tr * C_sV * Real.exp ((3 / 1000 : ℝ) * η) * Δ *
            Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))) *
          ((Real.exp ((22 / 1000 : ℝ) * η) - 1)⁻¹ *
            Real.exp (((22 / 1000 : ℝ) * η) * (l : ℝ))) :=
          mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg (mul_nonneg (mul_nonneg
              (mul_nonneg hCtr_pos.le hCsV_pos.le) (Real.exp_nonneg _)) hΔ_nn)
              (Real.exp_nonneg _))
      _ = (C_tr * C_sV * Real.exp ((3 / 1000 : ℝ) * η) *
            (Real.exp ((22 / 1000 : ℝ) * η) - 1)⁻¹ * Δ) *
          (Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ)) *
            Real.exp (((22 / 1000 : ℝ) * η) * (l : ℝ))) := by ring
      _ ≤ (C_tr * C_sV * Real.exp ((3 / 1000 : ℝ) * η) *
            (Real.exp ((22 / 1000 : ℝ) * η) - 1)⁻¹ * Δ) *
          Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_105
            (mul_nonneg (mul_nonneg (mul_nonneg
              (mul_nonneg hCtr_pos.le hCsV_pos.le) (Real.exp_nonneg _))
              (inv_nonneg.mpr hden22_pos.le)) hΔ_nn)
      _ = _ := by ring
  calc norm2 (curvePastTransfer A d z_idx.val C e_fn x 0 l (V_past x 0 - V_past t 0) +
          ∑ j ∈ Finset.range l, curvePastTransfer A d z_idx.val C e_fn x (j + 1) l (s_V x j))
      ≤ norm2 (curvePastTransfer A d z_idx.val C e_fn x 0 l (V_past x 0 - V_past t 0)) +
          norm2 (∑ j ∈ Finset.range l,
            curvePastTransfer A d z_idx.val C e_fn x (j + 1) l (s_V x j)) :=
        norm2_add_le _ _
    _ ≤ (C_V - 1) * Δ * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
        dsimp [C_V]; linarith only [h0_bd, hsum_bd]
    _ ≤ C_V * Δ * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hΔ_nn) (Real.exp_nonneg _)

/-- **Uniform past-regularity bin M-test (`R27` Proof L81–94)**:
on a single uniform past-regularity bin `E_bin` (`η > 0`, `|e_{-l}| ≤ C₀ exp(-0.999 η l)`,
`|y_{-l}| ≤ C₀ exp(1.002 η l)`, `m_cut ≤ M_cut`), at any `t ∈ E_bin ∩ Ioo α₁ β₁` that has density `1`
in `E_bin` and `HasApproxDerivAt c_fn c_dag_t t`, with `ξ := B.det * det2 (e_fn t) (V_fn t - a_fn t • V_star (z_c t))`
and `V_bar x := V_fn x - ξ • y_fn x`, the modified secant function
`x ↦ scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_bar x) (a_fn x)`
has `HasApproxLinearExpAt` at `t`. -/
private theorem hasApproxLinearExpAt_modified_secant_on_bin {γ : ℝ} {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ)
    {R A α β α₁ β₁ η C₀ : ℝ} {k_chart M_cut : ℕ}
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (_hR23 : RegularProfilesProp) (_hR : 0 < R)
    (_hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A' => B_fam A' u v) (Ioi 0))
    (hB_det : ∀ A' : ℝ, 0 < A' → (B_fam A').det ≠ 0)
    (hA : 0 < A) (hη : 0 < η) (hC₀ : 1 ≤ C₀)
    (hIcc_Ioo : Icc α₁ β₁ ⊆ Ioo α β) (hIcc_R : Icc α₁ β₁ ⊆ Icc (-R) R) (hα₁β₁ : α₁ ≤ β₁)
    {z : Fin d.period × RadianTorus} {Y : ℝ × ℝ} {χ₀ : ℝ}
    (hreg_z₀ : IsScheduleRegular A d (z.1, radianLiftProj (canonicalRadianLift z.2))
      (borelExpandingE (B_fam A) A d z Y) Y χ₀)
    (hbr₀ : (B_fam A).det * det2 (borelExpandingE (B_fam A) A d z Y) Y = 1)
    (C : CanonicalStableCurve A d z.1.val (canonicalRadianLift z.2)
      (borelExpandingE (B_fam A) A d z Y) Y (B_fam A).det)
    {V_star : Fin d.period × RadianTorus → ℝ × ℝ}
    (hV_rec : ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
      IsScheduleRegular A d w E_w Y_w χ_w →
      V_star (scheduleMap A d w) =
        matApp (scheduleDerivMat A d w) (V_star w) +
          (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
        norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
        norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)))
    {chartIdx : ℝ × Fin d.period × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℕ}
    {m_cut : (ℝ × Fin d.period × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℕ}
    {L_past : ℕ → ℕ → ℝ}
    (hchart_eq : chartIdx (A, z.1, canonicalRadianLift z.2,
      borelExpandingE (B_fam A) A d z Y, Y) = k_chart)
    (hsec_lip_sum : ∀ (x : ℝ) (e_x : ℝ × ℝ) (χ_x : ℝ),
      x ∈ Icc (-R) R →
      IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x →
      (B_fam A).det * det2 e_x (deriv (C.Γ 0) x) = 1 →
      (∀ (V : ℝ × ℝ) (a : ℝ),
        Summable (scheduleSecantTerm A d z.1.val (C.Γ 0 x) e_x V a)) ∧
      (m_cut ((A, z.1, canonicalRadianLift z.2, borelExpandingE (B_fam A) A d z Y, Y), x) ≤ M_cut →
        ∀ (x' : ℝ) (e_x' : ℝ × ℝ) (χ_x' : ℝ),
          x' ∈ Icc (-R) R →
          m_cut ((A, z.1, canonicalRadianLift z.2, borelExpandingE (B_fam A) A d z Y, Y), x') ≤ M_cut →
          IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 x')) e_x' (deriv (C.Γ 0) x') χ_x' →
          (B_fam A).det * det2 e_x' (deriv (C.Γ 0) x') = 1 →
          norm2 (e_x' - e_x) ≤ L_past k_chart M_cut * |x' - x|))
    {e_fn : ℝ → ℝ × ℝ} {c_fn : ℝ → ℝ}
    (he_decomp : ∀ s : ℝ, e_fn s = curveCompSeq (B_fam A) C 0 s + (c_fn s) • deriv (C.Γ 0) s)
    (hD₀_ana : AnalyticOnNhd ℝ (curveCompSeq (B_fam A) C 0) Set.univ)
    (hy_ana : AnalyticOnNhd ℝ (deriv (C.Γ 0)) Set.univ)
    {V_fn : ℝ → ℝ × ℝ} {a_fn : ℝ → ℝ}
    (hV_ana : AnalyticOnNhd ℝ V_fn (Ioo α β))
    (ha_ana : AnalyticOnNhd ℝ a_fn (Ioo α β))
    {E_bin : Set ℝ}
    (hE_sub : E_bin ⊆ Icc α₁ β₁)
    (hE_prop : ∀ x ∈ E_bin,
      (B_fam A).det * det2 (e_fn x) (deriv (C.Γ 0) x) = 1 ∧
      (∃ χ_x : ℝ, IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 x))
        (e_fn x) (deriv (C.Γ 0) x) χ_x) ∧
      m_cut ((A, z.1, canonicalRadianLift z.2, borelExpandingE (B_fam A) A d z Y, Y), x) ≤ M_cut ∧
      (∀ l : ℕ, norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) ≤
        C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ))) ∧
      (∀ l : ℕ, norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (deriv (C.Γ 0) x) l) ≤
        C₀ * Real.exp ((1002 / 1000 : ℝ) * η * (l : ℝ))))
    {t c_dag_t : ℝ}
    (ht_E : t ∈ E_bin)
    (hdens : Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ E_bin)).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 0))
    (hc_der : HasApproxDerivAt c_fn c_dag_t t) :
    let B := B_fam A
    let ξ : ℝ := B.det * det2 (e_fn t)
      (V_fn t - (a_fn t) • V_star (z.1, radianLiftProj (C.Γ 0 t)))
    let V_bar : ℝ → ℝ × ℝ := fun x => V_fn x - ξ • deriv (C.Γ 0) x
    HasApproxLinearExpAt (fun x =>
      scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_bar x) (a_fn x)) t := by
  intro B ξ V_bar
  have _ := hchart_eq
  have _ := hreg_z₀
  have _ := hbr₀
  have hB : B.det ≠ 0 := hB_det A hA
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀]
  have ht_Icc : t ∈ Icc α₁ β₁ := hE_sub ht_E
  have ht_Ioo : t ∈ Ioo α β := hIcc_Ioo ht_Icc
  let y_fn : ℝ → ℝ × ℝ := deriv (C.Γ 0)
  let D₀_fn : ℝ → ℝ × ℝ := curveCompSeq B C 0
  let z_p : ℝ → ℕ → ℝ × ℝ := fun x l => C.Γ (-(l : ℤ)) x
  let e_past : ℝ → ℕ → ℝ × ℝ := fun x l => scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l
  let V_past : ℝ → ℕ → ℝ × ℝ := fun x l =>
    scheduleVarPast A d z.1.val (C.Γ 0 x) (V_bar x) (a_fn x) l
  have hVbar_ana : AnalyticOnNhd ℝ V_bar (Ioo α β) := fun s hs =>
    (hV_ana s hs).sub ((analyticAt_const (v := ξ)).smul (hy_ana s trivial))
  -- Step 0: Finite-term `HasApproxDerivAt` at `t` for every `l : ℕ`
  have hterm_der : ∀ l : ℕ, ∃ d_l : ℝ,
      HasApproxDerivAt (fun x =>
        scheduleSecantTerm A d z.1.val (C.Γ 0 x) (e_fn x) (V_bar x) (a_fn x) l) d_l t := by
    intro l
    have hrew_e : (fun x => scheduleSecantTerm A d z.1.val (C.Γ 0 x) (e_fn x) (V_bar x) (a_fn x) l) =
        (fun x => scheduleSecantTerm A d z.1.val (C.Γ 0 x)
          (D₀_fn x + (c_fn x) • y_fn x) (V_bar x) (a_fn x) l) := by
      funext x; rw [he_decomp x]
    rw [hrew_e]
    exact exists_hasApproxDerivAt_secantTerm C ht_Ioo hD₀_ana hy_ana hVbar_ana ha_ana hc_der l
  choose d_term hd_term using hterm_der
  -- Steps 1–4: Assemble uniform past trig, `e_{-l}`, and `V_{-l}` difference estimates on `E_bin`
  obtain ⟨K_max, C_trig, hKmax_pos, hCtrig_pos, hK_entry_int, htrig_diff⟩ :=
    past_trig_diff_on_bin C hη hC₀ hIcc_Ioo hα₁β₁ hE_sub ht_E
      (hE_prop t ht_E).1 (hE_prop t ht_E).2.2.2.1 (hE_prop t ht_E).2.2.2.2
  have he0_lip : ∀ x ∈ E_bin, norm2 (e_fn x - e_fn t) ≤
      max (L_past k_chart M_cut) 1 * |x - t| := by
    intro x hx
    obtain ⟨hbr_x, ⟨χ_x, hreg_x⟩, hmcut_x, _, _⟩ := hE_prop x hx
    obtain ⟨hbr_t, ⟨χ_t, hreg_t⟩, hmcut_t, _, _⟩ := hE_prop t ht_E
    have hlip := (hsec_lip_sum t (e_fn t) χ_t (hIcc_R ht_Icc) hreg_t hbr_t).2 hmcut_t
      x (e_fn x) χ_x (hIcc_R (hE_sub hx)) hmcut_x hreg_x hbr_x
    exact hlip.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨C_e, hCe_pos, he_diff_le⟩ :=
    past_e_diff_on_bin C hη hC₀ hKmax_pos hCtrig_pos (le_max_right _ _) hK_entry_int ht_E he0_lip
      (fun x hx => (hE_prop x hx).1)
      (fun x hx => (hE_prop x hx).2.2.2.1)
      (fun x hx => (hE_prop x hx).2.2.2.2)
      (fun x hx j => (htrig_diff x hx j).2)
  obtain ⟨_, ⟨χ_t, hreg_t⟩, _, _, _⟩ := hE_prop t ht_E
  obtain ⟨C_Vt, C_V, M_a, L_a, hCVt_pos, hCV_pos, hMa_pos, hLa_pos,
      ha_bd, ha_lip, hVt_bd, hV_diff_le⟩ :=
    past_V_diff_on_bin hd hA hη hC₀ hKmax_pos hCtrig_pos hIcc_Ioo hα₁β₁ hK_entry_int
      (B := B) hB C hV_rec hV_ana ha_ana hy_ana hE_sub ht_E hreg_t
      (fun x hx => (hE_prop x hx).1)
      (fun x hx => (hE_prop x hx).2.2.2.1)
      (fun x hx => (hE_prop x hx).2.2.2.2)
      htrig_diff
  -- Step 5 (Estimate 4): 3-factor secant summand Lipschitz bound `≤ u l * |x - t|` (`R27` Proof L93–94)
  let C_p3 : ℝ := C_Vt * Real.exp ((1 / 1000 : ℝ) * η) + M_a
  let D_p3 : ℝ := C_V * Real.exp ((105 / 100 : ℝ) * η) +
    C_trig * C_Vt * Real.exp ((1 / 1000 : ℝ) * η) + L_a + M_a * C_trig
  let C_term : ℝ := K_max * (C_e * C₀ * C_p3 +
    C₀ * (C_e * Real.exp ((5 / 100 : ℝ) * η)) * C_p3 + C₀ * C₀ * D_p3)
  let u_maj : ℕ → ℝ := fun l => C_term * Real.exp (-(948 / 1000 : ℝ) * η * (l : ℝ))
  have hu_nn : ∀ l : ℕ, 0 ≤ u_maj l := fun l => by
    dsimp [u_maj, C_term, C_p3, D_p3]
    positivity
  have hu_sum : Summable u_maj := by
    have hrew : u_maj = fun l : ℕ =>
        C_term * (Real.exp (-((948 / 1000 : ℝ) * η))) ^ l := by
      funext l; dsimp [u_maj]; rw [← Real.exp_natCast_mul]; congr 2; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C_term
  have hterm_lip : ∀ l : ℕ, ∀ x ∈ E_bin,
      |scheduleSecantTerm A d z.1.val (C.Γ 0 x) (e_fn x) (V_bar x) (a_fn x) l -
        scheduleSecantTerm A d z.1.val (C.Γ 0 t) (e_fn t) (V_bar t) (a_fn t) l| ≤
        u_maj l * |x - t| := by
    intro l x hx
    set Δ := |x - t|
    let K_l := A * d.entry (z.1.val + (-((l + 1 : ℕ) : ℤ))).natAbs
    let p₁ : ℝ → ℝ := fun s => (e_past s l).2
    let p₂ : ℝ → ℝ := fun s => (e_past s (l + 1)).1
    let p₃ : ℝ → ℝ := fun s =>
      -Real.sin (z_p s (l + 1)).1 * (V_past s (l + 1)).1 +
        a_fn s * Real.cos (z_p s (l + 1)).1
    have hsec_eq : ∀ s : ℝ,
        scheduleSecantTerm A d z.1.val (C.Γ 0 s) (e_fn s) (V_bar s) (a_fn s) l =
          (-K_l) * (p₁ s * p₂ s * p₃ s) := by
      intro s
      unfold scheduleSecantTerm scheduleLiftDeriv2
      dsimp only
      rw [canonicalCurve_twoSidedOrb_negSucc_eq]
      dsimp only [K_l, p₁, p₂, p₃, e_past, V_past, z_p, det2]
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    rw [hsec_eq x, hsec_eq t]
    have htel : (-K_l) * (p₁ x * p₂ x * p₃ x) - (-K_l) * (p₁ t * p₂ t * p₃ t) =
        (-K_l) * ((p₁ x - p₁ t) * p₂ x * p₃ t +
          p₁ t * (p₂ x - p₂ t) * p₃ t +
          p₁ x * p₂ x * (p₃ x - p₃ t)) := by ring
    rw [htel, abs_mul, abs_neg]
    have hp1_x : |p₁ x| ≤ C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) :=
      (abs_snd_le_norm2 (e_past x l)).trans ((hE_prop x hx).2.2.2.1 l)
    have hp1_t : |p₁ t| ≤ C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) :=
      (abs_snd_le_norm2 (e_past t l)).trans ((hE_prop t ht_E).2.2.2.1 l)
    have hp2_x : |p₂ x| ≤ C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) := by
      refine ((abs_fst_le_norm2 (e_past x (l + 1))).trans
        ((hE_prop x hx).2.2.2.1 (l + 1))).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      push_cast; linarith [hη]
    have hp1_d : |p₁ x - p₁ t| ≤ C_e * Δ * Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) :=
      (abs_snd_le_norm2 (e_past x l - e_past t l)).trans (he_diff_le x hx l)
    have hp2_d : |p₂ x - p₂ t| ≤
        (C_e * Real.exp ((5 / 100 : ℝ) * η)) * Δ * Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) := by
      have hexp_s : Real.exp ((5 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) =
          Real.exp ((5 / 100 : ℝ) * η) * Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) := by
        rw [← Real.exp_add]; push_cast; congr 1; ring
      calc |p₂ x - p₂ t| ≤ norm2 (e_past x (l + 1) - e_past t (l + 1)) :=
            abs_fst_le_norm2 (e_past x (l + 1) - e_past t (l + 1))
        _ ≤ C_e * Δ * Real.exp ((5 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) :=
            he_diff_le x hx (l + 1)
        _ = _ := by rw [hexp_s]; ring
    have hp3_t : |p₃ t| ≤ C_p3 * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) := by
      dsimp only [p₃]
      have hV1 : |(-Real.sin (z_p t (l + 1)).1) * (V_past t (l + 1)).1| ≤
          (C_Vt * Real.exp ((1 / 1000 : ℝ) * η)) * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) := by
        rw [abs_mul, abs_neg]
        have hexp_s : Real.exp ((1 / 1000 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) =
            Real.exp ((1 / 1000 : ℝ) * η) * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) := by
          rw [← Real.exp_add]; push_cast; congr 1; ring
        calc |Real.sin (z_p t (l + 1)).1| * |(V_past t (l + 1)).1|
            ≤ 1 * (C_Vt * Real.exp ((1 / 1000 : ℝ) * η * ((l + 1 : ℕ) : ℝ))) :=
              mul_le_mul (Real.abs_sin_le_one _)
                ((abs_fst_le_norm2 (V_past t (l + 1))).trans (hVt_bd (l + 1)))
                (abs_nonneg _) zero_le_one
          _ = _ := by rw [hexp_s]; ring
      have ha1 : |a_fn t * Real.cos (z_p t (l + 1)).1| ≤
          M_a * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) := by
        rw [abs_mul]
        calc |a_fn t| * |Real.cos (z_p t (l + 1)).1|
            ≤ M_a * 1 := mul_le_mul (ha_bd t ht_Icc) (Real.abs_cos_le_one _)
                (abs_nonneg _) (by positivity)
          _ ≤ M_a * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
      exact (abs_add_le _ _).trans (by dsimp [C_p3]; linarith)
    have hp3_d : |p₃ x - p₃ t| ≤ D_p3 * Δ * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
      have hsplit3 : p₃ x - p₃ t =
          (-Real.sin (z_p x (l + 1)).1) * ((V_past x (l + 1)).1 - (V_past t (l + 1)).1) -
          (Real.sin (z_p x (l + 1)).1 - Real.sin (z_p t (l + 1)).1) * (V_past t (l + 1)).1 +
          (a_fn x - a_fn t) * Real.cos (z_p x (l + 1)).1 +
          a_fn t * (Real.cos (z_p x (l + 1)).1 - Real.cos (z_p t (l + 1)).1) := by
        dsimp [p₃]; ring
      rw [hsplit3]
      have hd_1 : |(-Real.sin (z_p x (l + 1)).1) * ((V_past x (l + 1)).1 - (V_past t (l + 1)).1)| ≤
          (C_V * Real.exp ((105 / 100 : ℝ) * η)) * Δ *
            Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
        rw [abs_mul, abs_neg]
        have hexp_s : Real.exp ((105 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) =
            Real.exp ((105 / 100 : ℝ) * η) * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
          rw [← Real.exp_add]; push_cast; congr 1; ring
        calc |Real.sin (z_p x (l + 1)).1| * |(V_past x (l + 1)).1 - (V_past t (l + 1)).1|
            ≤ 1 * (C_V * Δ * Real.exp ((105 / 100 : ℝ) * η * ((l + 1 : ℕ) : ℝ))) :=
              mul_le_mul (Real.abs_sin_le_one _)
                ((abs_fst_le_norm2 (V_past x (l + 1) - V_past t (l + 1))).trans
                  (hV_diff_le x hx (l + 1)))
                (abs_nonneg _) zero_le_one
          _ = _ := by rw [hexp_s]; ring
      have hd_2 : |(Real.sin (z_p x (l + 1)).1 - Real.sin (z_p t (l + 1)).1) *
            (V_past t (l + 1)).1| ≤
          (C_trig * C_Vt * Real.exp ((1 / 1000 : ℝ) * η)) * Δ *
            Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
        rw [abs_mul]
        have hexp_le : Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) *
            Real.exp ((1 / 1000 : ℝ) * η * ((l + 1 : ℕ) : ℝ)) ≤
            Real.exp ((1 / 1000 : ℝ) * η) * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
          push_cast
          have h1 : 0 ≤ η * (l : ℝ) := by positivity
          linarith
        calc |Real.sin (z_p x (l + 1)).1 - Real.sin (z_p t (l + 1)).1| * |(V_past t (l + 1)).1|
            ≤ (C_trig * Δ * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ))) *
                (C_Vt * Real.exp ((1 / 1000 : ℝ) * η * ((l + 1 : ℕ) : ℝ))) :=
              mul_le_mul (htrig_diff x hx l).1
                ((abs_fst_le_norm2 (V_past t (l + 1))).trans (hVt_bd (l + 1)))
                (abs_nonneg _) (by positivity)
          _ = (C_trig * C_Vt * Δ) * (Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) *
                Real.exp ((1 / 1000 : ℝ) * η * ((l + 1 : ℕ) : ℝ))) := by ring
          _ ≤ (C_trig * C_Vt * Δ) *
                (Real.exp ((1 / 1000 : ℝ) * η) * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg (mul_nonneg hCtrig_pos.le hCVt_pos.le) (abs_nonneg _))
          _ = _ := by ring
      have hd_3 : |(a_fn x - a_fn t) * Real.cos (z_p x (l + 1)).1| ≤
          L_a * Δ * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
        rw [abs_mul]
        calc |a_fn x - a_fn t| * |Real.cos (z_p x (l + 1)).1|
            ≤ (L_a * Δ) * 1 :=
              mul_le_mul (ha_lip x (hE_sub hx) t ht_Icc) (Real.abs_cos_le_one _)
                (abs_nonneg _) (mul_nonneg hLa_pos.le (abs_nonneg _))
          _ ≤ (L_a * Δ) * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity))
                (mul_nonneg hLa_pos.le (abs_nonneg _))
      have hd_4 : |a_fn t * (Real.cos (z_p x (l + 1)).1 - Real.cos (z_p t (l + 1)).1)| ≤
          (M_a * C_trig) * Δ * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) := by
        rw [abs_mul]
        have hexp_le : Real.exp ((102 / 100 : ℝ) * η * (l : ℝ)) ≤
            Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) :=
          Real.exp_le_exp.mpr (by
            have h1 : 0 ≤ η * (l : ℝ) := by positivity
            linarith)
        calc |a_fn t| * |Real.cos (z_p x (l + 1)).1 - Real.cos (z_p t (l + 1)).1|
            ≤ M_a * (C_trig * Δ * Real.exp ((102 / 100 : ℝ) * η * (l : ℝ))) :=
              mul_le_mul (ha_bd t ht_Icc) (htrig_diff x hx l).2 (abs_nonneg _) hMa_pos.le
          _ ≤ M_a * (C_trig * Δ * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hCtrig_pos.le (abs_nonneg _)))
                hMa_pos.le
          _ = _ := by ring
      have htri4 : |(-Real.sin (z_p x (l + 1)).1) * ((V_past x (l + 1)).1 - (V_past t (l + 1)).1) -
            (Real.sin (z_p x (l + 1)).1 - Real.sin (z_p t (l + 1)).1) * (V_past t (l + 1)).1 +
            (a_fn x - a_fn t) * Real.cos (z_p x (l + 1)).1 +
            a_fn t * (Real.cos (z_p x (l + 1)).1 - Real.cos (z_p t (l + 1)).1)| ≤
          |(-Real.sin (z_p x (l + 1)).1) * ((V_past x (l + 1)).1 - (V_past t (l + 1)).1)| +
          |(Real.sin (z_p x (l + 1)).1 - Real.sin (z_p t (l + 1)).1) * (V_past t (l + 1)).1| +
          |(a_fn x - a_fn t) * Real.cos (z_p x (l + 1)).1| +
          |a_fn t * (Real.cos (z_p x (l + 1)).1 - Real.cos (z_p t (l + 1)).1)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact abs_sub _ _
      exact htri4.trans (by dsimp [D_p3]; linarith)
    -- Combine the 3 products with common exponent `-(948 / 1000) * η * l`!
    have hexp_12 : Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) *
        Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) *
        Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) =
        Real.exp (-(948 / 1000 : ℝ) * η * (l : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_2 : Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) *
        Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) *
        Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ)) =
        Real.exp (-(948 / 1000 : ℝ) * η * (l : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_3 : Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) *
        Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) *
        Real.exp ((105 / 100 : ℝ) * η * (l : ℝ)) =
        Real.exp (-(948 / 1000 : ℝ) * η * (l : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hCp3_nn : 0 ≤ C_p3 := by dsimp [C_p3]; positivity
    have ht1 : |(p₁ x - p₁ t) * p₂ x * p₃ t| ≤
        (C_e * C₀ * C_p3) * Δ * Real.exp (-(948 / 1000 : ℝ) * η * (l : ℝ)) := by
      rw [abs_mul, abs_mul]
      calc |p₁ x - p₁ t| * |p₂ x| * |p₃ t|
          ≤ ((C_e * Δ * Real.exp ((5 / 100 : ℝ) * η * (l : ℝ))) *
              (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)))) *
              (C_p3 * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ))) :=
            mul_le_mul
              (mul_le_mul hp1_d hp2_x (abs_nonneg _)
                (mul_nonneg (mul_nonneg hCe_pos.le (abs_nonneg _)) (Real.exp_nonneg _)))
              hp3_t (abs_nonneg _)
              (mul_nonneg
                (mul_nonneg (mul_nonneg hCe_pos.le (abs_nonneg _)) (Real.exp_nonneg _))
                (mul_nonneg hC₀_pos.le (Real.exp_nonneg _)))
        _ = (C_e * C₀ * C_p3 * Δ) *
              (Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) *
                Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) *
                Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ))) := by ring
        _ = _ := by rw [hexp_12]
    have ht2 : |p₁ t * (p₂ x - p₂ t) * p₃ t| ≤
        (C₀ * (C_e * Real.exp ((5 / 100 : ℝ) * η)) * C_p3) * Δ *
          Real.exp (-(948 / 1000 : ℝ) * η * (l : ℝ)) := by
      rw [abs_mul, abs_mul]
      calc |p₁ t| * |p₂ x - p₂ t| * |p₃ t|
          ≤ ((C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ))) *
              ((C_e * Real.exp ((5 / 100 : ℝ) * η)) * Δ *
                Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)))) *
              (C_p3 * Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ))) :=
            mul_le_mul
              (mul_le_mul hp1_t hp2_d (abs_nonneg _)
                (mul_nonneg hC₀_pos.le (Real.exp_nonneg _)))
              hp3_t (abs_nonneg _)
              (mul_nonneg (mul_nonneg hC₀_pos.le (Real.exp_nonneg _))
                (mul_nonneg (mul_nonneg (mul_nonneg hCe_pos.le (Real.exp_nonneg _))
                  (abs_nonneg _)) (Real.exp_nonneg _)))
        _ = (C₀ * (C_e * Real.exp ((5 / 100 : ℝ) * η)) * C_p3 * Δ) *
              (Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) *
                Real.exp ((5 / 100 : ℝ) * η * (l : ℝ)) *
                Real.exp ((1 / 1000 : ℝ) * η * (l : ℝ))) := by ring
        _ = _ := by rw [hexp_2]
    have ht3 : |p₁ x * p₂ x * (p₃ x - p₃ t)| ≤
        (C₀ * C₀ * D_p3) * Δ * Real.exp (-(948 / 1000 : ℝ) * η * (l : ℝ)) := by
      rw [abs_mul, abs_mul]
      calc |p₁ x| * |p₂ x| * |p₃ x - p₃ t|
          ≤ ((C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ))) *
              (C₀ * Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)))) *
              (D_p3 * Δ * Real.exp ((105 / 100 : ℝ) * η * (l : ℝ))) :=
            mul_le_mul
              (mul_le_mul hp1_x hp2_x (abs_nonneg _)
                (mul_nonneg hC₀_pos.le (Real.exp_nonneg _)))
              hp3_d (abs_nonneg _)
              (mul_nonneg (mul_nonneg hC₀_pos.le (Real.exp_nonneg _))
                (mul_nonneg hC₀_pos.le (Real.exp_nonneg _)))
        _ = (C₀ * C₀ * D_p3 * Δ) *
              (Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) *
                Real.exp (-(999 / 1000 : ℝ) * η * (l : ℝ)) *
                Real.exp ((105 / 100 : ℝ) * η * (l : ℝ))) := by ring
        _ = _ := by rw [hexp_3]
    have hsum3 : |(p₁ x - p₁ t) * p₂ x * p₃ t + p₁ t * (p₂ x - p₂ t) * p₃ t +
          p₁ x * p₂ x * (p₃ x - p₃ t)| ≤
        (C_e * C₀ * C_p3 + C₀ * (C_e * Real.exp ((5 / 100 : ℝ) * η)) * C_p3 + C₀ * C₀ * D_p3) *
          Δ * Real.exp (-(948 / 1000 : ℝ) * η * (l : ℝ)) := by
      have htri : |(p₁ x - p₁ t) * p₂ x * p₃ t + p₁ t * (p₂ x - p₂ t) * p₃ t +
            p₁ x * p₂ x * (p₃ x - p₃ t)| ≤
          |(p₁ x - p₁ t) * p₂ x * p₃ t| + |p₁ t * (p₂ x - p₂ t) * p₃ t| +
            |p₁ x * p₂ x * (p₃ x - p₃ t)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      exact htri.trans (by linarith)
    calc |K_l| * |(p₁ x - p₁ t) * p₂ x * p₃ t + p₁ t * (p₂ x - p₂ t) * p₃ t +
            p₁ x * p₂ x * (p₃ x - p₃ t)|
        ≤ K_max * ((C_e * C₀ * C_p3 + C₀ * (C_e * Real.exp ((5 / 100 : ℝ) * η)) * C_p3 +
            C₀ * C₀ * D_p3) * Δ * Real.exp (-(948 / 1000 : ℝ) * η * (l : ℝ))) :=
          mul_le_mul (hK_entry_int _) hsum3 (abs_nonneg _) hKmax_pos.le
      _ = u_maj l * |x - t| := by dsimp [u_maj, C_term, Δ]; ring
  have hsum_on_E : ∀ x ∈ E_bin,
      Summable (fun l : ℕ =>
        scheduleSecantTerm A d z.1.val (C.Γ 0 x) (e_fn x) (V_bar x) (a_fn x) l) := by
    intro x hx
    obtain ⟨hbr_x, ⟨χ_x, hreg_x⟩, _, _, _⟩ := hE_prop x hx
    exact (hsec_lip_sum x (e_fn x) χ_x (hIcc_R (hE_sub hx)) hreg_x hbr_x).1 (V_bar x) (a_fn x)
  have hmtest := hasApproxDerivAt_tsum_of_lipschitz_majorant ht_E hdens hu_nn hu_sum
    hd_term hterm_lip hsum_on_E
  exact HasApproxDerivAt.hasApproxLinearExpAt hmtest.2

/-- **Variable-Scale Rigidity Test (`R27` Theorem L48–52, Proof L67–102)**:
Along any `BorelGoodCurve` canonical curve `C` at an allowed scale `0 < A` (`d ∈ {.constant, .alternating γ}`),
if real-analytic functions `V_fn : ℝ → ℝ × ℝ`, `a_fn : ℝ → ℝ`, and `N_fn : ℝ → Matrix (Fin 2) (Fin 2) ℝ`
on a connected open interval `Ioo α β` (`α < β`) satisfy
`scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_fn x) (a_fn x) = det2 (e_fn x) (matApp (N_fn x) (e_fn x))`
at a.e. point of a positive-measure measurable subset `S ⊆ Ioo α β`,
then `V_fn = (0, 0)`, `a_fn = 0`, and `N_fn` is a scalar multiple of `1` on all of `Ioo α β`. -/
theorem variable_scale_rigidity_test {γ : ℝ} {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR23 : RegularProfilesProp)
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A' => B_fam A' u v) (Ioi 0))
    (hB_det : ∀ A' : ℝ, 0 < A' → (B_fam A').det ≠ 0)
    {A : ℝ} (hA : 0 < A)
    {V_star : Fin d.period × RadianTorus → ℝ × ℝ}
    (hV_rec : ∀ (w : Fin d.period × RadianTorus) (E_w Y_w : ℝ × ℝ) (χ_w : ℝ),
      IsScheduleRegular A d w E_w Y_w χ_w →
      V_star (scheduleMap A d w) =
        matApp (scheduleDerivMat A d w) (V_star w) +
          (A * d.entry w.1.val * sineRad w.2.1, 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, ∀ n : ℕ,
        norm2 (V_star ((scheduleMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)) ∧
        norm2 (V_star ((scheduleInvMap A d)^[n] w)) ≤ C_ε * Real.exp (ε * (n : ℝ)))
    {z : Fin d.period × RadianTorus} {Y : ℝ × ℝ}
    (hgood : BorelGoodCurve (B_fam A) A d z Y)
    (C : CanonicalStableCurve A d z.1.val (canonicalRadianLift z.2)
      (borelExpandingE (B_fam A) A d z Y) Y (B_fam A).det)
    {α β : ℝ} (_hαβ : α < β) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ioo α β) (hS_pos : 0 < volume S)
    {V_fn : ℝ → ℝ × ℝ} {a_fn : ℝ → ℝ} {N_fn : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hV_ana : AnalyticOnNhd ℝ V_fn (Ioo α β))
    (ha_ana : AnalyticOnNhd ℝ a_fn (Ioo α β))
    (hN_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun x => N_fn x u v) (Ioo α β))
    (hagree :
      let B := B_fam A
      let z₀ := canonicalRadianLift z.2
      let e_fn := borelCurveE B A d z.1 z₀ Y
      ∀ᵐ x ∂(volume.restrict S),
        scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_fn x) (a_fn x) =
          det2 (e_fn x) (matApp (N_fn x) (e_fn x))) :
    ∀ x ∈ Ioo α β,
      V_fn x = (0, 0) ∧ a_fn x = 0 ∧
      N_fn x 0 1 = 0 ∧ N_fn x 1 0 = 0 ∧ N_fn x 0 0 = N_fn x 1 1 := by
  let B := B_fam A
  have hB : B.det ≠ 0 := hB_det A hA
  let z₀ := canonicalRadianLift z.2
  let e_fn := borelCurveE B A d z.1 z₀ Y
  let c_fn := borelCurveCoeffC B A d z.1 z₀ Y
  let c_dag := borelApproxDeriv c_fn
  let y_fn := deriv (C.Γ 0)
  let D₀_fn := curveCompSeq B C 0
  -- Step 1: Select a bounded compact subinterval `[α₁, β₁] ⊆ Ioo α β` with `α₁ < β₁`
  -- on whose interior `S₁ := S ∩ Ioo α₁ β₁` still has positive measure (`0 < volume S₁`)!
  let α_n : ℕ → ℝ := fun n => max (α + (((n + 1 : ℕ) : ℝ))⁻¹) (-(((n + 1 : ℕ) : ℝ)))
  let β_n : ℕ → ℝ := fun n => min (β - (((n + 1 : ℕ) : ℝ))⁻¹) (((n + 1 : ℕ) : ℝ))
  have hS_cov : S ⊆ ⋃ n : ℕ, (S ∩ Ioo (α_n n) (β_n n)) := by
    intro x hx
    have hxI := hS_sub hx
    rw [mem_iUnion]
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / (x - α))
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / (β - x))
    obtain ⟨n₃, hn₃⟩ := exists_nat_gt |x|
    let N := max (max n₁ n₂) n₃
    refine ⟨N, hx, ?_, ?_⟩
    · dsimp [α_n]
      refine max_lt ?_ ?_
      · have hpos : 0 < x - α := by linarith [hxI.1]
        have hlt : 1 / (x - α) < ((N + 1 : ℕ) : ℝ) :=
          lt_trans hn₁ (by exact_mod_cast (by omega : n₁ < N + 1))
        have hinv : (((N + 1 : ℕ) : ℝ))⁻¹ < x - α := by
          rw [← one_div, div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ hpos).mp hlt]
        linarith
      · have hlt : |x| < ((N + 1 : ℕ) : ℝ) :=
          lt_trans hn₃ (by exact_mod_cast (by omega : n₃ < N + 1))
        linarith [(abs_lt.mp hlt).1]
    · dsimp [β_n]
      refine lt_min ?_ ?_
      · have hpos : 0 < β - x := by linarith [hxI.2]
        have hlt : 1 / (β - x) < ((N + 1 : ℕ) : ℝ) :=
          lt_trans hn₂ (by exact_mod_cast (by omega : n₂ < N + 1))
        have hinv : (((N + 1 : ℕ) : ℝ))⁻¹ < β - x := by
          rw [← one_div, div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ hpos).mp hlt]
        linarith
      · have hlt : |x| < ((N + 1 : ℕ) : ℝ) :=
          lt_trans hn₃ (by exact_mod_cast (by omega : n₃ < N + 1))
        linarith [(abs_lt.mp hlt).2]
  have hex_n : ∃ n : ℕ, 0 < volume (S ∩ Ioo (α_n n) (β_n n)) := by
    by_contra hall0
    push Not at hall0
    have h0 : ∀ n : ℕ, volume (S ∩ Ioo (α_n n) (β_n n)) = 0 :=
      fun n => nonpos_iff_eq_zero.mp (hall0 n)
    have hunion0 : volume (⋃ n : ℕ, (S ∩ Ioo (α_n n) (β_n n))) = 0 :=
      measure_iUnion_null h0
    exact hS_pos.ne' (measure_mono_null hS_cov hunion0)
  obtain ⟨n₀, hn₀_pos⟩ := hex_n
  set α₁ := α_n n₀
  set β₁ := β_n n₀
  let S₁ : Set ℝ := S ∩ Ioo α₁ β₁
  have hS₁_meas : MeasurableSet S₁ := hS_meas.inter measurableSet_Ioo
  have hS₁_pos : 0 < volume S₁ := hn₀_pos
  have hα₁β₁_lt : α₁ < β₁ := by
    obtain ⟨x, _, hxI⟩ := nonempty_of_measure_ne_zero hS₁_pos.ne'
    exact lt_trans hxI.1 hxI.2
  have hIcc_Ioo : Icc α₁ β₁ ⊆ Ioo α β := by
    intro x hx
    have hα_lt : α < α₁ := by
      dsimp [α₁, α_n]
      exact lt_of_lt_of_le
        (by linarith [show (0 : ℝ) < (((n₀ + 1 : ℕ) : ℝ))⁻¹ by positivity])
        (le_max_left _ _)
    have hβ_lt : β₁ < β := by
      dsimp [β₁, β_n]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith [show (0 : ℝ) < (((n₀ + 1 : ℕ) : ℝ))⁻¹ by positivity])
    exact ⟨lt_of_lt_of_le hα_lt hx.1, lt_of_le_of_lt hx.2 hβ_lt⟩
  let R : ℝ := max |α₁| |β₁| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hIcc_R : Icc α₁ β₁ ⊆ Icc (-R) R := by
    intro x hx
    have h1 : -max |α₁| |β₁| ≤ α₁ := by
      linarith [neg_abs_le α₁, le_max_left |α₁| |β₁|]
    have h2 : β₁ ≤ max |α₁| |β₁| :=
      (le_abs_self β₁).trans (le_max_right |α₁| |β₁|)
    dsimp [R]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- Unpack `BorelGoodCurve` & curve analyticity
  have hgood_copy := hgood
  rcases hgood with ⟨⟨hbr₀, χ₀, hreg₀⟩, hae_reg_b, _, hae_cdag, hae_vstar_no⟩
  have hz₀_proj : radianLiftProj z₀ = z.2 := radianLiftProj_canonicalRadianLift z.2
  have hreg_z₀ : IsScheduleRegular A d (z.1, radianLiftProj z₀)
      (borelExpandingE B A d z Y) Y χ₀ := by
    rwa [hz₀_proj, Prod.mk.eta]
  have hΓ₀_eq := (borelGamma_eq_of_regular hR23 hA hB hbr₀ hreg_z₀).2 C 0
  have hsh_eq := borelShearSeries_eq_of_regular hR23 hA hB hbr₀ hreg_z₀ C
  have he_decomp : ∀ s : ℝ, e_fn s = D₀_fn s + (c_fn s) • y_fn s := by
    intro s
    unfold e_fn borelCurveE borelExpandingE
    dsimp only [D₀_fn, curveCompSeq, y_fn, c_fn, borelCurveCoeffC]
    rw [hsh_eq.1 0 s]
  have hy_ana : AnalyticOnNhd ℝ y_fn Set.univ := fun x _ => (C.analytic 0 x trivial).deriv
  have hy_ne_all : ∀ x : ℝ, y_fn x ≠ 0 := by
    intro x
    let D_dat := mkRegularOrbitData hB hbr₀ hreg_z₀
    have hCD : C.Γ 0 = D_dat.Γ 0 := by
      funext s
      rw [← hΓ₀_eq s]; unfold borelGamma
      rw [(borelGamma_eq_of_regular hR23 hA hB hbr₀ hreg_z₀).1 0 (s : ℂ)]; rfl
    dsimp [y_fn]; rw [hCD]; exact D_dat.deriv_Γ_ne_zero x
  have hD₀_ana : AnalyticOnNhd ℝ D₀_fn Set.univ := by
    intro x _
    have hBy_ne : matApp B (y_fn x) ≠ 0 := by
      intro h0
      have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
      have hm : matApp (B⁻¹ * B) (y_fn x) = matApp B⁻¹ (matApp B (y_fn x)) := matApp_mul_eq _ _ _
      rw [Matrix.nonsing_inv_mul B hu, matApp_one_eq, h0] at hm
      apply hy_ne_all x; rw [hm]; simp [matApp]
    have hnsq_pos : 0 < normSq2 (matApp B (y_fn x)) := by
      unfold normSq2
      by_cases h1 : (matApp B (y_fn x)).1 = 0
      · have h2 : (matApp B (y_fn x)).2 ≠ 0 := fun h2 => hBy_ne (Prod.ext h1 h2)
        linarith [sq_pos_of_ne_zero h2, sq_nonneg (matApp B (y_fn x)).1]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (matApp B (y_fn x)).2]
    let L_B : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((B 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((B 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let L_Binv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((B⁻¹ 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B⁻¹ 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((B⁻¹ 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (B⁻¹ 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hBy_an : AnalyticAt ℝ (fun s => matApp B (y_fn s)) x := by
      have hf : (fun s => matApp B (y_fn s)) = (fun s => L_B (y_fn s)) := by
        funext s; ext <;> simp [matApp, L_B]
      rw [hf]; exact (L_B.analyticAt _).comp (hy_ana x trivial)
    have hBy1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hBy_an
    have hBy2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hBy_an
    have hnsq_an := (hBy1.pow 2).add (hBy2.pow 2)
    have heuc_an : AnalyticAt ℝ (fun s => eucComp (matApp B (y_fn s))) x :=
      (hBy2.div hnsq_an hnsq_pos.ne').prod (hBy1.neg.div hnsq_an hnsq_pos.ne')
    have hf2 : D₀_fn = fun s => L_Binv (eucComp (matApp B (y_fn s))) := by
      funext s; ext <;> simp [D₀_fn, curveCompSeq, frameComp, matApp, L_Binv, y_fn]
    rw [hf2]
    exact (L_Binv.analyticAt _).comp heuc_an
  -- Formula (10) a.e. on `Icc (-R) R`
  have hae_f10 := (ae_restrict_iff' measurableSet_Icc).mp
    (signedSecant_vel_zero_ae hR23 hR hB_ana hB_det hA hgood_copy C)
  -- `hR23.2` chart & cutoff data on `[-R, R]`
  obtain ⟨chartIdx, _L_chart, m_cut, L_past, _hchart_meas, hmcut_meas, _, hsec_all⟩ :=
    hR23.2 d R B_fam hR hB_ana hB_det
  set k_chart := chartIdx (A, z.1, z₀, borelExpandingE B A d z Y, Y)
  have hsec_bin : ∀ (M_cut : ℕ) (x : ℝ) (e_x : ℝ × ℝ) (χ_x : ℝ),
      x ∈ Icc (-R) R →
      IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 x)) e_x (deriv (C.Γ 0) x) χ_x →
      B.det * det2 e_x (deriv (C.Γ 0) x) = 1 →
      (∀ (V : ℝ × ℝ) (a : ℝ),
        Summable (scheduleSecantTerm A d z.1.val (C.Γ 0 x) e_x V a)) ∧
      (m_cut ((A, z.1, z₀, borelExpandingE B A d z Y, Y), x) ≤ M_cut →
        ∀ (x' : ℝ) (e_x' : ℝ × ℝ) (χ_x' : ℝ),
          x' ∈ Icc (-R) R →
          m_cut ((A, z.1, z₀, borelExpandingE B A d z Y, Y), x') ≤ M_cut →
          IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 x')) e_x' (deriv (C.Γ 0) x') χ_x' →
          B.det * det2 e_x' (deriv (C.Γ 0) x') = 1 →
          norm2 (e_x' - e_x) ≤ L_past k_chart M_cut * |x' - x|) := by
    intro M_cut x e_x χ_x hx_R hreg_x hbr_x
    have hall := hsec_all k_chart M_cut A z.1 z₀ (borelExpandingE B A d z Y) Y χ₀ C x e_x χ_x
      hA hx_R hreg_z₀ hbr₀ rfl hreg_x hbr_x
    refine ⟨hall.1, fun hm_x x' e_x' χ_x' hx'_R hm_x' hreg_x' hbr_x' => ?_⟩
    have hlip := (hall.2.2.1 hm_x A z₀ (borelExpandingE B A d z Y) Y χ₀ C x' e_x' χ_x'
      hA hx'_R hreg_z₀ hbr₀ rfl hm_x' hreg_x' hbr_x').1
    simpa [sub_self, norm2_zero_eq, zero_add] using hlip
  -- Step 2: Countable uniform past-regularity bin exhaustion (`R27` Proof L81–85)
  let RegSet : Set ℝ :=
    { x : ℝ | B.det * det2 (e_fn x) (y_fn x) = 1 ∧
        ∃ χ_x : ℝ, IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 x)) (e_fn x) (y_fn x) χ_x }
  have he_meas : Measurable e_fn :=
    measurable_borelCurveE (fB := fun _ => B) (fA := fun _ => A)
      (fz₀ := fun _ => z₀) (fY := fun _ => Y)
      (fun _ _ => measurable_const) measurable_const
      measurable_const measurable_const measurable_id z.1
  have hy_meas : Measurable y_fn := (continuousOn_univ.mp hy_ana.continuousOn).measurable
  have hzc_meas : Measurable (fun x : ℝ => (z.1, radianLiftProj (C.Γ 0 x))) :=
    (measurable_const : Measurable fun _ : ℝ => z.1).prodMk
      (measurable_radianLiftProj.comp ((continuousOn_univ.mp (C.analytic 0).continuousOn).measurable))
  have hReg_meas : MeasurableSet RegSet :=
    (measurableSet_eq_fun (measurable_const.mul
      ((he_meas.fst.mul hy_meas.snd).sub (he_meas.snd.mul hy_meas.fst))) measurable_const).inter
      (measurableSet_exists_isScheduleRegular (fA := fun _ => A)
        measurable_const hzc_meas he_meas hy_meas)
  have hae_Reg : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ RegSet := by
    filter_upwards [hae_reg_b] with x ⟨hbr_x, χ_x, hreg_x⟩
    rw [hsh_eq.1 0 x] at hbr_x hreg_x
    rw [hΓ₀_eq x] at hreg_x
    exact ⟨hbr_x, χ_x, hreg_x⟩
  let E_bin : { r : ℚ // 0 < (r : ℝ) } → ℕ → ℕ → Set ℝ := fun r_L C_nat M_cut =>
    { x ∈ Icc α₁ β₁ |
      x ∈ RegSet ∧
      (r_L.val : ℝ) ≤ borelChi A d (z.1, radianLiftProj (C.Γ 0 x)) (e_fn x) ∧
      borelChi A d (z.1, radianLiftProj (C.Γ 0 x)) (e_fn x) ≤
        (10001 / 10000 : ℝ) * (r_L.val : ℝ) ∧
      m_cut ((A, z.1, z₀, borelExpandingE B A d z Y, Y), x) ≤ M_cut ∧
      (∀ l : ℕ, norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) ≤
        (((C_nat + 1 : ℕ) : ℝ)) * Real.exp (-(999 / 1000 : ℝ) * (r_L.val : ℝ) * (l : ℝ))) ∧
      (∀ l : ℕ, norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l) ≤
        (((C_nat + 1 : ℕ) : ℝ)) * Real.exp ((1002 / 1000 : ℝ) * (r_L.val : ℝ) * (l : ℝ))) }
  have hEbin_meas : ∀ r_L C_nat M_cut, MeasurableSet (E_bin r_L C_nat M_cut) := by
    intro r_L C_nat M_cut
    have hchi_m := measurable_borelChi (fA := fun _ : ℝ => A) measurable_const hzc_meas he_meas
    have hmcut_x : Measurable
        (fun x : ℝ => m_cut ((A, z.1, z₀, borelExpandingE B A d z Y, Y), x)) :=
      hmcut_meas.comp ((measurable_const :
        Measurable fun _ : ℝ => (A, z.1, z₀, borelExpandingE B A d z Y, Y)).prodMk measurable_id)
    have hvec_m : ∀ (v_fn : ℝ → ℝ × ℝ), Measurable v_fn → ∀ l : ℕ,
        Measurable (fun x : ℝ => norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (v_fn x) l)) := by
      intro v_fn hv_m l
      have hp : Measurable (fun x : ℝ => (A, (z.1, radianLiftProj (C.Γ 0 x)))) :=
        (measurable_const : Measurable fun _ : ℝ => A).prodMk hzc_meas
      have hm00 := (measurable_cocycleBwd_entry d l 0 0).comp hp
      have hm01 := (measurable_cocycleBwd_entry d l 0 1).comp hp
      have hm10 := (measurable_cocycleBwd_entry d l 1 0).comp hp
      have hm11 := (measurable_cocycleBwd_entry d l 1 1).comp hp
      have hv_l := (((hm00.mul hv_m.fst).add (hm01.mul hv_m.snd))).prodMk
        (((hm10.mul hv_m.fst).add (hm11.mul hv_m.snd)))
      have hrew : (fun x : ℝ => norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (v_fn x) l)) =
          (fun x : ℝ => norm2 (matApp (cocycleProdGen (scheduleInvMap A d)
            (scheduleInvDerivMat A d) (z.1, radianLiftProj (C.Γ 0 x)) l) (v_fn x))) := by
        funext x; rw [scheduleVecPast_eq_cocycleBwd]
      rw [hrew]
      exact measurable_norm2.comp hv_l
    have hset_eq : E_bin r_L C_nat M_cut =
        Icc α₁ β₁ ∩ (RegSet ∩
          ({ x | (r_L.val : ℝ) ≤ borelChi A d (z.1, radianLiftProj (C.Γ 0 x)) (e_fn x) } ∩
           ({ x | borelChi A d (z.1, radianLiftProj (C.Γ 0 x)) (e_fn x) ≤
              (10001 / 10000 : ℝ) * (r_L.val : ℝ) } ∩
            ({ x | m_cut ((A, z.1, z₀, borelExpandingE B A d z Y, Y), x) ≤ M_cut } ∩
             ((⋂ l : ℕ, { x | norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) ≤
                (((C_nat + 1 : ℕ) : ℝ)) *
                  Real.exp (-(999 / 1000 : ℝ) * (r_L.val : ℝ) * (l : ℝ)) }) ∩
              (⋂ l : ℕ, { x | norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l) ≤
                (((C_nat + 1 : ℕ) : ℝ)) *
                  Real.exp ((1002 / 1000 : ℝ) * (r_L.val : ℝ) * (l : ℝ)) })))))) := by
      ext x; simp [E_bin, and_assoc]
    rw [hset_eq]
    exact measurableSet_Icc.inter (hReg_meas.inter
      ((measurableSet_le measurable_const hchi_m).inter
        ((measurableSet_le hchi_m measurable_const).inter
          ((measurableSet_le hmcut_x measurable_const).inter
            ((MeasurableSet.iInter fun l =>
                measurableSet_le (hvec_m e_fn he_meas l) measurable_const).inter
              (MeasurableSet.iInter fun l =>
                measurableSet_le (hvec_m y_fn hy_meas l) measurable_const))))))
  have hEbin_exhaust : ∀ x ∈ Icc α₁ β₁, x ∈ RegSet →
      ∃ (r_L : { r : ℚ // 0 < (r : ℝ) }) (C_nat M_cut : ℕ), x ∈ E_bin r_L C_nat M_cut := by
    intro x hx_Icc hx_reg
    have hreg_chi : IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 x)) (e_fn x) (y_fn x)
        (borelChi A d (z.1, radianLiftProj (C.Γ 0 x)) (e_fn x)) :=
      (exists_isScheduleRegular_iff_borelChi _ _ _ _ _).mp hx_reg.2
    set χ_x := borelChi A d (z.1, radianLiftProj (C.Γ 0 x)) (e_fn x)
    have hχ_pos : 0 < χ_x := hreg_chi.1
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (by linarith : (10000 / 10001 : ℝ) * χ_x < χ_x)
    have hq_pos : 0 < (q : ℝ) := by linarith
    let r_L : { r : ℚ // 0 < (r : ℝ) } := ⟨q, hq_pos⟩
    have hr_le : (r_L.val : ℝ) ≤ χ_x := hq_hi.le
    have hr_hi : χ_x ≤ (10001 / 10000 : ℝ) * (r_L.val : ℝ) := by linarith
    -- Past rate bounds for `e_past` and `y_past`
    have he_ev := hreg_chi.2.2.2.2.1.eventually
      (gt_mem_nhds (by linarith : -(999 / 1000 : ℝ) * (q : ℝ) > -χ_x))
    have hy_ev := hreg_chi.2.2.2.2.2.eventually
      (gt_mem_nhds (by linarith : (1002 / 1000 : ℝ) * (q : ℝ) > χ_x))
    rw [Filter.eventually_atTop] at he_ev hy_ev
    obtain ⟨N₁, hN₁⟩ := he_ev
    obtain ⟨N₂, hN₂⟩ := hy_ev
    let N_max := max (max N₁ N₂) 1
    let B_fin : ℝ := 1 + ∑ l ∈ Finset.range N_max,
      (norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) *
          Real.exp ((999 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) +
        norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l) *
          Real.exp (-(1002 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)))
    obtain ⟨C_nat, hC_nat⟩ := exists_nat_gt B_fin
    have hB_le_C : max B_fin 1 ≤ ((C_nat + 1 : ℕ) : ℝ) := by
      refine max_le ?_ (by exact_mod_cast Nat.le_add_left 1 C_nat)
      exact le_trans hC_nat.le (by exact_mod_cast Nat.le_succ C_nat)
    refine ⟨r_L, C_nat, m_cut ((A, z.1, z₀, borelExpandingE B A d z Y, Y), x),
      hx_Icc, hx_reg, hr_le, hr_hi, le_rfl, ?_, ?_⟩
    · intro l
      by_cases hl : l < N_max
      · have hterm_nn : ∀ j, 0 ≤ norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) j) *
              Real.exp ((999 / 1000 : ℝ) * (q : ℝ) * (j : ℝ)) +
            norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) j) *
              Real.exp (-(1002 / 1000 : ℝ) * (q : ℝ) * (j : ℝ)) := fun j =>
          add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
        have h1 : norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) *
            Real.exp ((999 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) ≤ B_fin := by
          have hs := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_range.mpr hl)
          have hnn2 : 0 ≤ norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l) *
              Real.exp (-(1002 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
          dsimp [B_fin]; linarith
        have h2 : B_fin ≤ ((C_nat + 1 : ℕ) : ℝ) := (le_max_left _ _).trans hB_le_C
        calc norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l)
            = (norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) *
                Real.exp ((999 / 1000 : ℝ) * (q : ℝ) * (l : ℝ))) *
              Real.exp (-(999 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]
              have h0 : (999 / 1000 : ℝ) * (q : ℝ) * (l : ℝ) +
                  -(999 / 1000 : ℝ) * (q : ℝ) * (l : ℝ) = 0 := by ring
              rw [h0, Real.exp_zero, mul_one]
          _ ≤ (((C_nat + 1 : ℕ) : ℝ)) * Real.exp (-(999 / 1000 : ℝ) * (r_L.val : ℝ) * (l : ℝ)) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
      · have hl_ge : N_max ≤ l := not_lt.mp hl
        have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlt := hN₁ l (by omega)
        rw [← scheduleVecPast_eq_cocycleBwd] at hlt
        have hexp_l : norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) ≤
            Real.exp (-(999 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) := by
          by_cases h0 : norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) = 0
          · rw [h0]; exact Real.exp_nonneg _
          · have hpos : 0 < norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) :=
              lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
            rw [← Real.exp_log hpos]
            exact Real.exp_le_exp.mpr ((div_lt_iff₀ hl_pos).mp hlt).le
        calc norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l)
            ≤ 1 * Real.exp (-(999 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) := by simpa using hexp_l
          _ ≤ (((C_nat + 1 : ℕ) : ℝ)) * Real.exp (-(999 / 1000 : ℝ) * (r_L.val : ℝ) * (l : ℝ)) :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hB_le_C) (Real.exp_nonneg _)
    · intro l
      by_cases hl : l < N_max
      · have hterm_nn : ∀ j, 0 ≤ norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) j) *
              Real.exp ((999 / 1000 : ℝ) * (q : ℝ) * (j : ℝ)) +
            norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) j) *
              Real.exp (-(1002 / 1000 : ℝ) * (q : ℝ) * (j : ℝ)) := fun j =>
          add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
        have h1 : norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l) *
            Real.exp (-(1002 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) ≤ B_fin := by
          have hs := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_range.mpr hl)
          have hnn1 : 0 ≤ norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (e_fn x) l) *
              Real.exp ((999 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
          dsimp [B_fin]; linarith
        have h2 : B_fin ≤ ((C_nat + 1 : ℕ) : ℝ) := (le_max_left _ _).trans hB_le_C
        calc norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l)
            = (norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l) *
                Real.exp (-(1002 / 1000 : ℝ) * (q : ℝ) * (l : ℝ))) *
              Real.exp ((1002 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]
              have h0 : -(1002 / 1000 : ℝ) * (q : ℝ) * (l : ℝ) +
                  (1002 / 1000 : ℝ) * (q : ℝ) * (l : ℝ) = 0 := by ring
              rw [h0, Real.exp_zero, mul_one]
          _ ≤ (((C_nat + 1 : ℕ) : ℝ)) * Real.exp ((1002 / 1000 : ℝ) * (r_L.val : ℝ) * (l : ℝ)) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
      · have hl_ge : N_max ≤ l := not_lt.mp hl
        have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlt := hN₂ l (by omega)
        rw [← scheduleVecPast_eq_cocycleBwd] at hlt
        have hexp_l : norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l) ≤
            Real.exp ((1002 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) := by
          by_cases h0 : norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l) = 0
          · rw [h0]; exact Real.exp_nonneg _
          · have hpos : 0 < norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l) :=
              lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
            rw [← Real.exp_log hpos]
            exact Real.exp_le_exp.mpr ((div_lt_iff₀ hl_pos).mp hlt).le
        calc norm2 (scheduleVecPast A d z.1.val (C.Γ 0 x) (y_fn x) l)
            ≤ 1 * Real.exp ((1002 / 1000 : ℝ) * (q : ℝ) * (l : ℝ)) := by simpa using hexp_l
          _ ≤ (((C_nat + 1 : ℕ) : ℝ)) * Real.exp ((1002 / 1000 : ℝ) * (r_L.val : ℝ) * (l : ℝ)) :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hB_le_C) (Real.exp_nonneg _)
  -- Simultaneous density-1 across all countably many `E_bin r_L C_nat M_cut`!
  have hd_Ebin : ∀ᵐ t ∂(volume : Measure ℝ),
      ∀ (r_L : { r : ℚ // 0 < (r : ℝ) }) (C_nat M_cut : ℕ), t ∈ E_bin r_L C_nat M_cut →
      Tendsto (fun r : ℝ =>
        (volume (Icc (t - r) (t + r) \ E_bin r_L C_nat M_cut)).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0) := by
    rw [ae_all_iff]; intro r_L
    rw [ae_all_iff]; intro C_nat
    rw [ae_all_iff]; intro M_cut
    exact (ae_restrict_iff' (hEbin_meas r_L C_nat M_cut)).mp
      (ae_rel_compl_tendsto_zero (hEbin_meas r_L C_nat M_cut))
  -- Step 3: Build a measurable positive-measure subset `S₁' ⊆ S₁` on which `RegSet`, Formula (10),
  -- and the agreement equation hold everywhere, and prove `ξ(t) = 0` for a.e. `t ∈ S₁'`!
  have hc_meas : Measurable c_fn :=
    measurable_borelCurveCoeffC (fB := fun _ => B) (fA := fun _ => A)
      (fz₀ := fun _ => z₀) (fY := fun _ => Y)
      (fun _ _ => measurable_const) measurable_const
      measurable_const measurable_const measurable_id z.1
  have hcdag_meas : Measurable c_dag := by
    have hm1 := measurable_borelApproxDeriv (α := Unit) (f := fun _ => c_fn)
      (hc_meas.comp measurable_snd)
    have hm2 := hm1.comp ((measurable_const : Measurable fun _ : ℝ => ()).prodMk measurable_id)
    simpa only [c_dag, Function.comp_def, id_eq] using hm2
  -- Extract a measurable subset `S_ag ⊆ S₁` (`volume (S₁ \ S_ag) = 0`, hence `0 < volume S_ag`)
  -- where agreement, `RegSet`, and Formula (10) hold EVERYWHERE!
  have hae_agree_S1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S₁ →
      x ∈ RegSet ∧
      scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (y_fn x) 0 =
        det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x) + (B.det)⁻¹ * c_dag x ∧
      scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_fn x) (a_fn x) =
        det2 (e_fn x) (matApp (N_fn x) (e_fn x)) := by
    have hag_un := (ae_restrict_iff' hS_meas).mp hagree
    filter_upwards [hae_Reg, hae_f10, hag_un] with x hx_reg hx_f10 hx_ag hx_S1
    exact ⟨hx_reg, hx_f10 (hIcc_R (Ioo_subset_Icc_self hx_S1.2)), hx_ag hx_S1.1⟩
  let Bad_S1 : Set ℝ := { x ∈ S₁ | ¬ (x ∈ RegSet ∧
      scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (y_fn x) 0 =
        det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x) + (B.det)⁻¹ * c_dag x ∧
      scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_fn x) (a_fn x) =
        det2 (e_fn x) (matApp (N_fn x) (e_fn x))) }
  have hBad_null : volume Bad_S1 = 0 := by
    refine measure_mono_null (fun x hx => ?_) hae_agree_S1
    intro hgood_x; exact hx.2 (hgood_x hx.1)
  obtain ⟨N_sup, hBad_sub, hNsup_meas, hNsup_null⟩ := exists_measurable_superset_of_null hBad_null
  let S₁' : Set ℝ := S₁ \ N_sup
  have hS₁'_meas : MeasurableSet S₁' := hS₁_meas.diff hNsup_meas
  have hS₁'_pos : 0 < volume S₁' := by
    have hcov : S₁ ⊆ S₁' ∪ N_sup := fun x hx =>
      by_cases (fun h : x ∈ N_sup => Or.inr h) (fun h => Or.inl ⟨hx, h⟩)
    have hle : volume S₁ ≤ volume S₁' + volume N_sup :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [hNsup_null, add_zero] at hle
    exact lt_of_lt_of_le hS₁_pos hle
  have hS₁'_prop : ∀ x ∈ S₁',
      x ∈ Ioo α₁ β₁ ∧ x ∈ RegSet ∧
      scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (y_fn x) 0 =
        det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x) + (B.det)⁻¹ * c_dag x ∧
      scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_fn x) (a_fn x) =
        det2 (e_fn x) (matApp (N_fn x) (e_fn x)) := by
    intro x ⟨hx_S1, hx_notN⟩
    have hnot_bad : x ∉ Bad_S1 := fun hb => hx_notN (hBad_sub hb)
    have hp : x ∈ RegSet ∧
        scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (y_fn x) 0 =
          det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x) + (B.det)⁻¹ * c_dag x ∧
        scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_fn x) (a_fn x) =
          det2 (e_fn x) (matApp (N_fn x) (e_fn x)) := by
      by_contra hnp; exact hnot_bad ⟨hx_S1, hnp⟩
    exact ⟨hx_S1.2, hp.1, hp.2.1, hp.2.2⟩
  have hd_S1' : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ S₁' →
      Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S₁')).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0) :=
    (ae_restrict_iff' hS₁'_meas).mp (ae_rel_compl_tendsto_zero hS₁'_meas)
  -- Prove `ξ(t) = 0` for a.e. `t ∈ S₁'`!
  have hae_xi_zero : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ S₁' →
      B.det * det2 (e_fn t) (V_fn t - (a_fn t) • V_star (z.1, radianLiftProj (C.Γ 0 t))) = 0 := by
    filter_upwards [hae_cdag, hd_Ebin, hd_S1'] with t ⟨hc_der_t, hnoexp_t⟩ hd_bin_t hd_S_t ht_S1'
    set ξ_t := B.det * det2 (e_fn t)
      (V_fn t - (a_fn t) • V_star (z.1, radianLiftProj (C.Γ 0 t)))
    by_contra hξ_ne
    obtain ⟨ht_Ioo1, ht_reg, _, _⟩ := hS₁'_prop t ht_S1'
    have ht_Icc1 : t ∈ Icc α₁ β₁ := Ioo_subset_Icc_self ht_Ioo1
    have ht_Ioo : t ∈ Ioo α β := hIcc_Ioo ht_Icc1
    obtain ⟨r_L, C_nat, M_cut, ht_bin⟩ := hEbin_exhaust t ht_Icc1 ht_reg
    have hexp_Wbar : HasApproxLinearExpAt
        (fun x => scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x)
          (V_fn x - ξ_t • y_fn x) (a_fn x)) t :=
      hasApproxLinearExpAt_modified_secant_on_bin hd hR23 hR hB_ana hB_det hA
        r_L.2 (by exact_mod_cast Nat.le_add_left 1 C_nat : (1 : ℝ) ≤ ((C_nat + 1 : ℕ) : ℝ))
        hIcc_Ioo hIcc_R hα₁β₁_lt.le hreg_z₀ hbr₀ C hV_rec rfl (hsec_bin M_cut)
        he_decomp hD₀_ana hy_ana hV_ana ha_ana
        (fun x (h : x ∈ E_bin r_L C_nat M_cut) => h.1)
        (fun x (h : x ∈ E_bin r_L C_nat M_cut) => ⟨h.2.1.1, h.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
        ht_bin (hd_bin_t r_L C_nat M_cut ht_bin) hc_der_t
    -- `x ↦ det2 (e_fn x) (matApp (N_fn x) (e_fn x))` has `HasApproxLinearExpAt` at `t`!
    have hexp_N : HasApproxLinearExpAt
        (fun x => det2 (e_fn x) (matApp (N_fn x) (e_fn x))) t := by
      have hD1 := (hD₀_ana t trivial).differentiableAt.fst
      have hD2 := (hD₀_ana t trivial).differentiableAt.snd
      have hy1 := (hy_ana t trivial).differentiableAt.fst
      have hy2 := (hy_ana t trivial).differentiableAt.snd
      have he1_der : ∃ d1, HasApproxDerivAt (fun x => (e_fn x).1) d1 t := by
        have hrew : (fun x => (e_fn x).1) = (fun x => (D₀_fn x).1 + c_fn x * (y_fn x).1) := by
          funext x; rw [he_decomp x]; rfl
        rw [hrew]
        exact ⟨_, HasApproxDerivAt.add_fn
          (HasDerivAt.hasApproxDerivAt_of_real hD1.hasDerivAt)
          (HasApproxDerivAt.mul_fn hc_der_t
            (HasDerivAt.hasApproxDerivAt_of_real hy1.hasDerivAt))⟩
      have he2_der : ∃ d2, HasApproxDerivAt (fun x => (e_fn x).2) d2 t := by
        have hrew : (fun x => (e_fn x).2) = (fun x => (D₀_fn x).2 + c_fn x * (y_fn x).2) := by
          funext x; rw [he_decomp x]; rfl
        rw [hrew]
        exact ⟨_, HasApproxDerivAt.add_fn
          (HasDerivAt.hasApproxDerivAt_of_real hD2.hasDerivAt)
          (HasApproxDerivAt.mul_fn hc_der_t
            (HasDerivAt.hasApproxDerivAt_of_real hy2.hasDerivAt))⟩
      obtain ⟨de1, hde1⟩ := he1_der
      obtain ⟨de2, hde2⟩ := he2_der
      have hN00 := HasDerivAt.hasApproxDerivAt_of_real ((hN_ana 0 0 t ht_Ioo).differentiableAt.hasDerivAt)
      have hN01 := HasDerivAt.hasApproxDerivAt_of_real ((hN_ana 0 1 t ht_Ioo).differentiableAt.hasDerivAt)
      have hN10 := HasDerivAt.hasApproxDerivAt_of_real ((hN_ana 1 0 t ht_Ioo).differentiableAt.hasDerivAt)
      have hN11 := HasDerivAt.hasApproxDerivAt_of_real ((hN_ana 1 1 t ht_Ioo).differentiableAt.hasDerivAt)
      have hNe1 := HasApproxDerivAt.add_fn (HasApproxDerivAt.mul_fn hN00 hde1)
        (HasApproxDerivAt.mul_fn hN01 hde2)
      have hNe2 := HasApproxDerivAt.add_fn (HasApproxDerivAt.mul_fn hN10 hde1)
        (HasApproxDerivAt.mul_fn hN11 hde2)
      have hdet_N := HasApproxDerivAt.sub_fn (HasApproxDerivAt.mul_fn hde1 hNe2)
        (HasApproxDerivAt.mul_fn hde2 hNe1)
      have hrew_N : (fun x => det2 (e_fn x) (matApp (N_fn x) (e_fn x))) =
          (fun x => (e_fn x).1 * (N_fn x 1 0 * (e_fn x).1 + N_fn x 1 1 * (e_fn x).2) -
            (e_fn x).2 * (N_fn x 0 0 * (e_fn x).1 + N_fn x 0 1 * (e_fn x).2)) := by
        funext x; rfl
      rw [hrew_N]
      exact HasApproxDerivAt.hasApproxLinearExpAt hdet_N
    -- `x ↦ det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x)` also has `HasApproxLinearExpAt` at `t`!
    have hexp_f10_1 : HasApproxLinearExpAt
        (fun x => det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x)) t := by
      have hD1 := (hD₀_ana t trivial).differentiableAt.fst
      have hD2 := (hD₀_ana t trivial).differentiableAt.snd
      have hy1 := (hy_ana t trivial).differentiableAt.fst
      have hy2 := (hy_ana t trivial).differentiableAt.snd
      have hdD1 := (hD₀_ana.deriv t trivial).differentiableAt.fst
      have hdD2 := (hD₀_ana.deriv t trivial).differentiableAt.snd
      have hdy1 := (hy_ana.deriv t trivial).differentiableAt.fst
      have hdy2 := (hy_ana.deriv t trivial).differentiableAt.snd
      have he1 := HasApproxDerivAt.add_fn
        (HasDerivAt.hasApproxDerivAt_of_real hD1.hasDerivAt)
        (HasApproxDerivAt.mul_fn hc_der_t
          (HasDerivAt.hasApproxDerivAt_of_real hy1.hasDerivAt))
      have he2 := HasApproxDerivAt.add_fn
        (HasDerivAt.hasApproxDerivAt_of_real hD2.hasDerivAt)
        (HasApproxDerivAt.mul_fn hc_der_t
          (HasDerivAt.hasApproxDerivAt_of_real hy2.hasDerivAt))
      have hw1 := HasApproxDerivAt.add_fn
        (HasDerivAt.hasApproxDerivAt_of_real hdD1.hasDerivAt)
        (HasApproxDerivAt.mul_fn hc_der_t
          (HasDerivAt.hasApproxDerivAt_of_real hdy1.hasDerivAt))
      have hw2 := HasApproxDerivAt.add_fn
        (HasDerivAt.hasApproxDerivAt_of_real hdD2.hasDerivAt)
        (HasApproxDerivAt.mul_fn hc_der_t
          (HasDerivAt.hasApproxDerivAt_of_real hdy2.hasDerivAt))
      have hdet_w := HasApproxDerivAt.sub_fn (HasApproxDerivAt.mul_fn he1 hw2)
        (HasApproxDerivAt.mul_fn he2 hw1)
      have hrew_w : (fun x => det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x)) =
          (fun x => ((D₀_fn x).1 + c_fn x * (y_fn x).1) *
              ((deriv D₀_fn x).2 + c_fn x * (deriv y_fn x).2) -
            ((D₀_fn x).2 + c_fn x * (y_fn x).2) *
              ((deriv D₀_fn x).1 + c_fn x * (deriv y_fn x).1)) := by
        funext x; rw [he_decomp x]; rfl
      rw [hrew_w]
      exact HasApproxDerivAt.hasApproxLinearExpAt hdet_w
    -- Combine on `S₁'` to obtain `HasApproxLinearExpAt c_dag t`, contradiction!
    let F_rhs : ℝ → ℝ := fun x =>
      B.det * (ξ_t⁻¹ * (det2 (e_fn x) (matApp (N_fn x) (e_fn x)) -
        scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_fn x - ξ_t • y_fn x) (a_fn x)) -
        det2 (e_fn x) (deriv D₀_fn x + (c_fn x) • deriv y_fn x))
    have hexp_Frhs : HasApproxLinearExpAt F_rhs t := by
      have hdiff1 := HasApproxLinearExpAt.add_fn hexp_N
        (HasApproxLinearExpAt.const_mul_fn (-1) hexp_Wbar)
      have hmul1 := HasApproxLinearExpAt.const_mul_fn ξ_t⁻¹ hdiff1
      have hdiff2 := HasApproxLinearExpAt.add_fn hmul1
        (HasApproxLinearExpAt.const_mul_fn (-1) hexp_f10_1)
      have hmul2 := HasApproxLinearExpAt.const_mul_fn B.det hdiff2
      simpa only [F_rhs, sub_eq_add_neg, neg_one_mul] using hmul2
    have hEq_on_S1' : ∀ x ∈ S₁', c_dag x = F_rhs x := by
      intro x hx
      obtain ⟨hx_Ioo1, ⟨hbr_x, χ_x, hreg_x⟩, hf10_x, hag_x⟩ := hS₁'_prop x hx
      have hx_R : x ∈ Icc (-R) R := hIcc_R (Ioo_subset_Icc_self hx_Ioo1)
      have hlin_W := (hsec_all k_chart 0 A z.1 z₀ (borelExpandingE B A d z Y) Y χ₀ C x
        (e_fn x) χ_x hA hx_R hreg_z₀ hbr₀ rfl hreg_x hbr_x).2.1
        (V_fn x - ξ_t • y_fn x) (y_fn x) (a_fn x) 0 1 ξ_t
      have hV_comb : (1 : ℝ) • (V_fn x - ξ_t • y_fn x) + ξ_t • y_fn x = V_fn x := by
        ext <;> simp
      have ha_comb : (1 : ℝ) * a_fn x + ξ_t * 0 = a_fn x := by ring
      rw [hV_comb, ha_comb, one_mul] at hlin_W
      rw [hlin_W, hf10_x] at hag_x
      dsimp only [F_rhs]
      have h1 : ξ_t * (det2 (e_fn x) (deriv D₀_fn x + c_fn x • deriv y_fn x) +
          (B.det)⁻¹ * c_dag x) =
          det2 (e_fn x) (matApp (N_fn x) (e_fn x)) -
            scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x) (V_fn x - ξ_t • y_fn x) (a_fn x) := by
        linarith
      have h2 : det2 (e_fn x) (deriv D₀_fn x + c_fn x • deriv y_fn x) + (B.det)⁻¹ * c_dag x =
          ξ_t⁻¹ * (det2 (e_fn x) (matApp (N_fn x) (e_fn x)) -
            scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x)
              (V_fn x - ξ_t • y_fn x) (a_fn x)) := by
        rw [← h1, inv_mul_cancel_left₀ hξ_ne]
      have h3 : (B.det)⁻¹ * c_dag x =
          ξ_t⁻¹ * (det2 (e_fn x) (matApp (N_fn x) (e_fn x)) -
            scheduleSignedSecant A d z.1.val (C.Γ 0 x) (e_fn x)
              (V_fn x - ξ_t • y_fn x) (a_fn x)) -
          det2 (e_fn x) (deriv D₀_fn x + c_fn x • deriv y_fn x) := by linarith
      rw [← h3, mul_inv_cancel_left₀ hB]
    exact hnoexp_t (hasApproxLinearExpAt_of_eq_on_density_one hEq_on_S1' (hd_S_t ht_S1') hexp_Frhs)
  -- Step 4: Analyticity of `ψ(x)` (`R27` Proof L97–102) and deduction of `a_fn = 0` on `Ioo α₁ β₁`
  have hSfwd := fwd_V_star_series_analytic_and_eq hR23 hR hA hB hreg₀ hbr₀ C hV_rec
  let S_fwd : ℝ → ℝ := fun x => ∑' j : ℕ,
    det2 (A * d.entry (z.1.val + j) * Real.sin (C.Γ (j : ℤ) x).1, 0)
      (deriv (C.Γ ((j + 1 : ℕ) : ℤ)) x)
  have hSfwd_ana : AnalyticOnNhd ℝ S_fwd (Ioo α₁ β₁) :=
    hSfwd.1.mono fun x hx => by
      have hx_R := hIcc_R (Ioo_subset_Icc_self hx)
      exact ⟨by linarith [hx_R.1], by linarith [hx_R.2]⟩
  let ψ : ℝ → ℝ := fun x =>
    B.det * (det2 (V_fn x) (y_fn x) + a_fn x * S_fwd x)
  have hψ_ana : AnalyticOnNhd ℝ ψ (Ioo α₁ β₁) := by
    intro x hx
    have hx_Ioo : x ∈ Ioo α β := hIcc_Ioo (Ioo_subset_Icc_self hx)
    have hV1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := V_fn) (hV_ana x hx_Ioo)
    have hV2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := V_fn) (hV_ana x hx_Ioo)
    have hy1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := y_fn) (hy_ana x trivial)
    have hy2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := y_fn) (hy_ana x trivial)
    have hdet_Vy : AnalyticAt ℝ (fun s => det2 (V_fn s) (y_fn s)) x :=
      (hV1.mul hy2).sub (hV2.mul hy1)
    exact analyticAt_const.mul (hdet_Vy.add ((ha_ana x hx_Ioo).mul (hSfwd_ana x hx)))
  let vstar_fn : ℝ → ℝ × ℝ := fun s =>
    borelVStar A d (z.1, radianLiftProj (borelGamma A d z.1.val z₀ Y 0 s))
      (B.det • e_fn s) (borelGammaDeriv A d z.1.val z₀ Y 0 s)
  have hvstar_meas : Measurable vstar_fn := by
    have hΓ_m := measurable_borelGamma (fA := fun _ : ℝ => A) (fz := fun _ => z₀)
      (fY := fun _ => Y) measurable_const measurable_const measurable_const measurable_id
      d z.1.val 0
    have hy_bm := measurable_borelGammaDeriv (fA := fun _ : ℝ => A) (fz := fun _ => z₀)
      (fY := fun _ => Y) measurable_const measurable_const measurable_const measurable_id
      d z.1.val 0
    have hzc_bm := (measurable_const : Measurable fun _ : ℝ => z.1).prodMk
      (measurable_radianLiftProj.comp hΓ_m)
    exact measurable_borelVStar (fA := fun _ : ℝ => A) measurable_const hzc_bm
      ((he_meas.fst.const_mul B.det).prodMk (he_meas.snd.const_mul B.det)) hy_bm
  have hae_aVstar_eq : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ S₁' →
      (a_fn t) • vstar_fn t = V_fn t - (ψ t) • e_fn t := by
    filter_upwards [hae_xi_zero] with t hξ_t ht_S1'
    obtain ⟨_, ⟨hbr_t, χ_t, hreg_t⟩, _, _⟩ := hS₁'_prop t ht_S1'
    have hξ0 := hξ_t ht_S1'
    have hv_eq : vstar_fn t = V_star (z.1, radianLiftProj (C.Γ 0 t)) := by
      dsimp [vstar_fn]
      rw [hΓ₀_eq t, hsh_eq.1 0 t]
      have hreg_1 := isScheduleRegular_smul_E hB hreg_t
      have hdet_1 : det2 (B.det • e_fn t) (y_fn t) = 1 := by
        have : det2 (B.det • e_fn t) (y_fn t) = B.det * det2 (e_fn t) (y_fn t) := by
          simp [det2]; ring
        rw [this, hbr_t]
      exact borelVStar_eq_of_regular hd hA hV_rec hreg_1 hdet_1
    rw [hv_eq]
    have hSfwd_t : S_fwd t =
        -det2 (V_star (z.1, radianLiftProj (C.Γ 0 t))) (deriv (C.Γ 0) t) :=
      hSfwd.2 t (e_fn t) χ_t hreg_t
    have hψ_t : ψ t = B.det * det2
        (V_fn t - (a_fn t) • V_star (z.1, radianLiftProj (C.Γ 0 t))) (y_fn t) := by
      change B.det * (det2 (V_fn t) (y_fn t) + a_fn t * S_fwd t) = _
      rw [hSfwd_t]
      dsimp only [y_fn]
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hcram := cramer_basis_decomp hbr_t
      (V_fn t - (a_fn t) • V_star (z.1, radianLiftProj (C.Γ 0 t)))
    rw [← hψ_t, hξ0, zero_smul, add_zero] at hcram
    have hc1 := congrArg Prod.fst hcram
    have hc2 := congrArg Prod.snd hcram
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at hc1 ⊢; linarith
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at hc2 ⊢; linarith
  -- Deduce `a_fn = 0` on `Ioo α₁ β₁`!
  have ha_zero_1 : ∀ x ∈ Ioo α₁ β₁, a_fn x = 0 := by
    by_contra hnot_a0
    push Not at hnot_a0
    have ha_ana_1 : AnalyticOnNhd ℝ a_fn (Ioo α₁ β₁) :=
      ha_ana.mono fun _ hx => hIcc_Ioo (Ioo_subset_Icc_self hx)
    have hZa_null := analytic_zero_set_null ha_ana_1 hnot_a0
    -- Build measurable positive-measure `S₂ ⊆ S₁' ∩ { x ∈ Ioo α₁ β₁ | a_fn x ≠ 0 }` where
    -- `(a_fn x) • vstar_fn x = V_fn x - (ψ x) • e_fn x` holds everywhere!
    let Bad_a : Set ℝ := { x ∈ Ioo α₁ β₁ | a_fn x = 0 } ∪
      { x ∈ S₁' | (a_fn x) • vstar_fn x ≠ V_fn x - (ψ x) • e_fn x }
    have hBad_a_null : volume Bad_a = 0 := by
      refine measure_union_null hZa_null ?_
      refine measure_mono_null (fun x hx => ?_) hae_aVstar_eq
      intro hg; exact hx.2 (hg hx.1)
    obtain ⟨N_a, hBada_sub, hNa_meas, hNa_null⟩ := exists_measurable_superset_of_null hBad_a_null
    let S₂ : Set ℝ := S₁' \ N_a
    have hS₂_meas : MeasurableSet S₂ := hS₁'_meas.diff hNa_meas
    have hS₂_pos : 0 < volume S₂ := by
      have hcov : S₁' ⊆ S₂ ∪ N_a := fun x hx =>
        by_cases (fun h : x ∈ N_a => Or.inr h) (fun h => Or.inl ⟨hx, h⟩)
      have hle : volume S₁' ≤ volume S₂ + volume N_a :=
        (measure_mono hcov).trans (measure_union_le _ _)
      rw [hNa_null, add_zero] at hle
      exact lt_of_lt_of_le hS₁'_pos hle
    have hd_S₂ : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ S₂ →
        Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S₂)).toReal / (2 * r))
          (𝓝[>] 0) (𝓝 0) :=
      (ae_restrict_iff' hS₂_meas).mp (ae_rel_compl_tendsto_zero hS₂_meas)
    have hcomb_ae : ∀ᵐ t ∂(volume : Measure ℝ),
        (HasApproxDerivAt c_fn (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t) ∧
        ¬ (HasApproxDerivAt (fun s => (vstar_fn s).1)
            (borelApproxDeriv (fun s => (vstar_fn s).1) t) t ∧
          HasApproxDerivAt (fun s => (vstar_fn s).2)
            (borelApproxDeriv (fun s => (vstar_fn s).2) t) t) ∧
        (t ∈ S₂ → Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S₂)).toReal / (2 * r))
          (𝓝[>] 0) (𝓝 0)) := by
      filter_upwards [hae_cdag, hae_vstar_no, hd_S₂] with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hpos_good : 0 < volume (S₂ ∩ { t |
        (HasApproxDerivAt c_fn (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t) ∧
        ¬ (HasApproxDerivAt (fun s => (vstar_fn s).1)
            (borelApproxDeriv (fun s => (vstar_fn s).1) t) t ∧
          HasApproxDerivAt (fun s => (vstar_fn s).2)
            (borelApproxDeriv (fun s => (vstar_fn s).2) t) t) ∧
        (t ∈ S₂ → Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S₂)).toReal / (2 * r))
          (𝓝[>] 0) (𝓝 0)) }) := by
      set E_g := { t |
        (HasApproxDerivAt c_fn (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t) ∧
        ¬ (HasApproxDerivAt (fun s => (vstar_fn s).1)
            (borelApproxDeriv (fun s => (vstar_fn s).1) t) t ∧
          HasApproxDerivAt (fun s => (vstar_fn s).2)
            (borelApproxDeriv (fun s => (vstar_fn s).2) t) t) ∧
        (t ∈ S₂ → Tendsto (fun r : ℝ => (volume (Icc (t - r) (t + r) \ S₂)).toReal / (2 * r))
          (𝓝[>] 0) (𝓝 0)) }
      have hcov : S₂ ⊆ (S₂ ∩ E_g) ∪ E_gᶜ := fun x hx =>
        by_cases (fun h : x ∈ E_g => Or.inl ⟨hx, h⟩) (fun h => Or.inr h)
      have hle : volume S₂ ≤ volume (S₂ ∩ E_g) + volume E_gᶜ :=
        (measure_mono hcov).trans (measure_union_le _ _)
      have hc0 : volume E_gᶜ = 0 := hcomb_ae
      rw [hc0, add_zero] at hle
      exact lt_of_lt_of_le hS₂_pos hle
    obtain ⟨t₀, ht₀_S₂, ⟨hc_der0, _⟩, hno_vstar0, hdens0⟩ :=
      nonempty_of_measure_ne_zero hpos_good.ne'
    apply hno_vstar0
    have ht₀_Ioo1 : t₀ ∈ Ioo α₁ β₁ := (hS₁'_prop t₀ ht₀_S₂.1).1
    have ht₀_Ioo : t₀ ∈ Ioo α β := hIcc_Ioo (Ioo_subset_Icc_self ht₀_Ioo1)
    have ha_t₀_ne : a_fn t₀ ≠ 0 := fun h0 =>
      ht₀_S₂.2 (hBada_sub (Or.inl ⟨ht₀_Ioo1, h0⟩))
    let g₁ : ℝ → ℝ := fun x =>
      (a_fn x)⁻¹ * ((V_fn x).1 - ψ x * ((D₀_fn x).1 + c_fn x * (y_fn x).1))
    let g₂ : ℝ → ℝ := fun x =>
      (a_fn x)⁻¹ * ((V_fn x).2 - ψ x * ((D₀_fn x).2 + c_fn x * (y_fn x).2))
    have hainv_d : DifferentiableAt ℝ (fun x => (a_fn x)⁻¹) t₀ :=
      (ha_ana t₀ ht₀_Ioo).differentiableAt.inv ha_t₀_ne
    have hψ_d : DifferentiableAt ℝ ψ t₀ := (hψ_ana t₀ ht₀_Ioo1).differentiableAt
    have hV1_d : DifferentiableAt ℝ (fun x => (V_fn x).1) t₀ :=
      (hV_ana t₀ ht₀_Ioo).differentiableAt.fst
    have hV2_d : DifferentiableAt ℝ (fun x => (V_fn x).2) t₀ :=
      (hV_ana t₀ ht₀_Ioo).differentiableAt.snd
    have hD1_d : DifferentiableAt ℝ (fun x => (D₀_fn x).1) t₀ :=
      (hD₀_ana t₀ trivial).differentiableAt.fst
    have hD2_d : DifferentiableAt ℝ (fun x => (D₀_fn x).2) t₀ :=
      (hD₀_ana t₀ trivial).differentiableAt.snd
    have hy1_d : DifferentiableAt ℝ (fun x => (y_fn x).1) t₀ :=
      (hy_ana t₀ trivial).differentiableAt.fst
    have hy2_d : DifferentiableAt ℝ (fun x => (y_fn x).2) t₀ :=
      (hy_ana t₀ trivial).differentiableAt.snd
    have hg1_der : ∃ d1, HasApproxDerivAt g₁ d1 t₀ :=
      ⟨_, HasApproxDerivAt.mul_fn
        (HasDerivAt.hasApproxDerivAt_of_real hainv_d.hasDerivAt)
        (HasApproxDerivAt.sub_fn
          (HasDerivAt.hasApproxDerivAt_of_real hV1_d.hasDerivAt)
          (HasApproxDerivAt.mul_fn
            (HasDerivAt.hasApproxDerivAt_of_real hψ_d.hasDerivAt)
            (HasApproxDerivAt.add_fn
              (HasDerivAt.hasApproxDerivAt_of_real hD1_d.hasDerivAt)
              (HasApproxDerivAt.mul_fn hc_der0
                (HasDerivAt.hasApproxDerivAt_of_real hy1_d.hasDerivAt)))))⟩
    have hg2_der : ∃ d2, HasApproxDerivAt g₂ d2 t₀ :=
      ⟨_, HasApproxDerivAt.mul_fn
        (HasDerivAt.hasApproxDerivAt_of_real hainv_d.hasDerivAt)
        (HasApproxDerivAt.sub_fn
          (HasDerivAt.hasApproxDerivAt_of_real hV2_d.hasDerivAt)
          (HasApproxDerivAt.mul_fn
            (HasDerivAt.hasApproxDerivAt_of_real hψ_d.hasDerivAt)
            (HasApproxDerivAt.add_fn
              (HasDerivAt.hasApproxDerivAt_of_real hD2_d.hasDerivAt)
              (HasApproxDerivAt.mul_fn hc_der0
                (HasDerivAt.hasApproxDerivAt_of_real hy2_d.hasDerivAt)))))⟩
    obtain ⟨d1, hd1⟩ := hg1_der
    obtain ⟨d2, hd2⟩ := hg2_der
    have hEq_v : ∀ x ∈ S₂, vstar_fn x = (g₁ x, g₂ x) := by
      intro x hx
      have hx_Ioo1 : x ∈ Ioo α₁ β₁ := (hS₁'_prop x hx.1).1
      have ha_ne : a_fn x ≠ 0 := fun h0 => hx.2 (hBada_sub (Or.inl ⟨hx_Ioo1, h0⟩))
      have heq_a : (a_fn x) • vstar_fn x = V_fn x - (ψ x) • e_fn x := by
        by_contra hne
        exact hx.2 (hBada_sub (Or.inr ⟨hx.1, hne⟩))
      rw [he_decomp x] at heq_a
      have hsm := congrArg (fun u : ℝ × ℝ => (a_fn x)⁻¹ • u) heq_a
      rw [inv_smul_smul₀ ha_ne] at hsm
      rw [hsm]
      ext <;> dsimp only [g₁, g₂, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have hv1_der : HasApproxDerivAt (fun s => (vstar_fn s).1) d1 t₀ :=
      hasApproxDerivAt_of_eq_on_density_one ht₀_S₂
        (fun s hs => congrArg Prod.fst (hEq_v s hs)) (hdens0 ht₀_S₂) hd1
    have hv2_der : HasApproxDerivAt (fun s => (vstar_fn s).2) d2 t₀ :=
      hasApproxDerivAt_of_eq_on_density_one ht₀_S₂
        (fun s hs => congrArg Prod.snd (hEq_v s hs)) (hdens0 ht₀_S₂) hd2
    exact ⟨(exists_hasApproxDerivAt_iff_borel hvstar_meas.fst t₀).mp ⟨d1, hv1_der⟩,
      (exists_hasApproxDerivAt_iff_borel hvstar_meas.snd t₀).mp ⟨d2, hv2_der⟩⟩
  -- Step 5: Deduce `V_fn = (0, 0)` on `Ioo α₁ β₁` via `quad_nonrelation_of_no_approxLinearExp`
  have hV_zero_1 : ∀ x ∈ Ioo α₁ β₁, V_fn x = (0, 0) := by
    let Bad_V : Set ℝ := { x ∈ S₁' |
      B.det * det2 (e_fn x) (V_fn x - (a_fn x) • V_star (z.1, radianLiftProj (C.Γ 0 x))) ≠ 0 }
    have hBadV_null : volume Bad_V = 0 := by
      refine measure_mono_null (fun x hx => ?_) hae_xi_zero
      intro hg; exact hx.2 (hg hx.1)
    obtain ⟨N_V, hBadV_sub, hNV_meas, hNV_null⟩ := exists_measurable_superset_of_null hBadV_null
    let S₃ : Set ℝ := S₁' \ N_V
    have hS₃_meas : MeasurableSet S₃ := hS₁'_meas.diff hNV_meas
    have hS₃_sub : S₃ ⊆ Ioo α₁ β₁ := fun x hx => (hS₁'_prop x hx.1).1
    have hS₃_pos : 0 < volume S₃ := by
      have hcov : S₁' ⊆ S₃ ∪ N_V := fun x hx =>
        by_cases (fun h : x ∈ N_V => Or.inr h) (fun h => Or.inl ⟨hx, h⟩)
      have hle : volume S₁' ≤ volume S₃ + volume N_V :=
        (measure_mono hcov).trans (measure_union_le _ _)
      rw [hNV_null, add_zero] at hle
      exact lt_of_lt_of_le hS₁'_pos hle
    have ha1_ana : AnalyticOnNhd ℝ (fun x => det2 (y_fn x) (V_fn x)) (Ioo α₁ β₁) := by
      intro x hx
      have hx_Ioo := hIcc_Ioo (Ioo_subset_Icc_self hx)
      have hy1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := y_fn) (hy_ana x trivial)
      have hy2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := y_fn) (hy_ana x trivial)
      have hV1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := V_fn) (hV_ana x hx_Ioo)
      have hV2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := V_fn) (hV_ana x hx_Ioo)
      exact (hy1.mul hV2).sub (hy2.mul hV1)
    have ha0_ana : AnalyticOnNhd ℝ (fun x => det2 (D₀_fn x) (V_fn x)) (Ioo α₁ β₁) := by
      intro x hx
      have hx_Ioo := hIcc_Ioo (Ioo_subset_Icc_self hx)
      have hD1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := D₀_fn) (hD₀_ana x trivial)
      have hD2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := D₀_fn) (hD₀_ana x trivial)
      have hV1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := V_fn) (hV_ana x hx_Ioo)
      have hV2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := V_fn) (hV_ana x hx_Ioo)
      exact (hD1.mul hV2).sub (hD2.mul hV1)
    have hrel_V : ∀ t ∈ S₃,
        (0 : ℝ) * (c_fn t) ^ 2 + det2 (y_fn t) (V_fn t) * c_fn t +
          det2 (D₀_fn t) (V_fn t) = 0 := by
      intro t ht
      have hxi0 : B.det * det2 (e_fn t)
          (V_fn t - (a_fn t) • V_star (z.1, radianLiftProj (C.Γ 0 t))) = 0 := by
        by_contra hne; exact ht.2 (hBadV_sub ⟨ht.1, hne⟩)
      rw [ha_zero_1 t (hS₃_sub ht), zero_smul, sub_zero] at hxi0
      have hdet0 : det2 (e_fn t) (V_fn t) = 0 := (mul_eq_zero.mp hxi0).resolve_left hB
      rw [he_decomp t] at hdet0
      calc (0 : ℝ) * (c_fn t) ^ 2 + det2 (y_fn t) (V_fn t) * c_fn t + det2 (D₀_fn t) (V_fn t)
          = det2 (D₀_fn t + (c_fn t) • y_fn t) (V_fn t) := by simp [det2]; ring
        _ = 0 := hdet0
    have hquad := quad_nonrelation_of_no_approxLinearExp hc_meas hcdag_meas hae_cdag
      hα₁β₁_lt hS₃_meas hS₃_sub hS₃_pos ha0_ana ha1_ana (fun _ _ => analyticAt_const) hrel_V
    intro x hx
    have hbr_Dy : B.det * det2 (D₀_fn x) (y_fn x) = 1 :=
      frameComp_det2_self_eq_one hB (hy_ne_all x)
    have hcram := cramer_basis_decomp hbr_Dy (V_fn x)
    have hVy : det2 (V_fn x) (y_fn x) = 0 := by
      have h1 := (hquad x hx).2.1
      simp only [det2] at h1 ⊢; linarith
    have hDV : det2 (D₀_fn x) (V_fn x) = 0 := (hquad x hx).2.2
    rw [hVy, hDV, mul_zero, zero_smul, zero_add, zero_smul] at hcram
    exact hcram.symm
  -- Step 6: Deduce `N_fn` is scalar on `Ioo α₁ β₁` via `quad_nonrelation_of_no_approxLinearExp` + `scalar_matrix_of_det2_basis_zero`
  have hN_scalar_1 : ∀ x ∈ Ioo α₁ β₁,
      N_fn x 0 1 = 0 ∧ N_fn x 1 0 = 0 ∧ N_fn x 0 0 = N_fn x 1 1 := by
    have hS1'_sub : S₁' ⊆ Ioo α₁ β₁ := fun x hx => (hS₁'_prop x hx).1
    have hN_entry_1 : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun x => N_fn x u v) (Ioo α₁ β₁) :=
      fun u v => (hN_ana u v).mono fun _ hx => hIcc_Ioo (Ioo_subset_Icc_self hx)
    have hbilin_ana : ∀ (u_fn v_fn : ℝ → ℝ × ℝ),
        AnalyticOnNhd ℝ u_fn Set.univ → AnalyticOnNhd ℝ v_fn Set.univ →
        AnalyticOnNhd ℝ (fun x => det2 (u_fn x) (matApp (N_fn x) (v_fn x))) (Ioo α₁ β₁) := by
      intro u_fn v_fn hu_an hv_an x hx
      have hu1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := u_fn) (hu_an x trivial)
      have hu2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := u_fn) (hu_an x trivial)
      have hv1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := v_fn) (hv_an x trivial)
      have hv2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := v_fn) (hv_an x trivial)
      have hNv1 := ((hN_entry_1 0 0 x hx).mul hv1).add ((hN_entry_1 0 1 x hx).mul hv2)
      have hNv2 := ((hN_entry_1 1 0 x hx).mul hv1).add ((hN_entry_1 1 1 x hx).mul hv2)
      exact (hu1.mul hNv2).sub (hu2.mul hNv1)
    have hb2_ana := hbilin_ana y_fn y_fn hy_ana hy_ana
    have hb1_ana : AnalyticOnNhd ℝ
        (fun x => det2 (D₀_fn x) (matApp (N_fn x) (y_fn x)) +
          det2 (y_fn x) (matApp (N_fn x) (D₀_fn x))) (Ioo α₁ β₁) :=
      fun x hx => (hbilin_ana D₀_fn y_fn hD₀_ana hy_ana x hx).add
        (hbilin_ana y_fn D₀_fn hy_ana hD₀_ana x hx)
    have hb0_ana := hbilin_ana D₀_fn D₀_fn hD₀_ana hD₀_ana
    have hrel_N : ∀ t ∈ S₁',
        det2 (y_fn t) (matApp (N_fn t) (y_fn t)) * (c_fn t) ^ 2 +
          (det2 (D₀_fn t) (matApp (N_fn t) (y_fn t)) +
            det2 (y_fn t) (matApp (N_fn t) (D₀_fn t))) * c_fn t +
          det2 (D₀_fn t) (matApp (N_fn t) (D₀_fn t)) = 0 := by
      intro t ht
      obtain ⟨ht_Ioo1, ⟨hbr_t, χ_t, hreg_t⟩, _, hag_t⟩ := hS₁'_prop t ht
      rw [hV_zero_1 t ht_Ioo1, ha_zero_1 t ht_Ioo1] at hag_t
      have hW0 : scheduleSignedSecant A d z.1.val (C.Γ 0 t) (e_fn t) (0, 0) 0 = 0 := by
        have ht_R : t ∈ Icc (-R) R := hIcc_R (Ioo_subset_Icc_self ht_Ioo1)
        have hlin0 := (hsec_all k_chart 0 A z.1 z₀ (borelExpandingE B A d z Y) Y χ₀ C t
          (e_fn t) χ_t hA ht_R hreg_z₀ hbr₀ rfl hreg_t hbr_t).2.1
          (0, 0) (0, 0) 0 0 0 0
        have hv0 : (0 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (0 : ℝ) • ((0 : ℝ), (0 : ℝ)) = (0, 0) := by
          ext <;> simp
        have ha0 : (0 : ℝ) * 0 + 0 * 0 = 0 := by ring
        rw [hv0, ha0] at hlin0
        linarith
      rw [hW0] at hag_t
      rw [he_decomp t] at hag_t
      calc det2 (y_fn t) (matApp (N_fn t) (y_fn t)) * (c_fn t) ^ 2 +
              (det2 (D₀_fn t) (matApp (N_fn t) (y_fn t)) +
                det2 (y_fn t) (matApp (N_fn t) (D₀_fn t))) * c_fn t +
              det2 (D₀_fn t) (matApp (N_fn t) (D₀_fn t))
          = det2 (D₀_fn t + (c_fn t) • y_fn t)
              (matApp (N_fn t) (D₀_fn t + (c_fn t) • y_fn t)) := by
            simp [det2, matApp]; ring
        _ = 0 := hag_t.symm
    have hquad := quad_nonrelation_of_no_approxLinearExp hc_meas hcdag_meas hae_cdag
      hα₁β₁_lt hS₁'_meas hS1'_sub hS₁'_pos hb0_ana hb1_ana hb2_ana hrel_N
    intro x hx
    have hbr_Dy : B.det * det2 (D₀_fn x) (y_fn x) = 1 :=
      frameComp_det2_self_eq_one hB (hy_ne_all x)
    have hdet_ne : det2 (D₀_fn x) (y_fn x) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hbr_Dy; exact zero_ne_one hbr_Dy
    obtain ⟨h_yy, h_Dy, h_DD⟩ := hquad x hx
    exact scalar_matrix_of_det2_basis_zero hdet_ne h_yy h_Dy h_DD
  -- Step 7: Extend from `Ioo α₁ β₁` (`0 < volume (Ioo α₁ β₁)`) to all of `Ioo α β` via `analytic_zero_set_null`!
  have hIoo1_pos : 0 < volume (Ioo α₁ β₁) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hIoo1_sub : Ioo α₁ β₁ ⊆ Ioo α β := fun x hx => hIcc_Ioo (Ioo_subset_Icc_self hx)
  have hext_zero : ∀ {g : ℝ → ℝ}, AnalyticOnNhd ℝ g (Ioo α β) →
      (∀ x ∈ Ioo α₁ β₁, g x = 0) → ∀ x ∈ Ioo α β, g x = 0 := by
    intro g hg hg1 x hx
    by_contra hne
    have hnull := analytic_zero_set_null hg ⟨x, hx, hne⟩
    have hsub_z : Ioo α₁ β₁ ⊆ { t ∈ Ioo α β | g t = 0 } :=
      fun t ht => ⟨hIoo1_sub ht, hg1 t ht⟩
    exact hIoo1_pos.ne' (measure_mono_null hsub_z hnull)
  have hV1_ana : AnalyticOnNhd ℝ (fun s => (V_fn s).1) (Ioo α β) := fun s hs =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := V_fn) (hV_ana s hs)
  have hV2_ana : AnalyticOnNhd ℝ (fun s => (V_fn s).2) (Ioo α β) := fun s hs =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (f := V_fn) (hV_ana s hs)
  have hV1_all := hext_zero hV1_ana (fun s hs => congrArg Prod.fst (hV_zero_1 s hs))
  have hV2_all := hext_zero hV2_ana (fun s hs => congrArg Prod.snd (hV_zero_1 s hs))
  have ha_all := hext_zero ha_ana ha_zero_1
  have hN01_all := hext_zero (hN_ana 0 1) (fun s hs => (hN_scalar_1 s hs).1)
  have hN10_all := hext_zero (hN_ana 1 0) (fun s hs => (hN_scalar_1 s hs).2.1)
  have hNdiag_ana : AnalyticOnNhd ℝ (fun s => N_fn s 0 0 - N_fn s 1 1) (Ioo α β) :=
    fun s hs => (hN_ana 0 0 s hs).sub (hN_ana 1 1 s hs)
  have hNdiag_all := hext_zero hNdiag_ana (fun s hs => sub_eq_zero.mpr (hN_scalar_1 s hs).2.2)
  intro x hx
  exact ⟨Prod.ext (hV1_all x hx) (hV2_all x hx), ha_all x hx,
    hN01_all x hx, hN10_all x hx, sub_eq_zero.mp (hNdiag_all x hx)⟩

end R27

end SmallParameterStandardMap
