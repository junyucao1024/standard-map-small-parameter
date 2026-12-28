module

public import SmallParameterStandardMap.Rigidity.R24.Step3a_ApproxDerivMeas
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# Track 5 (`R09`, Stage 4a): Lebesgue Density, Approximate Linear Expansion Calculus & Polynomial Non-Relation

Provides the pure real-analysis engine for `R09` Stage 4:
1. `HasDensityOneAt S x` on symmetric intervals `[x - r, x + r]` via Lebesgue's density theorem,
   plus transfer of `HasApproxDerivAt` and `HasApproxLinearExpAt` across density-1 sets.
2. Full calculus and measurable slope extraction (`approxLinSlopeCand`) for `HasApproxLinearExpAt`.
3. `poly2_nonrelation_of_no_approxLinExp`: any measurable `c` with a.e. approximate derivative `c_dag`
   satisfying a.e. `¬ HasApproxLinearExpAt c_dag t` admits no nontrivial degree-`≤ 2` polynomial
   relation with real-analytic coefficients on any positive-measure subset of an open interval.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R24

/-! ### 1. Lebesgue density one on symmetric intervals -/

/-- `S ⊆ ℝ` has Lebesgue density `1` at `x` on symmetric intervals `[x - r, x + r]`. -/
def HasDensityOneAt (S : Set ℝ) (x : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (volume (Icc (x - r) (x + r) \ S)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0)

private lemma volume_Icc_symm_eq (x r : ℝ) :
    volume (Icc (x - r) (x + r)) = ENNReal.ofReal (2 * r) := by
  rw [Real.volume_Icc]; congr 1; ring

private lemma volume_Icc_symm_ne_top (x r : ℝ) : volume (Icc (x - r) (x + r)) ≠ ⊤ := by
  rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

private lemma volume_subset_Icc_symm_ne_top {A : Set ℝ} {x r : ℝ} (hA : A ⊆ Icc (x - r) (x + r)) :
    volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_Icc_symm_ne_top x r) (measure_mono hA)

lemma ae_hasDensityOneAt {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ x ∂(volume.restrict S), HasDensityOneAt S x := by
  have hd := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure ℝ)) S 1
  filter_upwards [hd] with x hx
  have h1 := hx (fun _ : ℝ => x) (fun r : ℝ => r) tendsto_id
    (by filter_upwards [self_mem_nhdsWithin] with r hr
        have hr_pos : 0 < r := hr
        simp [Metric.mem_closedBall, dist_self, hr_pos.le])
  have h1' : Tendsto (fun r : ℝ => (volume (S ∩ Icc (x - r) (x + r))).toReal / (2 * r)) (𝓝[>] 0) (𝓝 1) := by
    have htr := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h1
    simp only [ENNReal.toReal_one] at htr
    refine htr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := hr
    dsimp only [Function.comp_apply]
    rw [Real.closedBall_eq_Icc, ENNReal.toReal_div, volume_Icc_symm_eq x r,
      ENNReal.toReal_ofReal (by positivity)]
  have hsub : Tendsto (fun r : ℝ => 1 - (volume (S ∩ Icc (x - r) (x + r))).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1'
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := hr
  have hsplit : volume (Icc (x - r) (x + r)) =
      volume (S ∩ Icc (x - r) (x + r)) + volume (Icc (x - r) (x + r) \ S) := by
    have hu : Icc (x - r) (x + r) = (S ∩ Icc (x - r) (x + r)) ∪ (Icc (x - r) (x + r) \ S) := by
      ext t; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    conv_lhs => rw [hu]
    exact measure_union (Set.disjoint_left.mpr fun t ht1 ht2 => ht2.2 ht1.1) (measurableSet_Icc.diff hS)
  have htr : (2 * r) = (volume (S ∩ Icc (x - r) (x + r))).toReal + (volume (Icc (x - r) (x + r) \ S)).toReal := by
    have h1 := congrArg ENNReal.toReal hsplit
    rw [volume_Icc_symm_eq x r, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (volume_subset_Icc_symm_ne_top inter_subset_right)
        (volume_subset_Icc_symm_ne_top sdiff_subset)] at h1
    exact h1
  have h2r : (2 * r : ℝ) ≠ 0 := by positivity
  field_simp [h2r]; linarith only [htr]

lemma HasDensityOneAt.mono {S₁ S₂ : Set ℝ} {x : ℝ} (hsub : S₁ ⊆ S₂) (h : HasDensityOneAt S₁ x) :
    HasDensityOneAt S₂ x := by
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by have : 0 < r := hr; positivity)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (volume_subset_Icc_symm_ne_top sdiff_subset)
      (measure_mono (Set.sdiff_subset_sdiff_right hsub))) (by have : 0 < r := hr; positivity)

lemma HasDensityOneAt.inter {S₁ S₂ : Set ℝ} {x : ℝ}
    (h1 : HasDensityOneAt S₁ x) (h2 : HasDensityOneAt S₂ x) :
    HasDensityOneAt (S₁ ∩ S₂) x := by
  have hsum : Tendsto (fun r : ℝ =>
      (volume (Icc (x - r) (x + r) \ S₁)).toReal / (2 * r) +
      (volume (Icc (x - r) (x + r) \ S₂)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by have : 0 < r := hr; positivity)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have h2r : 0 < 2 * r := by have : 0 < r := hr; positivity
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ h2r.le
    have hsub : Icc (x - r) (x + r) \ (S₁ ∩ S₂) ⊆ (Icc (x - r) (x + r) \ S₁) ∪ (Icc (x - r) (x + r) \ S₂) := by
      intro t ⟨htI, htnot⟩; simp only [mem_union, Set.mem_sdiff, mem_inter_iff] at htnot ⊢; tauto
    have hmu := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨volume_subset_Icc_symm_ne_top sdiff_subset,
      volume_subset_Icc_symm_ne_top sdiff_subset⟩) hmu).trans_eq
      (ENNReal.toReal_add (volume_subset_Icc_symm_ne_top sdiff_subset) (volume_subset_Icc_symm_ne_top sdiff_subset))

lemma HasDensityOneAt.frequently_mem_nhdsWithin {S : Set ℝ} {x : ℝ} (h : HasDensityOneAt S x) :
    ∃ᶠ t in 𝓝[≠] x, t ∈ S := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  obtain ⟨V, hV_open, hxV, hVU⟩ := hU
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open x hxV
  have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), (volume (Icc (x - r) (x + r) \ S)).toReal / (2 * r) < 1 / 2 :=
    h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hboth := hlt.and (Ioo_mem_nhdsGT hδ_pos)
  obtain ⟨r, hr_lt, hr_pos, hr_δ⟩ := hboth.exists
  have hvol_pos : 0 < volume ((Icc (x - r) (x + r) ∩ S) \ {x}) := by
    have hsub : Icc (x - r) (x + r) ⊆ ((Icc (x - r) (x + r) ∩ S) \ {x}) ∪ (Icc (x - r) (x + r) \ S) ∪ {x} := by
      intro t ht; by_cases htx : t = x
      · exact Or.inr htx
      · by_cases htS : t ∈ S
        · exact Or.inl (Or.inl ⟨⟨ht, htS⟩, htx⟩)
        · exact Or.inl (Or.inr ⟨ht, htS⟩)
    have hle := (measure_mono (μ := volume) hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    rw [Real.volume_singleton, add_zero, volume_Icc_symm_eq x r] at hle
    by_contra h0
    have h0' : volume ((Icc (x - r) (x + r) ∩ S) \ {x}) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [h0', zero_add] at hle
    have htr := ENNReal.toReal_mono (volume_subset_Icc_symm_ne_top sdiff_subset) hle
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    have hdiv : (volume (Icc (x - r) (x + r) \ S)).toReal / (2 * r) ≥ 1 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]; linarith only [htr]
    linarith only [hr_lt, hdiv]
  have hne : ((Icc (x - r) (x + r) ∩ S) \ {x}).Nonempty :=
    nonempty_of_measure_ne_zero hvol_pos.ne'
  obtain ⟨t, ⟨htI, htS⟩, htx⟩ := hne
  refine ⟨t, hVU ⟨hball ?_, htx⟩, htS⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith only [htI.1], by linarith only [htI.2]⟩).trans_lt hr_δ

lemma HasDensityOneAt.hasApproxDerivAt_of_tendsto_within {f : ℝ → ℝ} {S : Set ℝ} {d x : ℝ}
    (hS : HasDensityOneAt S x)
    (htend : Tendsto (fun t => (f t - f x) / (t - x)) (𝓝[S \ {x}] x) (𝓝 d)) :
    HasApproxDerivAt f d x := fun ε hε => by
  have hev := htend.eventually (Metric.ball_mem_nhds d hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine squeeze_zero' ?_ ?_ hS
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by have : 0 < r := hr; positivity)
  · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr_pos, hr_δ⟩
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (volume_subset_Icc_symm_ne_top sdiff_subset)
      (measure_mono ?_)) (by positivity)
    intro t ⟨htI, hgt⟩
    refine ⟨htI, fun htS => ?_⟩
    by_cases htx : t = x
    · subst htx; simp at hgt
    · have hdist : dist t x < δ := by
        rw [Real.dist_eq]; exact (abs_le.mpr ⟨by linarith only [htI.1], by linarith only [htI.2]⟩).trans_lt hr_δ
      have hbd : |(f t - f x) / (t - x) - d| < ε := by
        have h := hδ hdist ⟨htS, htx⟩
        simpa [Metric.mem_ball, Real.dist_eq] using h
      have hne : t - x ≠ 0 := sub_ne_zero.mpr htx
      have heq : |(f t - f x) / (t - x) - d| = |f t - f x - d * (t - x)| / |t - x| := by
        rw [← abs_div]; congr 1; field_simp [hne]
      rw [heq, div_lt_iff₀ (abs_pos.mpr hne)] at hbd
      linarith only [hgt, hbd]

lemma HasDensityOneAt.hasApproxDerivAt_congr {f g : ℝ → ℝ} {S : Set ℝ} {d x : ℝ}
    (hS : HasDensityOneAt S x) (hfx : f x = g x) (heq : ∀ t ∈ S, f t = g t)
    (hg : HasApproxDerivAt g d x) : HasApproxDerivAt f d x := fun ε hε => by
  have hsum : Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g t - g x - d * (t - x)| }).toReal / (2 * r) +
      (volume (Icc (x - r) (x + r) \ S)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using (hg ε hε).add hS
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by have : 0 < r := hr; positivity)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have h2r : 0 < 2 * r := by have : 0 < r := hr; positivity
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ h2r.le
    have hsub : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - d * (t - x)| } ⊆
        { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g t - g x - d * (t - x)| } ∪ (Icc (x - r) (x + r) \ S) := by
      intro t ⟨htI, hgt⟩
      by_cases htS : t ∈ S
      · left; exact ⟨htI, by rwa [← heq t htS, ← hfx]⟩
      · right; exact ⟨htI, htS⟩
    have hmu := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    have hnt1 : volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g t - g x - d * (t - x)| } ≠ ⊤ :=
      volume_subset_Icc_symm_ne_top (fun _ h => h.1)
    have hnt2 : volume (Icc (x - r) (x + r) \ S) ≠ ⊤ := volume_subset_Icc_symm_ne_top sdiff_subset
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hnt1, hnt2⟩) hmu).trans_eq (ENNReal.toReal_add hnt1 hnt2)

lemma HasDensityOneAt.hasApproxLinearExpAt_congr {f g : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hS : HasDensityOneAt S x) (heq : ∀ t ∈ S, f t = g t)
    (hg : HasApproxLinearExpAt g x) : HasApproxLinearExpAt f x := by
  obtain ⟨c₀, c₁, hc⟩ := hg
  refine ⟨c₀, c₁, fun ε hε => ?_⟩
  have hsum : Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g t - c₀ - c₁ * (t - x)| }).toReal / (2 * r) +
      (volume (Icc (x - r) (x + r) \ S)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using (hc ε hε).add hS
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by have : 0 < r := hr; positivity)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have h2r : 0 < 2 * r := by have : 0 < r := hr; positivity
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ h2r.le
    have hsub : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - c₀ - c₁ * (t - x)| } ⊆
        { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g t - c₀ - c₁ * (t - x)| } ∪ (Icc (x - r) (x + r) \ S) := by
      intro t ⟨htI, hgt⟩
      by_cases htS : t ∈ S
      · left; exact ⟨htI, by rwa [← heq t htS]⟩
      · right; exact ⟨htI, htS⟩
    have hmu := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    have hnt1 : volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |g t - c₀ - c₁ * (t - x)| } ≠ ⊤ :=
      volume_subset_Icc_symm_ne_top (fun _ h => h.1)
    have hnt2 : volume (Icc (x - r) (x + r) \ S) ≠ ⊤ := volume_subset_Icc_symm_ne_top sdiff_subset
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hnt1, hnt2⟩) hmu).trans_eq (ENNReal.toReal_add hnt1 hnt2)

/-! ### 2. `HasApproxLinearExpAt` calculus & measurable slope extraction -/

/-- Exact characterization of a specific `(c₀, c₁)` linear expansion at `x`. -/
def HasApproxLinExpAt (f : ℝ → ℝ) (c₀ c₁ x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - c₀ - c₁ * (t - x)| }).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 0)

lemma hasApproxLinearExpAt_iff (f : ℝ → ℝ) (x : ℝ) :
    HasApproxLinearExpAt f x ↔ ∃ c₀ c₁ : ℝ, HasApproxLinExpAt f c₀ c₁ x := Iff.rfl

lemma HasApproxDerivAt.hasApproxLinExpAt {f : ℝ → ℝ} {d x : ℝ} (h : HasApproxDerivAt f d x) :
    HasApproxLinExpAt f (f x) d x := h

lemma HasApproxDerivAt.hasApproxLinearExpAt {f : ℝ → ℝ} {d x : ℝ} (h : HasApproxDerivAt f d x) :
    HasApproxLinearExpAt f x := ⟨f x, d, h⟩

lemma HasApproxLinExpAt.hasRelLenLimAt_val {f : ℝ → ℝ} {c₀ c₁ x : ℝ} (h : HasApproxLinExpAt f c₀ c₁ x) :
    HasRelLenLimAt f c₀ x := fun ε hε => by
  have h1 := h 1 zero_lt_one
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by have : 0 < r := hr; positivity)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / (|c₁| + 1) by positivity)] with r ⟨hr_pos, hr_lt⟩
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (volume_subset_Icc_symm_ne_top fun _ h => h.1)
      (measure_mono ?_)) (by positivity)
    intro t ⟨⟨ht1, ht2⟩, hgt⟩
    refine ⟨⟨ht1, ht2⟩, ?_⟩
    have htx : |t - x| ≤ r := abs_le.mpr ⟨by linarith only [ht1], by linarith only [ht2]⟩
    have hr_mul : (|c₁| + 1) * r < ε := by
      have := (lt_div_iff₀ (show (0 : ℝ) < |c₁| + 1 by positivity)).mp hr_lt; linarith
    have htri : |f t - c₀| ≤ |f t - c₀ - c₁ * (t - x)| + |c₁| * |t - x| := by
      have heq' : f t - c₀ = (f t - c₀ - c₁ * (t - x)) + c₁ * (t - x) := by ring
      conv_lhs => rw [heq']
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
    nlinarith [htx, hr_mul, htri, abs_nonneg c₁, abs_nonneg (t - x)]

lemma HasApproxDerivAt.hasApproxContAt {f : ℝ → ℝ} {d x : ℝ} (h : HasApproxDerivAt f d x) :
    HasApproxContAt f x :=
  (hasApproxContAt_iff_hasRelLenLimAt f x).mpr (HasApproxLinExpAt.hasRelLenLimAt_val (HasApproxDerivAt.hasApproxLinExpAt h))

lemma hasApproxLinExpAt_iff_hasRelLenLimAt (f : ℝ → ℝ) (c₀ c₁ x : ℝ) :
    HasApproxLinExpAt f c₀ c₁ x ↔ HasRelLenLimAt (fun t => (f t - c₀) / (t - x)) c₁ x := by
  have hv : ∀ ε r : ℝ,
      volume { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - c₀ - c₁ * (t - x)| } =
      volume { t ∈ Icc (x - r) (x + r) | ε < |(f t - c₀) / (t - x) - c₁| } := fun ε r => by
    have hne_ae : ∀ᵐ t : ℝ ∂volume, t ≠ x := ae_iff.mpr (by simp only [not_not]; exact Real.volume_singleton)
    refine measure_congr ?_
    filter_upwards [hne_ae] with t ht
    change (t ∈ { s ∈ Icc (x - r) (x + r) | ε * |s - x| < |f s - c₀ - c₁ * (s - x)| }) ↔
      (t ∈ { s ∈ Icc (x - r) (x + r) | ε < |(f s - c₀) / (s - x) - c₁| })
    have hne : t - x ≠ 0 := sub_ne_zero.mpr ht
    have heq' : |(f t - c₀) / (t - x) - c₁| = |f t - c₀ - c₁ * (t - x)| / |t - x| := by
      rw [← abs_div]; congr 1; field_simp [hne]
    exact ⟨fun ⟨hm, h1⟩ => ⟨hm, by rw [heq', lt_div_iff₀ (abs_pos.mpr hne)]; exact h1⟩,
      fun ⟨hm, h1⟩ => ⟨hm, by rw [heq', lt_div_iff₀ (abs_pos.mpr hne)] at h1; exact h1⟩⟩
  unfold HasApproxLinExpAt HasRelLenLimAt; simp_rw [hv]

lemma HasApproxLinExpAt.unique {f : ℝ → ℝ} {c₀ c₁ d₀ d₁ x : ℝ}
    (h1 : HasApproxLinExpAt f c₀ c₁ x) (h2 : HasApproxLinExpAt f d₀ d₁ x) :
    c₀ = d₀ ∧ c₁ = d₁ := by
  have h0 : c₀ = d₀ := hasRelLenLimAt_unique h1.hasRelLenLimAt_val h2.hasRelLenLimAt_val
  subst h0
  exact ⟨rfl, hasRelLenLimAt_unique ((hasApproxLinExpAt_iff_hasRelLenLimAt f c₀ c₁ x).mp h1)
    ((hasApproxLinExpAt_iff_hasRelLenLimAt f c₀ d₁ x).mp h2)⟩

/-- Canonical Borel-measurable candidate for the linear-expansion slope `c₁` of `f` at `x`. -/
def approxLinSlopeCand (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  approxLimitCand (fun t => (f t - approxLimitCand f x) / (t - x)) x

lemma measurable_approxLinSlopeCand {α : Type*} [MeasurableSpace α]
    {F : α → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) (x : ℝ) :
    Measurable (fun a : α => approxLinSlopeCand (F a) x) := by
  have hc₀ : Measurable (fun a : α => approxLimitCand (F a) x) := measurable_approxLimitCand hF x
  have hQ : Measurable (Function.uncurry fun a t => (F a t - approxLimitCand (F a) x) / (t - x)) :=
    (hF.sub (hc₀.comp measurable_fst)).div (measurable_snd.sub measurable_const)
  exact measurable_approxLimitCand hQ x

lemma approxLinSlopeCand_eq_of_hasApproxLinExpAt {f : ℝ → ℝ} (hf : Measurable f)
    {c₀ c₁ x : ℝ} (h : HasApproxLinExpAt f c₀ c₁ x) :
    approxLinSlopeCand f x = c₁ := by
  have hc0 : approxLimitCand f x = c₀ := approxLimitCand_eq_of_hasRelLenLimAt hf h.hasRelLenLimAt_val
  unfold approxLinSlopeCand; rw [hc0]
  have hQ : Measurable (fun t => (f t - c₀) / (t - x)) := (hf.sub measurable_const).div (measurable_id.sub measurable_const)
  exact approxLimitCand_eq_of_hasRelLenLimAt hQ ((hasApproxLinExpAt_iff_hasRelLenLimAt f c₀ c₁ x).mp h)

lemma HasApproxLinExpAt.congr_ae {f g : ℝ → ℝ} {c₀ c₁ x : ℝ}
    (hae : f =ᵐ[volume] g) (hf : HasApproxLinExpAt f c₀ c₁ x) :
    HasApproxLinExpAt g c₀ c₁ x := fun ε hε => by
  refine (hf ε hε).congr fun r => ?_
  congr 2; refine measure_congr ?_
  filter_upwards [hae] with t ht
  change (t ∈ { s ∈ Icc (x - r) (x + r) | ε * |s - x| < |f s - c₀ - c₁ * (s - x)| }) ↔
    (t ∈ { s ∈ Icc (x - r) (x + r) | ε * |s - x| < |g s - c₀ - c₁ * (s - x)| })
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [← ht]⟩, fun ⟨h1, h2⟩ => ⟨h1, by rwa [ht]⟩⟩

lemma HasApproxLinExpAt.congr_on_Icc {f g : ℝ → ℝ} {c₀ c₁ R : ℝ} (hR : 0 < R)
    (heq : ∀ s ∈ Icc (-R) R, f s = g s) (hf : HasApproxLinExpAt f c₀ c₁ 0) :
    HasApproxLinExpAt g c₀ c₁ 0 := fun ε hε => by
  refine (hf ε hε).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r ⟨_, hr_lt⟩
  congr 3; ext s; simp only [mem_ofPred_eq, sub_zero, zero_sub, zero_add, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by rwa [← heq s ⟨by linarith, by linarith⟩]⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by rwa [heq s ⟨by linarith, by linarith⟩]⟩

lemma HasApproxLinExpAt.of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasApproxLinExpAt f (f x) d x :=
  HasApproxDerivAt.hasApproxLinExpAt (HasApproxDerivAt.of_hasDerivAt h)

private lemma hasApproxLinExpAt_to_deriv {f : ℝ → ℝ} {c₀ c₁ x : ℝ}
    (hf : HasApproxLinExpAt f c₀ c₁ x) :
    HasApproxDerivAt (fun t => if t = x then c₀ else f t) c₁ x := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ x := ae_iff.mpr (by simp only [not_not]; exact Real.volume_singleton)
  have h1 : HasApproxLinExpAt (fun t => if t = x then c₀ else f t) c₀ c₁ x :=
    HasApproxLinExpAt.congr_ae (g := fun t => if t = x then c₀ else f t)
      (hne.mono fun t ht => by dsimp only; split_ifs <;> [contradiction; rfl]) hf
  simpa only [HasApproxDerivAt, HasApproxLinExpAt, ↓reduceIte] using h1

lemma HasApproxLinExpAt.add {f g : ℝ → ℝ} {c₀ c₁ d₀ d₁ x : ℝ}
    (hf : HasApproxLinExpAt f c₀ c₁ x) (hg : HasApproxLinExpAt g d₀ d₁ x) :
    HasApproxLinExpAt (fun t => f t + g t) (c₀ + d₀) (c₁ + d₁) x := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ x := ae_iff.mpr (by simp only [not_not]; exact Real.volume_singleton)
  have hsum := HasApproxDerivAt.hasApproxLinExpAt (HasApproxDerivAt.add (hasApproxLinExpAt_to_deriv hf) (hasApproxLinExpAt_to_deriv hg))
  simp only [↓reduceIte] at hsum
  exact HasApproxLinExpAt.congr_ae (g := fun t => f t + g t)
    (hne.mono fun t ht => by dsimp only; split_ifs <;> [contradiction; rfl]) hsum

lemma HasApproxLinExpAt.const_mul {f : ℝ → ℝ} {c₀ c₁ x : ℝ} (a : ℝ)
    (hf : HasApproxLinExpAt f c₀ c₁ x) :
    HasApproxLinExpAt (fun t => a * f t) (a * c₀) (a * c₁) x := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ x := ae_iff.mpr (by simp only [not_not]; exact Real.volume_singleton)
  have hcm := HasApproxDerivAt.hasApproxLinExpAt (HasApproxDerivAt.const_mul a (hasApproxLinExpAt_to_deriv hf))
  simp only [↓reduceIte] at hcm
  exact HasApproxLinExpAt.congr_ae (g := fun t => a * f t)
    (hne.mono fun t ht => by dsimp only; split_ifs <;> [contradiction; rfl]) hcm

lemma HasApproxLinExpAt.sub {f g : ℝ → ℝ} {c₀ c₁ d₀ d₁ x : ℝ}
    (hf : HasApproxLinExpAt f c₀ c₁ x) (hg : HasApproxLinExpAt g d₀ d₁ x) :
    HasApproxLinExpAt (fun t => f t - g t) (c₀ - d₀) (c₁ - d₁) x := by
  have h := HasApproxLinExpAt.add hf (HasApproxLinExpAt.const_mul (-1) hg)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

lemma HasApproxLinExpAt.mul_smooth_left {m f : ℝ → ℝ} {dm c₀ c₁ x : ℝ}
    (hm : HasDerivAt m dm x) (hf : HasApproxLinExpAt f c₀ c₁ x) :
    HasApproxLinExpAt (fun t => m t * f t) (m x * c₀) (dm * c₀ + m x * c₁) x := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ x := ae_iff.mpr (by simp only [not_not]; exact Real.volume_singleton)
  have hml := HasApproxDerivAt.hasApproxLinExpAt (HasApproxDerivAt.mul_smooth_left hm (hasApproxLinExpAt_to_deriv hf))
  simp only [↓reduceIte] at hml
  exact HasApproxLinExpAt.congr_ae (g := fun t => m t * f t)
    (hne.mono fun t ht => by dsimp only; split_ifs <;> [contradiction; rfl]) hml

lemma HasApproxLinExpAt.mul {f g : ℝ → ℝ} {c₀ c₁ d₀ d₁ x : ℝ}
    (hf : HasApproxLinExpAt f c₀ c₁ x) (hg : HasApproxLinExpAt g d₀ d₁ x) :
    HasApproxLinExpAt (fun t => f t * g t) (c₀ * d₀) (c₁ * d₀ + c₀ * d₁) x := by
  intro ε hε
  set M : ℝ := |c₀| + |d₀| + |c₁| + |d₁| + 1
  have hM_pos : 0 < M := by positivity
  set η : ℝ := min 1 (ε / (3 * M))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have h1 := hf η hη_pos
  have h2 := hg η hη_pos
  have hsum : Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | η * |t - x| < |f t - c₀ - c₁ * (t - x)| }).toReal / (2 * r) +
      (volume { t ∈ Icc (x - r) (x + r) | η * |t - x| < |g t - d₀ - d₁ * (t - x)| }).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  set δ : ℝ := ε / (3 * (|c₁| + 1) * (|d₁| + 1))
  have hδ_pos : 0 < δ := by positivity
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by have : 0 < r := hr; positivity)
  · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr_pos, hr_δ⟩
    have h2r : 0 < 2 * r := by positivity
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ h2r.le
    have hsub : { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t * g t - c₀ * d₀ - (c₁ * d₀ + c₀ * d₁) * (t - x)| } ⊆
        { t ∈ Icc (x - r) (x + r) | η * |t - x| < |f t - c₀ - c₁ * (t - x)| } ∪
        { t ∈ Icc (x - r) (x + r) | η * |t - x| < |g t - d₀ - d₁ * (t - x)| } := by
      intro t ⟨htI, hgt⟩
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_lt] at hnot
      have hrf := hnot.1 htI
      have hrg := hnot.2 htI
      set rf := f t - c₀ - c₁ * (t - x)
      set rg := g t - d₀ - d₁ * (t - x)
      have hid : f t * g t - c₀ * d₀ - (c₁ * d₀ + c₀ * d₁) * (t - x) =
          d₀ * rf + c₀ * rg + (c₁ * (t - x) + rf) * (d₁ * (t - x) + rg) := by
        dsimp only [rf, rg]; ring
      have htx : |t - x| ≤ r := abs_le.mpr ⟨by linarith only [htI.1], by linarith only [htI.2]⟩
      have hη1 : η ≤ 1 := min_le_left _ _
      have hηε : η ≤ ε / (3 * M) := min_le_right _ _
      have hηM : η * M ≤ ε / 3 := by
        have := mul_le_mul_of_nonneg_right hηε (by positivity : 0 ≤ 3 * M)
        rw [div_mul_cancel₀ _ (by positivity)] at this; linarith only [this]
      have h1_bd : |d₀ * rf| ≤ (|d₀| * η) * |t - x| := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hrf (abs_nonneg _)).trans_eq (by ring)
      have h2_bd : |c₀ * rg| ≤ (|c₀| * η) * |t - x| := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hrg (abs_nonneg _)).trans_eq (by ring)
      have hfa : |c₁ * (t - x) + rf| ≤ (|c₁| + 1) * |t - x| := by
        have h := (abs_add_le (c₁ * (t - x)) rf).trans (add_le_add (le_of_eq (abs_mul c₁ (t - x))) hrf)
        nlinarith only [h, hη1, abs_nonneg (t - x)]
      have hga : |d₁ * (t - x) + rg| ≤ (|d₁| + 1) * |t - x| := by
        have h := (abs_add_le (d₁ * (t - x)) rg).trans (add_le_add (le_of_eq (abs_mul d₁ (t - x))) hrg)
        nlinarith only [h, hη1, abs_nonneg (t - x)]
      have h3_bd : |(c₁ * (t - x) + rf) * (d₁ * (t - x) + rg)| ≤ (ε / 3) * |t - x| := by
        rw [abs_mul]
        have hp := mul_le_mul hfa hga (abs_nonneg _) (by positivity)
        have hδr : (|c₁| + 1) * (|d₁| + 1) * r ≤ ε / 3 := by
          have := (lt_div_iff₀ (show (0 : ℝ) < 3 * (|c₁| + 1) * (|d₁| + 1) by positivity)).mp hr_δ
          linarith only [this]
        have htx2 : |t - x| * |t - x| ≤ r * |t - x| := mul_le_mul_of_nonneg_right htx (abs_nonneg _)
        have hstep : ((|c₁| + 1) * |t - x|) * ((|d₁| + 1) * |t - x|) =
            ((|c₁| + 1) * (|d₁| + 1)) * (|t - x| * |t - x|) := by ring
        rw [hstep] at hp
        have hp2 := hp.trans (mul_le_mul_of_nonneg_left htx2 (by positivity))
        have hstep2 : ((|c₁| + 1) * (|d₁| + 1)) * (r * |t - x|) =
            ((|c₁| + 1) * (|d₁| + 1) * r) * |t - x| := by ring
        rw [hstep2] at hp2
        exact hp2.trans (mul_le_mul_of_nonneg_right hδr (abs_nonneg _))
      have htri : |f t * g t - c₀ * d₀ - (c₁ * d₀ + c₀ * d₁) * (t - x)| ≤
          |d₀ * rf| + |c₀ * rg| + |(c₁ * (t - x) + rf) * (d₁ * (t - x) + rg)| := by
        rw [hid]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hsum_coeff : |d₀| * η + |c₀| * η ≤ 2 * (ε / 3) := by
        have h1' : |d₀| * η ≤ M * η := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg d₁]) hη_pos.le
        have h2' : |c₀| * η ≤ M * η := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [abs_nonneg d₀, abs_nonneg c₁, abs_nonneg d₁]) hη_pos.le
        linarith only [h1', h2', hηM]
      have hfinal : |f t * g t - c₀ * d₀ - (c₁ * d₀ + c₀ * d₁) * (t - x)| ≤ ε * |t - x| := by
        have hcomb := htri.trans (add_le_add (add_le_add h1_bd h2_bd) h3_bd)
        nlinarith only [hcomb, hsum_coeff, abs_nonneg (t - x)]
      linarith only [hgt, hfinal]
    have hmu := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    have hnt1 : volume { t ∈ Icc (x - r) (x + r) | η * |t - x| < |f t - c₀ - c₁ * (t - x)| } ≠ ⊤ :=
      volume_subset_Icc_symm_ne_top (fun _ h => h.1)
    have hnt2 : volume { t ∈ Icc (x - r) (x + r) | η * |t - x| < |g t - d₀ - d₁ * (t - x)| } ≠ ⊤ :=
      volume_subset_Icc_symm_ne_top (fun _ h => h.1)
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hnt1, hnt2⟩) hmu).trans_eq (ENNReal.toReal_add hnt1 hnt2)

lemma HasApproxLinExpAt.comp_scale {f : ℝ → ℝ} {c₀ c₁ : ℝ} (b : ℝ) (hb : b ≠ 0)
    (hf : HasApproxLinExpAt f c₀ c₁ 0) :
    HasApproxLinExpAt (fun s => f (b * s)) c₀ (b * c₁) 0 := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp only [not_not]; exact Real.volume_singleton)
  have hsc := HasApproxDerivAt.hasApproxLinExpAt (HasApproxDerivAt.comp_scale b hb (hasApproxLinExpAt_to_deriv hf))
  simp only [mul_zero, ↓reduceIte] at hsc
  exact HasApproxLinExpAt.congr_ae (g := fun s => f (b * s)) (hne.mono fun t ht => by
    dsimp only; split_ifs with h0
    · exact absurd h0 (mul_ne_zero hb ht)
    · rfl) hsc

lemma HasApproxLinExpAt.comp_shift {f : ℝ → ℝ} {c₀ c₁ x₀ : ℝ}
    (hf : HasApproxLinExpAt f c₀ c₁ x₀) :
    HasApproxLinExpAt (fun s => f (x₀ + s)) c₀ c₁ 0 := by
  have hne_0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := ae_iff.mpr (by simp only [not_not]; exact Real.volume_singleton)
  have hsh := HasApproxDerivAt.hasApproxLinExpAt (HasApproxDerivAt.comp_shift (hasApproxLinExpAt_to_deriv hf))
  simp only [add_zero, ↓reduceIte] at hsh
  exact HasApproxLinExpAt.congr_ae (g := fun s => f (x₀ + s)) (hne_0.mono fun s hs => by
    dsimp only; split_ifs with h0
    · exact absurd (by linarith only [h0] : s = 0) hs
    · rfl) hsh

lemma HasApproxLinearExpAt.of_poly2_hasApproxDerivAt {c a₀ a₁ a₂ : ℝ → ℝ} {dc da₀ da₁ da₂ x : ℝ}
    (hc : HasApproxDerivAt c dc x)
    (ha₀ : HasDerivAt a₀ da₀ x) (ha₁ : HasDerivAt a₁ da₁ x) (ha₂ : HasDerivAt a₂ da₂ x) :
    HasApproxLinearExpAt (fun t => a₂ t * (c t) ^ 2 + a₁ t * c t + a₀ t) x := by
  have hc_lin := HasApproxDerivAt.hasApproxLinExpAt hc
  have hc2 : HasApproxLinExpAt (fun t => (c t) ^ 2) ((c x) ^ 2) (dc * c x + c x * dc) x := by
    simpa only [sq] using HasApproxLinExpAt.mul hc_lin hc_lin
  have ht2 := HasApproxLinExpAt.mul_smooth_left ha₂ hc2
  have ht1 := HasApproxLinExpAt.mul_smooth_left ha₁ hc_lin
  have ht0 := HasApproxLinExpAt.of_hasDerivAt ha₀
  exact ⟨_, _, HasApproxLinExpAt.add (HasApproxLinExpAt.add ht2 ht1) ht0⟩

/-! ### 3. Analytic identity on positive-measure sets & degree-`≤ 2` polynomial non-relation -/

lemma analyticOnNhd_eq_zero_of_pos_measure {a b : ℝ} {f : ℝ → ℝ} {S : Set ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo a b)) (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Ioo a b) (hS_pos : 0 < volume S) (hzero : ∀ t ∈ S, f t = 0) :
    ∀ t ∈ Ioo a b, f t = 0 := by
  have hd := ae_hasDensityOneAt hS_meas
  have hne : (volume.restrict S) univ ≠ 0 := by rw [Measure.restrict_apply_univ]; exact hS_pos.ne'
  have : NeZero (volume.restrict S) := ⟨by intro h0; apply hne; simp [h0]⟩
  have hmem : ∀ᵐ x ∂(volume.restrict S), x ∈ S := ae_restrict_mem hS_meas
  obtain ⟨x, hxS, hx_dens⟩ := (hmem.and hd).exists
  have hfreq : ∃ᶠ t in 𝓝[≠] x, f t = 0 :=
    hx_dens.frequently_mem_nhdsWithin.mono fun t htS => hzero t htS
  exact fun t ht => hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo (hS_sub hxS) hfreq ht

private lemma measurable_indicator_Ioo_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) : Measurable (Set.indicator (Ioo a b) f) := by
  refine measurable_of_isOpen fun U hU => ?_
  have heq : Set.indicator (Ioo a b) f ⁻¹' U =
      (Ioo a b ∩ f ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then (Ioo a b)ᶜ else ∅) := by
    ext t; simp only [mem_preimage, mem_union, mem_inter_iff]
    by_cases ht : t ∈ Ioo a b
    · simp [ht]
    · by_cases h0 : (0 : ℝ) ∈ U <;> simp [ht, h0]
  rw [heq]
  refine (hf.isOpen_inter_preimage isOpen_Ioo hU).measurableSet.union ?_
  split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

private lemma no_smooth_branch_on_pos_set {c c_dag φ : ℝ → ℝ} {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < volume S)
    (hc_ae : ∀ᵐ t ∂(volume : Measure ℝ), HasApproxDerivAt c (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t)
    (hφ_c2 : ∀ t ∈ S, ContDiffAt ℝ 2 φ t)
    (heq : ∀ t ∈ S, c t = φ t) : False := by
  have hd_S := ae_hasDensityOneAt hS_meas
  have hc_S : ∀ᵐ t ∂(volume.restrict S), HasApproxDerivAt c (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t :=
    ae_restrict_of_ae hc_ae
  have hmem_S : ∀ᵐ t ∂(volume.restrict S), t ∈ S := ae_restrict_mem hS_meas
  let S₁ : Set ℝ := { t ∈ S | c_dag t = deriv φ t }
  have hS_diff : ∀ᵐ t ∂(volume.restrict S), t ∈ S₁ := by
    filter_upwards [hmem_S, hd_S, hc_S] with t htS ht_dens ⟨hcd, _⟩
    refine ⟨htS, ?_⟩
    have hφ_d : HasApproxDerivAt φ (deriv φ t) t :=
      HasApproxDerivAt.of_hasDerivAt ((hφ_c2 t htS).differentiableAt (by norm_num)).hasDerivAt
    have hc_d2 : HasApproxDerivAt c (deriv φ t) t := ht_dens.hasApproxDerivAt_congr (heq t htS) heq hφ_d
    exact HasApproxDerivAt.unique hcd hc_d2
  have hS_sub_dens : ∀ t, HasDensityOneAt S t → HasDensityOneAt S₁ t := fun t ht => by
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_nonneg ENNReal.toReal_nonneg (by have : 0 < r := hr; positivity)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have h2r : 0 < 2 * r := by have : 0 < r := hr; positivity
      refine div_le_div_of_nonneg_right ?_ h2r.le
      have hnull : volume (S \ S₁) = 0 := by
        have h0 : (volume.restrict S) { u | ¬ (u ∈ S₁) } = 0 := ae_iff.mp hS_diff
        rw [Measure.restrict_apply' hS_meas] at h0
        exact measure_mono_null (s := S \ S₁) (t := { u | ¬ (u ∈ S₁) } ∩ S) (fun u hu => ⟨hu.2, hu.1⟩) h0
      have hsub : Icc (t - r) (t + r) \ S₁ ⊆ (Icc (t - r) (t + r) \ S) ∪ (S \ S₁) := by
        intro u ⟨huI, hu1⟩; by_cases huS : u ∈ S; exact Or.inr ⟨huS, hu1⟩; exact Or.inl ⟨huI, huS⟩
      have hmu := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
      rw [hnull, add_zero] at hmu
      exact ENNReal.toReal_mono (volume_subset_Icc_symm_ne_top sdiff_subset) hmu
  have hne : (volume.restrict S) univ ≠ 0 := by rw [Measure.restrict_apply_univ]; exact hS_pos.ne'
  have : NeZero (volume.restrict S) := ⟨by intro h0; apply hne; simp [h0]⟩
  obtain ⟨t₀, ht₀S, ht₀_dens, _, hno_exp⟩ := (hmem_S.and (hd_S.and hc_S)).exists
  have ht₀_d1 : HasDensityOneAt S₁ t₀ := hS_sub_dens t₀ ht₀_dens
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) t₀ :=
    (ContDiffAt.derivWithin (hφ_c2 t₀ ht₀S) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hφ'_lin : HasApproxLinearExpAt (deriv φ) t₀ :=
    ⟨deriv φ t₀, deriv (deriv φ) t₀, HasApproxLinExpAt.of_hasDerivAt hφ'_diff.hasDerivAt⟩
  exact hno_exp (ht₀_d1.hasApproxLinearExpAt_congr (fun t ht => ht.2) hφ'_lin)

/-- Pure real-analysis degree-`≤ 2` analytic polynomial non-relation (`R09` Part 2). -/
theorem poly2_nonrelation_of_no_approxLinExp {c c_dag a₀ a₁ a₂ : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hc_meas : Measurable c)
    (hc_ae : ∀ᵐ t ∂(volume : Measure ℝ), HasApproxDerivAt c (c_dag t) t ∧ ¬ HasApproxLinearExpAt c_dag t)
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ioo a b) (hS_pos : 0 < volume S)
    (ha₀ : AnalyticOnNhd ℝ a₀ (Ioo a b)) (ha₁ : AnalyticOnNhd ℝ a₁ (Ioo a b))
    (ha₂ : AnalyticOnNhd ℝ a₂ (Ioo a b))
    (hpoly : ∀ t ∈ S, a₂ t * (c t) ^ 2 + a₁ t * c t + a₀ t = 0) :
    ∀ t ∈ Ioo a b, a₂ t = 0 ∧ a₁ t = 0 ∧ a₀ t = 0 := by
  have hmeas_zero_set : ∀ {f : ℝ → ℝ}, AnalyticOnNhd ℝ f (Ioo a b) → MeasurableSet { t ∈ Ioo a b | f t = 0 } :=
    fun {f} hf => by
      have hm := measurable_indicator_Ioo_of_continuousOn hf.continuousOn
      have heq : { t ∈ Ioo a b | f t = 0 } = Ioo a b ∩ (Set.indicator (Ioo a b) f) ⁻¹' {0} := by
        ext t; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
        by_cases ht : t ∈ Ioo a b <;> simp [Set.indicator, ht]
      rw [heq]; exact measurableSet_Ioo.inter (hm (measurableSet_singleton 0))
  have hzero_null : ∀ {f : ℝ → ℝ}, AnalyticOnNhd ℝ f (Ioo a b) →
      (¬ ∀ t ∈ Ioo a b, f t = 0) → volume { t ∈ Ioo a b | f t = 0 } = 0 := fun {f} hf hne => by
    by_contra hpos
    exact hne (analyticOnNhd_eq_zero_of_pos_measure hf (hmeas_zero_set hf) (fun _ h => h.1)
      (pos_iff_ne_zero.mpr hpos) (fun _ h => h.2))
  by_cases ha2_all : ∀ t ∈ Ioo a b, a₂ t = 0
  · by_cases ha1_all : ∀ t ∈ Ioo a b, a₁ t = 0
    · have ha0_S : ∀ t ∈ S, a₀ t = 0 := fun t ht => by
        have h := hpoly t ht; rw [ha2_all t (hS_sub ht), ha1_all t (hS_sub ht)] at h; linarith only [h]
      have ha0_all := analyticOnNhd_eq_zero_of_pos_measure ha₀ hS_meas hS_sub hS_pos ha0_S
      exact fun t ht => ⟨ha2_all t ht, ha1_all t ht, ha0_all t ht⟩
    · exfalso
      let Z₁ := { t ∈ Ioo a b | a₁ t = 0 }
      have hZ1_null : volume Z₁ = 0 := hzero_null ha₁ ha1_all
      let S' := S \ Z₁
      have hS'_meas : MeasurableSet S' := hS_meas.diff (hmeas_zero_set ha₁)
      have hS'_pos : 0 < volume S' := by
        have hle : volume S ≤ volume S' + volume Z₁ :=
          (measure_mono (μ := volume) (fun t ht => by by_cases h : t ∈ Z₁; exact Or.inr h; exact Or.inl ⟨ht, h⟩)).trans (measure_union_le _ _)
        rw [hZ1_null, add_zero] at hle; exact hS_pos.trans_le hle
      refine no_smooth_branch_on_pos_set (φ := fun t => -(a₀ t) / a₁ t) hS'_meas hS'_pos hc_ae ?_ ?_
      · intro t ⟨htS, htZ⟩
        have hne : a₁ t ≠ 0 := fun h0 => htZ ⟨hS_sub htS, h0⟩
        exact ((ha₀ t (hS_sub htS)).neg.div (ha₁ t (hS_sub htS)) hne).contDiffAt
      · intro t ⟨htS, htZ⟩
        have hne : a₁ t ≠ 0 := fun h0 => htZ ⟨hS_sub htS, h0⟩
        have h := hpoly t htS; rw [ha2_all t (hS_sub htS)] at h
        field_simp [hne]; linarith only [h]
  · exfalso
    let Z₂ := { t ∈ Ioo a b | a₂ t = 0 }
    have hZ2_null : volume Z₂ = 0 := hzero_null ha₂ ha2_all
    let S₁ := S \ Z₂
    have hS1_meas : MeasurableSet S₁ := hS_meas.diff (hmeas_zero_set ha₂)
    have hS1_pos : 0 < volume S₁ := by
      have hle : volume S ≤ volume S₁ + volume Z₂ :=
        (measure_mono (μ := volume) (fun t ht => by by_cases h : t ∈ Z₂; exact Or.inr h; exact Or.inl ⟨ht, h⟩)).trans (measure_union_le _ _)
      rw [hZ2_null, add_zero] at hle; exact hS_pos.trans_le hle
    let Δ : ℝ → ℝ := fun t => (a₁ t) ^ 2 - 4 * a₂ t * a₀ t
    have hΔ_ana : AnalyticOnNhd ℝ Δ (Ioo a b) :=
      (ha₁.pow 2).sub ((analyticOnNhd_const.mul ha₂).mul ha₀)
    have hΔ_sq : ∀ t ∈ S₁, (2 * a₂ t * c t + a₁ t) ^ 2 = Δ t := fun t ⟨htS, _⟩ => by
      have h := hpoly t htS; dsimp only [Δ]; linear_combination 4 * a₂ t * h
    by_cases hΔ_all : ∀ t ∈ Ioo a b, Δ t = 0
    · refine no_smooth_branch_on_pos_set (φ := fun t => -(a₁ t) / (2 * a₂ t)) hS1_meas hS1_pos hc_ae ?_ ?_
      · intro t ⟨htS, htZ⟩
        have hne : a₂ t ≠ 0 := fun h0 => htZ ⟨hS_sub htS, h0⟩
        exact ((ha₁ t (hS_sub htS)).neg.div (analyticAt_const.mul (ha₂ t (hS_sub htS))) (mul_ne_zero two_ne_zero hne)).contDiffAt
      · intro t ⟨htS, htZ⟩
        have hne : a₂ t ≠ 0 := fun h0 => htZ ⟨hS_sub htS, h0⟩
        have hsq := hΔ_sq t ⟨htS, htZ⟩; rw [hΔ_all t (hS_sub htS)] at hsq
        have h0 : 2 * a₂ t * c t + a₁ t = 0 := sq_eq_zero_iff.mp hsq
        field_simp [hne]; linarith only [h0]
    · let ZΔ := { t ∈ Ioo a b | Δ t = 0 }
      have hZΔ_null : volume ZΔ = 0 := hzero_null hΔ_ana hΔ_all
      let S₂ := S₁ \ ZΔ
      have hS2_meas : MeasurableSet S₂ := hS1_meas.diff (hmeas_zero_set hΔ_ana)
      have hS2_pos : 0 < volume S₂ := by
        have hle : volume S₁ ≤ volume S₂ + volume ZΔ :=
          (measure_mono (μ := volume) (fun t ht => by by_cases h : t ∈ ZΔ; exact Or.inr h; exact Or.inl ⟨ht, h⟩)).trans (measure_union_le _ _)
        rw [hZΔ_null, add_zero] at hle; exact hS1_pos.trans_le hle
      let φ_p : ℝ → ℝ := fun t => (-a₁ t + Real.sqrt (Δ t)) / (2 * a₂ t)
      let φ_m : ℝ → ℝ := fun t => (-a₁ t - Real.sqrt (Δ t)) / (2 * a₂ t)
      have hS2_cov : S₂ ⊆ { t ∈ S₂ | c t = φ_p t } ∪ { t ∈ S₂ | c t = φ_m t } := by
        intro t ⟨⟨htS, htZ2⟩, htZΔ⟩
        have hne2 : a₂ t ≠ 0 := fun h0 => htZ2 ⟨hS_sub htS, h0⟩
        have hsq := hΔ_sq t ⟨htS, htZ2⟩
        have habs : |2 * a₂ t * c t + a₁ t| = Real.sqrt (Δ t) := by
          rw [← Real.sqrt_sq_eq_abs, hsq]
        rcases abs_cases (2 * a₂ t * c t + a₁ t) with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; refine ⟨⟨⟨htS, htZ2⟩, htZΔ⟩, ?_⟩
          dsimp only [φ_p]; field_simp [hne2]; linarith only [h1, habs]
        · right; refine ⟨⟨⟨htS, htZ2⟩, htZΔ⟩, ?_⟩
          dsimp only [φ_m]; field_simp [hne2]; linarith only [h1, habs]
      have ha1_m := measurable_indicator_Ioo_of_continuousOn ha₁.continuousOn
      have ha2_m := measurable_indicator_Ioo_of_continuousOn ha₂.continuousOn
      have hΔ_m := measurable_indicator_Ioo_of_continuousOn hΔ_ana.continuousOn
      have hS2_meas_p : MeasurableSet { t ∈ S₂ | c t = φ_p t } := by
        let ψ_p : ℝ → ℝ := fun t => (-(Set.indicator (Ioo a b) a₁ t) + Real.sqrt (Set.indicator (Ioo a b) Δ t)) /
          (2 * Set.indicator (Ioo a b) a₂ t)
        have hψp_m : Measurable ψ_p :=
          (ha1_m.neg.add (Real.continuous_sqrt.measurable.comp hΔ_m)).div (measurable_const.mul ha2_m)
        have heq : { t ∈ S₂ | c t = φ_p t } = S₂ ∩ { t | c t = ψ_p t } := by
          ext t; simp only [mem_ofPred_eq, mem_inter_iff]
          constructor
          · rintro ⟨ht2, hc⟩; refine ⟨ht2, ?_⟩
            have hI : t ∈ Ioo a b := hS_sub ht2.1.1
            simpa only [ψ_p, φ_p, Set.indicator_of_mem hI] using hc
          · rintro ⟨ht2, hc⟩; refine ⟨ht2, ?_⟩
            have hI : t ∈ Ioo a b := hS_sub ht2.1.1
            simpa only [ψ_p, φ_p, Set.indicator_of_mem hI] using hc
        rw [heq]; exact hS2_meas.inter (measurableSet_eq_fun hc_meas hψp_m)
      have hS2_meas_m : MeasurableSet { t ∈ S₂ | c t = φ_m t } := by
        let ψ_m : ℝ → ℝ := fun t => (-(Set.indicator (Ioo a b) a₁ t) - Real.sqrt (Set.indicator (Ioo a b) Δ t)) /
          (2 * Set.indicator (Ioo a b) a₂ t)
        have hψm_m : Measurable ψ_m :=
          (ha1_m.neg.sub (Real.continuous_sqrt.measurable.comp hΔ_m)).div (measurable_const.mul ha2_m)
        have heq : { t ∈ S₂ | c t = φ_m t } = S₂ ∩ { t | c t = ψ_m t } := by
          ext t; simp only [mem_ofPred_eq, mem_inter_iff]
          constructor
          · rintro ⟨ht2, hc⟩; refine ⟨ht2, ?_⟩
            have hI : t ∈ Ioo a b := hS_sub ht2.1.1
            simpa only [ψ_m, φ_m, Set.indicator_of_mem hI] using hc
          · rintro ⟨ht2, hc⟩; refine ⟨ht2, ?_⟩
            have hI : t ∈ Ioo a b := hS_sub ht2.1.1
            simpa only [ψ_m, φ_m, Set.indicator_of_mem hI] using hc
        rw [heq]; exact hS2_meas.inter (measurableSet_eq_fun hc_meas hψm_m)
      have hsqrt_c2 : ∀ t ∈ S₂, ContDiffAt ℝ 2 (fun s => Real.sqrt (Δ s)) t := fun t ⟨⟨htS, _⟩, htZΔ⟩ => by
        have hΔ_ne : Δ t ≠ 0 := fun h0 => htZΔ ⟨hS_sub htS, h0⟩
        exact (Real.contDiffAt_sqrt hΔ_ne).comp t (hΔ_ana t (hS_sub htS)).contDiffAt
      have hor : 0 < volume { t ∈ S₂ | c t = φ_p t } ∨ 0 < volume { t ∈ S₂ | c t = φ_m t } := by
        by_contra hboth
        push Not at hboth
        have h1 : volume { t ∈ S₂ | c t = φ_p t } = 0 := nonpos_iff_eq_zero.mp hboth.1
        have h2 : volume { t ∈ S₂ | c t = φ_m t } = 0 := nonpos_iff_eq_zero.mp hboth.2
        have hle := (measure_mono (μ := volume) hS2_cov).trans (measure_union_le _ _)
        rw [h1, h2, add_zero] at hle
        exact (hS2_pos.trans_le hle).false
      rcases hor with hp | hm
      · refine no_smooth_branch_on_pos_set hS2_meas_p hp hc_ae ?_ (fun _ h => h.2)
        intro t ⟨ht2, _⟩
        have hne2 : a₂ t ≠ 0 := fun h0 => ht2.1.2 ⟨hS_sub ht2.1.1, h0⟩
        exact (((ha₁ t (hS_sub ht2.1.1)).contDiffAt.neg).add (hsqrt_c2 t ht2)).div
          (contDiffAt_const.mul (ha₂ t (hS_sub ht2.1.1)).contDiffAt) (mul_ne_zero two_ne_zero hne2)
      · refine no_smooth_branch_on_pos_set hS2_meas_m hm hc_ae ?_ (fun _ h => h.2)
        intro t ⟨ht2, _⟩
        have hne2 : a₂ t ≠ 0 := fun h0 => ht2.1.2 ⟨hS_sub ht2.1.1, h0⟩
        exact (((ha₁ t (hS_sub ht2.1.1)).contDiffAt.neg).sub (hsqrt_c2 t ht2)).div
          (contDiffAt_const.mul (ha₂ t (hS_sub ht2.1.1)).contDiffAt) (mul_ne_zero two_ne_zero hne2)

end SmallParameterStandardMap.Rigidity.R09
