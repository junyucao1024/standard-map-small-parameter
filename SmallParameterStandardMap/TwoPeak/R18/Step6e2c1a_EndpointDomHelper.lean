module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2b2b_SlowCutoffs

@[expose] public section

/-!
# `R18` Step 6e2c1a: Compact-Metric Domination & Interval-Integral Helpers (`R04`, `R12`)

Reusable measure-theoretic building blocks for `Step6e2c1b_EndpointDomination`:
1. `measure_le_of_integral_cont_le`: on a compact metric Borel space `K`, `∫ φ dμ ≤ ∫ φ dν`
   for all nonnegative continuous `φ : K → ℝ` implies `μ ≤ ν`.
2. `liftToKLim`, `canonKLim`, `canonKLim_preserves`, and `tendsto_liftToKLim_of_coupled`.
3. `tendsto_interval_integral_squash`, `interval_integral_squash_le_add`,
   `measurable_interval_integral_squash`, `integral_prod_restrict_squash`,
   and `limWp_limWm_integrable_K`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-- On a compact metric Borel space, inequality of integrals over all nonnegative continuous
functions implies `μ ≤ ν` for finite Borel measures. -/
lemma measure_le_of_integral_cont_le {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : K → ℝ, Continuous φ → (∀ x, 0 ≤ φ x) → (∫ x, φ x ∂μ) ≤ ∫ x, φ x ∂ν) :
    μ ≤ ν := by
  have hclosed : ∀ F : Set K, IsClosed F → μ F ≤ ν F := fun F hF => by
    by_cases hne : F.Nonempty
    · let φ (n : ℕ) (x : K) : ℝ := max 0 (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist x F)
      have hφ_cont : ∀ n, Continuous (φ n) := fun n =>
        continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))
      have hφ_nn : ∀ n x, 0 ≤ φ n x := fun _ _ => le_max_left 0 _
      have hφ_le1 : ∀ n x, φ n x ≤ 1 := fun n x =>
        max_le zero_le_one (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (Metric.infDist_nonneg (x := x) (s := F))])
      have hφ_tend : ∀ x : K, Tendsto (fun n => φ n x) atTop (𝓝 (F.indicator (1 : K → ℝ) x)) := fun x => by
        by_cases hx : x ∈ F
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          refine tendsto_const_nhds.congr fun n => ?_
          dsimp only [φ]; rw [Metric.infDist_zero_of_mem hx, mul_zero, sub_zero, max_eq_right zero_le_one]
        · rw [Set.indicator_of_notMem hx]
          have hd_pos : 0 < Metric.infDist x F :=
            lt_of_le_of_ne Metric.infDist_nonneg (fun h0 => hx ((hF.mem_iff_infDist_zero hne).mpr h0.symm))
          have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ ((n + 1 : ℕ) : ℝ) * Metric.infDist x F :=
            (Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
              (1 / Metric.infDist x F)).mono fun n hn => by
                change 1 / Metric.infDist x F ≤ ((n + 1 : ℕ) : ℝ) at hn
                have := (div_le_iff₀ hd_pos).mp hn; linarith
          refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
          dsimp only [φ]; symm; exact max_eq_left (by linarith)
      have hμ_t : Tendsto (fun n => ∫ x, φ n x ∂μ) atTop (𝓝 (μ F).toReal) := by
        have h1 := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
          (fun n => (hφ_cont n).aestronglyMeasurable) (integrable_const 1)
          (fun n => Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn n x)]; exact hφ_le1 n x)
          (Eventually.of_forall hφ_tend)
        simpa only [integral_indicator_one hF.measurableSet, Measure.real] using h1
      have hν_t : Tendsto (fun n => ∫ x, φ n x ∂ν) atTop (𝓝 (ν F).toReal) := by
        have h1 := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
          (fun n => (hφ_cont n).aestronglyMeasurable) (integrable_const 1)
          (fun n => Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn n x)]; exact hφ_le1 n x)
          (Eventually.of_forall hφ_tend)
        simpa only [integral_indicator_one hF.measurableSet, Measure.real] using h1
      have hle_r : (μ F).toReal ≤ (ν F).toReal :=
        le_of_tendsto_of_tendsto hμ_t hν_t (Eventually.of_forall fun n => h (φ n) (hφ_cont n) (hφ_nn n))
      exact (ENNReal.toReal_le_toReal (measure_ne_top μ F) (measure_ne_top ν F)).mp hle_r
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [hA.measure_eq_iSup_isCompact (μ := μ)]
  refine iSup₂_le fun S hSA => iSup_le fun hS_comp => ?_
  exact (hclosed S hS_comp.isClosed).trans (measure_mono hSA)

/-- Stage embedding `LiftState Torus → KLimPath`. -/
noncomputable def liftToKLim {d_plus d_minus : ℝ → ℝ} (h_mult : ℝ → ℝ) {b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (z : LiftState Torus) : KLimPath :=
  fun t => ((sqFast (fastLiftOf h_mult F k (z.1 t)), clampBox (z.2.1 t)), clampToI1 (z.2.2 t))

lemma measurable_liftToKLim {d_plus d_minus : ℝ → ℝ} (h_mult : ℝ → ℝ) {b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) :
    Measurable (liftToKLim h_mult F k) :=
  measurable_pi_iff.mpr fun t =>
    ((continuous_sqFast.measurable.comp ((measurable_fastLiftOf h_mult F k).comp
      ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst))).prodMk
      (continuous_clampBox.measurable.comp
        ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) t).comp
          (measurable_fst.comp measurable_snd)))).prodMk
    (continuous_clampToI1.measurable.comp
      ((measurable_pi_apply (X := fun _ : ℤ => ℝ) t).comp (measurable_snd.comp measurable_snd)))

/-- Canonical normalization `KLimPath → KLimPath` projecting each step onto the range of
`(sqFast, clampBox, clampToI1)`. -/
noncomputable def canonKLim (w : KLimPath) : KLimPath :=
  fun t => ((sqFast (limX w t), clampBox (limE w t)), clampToI1 (limR w t))

lemma measurable_canonKLim : Measurable canonKLim :=
  measurable_pi_iff.mpr fun t =>
    ((continuous_sqFast.measurable.comp (measurable_limX t)).prodMk
      (continuous_clampBox.measurable.comp (measurable_limE t))).prodMk
      (continuous_clampToI1.measurable.comp (measurable_limR t))

lemma canonKLim_preserves (D_plus D_minus C₁ : ℝ) {w : KLimPath}
    (hE : ∀ t : ℤ, sl2NormSq2 (limE w t) = 1) (hR : ∀ t : ℤ, limR w t ∈ Ioo (0 : ℝ) 1) :
    (∀ t : ℤ, limX (canonKLim w) t = limX w t) ∧
    (∀ t : ℤ, limE (canonKLim w) t = limE w t) ∧
    (∀ t : ℤ, limR (canonKLim w) t = limR w t) ∧
    (∀ t : ℤ, limH D_plus D_minus C₁ (canonKLim w) t = limH D_plus D_minus C₁ w t) ∧
    limWp D_plus D_minus C₁ (canonKLim w) = limWp D_plus D_minus C₁ w ∧
    limWm D_plus D_minus C₁ (canonKLim w) = limWm D_plus D_minus C₁ w := by
  have hX : ∀ t : ℤ, limX (canonKLim w) t = limX w t := fun t => unsqFast_sqFast (limX w t)
  have hE' : ∀ t : ℤ, limE (canonKLim w) t = limE w t := fun t => by
    have hsq := hE t; unfold sl2NormSq2 at hsq
    have h1 : |(limE w t).1| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (limE w t).1, sq_nonneg (limE w t).2]
    have h2 : |(limE w t).2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (limE w t).1, sq_nonneg (limE w t).2]
    have h1_lo : -1 ≤ (limE w t).1 := (abs_le.mp h1).1
    have h1_hi : (limE w t).1 ≤ 1 := (abs_le.mp h1).2
    have h2_lo : -1 ≤ (limE w t).2 := (abs_le.mp h2).1
    have h2_hi : (limE w t).2 ≤ 1 := (abs_le.mp h2).2
    exact Prod.ext
      (show max (-1 : ℝ) (min 1 (limE w t).1) = (limE w t).1 by
        rw [min_eq_right h1_hi, max_eq_right h1_lo])
      (show max (-1 : ℝ) (min 1 (limE w t).2) = (limE w t).2 by
        rw [min_eq_right h2_hi, max_eq_right h2_lo])
  have hR' : ∀ t : ℤ, limR (canonKLim w) t = limR w t := fun t => by
    have hr := hR t
    exact show max (-1 : ℝ) (min 1 (limR w t)) = limR w t by
      rw [min_eq_right hr.2.le, max_eq_right (by linarith [hr.1])]
  have hstep : ∀ t : ℤ, limStepLog D_plus D_minus C₁ (canonKLim w) t = limStepLog D_plus D_minus C₁ w t :=
    fun t => by unfold limStepLog; rw [hX t, hE' t]
  have hH : ∀ t : ℤ, limH D_plus D_minus C₁ (canonKLim w) t = limH D_plus D_minus C₁ w t := fun t => by
    induction t using Int.induction_on with
    | zero => simp [limH_zero]
    | succ k ih =>
      have h1 := limH_step D_plus D_minus C₁ (canonKLim w) (k : ℤ)
      have h2 := limH_step D_plus D_minus C₁ w (k : ℤ)
      rw [hstep] at h1; linarith
    | pred k ih =>
      have h1 := limH_step D_plus D_minus C₁ (canonKLim w) (-(k : ℤ) - 1)
      have h2 := limH_step D_plus D_minus C₁ w (-(k : ℤ) - 1)
      rw [hstep, sub_add_cancel] at h1; rw [sub_add_cancel] at h2; linarith
  refine ⟨hX, hE', hR', hH, ?_, ?_⟩
  · unfold limWp; simp_rw [hH]
  · unfold limWm; simp_rw [hH]

lemma tendsto_liftToKLim_of_coupled {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC) :
    ∀ᵐ ω ∂L.ℙ_inf, Tendsto (fun m => liftToKLim h_mult F (ks (L.sub m)) (L.stgLift m ω))
      atTop (𝓝 (canonKLim (L.limRec ω))) := by
  filter_upwards [L.ae_coupled] with ω hω
  rw [tendsto_pi_nhds]; intro t
  have ht := hω.2.2.2.2.2.2 t
  exact ((continuous_sqFast.continuousAt.tendsto.comp ht.1).prodMk_nhds
    (continuous_clampBox.continuousAt.tendsto.comp ht.2.2.2.1)).prodMk_nhds
    (continuous_clampToI1.continuousAt.tendsto.comp ht.2.2.2.2.2)

lemma measurable_interval_integral_squash {α : Type*} [MeasurableSpace α]
    {φ : KLimPath × I1 → ℝ} (hφ : Continuous φ)
    {W : α → ℝ} {Z : α → KLimPath} (hWm : Measurable W) (hZm : Measurable Z) :
    Measurable fun a => ∫ u in Ioo 0 (W a), φ (Z a, squashToI1 u) := by
  have : BorelSpace KLimStep := inferInstance
  have : BorelSpace KLimPath := Pi.borelSpace
  have hS : MeasurableSet { p : α × ℝ | 0 < p.2 ∧ p.2 < W p.1 } :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hWm.comp measurable_fst))
  let F : α → ℝ → ℝ := fun a u => ({ p : α × ℝ | 0 < p.2 ∧ p.2 < W p.1 }).indicator
    (fun p => φ (Z p.1, squashToI1 p.2)) (a, u)
  have heq : (fun a => ∫ u in Ioo 0 (W a), φ (Z a, squashToI1 u)) = fun a => ∫ u, F a u := funext fun a => by
    rw [← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun u => by
      dsimp only [F]
      by_cases hu : 0 < u ∧ u < W a <;> simp [Set.indicator, hu])
  rw [heq]
  have hF_sm : StronglyMeasurable (Function.uncurry F) :=
    ((hφ.measurable.comp ((hZm.comp measurable_fst).prodMk
      (continuous_squashToI1.measurable.comp measurable_snd))).indicator hS).stronglyMeasurable
  exact hF_sm.integral_prod_right.measurable

lemma interval_integral_squash_bounds {φ : KLimPath × I1 → ℝ} (hφ : Continuous φ)
    (hφnn : ∀ z, 0 ≤ φ z) {Mφ : ℝ} (hMφ : ∀ z, ‖φ z‖ ≤ Mφ)
    (z : KLimPath) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (∫ u in Ioo 0 r, φ (z, squashToI1 u)) ∧ (∫ u in Ioo 0 r, φ (z, squashToI1 u)) ≤ Mφ * r := by
  refine ⟨setIntegral_nonneg measurableSet_Ioo fun _ _ => hφnn _, ?_⟩
  have hfin : (volume : Measure ℝ) (Ioo 0 r) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have h1 : (∫ u in Ioo 0 r, φ (z, squashToI1 u)) ≤ ∫ _u in Ioo 0 r, Mφ :=
    setIntegral_mono_on
      ((integrableOn_const hfin.ne).mono' (hφ.comp (continuous_const.prodMk continuous_squashToI1)).aestronglyMeasurable
        (Eventually.of_forall fun u => by simpa using hMφ _))
      (integrableOn_const hfin.ne)
      measurableSet_Ioo fun u _ => le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMφ (z, squashToI1 u))
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hr] at h1
  linarith

lemma interval_integral_squash_le_add {φ : KLimPath × I1 → ℝ} (hφ : Continuous φ)
    (hφnn : ∀ z, 0 ≤ φ z) {Mφ : ℝ} (hMφ : ∀ z, ‖φ z‖ ≤ Mφ) (hMnn : 0 ≤ Mφ)
    (z : KLimPath) (r₁ r₂ : ℝ) :
    (∫ u in Ioo 0 r₁, φ (z, squashToI1 u)) ≤
      (∫ u in Ioo 0 r₂, φ (z, squashToI1 u)) + Mφ * |r₁ - r₂| := by
  have hint : ∀ s : Set ℝ, volume s < ⊤ → IntegrableOn (fun u => φ (z, squashToI1 u)) s volume := fun s hs =>
    ((integrableOn_const hs.ne).mono' (hφ.comp (continuous_const.prodMk continuous_squashToI1)).aestronglyMeasurable
      (Eventually.of_forall fun u => by simpa using hMφ _))
  by_cases hle : r₁ ≤ r₂
  · have h1 := setIntegral_mono_set (hint (Ioo 0 r₂) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
      (Eventually.of_forall fun _ => hφnn _) (Eventually.of_forall (Ioo_subset_Ioo_right hle))
    linarith [mul_nonneg hMnn (abs_nonneg (r₁ - r₂))]
  · push Not at hle
    have hsub : Ioo 0 r₁ ⊆ Ioo 0 r₂ ∪ Ioo r₂ r₁ ∪ {r₂} := fun u hu => by
      rcases lt_trichotomy u r₂ with h | h | h
      · exact Or.inl (Or.inl ⟨hu.1, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨h, hu.2⟩)
    have hdisj1 : Disjoint (Ioo 0 r₂) (Ioo r₂ r₁) := disjoint_left.mpr fun u h1 h2 => not_lt_of_gt h1.2 h2.1
    have hfin1 : volume (Ioo 0 r₂) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have hfin2 : volume (Ioo r₂ r₁) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have hfin3 : volume ({r₂} : Set ℝ) < ⊤ := by simp
    have hfin12 : volume (Ioo 0 r₂ ∪ Ioo r₂ r₁) < ⊤ :=
      lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩)
    have hfin123 : volume (Ioo 0 r₂ ∪ Ioo r₂ r₁ ∪ {r₂}) < ⊤ :=
      lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hfin12, hfin3⟩)
    have h1 := setIntegral_mono_set (hint _ hfin123) (Eventually.of_forall fun _ => hφnn _)
      (Eventually.of_forall hsub)
    have hdisj2 : Disjoint (Ioo 0 r₂ ∪ Ioo r₂ r₁) ({r₂} : Set ℝ) :=
      disjoint_left.mpr fun u h1' h2' => by
        rw [mem_singleton_iff] at h2'; subst h2'
        rcases h1' with h | h <;> exact lt_irrefl _ (by first | exact h.2 | exact h.1)
    rw [setIntegral_union hdisj2 (measurableSet_singleton r₂) (hint _ hfin12) (hint _ hfin3),
      setIntegral_union hdisj1 measurableSet_Ioo (hint _ hfin1) (hint _ hfin2),
      setIntegral_measure_zero _ (by simp : (volume : Measure ℝ) {r₂} = 0), add_zero] at h1
    have h2 : (∫ u in Ioo r₂ r₁, φ (z, squashToI1 u)) ≤ Mφ * (r₁ - r₂) := by
      have hm := setIntegral_mono_on (hint _ hfin2) (integrableOn_const hfin2.ne) measurableSet_Ioo
        fun u _ => le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMφ (z, squashToI1 u))
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hm
      linarith
    rw [abs_of_pos (sub_pos.mpr hle)]
    linarith

lemma tendsto_interval_integral_squash {φ : KLimPath × I1 → ℝ} (hφ : Continuous φ)
    {w_seq : ℕ → KLimPath} {w : KLimPath} {r_seq : ℕ → ℝ} {r : ℝ}
    (hw : Tendsto w_seq atTop (𝓝 w)) (hr : Tendsto r_seq atTop (𝓝 r)) :
    Tendsto (fun m => ∫ u in Ioo 0 (r_seq m), φ (w_seq m, squashToI1 u)) atTop
      (𝓝 (∫ u in Ioo 0 r, φ (w, squashToI1 u))) := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn (f := φ) hφ.continuousOn
  have hM_nn : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ (w, squashToI1 0) (mem_univ _))
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hr 1 zero_lt_one
  let R_top : ℝ := max (r + 2) ((Finset.range (R + 1)).sup' Finset.nonempty_range_add_one r_seq + 1)
  have hr_le : ∀ m, r_seq m ≤ R_top := fun m => by
    by_cases hm : m ≤ R
    · exact ((Finset.le_sup' (s := Finset.range (R + 1)) (f := r_seq)
        (Finset.mem_range.mpr (by omega))).trans (by linarith)).trans (le_max_right _ _)
    · have h1 := hR m (by omega); rw [Real.dist_eq] at h1
      exact (by linarith [(abs_lt.mp h1).2] : r_seq m ≤ r + 2).trans (le_max_left _ _)
  have hR_ge_r : r ≤ R_top := (by linarith : r ≤ r + 2).trans (le_max_left _ _)
  have hrew : ∀ m, (∫ u in Ioo 0 (r_seq m), φ (w_seq m, squashToI1 u)) =
      ∫ u in Ioo 0 R_top, (Ioo 0 (r_seq m)).indicator (fun u => φ (w_seq m, squashToI1 u)) u := fun m => by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right (hr_le m))]
  have hrew0 : (∫ u in Ioo 0 r, φ (w, squashToI1 u)) =
      ∫ u in Ioo 0 R_top, (Ioo 0 r).indicator (fun u => φ (w, squashToI1 u)) u := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hR_ge_r)]
  simp_rw [hrew]; rw [hrew0]
  refine tendsto_integral_of_dominated_convergence (fun _ => Mφ)
    (fun m => ((hφ.comp (continuous_const.prodMk continuous_squashToI1)).measurable.indicator measurableSet_Ioo).aestronglyMeasurable)
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
    (fun m => Eventually.of_forall fun u => by
      by_cases hu : u ∈ Ioo 0 (r_seq m)
      · rw [Set.indicator_of_mem hu]; exact hMφ _ (mem_univ _)
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact hM_nn) ?_
  have hnull : ((volume : Measure ℝ).restrict (Ioo 0 R_top)) {r} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by simp))
  have hae : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioo 0 R_top)), u ≠ r := by
    rw [ae_iff, show { a : ℝ | ¬a ≠ r } = {r} by ext; simp]; exact hnull
  filter_upwards [hae] with u hu_ne
  have hφ_t : Tendsto (fun m => φ (w_seq m, squashToI1 u)) atTop (𝓝 (φ (w, squashToI1 u))) :=
    (hφ.tendsto _).comp (hw.prodMk_nhds tendsto_const_nhds)
  by_cases hu_in : u ∈ Ioo 0 r
  · rw [Set.indicator_of_mem hu_in]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr (r - u) (sub_pos.mpr hu_in.2)
    have hev : ∀ᶠ m in atTop, u ∈ Ioo 0 (r_seq m) :=
      Filter.eventually_atTop.mpr ⟨N, fun m hm => ⟨hu_in.1, by
        have := hN m hm; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]⟩⟩
    exact hφ_t.congr' (hev.mono fun m hm => (Set.indicator_of_mem hm _).symm)
  · rw [Set.indicator_of_notMem hu_in]
    rcases le_or_gt u 0 with hu0 | hu_pos
    · exact tendsto_const_nhds.congr fun m => (Set.indicator_of_notMem (fun (h : u ∈ Ioo 0 (r_seq m)) => not_lt_of_ge hu0 h.1) _).symm
    · have hu_gt : r < u := lt_of_le_of_ne (not_lt.mp fun hlt => hu_in ⟨hu_pos, hlt⟩) hu_ne.symm
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr (u - r) (sub_pos.mpr hu_gt)
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun m hm => by
        have := hN m hm; rw [Real.dist_eq] at this
        exact (Set.indicator_of_notMem (fun (h : u ∈ Ioo 0 (r_seq m)) => by linarith [(abs_lt.mp this).2, h.2]) _).symm⟩)

lemma limWp_limWm_integrable_and_canon {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC) :
    (∀ᵐ w ∂L.μ_K, (∀ t : ℤ, sl2NormSq2 (limE w t) = 1) ∧ (∀ t : ℤ, limR w t ∈ Ioo (0 : ℝ) 1)) ∧
    Integrable (limWp D_plus D_minus L.C₁) L.μ_K ∧
    Integrable (limWm D_plus D_minus L.C₁) L.μ_K := by
  let _ : MeasurableSpace L.Ω_inf := L.mΩ_inf
  have _ : IsProbabilityMeasure L.ℙ_inf := L.isProb_inf
  have _ : IsProbabilityMeasure L.μ_K := L.isProb_K
  have hae : ∀ᵐ w ∂L.μ_K, (∀ t : ℤ, sl2NormSq2 (limE w t) = 1) ∧ (∀ t : ℤ, limR w t ∈ Ioo (0 : ℝ) 1) := by
    rw [L.μ_K_eq]; refine (ae_map_iff L.measurable_limRec.aemeasurable ?_).mpr
      (L.ae_coupled.mono fun ω hω => ⟨hω.2.2.2.1, hω.2.1.1⟩)
    have hEq : { w : KLimPath | (∀ t : ℤ, sl2NormSq2 (limE w t) = 1) ∧ (∀ t : ℤ, limR w t ∈ Ioo (0 : ℝ) 1) } =
        (⋂ t : ℤ, { w : KLimPath | sl2NormSq2 (limE w t) = 1 }) ∩
        (⋂ t : ℤ, (fun w => limR w t) ⁻¹' Ioo (0 : ℝ) 1) := by ext w; simp
    rw [hEq]
    exact (MeasurableSet.iInter fun t => measurableSet_eq_fun
      ((by unfold sl2NormSq2; fun_prop : Continuous sl2NormSq2).measurable.comp (measurable_limE t))
      measurable_const).inter (MeasurableSet.iInter fun t => measurableSet_Ioo.preimage (measurable_limR t))
  have hH1 : Integrable (fun w => limH D_plus D_minus L.C₁ w 1) L.μ_K :=
    ((integrable_const (1 : ℝ)).add L.integrable_H1_sq).mono'
      (measurable_limH D_plus D_minus L.C₁ 1).aestronglyMeasurable (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|limH D_plus D_minus L.C₁ w 1| - 1), sq_abs (limH D_plus D_minus L.C₁ w 1)])
  have hWp : Integrable (limWp D_plus D_minus L.C₁) L.μ_K :=
    ((integrable_const 0).sup hH1).mono' (measurable_limWp D_plus D_minus L.C₁).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        by_cases hbdd : BddBelow (range fun i : ℕ => limH D_plus D_minus L.C₁ w ((i : ℤ) + 1))
        · exact max_le_max_left 0 (by simpa using ciInf_le hbdd 0)
        · unfold limWp; rw [Real.iInf_of_not_bddBelow hbdd, max_self]; exact le_max_left 0 _)
  have hHm1 : Integrable (fun w => limH D_plus D_minus L.C₁ w (-1)) L.μ_K := by
    have heq : (fun w => limH D_plus D_minus L.C₁ w (-1)) = fun w => -limH D_plus D_minus L.C₁ (shiftKLimInv w) 1 :=
      funext fun w => by
        have h1' := limH_iterate D_plus D_minus L.C₁ (shiftKLimInv w) 1 (-1)
        have hinv : shiftKLim (shiftKLimInv w) = w := by funext t; simp [shiftKLim, shiftKLimInv]
        rw [Function.iterate_one, hinv, Nat.cast_one, neg_add_cancel, limH_zero] at h1'; linarith
    rw [heq]; exact (L.shiftInv_mp.integrable_comp_of_integrable hH1).neg
  have hWm : Integrable (limWm D_plus D_minus L.C₁) L.μ_K :=
    ((integrable_const 0).sup hHm1).mono' (measurable_limWm D_plus D_minus L.C₁).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        by_cases hbdd : BddBelow (range fun i : ℕ => limH D_plus D_minus L.C₁ w (-((i : ℤ) + 1)))
        · exact max_le_max_left 0 (by simpa using ciInf_le hbdd 0)
        · unfold limWm; rw [Real.iInf_of_not_bddBelow hbdd, max_self]; exact le_max_left 0 _)
  exact ⟨hae, hWp, hWm⟩

lemma finite_and_integral_prod_restrict_squash {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    {W : KLimPath → ℝ} (hWm : Measurable W) (hWnn : ∀ w, 0 ≤ W w)
    (hWae : ∀ᵐ w ∂L.μ_K, W (canonKLim w) = W w) (hWint : Integrable W L.μ_K)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    let μ_K_c : Measure KLimPath := Measure.map canonKLim L.μ_K
    let emb : KLimPath × ℝ → KLimPath × I1 := fun q => (q.1, squashToI1 q.2)
    let ν : Measure (KLimPath × I1) := ENNReal.ofReal δ₀⁻¹ • Measure.map emb
      ((μ_K_c.prod (volume : Measure ℝ)).restrict { q | 0 < q.2 ∧ q.2 < W q.1 })
    IsFiniteMeasure ν ∧
    ∀ {φ : KLimPath × I1 → ℝ}, Continuous φ →
      (∫ z, φ z ∂ν) = δ₀⁻¹ * ∫ ω, (∫ u in Ioo 0 (W (L.limRec ω)), φ (canonKLim (L.limRec ω), squashToI1 u)) ∂L.ℙ_inf := by
  let _ : MeasurableSpace L.Ω_inf := L.mΩ_inf
  have _ : IsProbabilityMeasure L.ℙ_inf := L.isProb_inf
  have _ : IsProbabilityMeasure L.μ_K := L.isProb_K
  have : BorelSpace KLimStep := inferInstance
  have : BorelSpace KLimPath := Pi.borelSpace
  let μ_K_c : Measure KLimPath := Measure.map canonKLim L.μ_K
  have hμKc_prob : IsProbabilityMeasure μ_K_c :=
    ⟨by rw [Measure.map_apply measurable_canonKLim MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let emb (q : KLimPath × ℝ) : KLimPath × I1 := (q.1, squashToI1 q.2)
  have hemb_m : Measurable emb := measurable_fst.prodMk (continuous_squashToI1.measurable.comp measurable_snd)
  have hSm : MeasurableSet { q : KLimPath × ℝ | 0 < q.2 ∧ q.2 < W q.1 } :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hWm.comp measurable_fst))
  have hraw_fin : Measure.map emb ((μ_K_c.prod (volume : Measure ℝ)).restrict { q | 0 < q.2 ∧ q.2 < W q.1 }) univ < ⊤ := by
    rw [Measure.map_apply hemb_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Measure.prod_apply hSm]
    have hslice : ∀ w, (volume : Measure ℝ) (Prod.mk w ⁻¹' { q | 0 < q.2 ∧ q.2 < W q.1 }) = ENNReal.ofReal (W w) :=
      fun w => by rw [show Prod.mk w ⁻¹' { q : KLimPath × ℝ | 0 < q.2 ∧ q.2 < W q.1 } = Ioo 0 (W w) by ext u; simp,
        Real.volume_Ioo, sub_zero]
    simp_rw [hslice]
    rw [lintegral_map (f := fun x => ENNReal.ofReal (W x)) (ENNReal.measurable_ofReal.comp hWm) measurable_canonKLim,
      lintegral_congr_ae (hWae.mono fun w hw => congrArg ENNReal.ofReal hw),
      ← ofReal_integral_eq_lintegral_ofReal hWint (Eventually.of_forall hWnn)]
    exact ENNReal.ofReal_lt_top
  have hfin : IsFiniteMeasure (ENNReal.ofReal δ₀⁻¹ • Measure.map emb
      ((μ_K_c.prod (volume : Measure ℝ)).restrict { q | 0 < q.2 ∧ q.2 < W q.1 })) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hraw_fin⟩
  refine ⟨hfin, fun {φ} hφ => ?_⟩
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn (f := φ) hφ.continuousOn
  have : IsFiniteMeasure (Measure.map emb ((μ_K_c.prod (volume : Measure ℝ)).restrict { q | 0 < q.2 ∧ q.2 < W q.1 })) := ⟨hraw_fin⟩
  have hmap_int : Integrable φ (Measure.map emb ((μ_K_c.prod (volume : Measure ℝ)).restrict { q | 0 < q.2 ∧ q.2 < W q.1 })) :=
    (integrable_const Mφ).mono' hφ.aestronglyMeasurable (Eventually.of_forall fun z => hMφ z (mem_univ _))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hδ₀.le), smul_eq_mul,
    integral_map hemb_m.aemeasurable hφ.aestronglyMeasurable]
  congr 1
  have hind_int : Integrable (({ q : KLimPath × ℝ | 0 < q.2 ∧ q.2 < W q.1 }).indicator (fun q => φ (emb q)))
      (μ_K_c.prod (volume : Measure ℝ)) :=
    (integrable_indicator_iff hSm).mpr ((integrable_map_measure hφ.aestronglyMeasurable hemb_m.aemeasurable).mp hmap_int)
  rw [← integral_indicator hSm, integral_prod _ hind_int]
  have hinner : ∀ w : KLimPath,
      (∫ u, ({ q : KLimPath × ℝ | 0 < q.2 ∧ q.2 < W q.1 }).indicator (fun q => φ (emb q)) (w, u)) =
      ∫ u in Ioo 0 (W w), φ (w, squashToI1 u) := fun w => by
    rw [← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun u => by
      by_cases hu : 0 < u ∧ u < W w <;> simp [Set.indicator, emb, hu])
  simp_rw [hinner]
  have houter_m : Measurable fun a : KLimPath => ∫ u in Ioo 0 (W a), φ (a, squashToI1 u) := by
    simpa only [id_eq] using measurable_interval_integral_squash hφ hWm measurable_id
  rw [show μ_K_c = Measure.map (canonKLim ∘ L.limRec) L.ℙ_inf by
      rw [← Measure.map_map measurable_canonKLim L.measurable_limRec, ← L.μ_K_eq],
    integral_map (measurable_canonKLim.comp L.measurable_limRec).aemeasurable houter_m.aestronglyMeasurable]
  refine integral_congr_ae ?_
  have hae_W : ∀ᵐ ω ∂L.ℙ_inf, W (canonKLim (L.limRec ω)) = W (L.limRec ω) := by
    rw [L.μ_K_eq] at hWae; exact ae_of_ae_map L.measurable_limRec.aemeasurable hWae
  filter_upwards [hae_W] with ω hWω; dsimp only [Function.comp_apply]; rw [hWω]

end SmallParameterStandardMap.TwoPeak.R18
