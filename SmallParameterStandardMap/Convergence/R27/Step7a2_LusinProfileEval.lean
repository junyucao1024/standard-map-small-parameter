module

public import SmallParameterStandardMap.Convergence.R27.Step7a1_GridDomination

@[expose] public section

/-!
# R27 Step 7a2 (`R26` Lusin Compact Profile Evaluation & Uniform-Continuity Transfer)

Combines 2D shear domination (`Step7a1`), `ae_simultaneous_stable_invariance` (`Step6b`),
`tv_bound_with_uv` (`Step6b5b`), and Lusin's theorem on `borelProfileCode γ` (`Step6b2`) to prove:
1. `tendsto_prob_eval_close_of_codeDist`: uniform-continuity transfer (`whnf`-safe) from
   `codeDist (P_δ w) (Q_δ w) → 0` in probability to `|F_prof (P_δ w) (T w) - F_prof (Q_δ w) (T w)| → 0`.
2. `exists_compact_profile_eval_row` and `exists_compact_profile_eval_col`: single compact
   `K_prof ⊆ CrossingCode × ℝ` on which `borelProfileCode γ` is continuous and both the
   shifted-grid and recentered-base evaluations lie in `K_prof` with probability `> 1 - η`.
-/

namespace SmallParameterStandardMap.R27.Step7

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2
  SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.R27.Step5 SmallParameterStandardMap.R27.Step6

/-! ## 1. Uniform-continuity transfer (`whnf`-safe) -/

/-- **Uniform-continuity transfer (`whnf`-safe):**
Given `P_δ, Q_δ` with `codeDist (P_δ w) (Q_δ w) → 0` in probability and a function `F_prof` such that
for every `η > 0` there is a compact `K` on which `F_prof` is continuous with both `(P_δ, T)` and
`(Q_δ, T)` lying in `K` with probability `> 1 - η`, proves `|F_prof (P_δ w) (T w) - F_prof (Q_δ w) (T w)| → 0`
in probability. -/
theorem tendsto_prob_eval_close_of_codeDist {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) [∀ δ, IsProbabilityMeasure (μ δ)]
    (P Q : ℝ → Ω → CrossingCode) (T : ℝ → Ω → ℝ)
    (F_prof : CrossingCode → ℝ → ℝ)
    (hdist : ∀ ε > 0, Tendsto (fun δ => (μ δ { w | ε ≤ codeDist (P δ w) (Q δ w) }).toReal) (𝓝[>] 0) (𝓝 0))
    (hcomp : ∀ η > 0, ∃ K : Set (CrossingCode × ℝ), IsCompact K ∧
      ContinuousOn (fun p : CrossingCode × ℝ => F_prof p.1 p.2) K ∧
      (∀ᶠ δ in 𝓝[>] 0, (μ δ { w | (P δ w, T δ w) ∉ K }).toReal < η) ∧
      (∀ᶠ δ in 𝓝[>] 0, (μ δ { w | (Q δ w, T δ w) ∉ K }).toReal < η)) :
    ∀ ε > 0, Tendsto (fun δ => (μ δ { w | ε ≤ |F_prof (P δ w) (T δ w) - F_prof (Q δ w) (T δ w)| }).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨K, hK_comp, hK_cont, hP_ev, hQ_ev⟩ := hcomp (η / 3) (by linarith)
  let e : (CrossingCode × ℝ) ≃ₜ (CodeMetric × ℝ) := codeMetricHomeo.symm.prodCongr (Homeomorph.refl ℝ)
  let K' : Set (CodeMetric × ℝ) := e '' K
  have hK'_comp : IsCompact K' := hK_comp.image e.continuous
  have hF'_cont : ContinuousOn (fun p : CodeMetric × ℝ => F_prof (e.symm p).1 (e.symm p).2) K' := by
    refine hK_cont.comp e.symm.continuous.continuousOn ?_
    intro x hx; rcases hx with ⟨y, hy, rfl⟩; simpa using hy
  have huc : UniformContinuousOn (fun p : CodeMetric × ℝ => F_prof (e.symm p).1 (e.symm p).2) K' :=
    hK'_comp.uniformContinuousOn_of_continuous hF'_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r, hr_pos, hr_uc⟩ := huc ε hε
  filter_upwards [hP_ev, hQ_ev, (hdist r hr_pos).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 3))]
    with δ hPδ hQδ hDδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hsub : { w | ε ≤ |F_prof (P δ w) (T δ w) - F_prof (Q δ w) (T δ w)| } ⊆
      { w | (P δ w, T δ w) ∉ K } ∪ { w | (Q δ w, T δ w) ∉ K } ∪ { w | r ≤ codeDist (P δ w) (Q δ w) } := by
    intro w hw; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hnot
    rcases hnot with ⟨⟨hPK, hQK⟩, hdist_lt⟩
    have hp1 : e (P δ w, T δ w) ∈ K' := ⟨(P δ w, T δ w), hPK, rfl⟩
    have hp2 : e (Q δ w, T δ w) ∈ K' := ⟨(Q δ w, T δ w), hQK, rfl⟩
    have hd : dist (e (P δ w, T δ w)) (e (Q δ w, T δ w)) < r := by
      rw [Prod.dist_eq]
      exact max_lt (by change codeDist (P δ w) (Q δ w) < r; exact hdist_lt) (by simpa [e] using hr_pos)
    have hlt := hr_uc _ hp1 _ hp2 hd
    simp only [Homeomorph.symm_apply_apply, Real.dist_eq] at hlt
    simp only [Set.mem_ofPred_eq] at hw
    linarith
  have hle := (measure_mono (μ := μ δ) hsub).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  have htr := ENNReal.toReal_mono (by finiteness) hle
  rw [ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  linarith

/-! ## 2. Compact Lusin evaluation for `borelProfileCode` on the shifted grid -/

/-- Generic Lusin compact-evaluation engine for `borelProfileCode γ` driven by
2D shear domination + `ae` recentering invariance (`R26` L195–198). -/
lemma exists_compact_profile_eval_core
    {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂)
    {Ω_uv : Type*} [MeasurableSpace Ω_uv] {ν_uv : Measure Ω_uv} [IsProbabilityMeasure ν_uv]
    {A B_sz : ℕ} {u : Ω_uv → Fin A → ℝ} {v : Ω_uv → Fin B_sz → ℝ}
    (S : TranslatedGridSampling B.P_H ν_uv B.κ₁ B.κ₂ B.P_row.Part B.P_col.Part u v)
    (i_idx : Fin A) (j_idx : Fin B_sz)
    (S_code : ℝ → H × (ℝ × α₁) × (ℝ × α₂) → CrossingCode)
    (hS_m : ∀ δ, Measurable (S_code δ))
    (μ_sec : Measure CrossingCode) [IsProbabilityMeasure μ_sec]
    (hS_law : ∀ δ, 0 < δ → B.μ_base.map (S_code δ) = μ_sec)
    (F_rec : CrossingCode → ℝ → CrossingCode)
    (hF_rec_m : Measurable (fun p : CrossingCode × ℝ => F_rec p.1 p.2))
    (F_prof : CrossingCode → ℝ → ℝ)
    (hF_prof_m : Measurable (fun p : CrossingCode × ℝ => F_prof p.1 p.2))
    (hsec_inv : ∀ᵐ t₁ ∂(volume : Measure ℝ), μ_sec.map (fun c => F_rec c t₁) = μ_sec)
    (α_fn : H × (ℝ × α₁) × (ℝ × α₂) → ℝ) (hα_m : Measurable α_fn)
    (t₁_fn : ℝ → Ω_uv → ℝ) (t₂_fn : Ω_uv → ℝ)
    (ht₁_m : Measurable (fun p : ℝ × Ω_uv => t₁_fn p.1 p.2)) (ht₂_m : Measurable t₂_fn)
    (R₂ C_base : ℝ) (hR₂_pos : 0 < R₂) (hC_pos : 0 < C_base)
    (R₁_of : ℝ → ℝ) (hR₁_pos : ∀ K, 0 < K → 0 < R₁_of K)
    (hdom2D : ∀ K > 0, ∀ c, |c| ≤ K → ∀ E : Set (ℝ × ℝ), MeasurableSet E →
      ν_uv { ω | (t₁_fn c ω, t₂_fn ω) ∈ E } ≤
        ENNReal.ofReal C_base *
          ((volume.restrict (Icc (-(R₁_of K)) (R₁_of K))).prod (volume.restrict (Icc (-R₂) R₂))) E) :
    ∀ η > 0, ∃ K_prof : Set (CrossingCode × ℝ), IsCompact K_prof ∧
      ContinuousOn (fun p : CrossingCode × ℝ => F_prof p.1 p.2) K_prof ∧
      (∀ᶠ δ in 𝓝[>] 0, (S.μ_samp δ { w |
        (S_code δ (w.1.1, (w.2.2.2.1 i_idx, w.2.2.2.2 j_idx)), t₂_fn w.1.2) ∉ K_prof }).toReal < η) ∧
      (∀ᶠ δ in 𝓝[>] 0, (S.μ_samp δ { w |
        (F_rec (S_code δ (w.1.1, (w.2.1, w.2.2.1)))
          (t₁_fn (α_fn (w.1.1, (w.2.1, w.2.2.1))) w.1.2), t₂_fn w.1.2) ∉ K_prof }).toReal < η) := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  have := S.prob_samp
  intro η hη
  obtain ⟨K_nat, hK_nat⟩ := eventually_atTop.mp
    ((tendsto_measure_gt_nat B.μ_base hα_m).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 3)))
  let K : ℝ := max 1 (K_nat : ℝ)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R₁ : ℝ := R₁_of K
  have hR₁_p : 0 < R₁ := hR₁_pos K hK_pos
  let ν₂ : Measure ℝ := unifIooMeasure (-R₂) R₂
  have : IsProbabilityMeasure ν₂ := isProbabilityMeasure_unifIoo_symm hR₂_pos
  let μ_ref : Measure (CrossingCode × ℝ) := μ_sec.prod ν₂
  let C_dom : ℝ := C_base * (2 * R₁) * (2 * R₂)
  have hCdom_pos : 0 < C_dom := by dsimp [C_dom]; positivity
  have hε_pos : 0 < η / (3 * C_dom) := by positivity
  obtain ⟨K_prof, _, hK_comp, hK_meas_enn, hK_cont⟩ := exists_compact_continuousOn_of_measurable
    (μ := μ_ref) (f := fun p : CrossingCode × ℝ => F_prof p.1 p.2)
    hF_prof_m (A := Set.univ) MeasurableSet.univ
    (ε := ENNReal.ofReal (η / (3 * C_dom))) (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hK_meas : (μ_ref K_profᶜ).toReal < η / (3 * C_dom) := by
    rw [show Set.univ \ K_prof = K_profᶜ by ext; simp] at hK_meas_enn
    have htr := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hK_meas_enn
    rwa [ENNReal.toReal_ofReal hε_pos.le] at htr
  have hK_closed : MeasurableSet K_prof := hK_comp.isClosed.measurableSet
  have hvol_le_ν₂ : ∀ s : Set ℝ, MeasurableSet s →
      volume.restrict (Icc (-R₂) R₂) s ≤ ENNReal.ofReal (2 * R₂) * ν₂ s := fun s _ => by
    dsimp only [ν₂]
    rw [unifIooMeasure_of_lt (by linarith : -R₂ < R₂), Measure.smul_apply, smul_eq_mul,
      show R₂ - -R₂ = 2 * R₂ by ring, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul,
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hCdom_lt : C_dom * (μ_ref K_profᶜ).toReal < η / 3 := by
    have h1 := mul_lt_mul_of_pos_left hK_meas hCdom_pos
    have h2 : C_dom * (η / (3 * C_dom)) = η / 3 := by field_simp
    linarith
  refine ⟨K_prof, hK_comp, hK_cont, ?_, ?_⟩
  · -- Part 1: `(S_code δ (shifted), t₂) ∉ K_prof` via `tv_bound_with_uv` + `hdom2D` at `c = 0`
    filter_upwards [(S.tendsto_tvErr.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually
        (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 3)), self_mem_nhdsWithin] with δ htv_lt hδ
    let g_sh : (H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv → CrossingCode × ℝ := fun p => (S_code δ p.1, t₂_fn p.2)
    have hg_m : Measurable g_sh := ((hS_m δ).comp measurable_fst).prodMk (ht₂_m.comp measurable_snd)
    have htv := B.tv_bound_with_uv S δ i_idx j_idx (hg_m hK_closed.compl)
    have h1 : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 i_idx, w.2.2.2.2 j_idx)), w.1.2)) (g_sh ⁻¹' K_profᶜ) =
        S.μ_samp δ { w | (S_code δ (w.1.1, (w.2.2.2.1 i_idx, w.2.2.2.2 j_idx)), t₂_fn w.1.2) ∉ K_prof } := by
      rw [Measure.map_apply (R26SamplingBridge.measurable_projShiftUV i_idx j_idx) (hg_m hK_closed.compl)]; rfl
    have h2 : (B.μ_base.prod ν_uv) (g_sh ⁻¹' K_profᶜ) ≤ ENNReal.ofReal C_dom * μ_ref K_profᶜ := by
      rw [← Measure.map_apply hg_m hK_closed.compl,
        show g_sh = Prod.map (S_code δ) t₂_fn from rfl,
        ← Measure.map_prod_map _ _ (hS_m δ) ht₂_m, hS_law δ hδ,
        Measure.prod_apply hK_closed.compl, Measure.prod_apply hK_closed.compl,
        ← lintegral_const_mul _ (measurable_measure_prodMk_left hK_closed.compl)]
      refine lintegral_mono fun c => ?_
      have hsc_m : MeasurableSet (Prod.mk c ⁻¹' K_profᶜ) := measurable_prodMk_left hK_closed.compl
      rw [Measure.map_apply ht₂_m hsc_m]
      have hsub : t₂_fn ⁻¹' (Prod.mk c ⁻¹' K_profᶜ) ⊆
          { ω | (t₁_fn 0 ω, t₂_fn ω) ∈ Set.univ ×ˢ (Prod.mk c ⁻¹' K_profᶜ) } := fun ω hω => ⟨trivial, hω⟩
      calc ν_uv (t₂_fn ⁻¹' (Prod.mk c ⁻¹' K_profᶜ))
          ≤ ν_uv { ω | (t₁_fn 0 ω, t₂_fn ω) ∈ Set.univ ×ˢ (Prod.mk c ⁻¹' K_profᶜ) } := measure_mono hsub
        _ ≤ ENNReal.ofReal C_base *
              ((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂)))
                (Set.univ ×ˢ (Prod.mk c ⁻¹' K_profᶜ)) :=
            hdom2D K hK_pos 0 (by simp [hK_pos.le]) _ (MeasurableSet.univ.prod hsc_m)
        _ = ENNReal.ofReal (C_base * (2 * R₁)) * volume.restrict (Icc (-R₂) R₂) (Prod.mk c ⁻¹' K_profᶜ) := by
            rw [Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc, ← mul_assoc,
              ← ENNReal.ofReal_mul hC_pos.le, show R₁ - -R₁ = 2 * R₁ by ring]
        _ ≤ ENNReal.ofReal (C_base * (2 * R₁)) * (ENNReal.ofReal (2 * R₂) * ν₂ (Prod.mk c ⁻¹' K_profᶜ)) :=
            mul_le_mul_right (hvol_le_ν₂ _ hsc_m) _
        _ = ENNReal.ofReal C_dom * ν₂ (Prod.mk c ⁻¹' K_profᶜ) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h2r : ((B.μ_base.prod ν_uv) (g_sh ⁻¹' K_profᶜ)).toReal ≤ C_dom * (μ_ref K_profᶜ).toReal := by
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCdom_pos.le] at htr
    rw [h1] at htv
    have hle_tv := (le_abs_self _).trans htv
    linarith
  · -- Part 2: `(F_rec (S_code δ z) (t₁(α, ω)), t₂(ω)) ∉ K_prof` via `hdom2D` + `hsec_inv`
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    let BadAll : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv) :=
      { p | (F_rec (S_code δ p.1) (t₁_fn (α_fn p.1) p.2), t₂_fn p.2) ∉ K_prof }
    let BadK : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv) :=
      { p | |α_fn p.1| ≤ K ∧ (F_rec (S_code δ p.1) (t₁_fn (α_fn p.1) p.2), t₂_fn p.2) ∉ K_prof }
    have hBadAll_m : MeasurableSet BadAll :=
      ((hF_rec_m.comp
        (((hS_m δ).comp measurable_fst).prodMk (ht₁_m.comp ((hα_m.comp measurable_fst).prodMk measurable_snd)))).prodMk
        (ht₂_m.comp measurable_snd)) hK_closed.compl
    have hBadK_m : MeasurableSet BadK :=
      ((measurableSet_le (continuous_abs.measurable.comp (hα_m.comp measurable_fst)) measurable_const).inter hBadAll_m)
    have hbase_eq : S.μ_samp δ { w | (F_rec (S_code δ (w.1.1, (w.2.1, w.2.2.1)))
          (t₁_fn (α_fn (w.1.1, (w.2.1, w.2.2.1))) w.1.2), t₂_fn w.1.2) ∉ K_prof } =
        (B.μ_base.prod ν_uv) BadAll := by
      rw [← B.base_marginal_prod_eq S δ, Measure.map_apply R26SamplingBridge.measurable_projBaseUV hBadAll_m]; rfl
    rw [hbase_eq]
    have hsub : BadAll ⊆ ({ z : H × (ℝ × α₁) × (ℝ × α₂) | (K_nat : ℝ) < |α_fn z| } ×ˢ Set.univ) ∪ BadK := by
      intro p hp
      by_cases hle : |α_fn p.1| ≤ K
      · exact Or.inr ⟨hle, hp⟩
      · left; exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hle), trivial⟩
    have hBadK_le : (B.μ_base.prod ν_uv) BadK ≤ ENNReal.ofReal C_dom * μ_ref K_profᶜ := by
      rw [Measure.prod_apply hBadK_m]
      let g_zt : (H × (ℝ × α₁) × (ℝ × α₂)) → ℝ × ℝ → ℝ≥0∞ := fun z t =>
        K_profᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (F_rec (S_code δ z) t.1, t.2)
      have hg_m : Measurable (Function.uncurry g_zt) :=
        (measurable_const.indicator hK_closed.compl).comp
          ((hF_rec_m.comp
            (((hS_m δ).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd))
      have hsec_le : ∀ z, ν_uv (Prod.mk z ⁻¹' BadK) ≤
          ENNReal.ofReal C_base * ∫⁻ t, g_zt z t ∂((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂))) := fun z => by
        by_cases hz : |α_fn z| ≤ K
        · let E_z : Set (ℝ × ℝ) := { t | (F_rec (S_code δ z) t.1, t.2) ∉ K_prof }
          have hEz_m : MeasurableSet E_z :=
            ((hF_rec_m.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
              hK_closed.compl
          have hsub_z : Prod.mk z ⁻¹' BadK ⊆ { ω | (t₁_fn (α_fn z) ω, t₂_fn ω) ∈ E_z } := fun ω hω => hω.2
          have hl : ((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂))) E_z =
              ∫⁻ t, g_zt z t ∂((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂))) := by
            rw [← lintegral_indicator_one hEz_m]
            refine lintegral_congr fun t => ?_
            by_cases ht : (F_rec (S_code δ z) t.1, t.2) ∈ K_prof <;> simp [g_zt, E_z, ht]
          rw [← hl]
          exact (measure_mono hsub_z).trans (hdom2D K hK_pos (α_fn z) hz E_z hEz_m)
        · have hemp : Prod.mk z ⁻¹' BadK = ∅ := by ext ω; simp [BadK, hz]
          rw [hemp, measure_empty]; exact bot_le
      have hg_left : Measurable (fun t : ℝ × ℝ => ∫⁻ z, g_zt z t ∂B.μ_base) := hg_m.lintegral_prod_left'
      calc ∫⁻ z, ν_uv (Prod.mk z ⁻¹' BadK) ∂B.μ_base
          ≤ ∫⁻ z, ENNReal.ofReal C_base *
              ∫⁻ t, g_zt z t ∂((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂))) ∂B.μ_base :=
            lintegral_mono hsec_le
        _ = ENNReal.ofReal C_base *
              ∫⁻ z, ∫⁻ t, g_zt z t ∂((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂))) ∂B.μ_base :=
            lintegral_const_mul _ (hg_m.lintegral_prod_right')
        _ = ENNReal.ofReal C_base *
              ∫⁻ t, ∫⁻ z, g_zt z t ∂B.μ_base ∂((volume.restrict (Icc (-R₁) R₁)).prod (volume.restrict (Icc (-R₂) R₂))) := by
            rw [lintegral_lintegral_swap hg_m.aemeasurable]
        _ = ENNReal.ofReal C_base *
              ∫⁻ t₁ in Icc (-R₁) R₁, ∫⁻ t₂ in Icc (-R₂) R₂,
                ∫⁻ z, g_zt z (t₁, t₂) ∂B.μ_base := by
            rw [lintegral_prod _ hg_left.aemeasurable]
        _ = ENNReal.ofReal C_base *
              ∫⁻ t₁ in Icc (-R₁) R₁, (μ_sec.prod (volume.restrict (Icc (-R₂) R₂))) K_profᶜ := by
            congr 1
            refine setLIntegral_congr_fun_ae measurableSet_Icc ?_
            filter_upwards [hsec_inv] with t₁ ht₁ _
            have hrec_m : Measurable (fun c : CrossingCode => F_rec c t₁) :=
              hF_rec_m.comp (measurable_id.prodMk measurable_const)
            have hinner_eq : ∀ t₂ : ℝ, ∫⁻ z, g_zt z (t₁, t₂) ∂B.μ_base =
                μ_sec { c | (c, t₂) ∈ K_profᶜ } := fun t₂ => by
              have hst_m : MeasurableSet { c : CrossingCode | (c, t₂) ∈ K_profᶜ } :=
                (measurable_id.prodMk measurable_const) hK_closed.compl
              rw [← ht₁, ← hS_law δ hδ, Measure.map_map hrec_m (hS_m δ),
                Measure.map_apply (hrec_m.comp (hS_m δ)) hst_m,
                ← lintegral_indicator_one ((hrec_m.comp (hS_m δ)) hst_m)]
              refine lintegral_congr fun z => ?_
              by_cases hz : (F_rec (S_code δ z) t₁, t₂) ∈ K_prof <;> simp [g_zt, Set.mem_compl_iff, hz]
            simp_rw [hinner_eq]
            exact (Measure.prod_apply_symm hK_closed.compl).symm
        _ = ENNReal.ofReal (C_base * (2 * R₁)) *
              (μ_sec.prod (volume.restrict (Icc (-R₂) R₂))) K_profᶜ := by
            rw [setLIntegral_const, Real.volume_Icc, show R₁ - -R₁ = 2 * R₁ by ring,
              mul_comm ((μ_sec.prod _) _), ← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le]
        _ ≤ ENNReal.ofReal C_dom * μ_ref K_profᶜ := by
            rw [Measure.prod_apply hK_closed.compl, Measure.prod_apply hK_closed.compl,
              ← lintegral_const_mul _ (measurable_measure_prodMk_left hK_closed.compl),
              ← lintegral_const_mul _ (measurable_measure_prodMk_left hK_closed.compl)]
            refine lintegral_mono fun c => ?_
            calc ENNReal.ofReal (C_base * (2 * R₁)) *
                  volume.restrict (Icc (-R₂) R₂) (Prod.mk c ⁻¹' K_profᶜ)
                ≤ ENNReal.ofReal (C_base * (2 * R₁)) *
                    (ENNReal.ofReal (2 * R₂) * ν₂ (Prod.mk c ⁻¹' K_profᶜ)) :=
                  mul_le_mul_right (hvol_le_ν₂ _ (measurable_prodMk_left hK_closed.compl)) _
              _ = ENNReal.ofReal C_dom * ν₂ (Prod.mk c ⁻¹' K_profᶜ) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hle_all := (measure_mono (μ := B.μ_base.prod ν_uv) hsub).trans (measure_union_le _ _)
    have htr := ENNReal.toReal_mono (by finiteness) hle_all
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.prod_prod, measure_univ, mul_one] at htr
    have hBadK_r : ((B.μ_base.prod ν_uv) BadK).toReal ≤ C_dom * (μ_ref K_profᶜ).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hBadK_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCdom_pos.le] at h1
    linarith [hK_nat K_nat le_rfl]

private lemma ae_map_fst_inv_of_pair_inv {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × X)) (F : X → ℝ → X) (hF : Measurable (fun p : X × ℝ => F p.1 p.2))
    (hinv : ∀ᵐ t ∂(volume : Measure ℝ), μ.map (fun p => (F p.1 t, F p.2 t)) = μ) :
    ∀ᵐ t ∂(volume : Measure ℝ), (μ.map Prod.fst).map (fun c => F c t) = μ.map Prod.fst := by
  filter_upwards [hinv] with t ht
  have hrec_m : Measurable (fun c : X => F c t) := hF.comp (measurable_id.prodMk measurable_const)
  have hpair_m : Measurable (fun p : X × X => (F p.1 t, F p.2 t)) :=
    (hrec_m.comp measurable_fst).prodMk (hrec_m.comp measurable_snd)
  rw [Measure.map_map hrec_m measurable_fst]
  calc μ.map (fun p => F p.1 t)
      = (μ.map (fun p => (F p.1 t, F p.2 t))).map Prod.fst := by
        rw [Measure.map_map measurable_fst hpair_m]; rfl
    _ = μ.map Prod.fst := by rw [ht]

private lemma ae_map_snd_inv_of_pair_inv {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × X)) (F : X → ℝ → X) (hF : Measurable (fun p : X × ℝ => F p.1 p.2))
    (hinv : ∀ᵐ t ∂(volume : Measure ℝ), μ.map (fun p => (F p.1 t, F p.2 t)) = μ) :
    ∀ᵐ t ∂(volume : Measure ℝ), (μ.map Prod.snd).map (fun c => F c t) = μ.map Prod.snd := by
  filter_upwards [hinv] with t ht
  have hrec_m : Measurable (fun c : X => F c t) := hF.comp (measurable_id.prodMk measurable_const)
  have hpair_m : Measurable (fun p : X × X => (F p.1 t, F p.2 t)) :=
    (hrec_m.comp measurable_fst).prodMk (hrec_m.comp measurable_snd)
  rw [Measure.map_map hrec_m measurable_snd]
  calc μ.map (fun p => F p.2 t)
      = (μ.map (fun p => (F p.1 t, F p.2 t))).map Prod.snd := by
        rw [Measure.map_map measurable_snd hpair_m]; rfl
    _ = μ.map Prod.snd := by rw [ht]

/-- **Row-side compact Lusin evaluation (`R26` L195–198):**
Produces a single compact `K_prof` on which `borelProfileCode γ` is continuous, such that
eventually as `δ ↓ 0`, BOTH `(R_i(δ), v_j - b)` AND `(S_{b + α u_i} X_sec(δ), v_j - b)`
lie in `K_prof` with probability `> 1 - η`. -/
lemma exists_compact_profile_eval_row {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) (hR23 : RegularProfilesProp)
    [StandardBorelSpace α₁] [Nonempty α₁] [StandardBorelSpace α₂] [Nonempty α₂]
    {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M)
    (S : TranslatedGridSampling B.P_H (unif4Measure M) B.κ₁ B.κ₂ B.P_row.Part B.P_col.Part
      (gridShiftU q h M) (gridShiftV q h M))
    (i j : Fin (q + 2)) :
    ∀ η > 0, ∃ K_prof : Set (CrossingCode × ℝ), IsCompact K_prof ∧
      ContinuousOn (fun p : CrossingCode × ℝ => borelProfileCode γ p.1 p.2) K_prof ∧
      (∀ᶠ δ in 𝓝[>] 0, (S.μ_samp δ { w |
        ((toLastGeOneSection ((B.evalRow (w.2.2.2.1 i.succ).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode,
          gridShiftV q h M w.1.2 j.succ - gridShiftV q h M w.1.2 0) ∉ K_prof }).toReal < η) ∧
      (∀ᶠ δ in 𝓝[>] 0, (S.μ_samp δ { w |
        (borelRecenterCode γ
            (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
            (gridShiftV q h M w.1.2 0 +
              borelAlpha γ (B.evalRow w.2.1.2 w.2.2.1.1).encode
                (B.P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1) (B.P_row.k_dot (w.1.1, w.2.1)) *
                gridShiftU q h M w.1.2 i.succ),
          gridShiftV q h M w.1.2 j.succ - gridShiftV q h M w.1.2 0) ∉ K_prof }).toReal < η) := by
  have := B.prob_pair; have := isProbabilityMeasure_unif4Measure hM
  have : IsProbabilityMeasure B.μ_sec₁ :=
    ⟨by rw [R26SamplingBridge.μ_sec₁, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsec_inv : ∀ᵐ t₁ ∂(volume : Measure ℝ), B.μ_sec₁.map (fun c => borelRecenterCode γ c t₁) = B.μ_sec₁ :=
    ae_map_fst_inv_of_pair_inv B.μ_pair (borelRecenterCode γ) (measurable_borelRecenterCode γ)
      (B.ae_simultaneous_stable_invariance hR23)
  exact exists_compact_profile_eval_core B S i.succ 0
    (fun δ z => (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode)
    B.measurable_secHeightShift_row B.μ_sec₁
    (fun δ hδ => by
      rw [R26SamplingBridge.μ_sec₁, ← B.μ_pair_eq_heightShift δ hδ, Measure.map_map measurable_fst
        ((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ))]; rfl)
    (borelRecenterCode γ) (measurable_borelRecenterCode γ)
    (borelProfileCode γ) (measurable_borelProfileCode γ)
    hsec_inv
    (fun z => borelAlpha γ (B.evalRow z.2.1.2 z.2.2.1).encode
      (B.P_row.Γ_dot (z.1, z.2.1) z.2.2.1) (B.P_row.k_dot (z.1, z.2.1)))
    ((measurable_borelAlpha γ).comp (B.measurable_baseRow.prodMk
      ((B.measurable_row_Γ_dot.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
       (B.P_row.meas_k_dot.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))))
    (fun c ω => gridShiftV q h M ω 0 + c * gridShiftU q h M ω i.succ)
    (fun ω => gridShiftV q h M ω j.succ - gridShiftV q h M ω 0)
    ((((measurable_pi_apply 0).comp (measurable_gridShiftV q h M)).comp measurable_snd).add
      (measurable_fst.mul (((measurable_pi_apply i.succ).comp (measurable_gridShiftU q h M)).comp measurable_snd)))
    (((measurable_pi_apply j.succ).comp (measurable_gridShiftV q h M)).sub
      ((measurable_pi_apply 0).comp (measurable_gridShiftV q h M)))
    (M + ((q + 1 : ℕ) : ℝ) * h + 1) (4 * M)⁻¹ (by positivity) (by positivity)
    (fun K => 1 + K * gridShiftBound q h M)
    (fun K hK => by have := gridShiftBound_pos (q := q) hh hM; positivity)
    (fun K hK c hc E hE => unif4_shear_dom_row hh hM hK i j hc hE)

/-- **Column-side compact Lusin evaluation (`R26` L195–198):**
Produces a single compact `K_prof` on which `borelProfileCode γ` is continuous, such that
eventually as `δ ↓ 0`, BOTH `(C_j(δ), u_i - a)` AND `(S_{a + v_j} Z_sec(δ), u_i - a)`
lie in `K_prof` with probability `> 1 - η`. -/
lemma exists_compact_profile_eval_col {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) (hR23 : RegularProfilesProp)
    [StandardBorelSpace α₁] [Nonempty α₁] [StandardBorelSpace α₂] [Nonempty α₂]
    {q : ℕ} {h M : ℝ} (hh : 0 < h) (hM : 0 < M)
    (S : TranslatedGridSampling B.P_H (unif4Measure M) B.κ₁ B.κ₂ B.P_row.Part B.P_col.Part
      (gridShiftU q h M) (gridShiftV q h M))
    (i j : Fin (q + 2)) :
    ∀ η > 0, ∃ K_prof : Set (CrossingCode × ℝ), IsCompact K_prof ∧
      ContinuousOn (fun p : CrossingCode × ℝ => borelProfileCode γ p.1 p.2) K_prof ∧
      (∀ᶠ δ in 𝓝[>] 0, (S.μ_samp δ { w |
        ((toLastGeOneSection ((B.evalCol (w.2.2.2.2 j.succ).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode,
          gridShiftU q h M w.1.2 i.succ - gridShiftU q h M w.1.2 0) ∉ K_prof }).toReal < η) ∧
      (∀ᶠ δ in 𝓝[>] 0, (S.μ_samp δ { w |
        (borelRecenterCode γ
            (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
            (gridShiftU q h M w.1.2 0 + gridShiftV q h M w.1.2 j.succ),
          gridShiftU q h M w.1.2 i.succ - gridShiftU q h M w.1.2 0) ∉ K_prof }).toReal < η) := by
  have := B.prob_pair; have := isProbabilityMeasure_unif4Measure hM
  have : IsProbabilityMeasure B.μ_sec₂ :=
    ⟨by rw [R26SamplingBridge.μ_sec₂, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsec_inv : ∀ᵐ t₁ ∂(volume : Measure ℝ), B.μ_sec₂.map (fun c => borelRecenterCode γ c t₁) = B.μ_sec₂ :=
    ae_map_snd_inv_of_pair_inv B.μ_pair (borelRecenterCode γ) (measurable_borelRecenterCode γ)
      (B.ae_simultaneous_stable_invariance hR23)
  exact exists_compact_profile_eval_core B S 0 j.succ
    (fun δ z => (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode)
    B.measurable_secHeightShift_col B.μ_sec₂
    (fun δ hδ => by
      rw [R26SamplingBridge.μ_sec₂, ← B.μ_pair_eq_heightShift δ hδ, Measure.map_map measurable_snd
        ((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ))]; rfl)
    (borelRecenterCode γ) (measurable_borelRecenterCode γ)
    (borelProfileCode γ) (measurable_borelProfileCode γ)
    hsec_inv
    (fun _ => (1 : ℝ)) measurable_const
    (fun _ ω => gridShiftU q h M ω 0 + gridShiftV q h M ω j.succ)
    (fun ω => gridShiftU q h M ω i.succ - gridShiftU q h M ω 0)
    ((((measurable_pi_apply 0).comp (measurable_gridShiftU q h M)).comp measurable_snd).add
      (((measurable_pi_apply j.succ).comp (measurable_gridShiftV q h M)).comp measurable_snd))
    (((measurable_pi_apply i.succ).comp (measurable_gridShiftU q h M)).sub
      ((measurable_pi_apply 0).comp (measurable_gridShiftU q h M)))
    (M + ((q + 1 : ℕ) : ℝ) * h + 1) (4 * M)⁻¹ (by positivity) (by positivity)
    (fun _ => 1 + 1 * gridShiftBound q h M)
    (fun _ _ => by have := gridShiftBound_pos (q := q) hh hM; positivity)
    (fun _ _ _ _ E hE => unif4_shear_dom_col hh hM i j hE)

end SmallParameterStandardMap.R27.Step7
