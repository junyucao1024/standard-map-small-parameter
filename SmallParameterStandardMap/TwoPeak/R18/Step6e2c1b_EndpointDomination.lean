module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c1a_EndpointDomHelper
public import SmallParameterStandardMap.TwoPeak.NestedCoupling

@[expose] public section

/-!
# `R18` Step 6e2c1b: Coupled Selection Limits & Endpoint Domination (`R04`, `R07`, `R12`)

Given any positive-mass sequence of selected subsets `Sel n` of `highPairMeas` along a
width-convergent subsequence `(sub', J_seq)` on a `CoupledLimitingLift`, extracts via
`NestedCoupling.exists_subseq_ae_coupled_restoration` a `CoupledSelectionLimit` carrying:
1. Full-stage conditional restoration `stg m` preserving the normalized selection measure `normSelMeas`;
2. Simultaneous a.s. convergence of both left and right endpoint lifted trajectories `(w_L, u_L)`,
   `(w_R, u_R)` and an arbitrary compact auxiliary record `z_aux : Ω_s → K_aux`;
3. Exact product-measure domination of `(w_L, u_L)` by `δ₀⁻¹ • ((canonKLim_* μ_K) × vol)|_{0 < u < limWp}`
   and of `(w_R, u_R)` by `δ₀⁻¹ • ((canonKLim_* μ_K) × vol)|_{0 < u < limWm}`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-- Normalized selection probability measure on `LiftState Torus × ℝ`. -/
noncomputable def normSelMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (J : ℝ) (Sel : Set (LiftState Torus × ℝ)) :
    Measure (LiftState Torus × ℝ) :=
  (highPairMeas SL J Sel)⁻¹ • (highPairMeas SL J).restrict Sel

lemma highPairMeas_le_pairMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (J : ℝ) :
    highPairMeas SL J ≤ pairMeas SL := by
  unfold highPairMeas pairMeas
  refine Measure.restrict_mono ?_ le_rfl
  exact fun _ h => h.1

private lemma tendsto_finset_inf' {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ r ∈ s, Tendsto (fun m => f m r) atTop (𝓝 (g r))) :
    Tendsto (fun m => s.inf' hs (fun r => f m r)) atTop (𝓝 (s.inf' hs g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    simp_rw [Finset.inf'_cons ht]
    exact (hf i (Finset.mem_cons_self i t)).min (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

private lemma tendsto_finset_sup' {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ r ∈ s, Tendsto (fun m => f m r) atTop (𝓝 (g r))) :
    Tendsto (fun m => s.sup' hs (fun r => f m r)) atTop (𝓝 (s.sup' hs g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf i (Finset.mem_cons_self i t)).max (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

private lemma pairWidthFwd_le_max_zero_H1 (H : ℤ → ℝ) (J : ℝ) :
    pairWidthFwd H J ≤ max 0 (H 1) := by
  refine max_le (le_max_left 0 _) ?_
  by_cases hbdd : BddAbove (range fun i : ℕ =>
      min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
        (fun r => H ((r + 1 : ℕ) : ℤ))) (H ((i + 1 : ℕ) : ℤ) - J))
  · refine ciSup_le fun i => ((min_le_left _ _).trans ?_).trans (le_max_right 0 _)
    exact Finset.inf'_le (f := fun r : ℕ => H ((r + 1 : ℕ) : ℤ)) (Finset.mem_range.mpr (Nat.succ_pos i))
  · rw [Real.iSup_of_not_bddAbove hbdd]; exact le_max_left 0 _

private lemma pairWidthBwd_le_max_zero_Hm1 (H : ℤ → ℝ) (J : ℝ) :
    pairWidthBwd H J ≤ max 0 (H (-1)) := by
  refine max_le (le_max_left 0 _) ?_
  by_cases hbdd : BddAbove (range fun i : ℕ =>
      min ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one
        (fun r => H (-((r + 1 : ℕ) : ℤ)))) (H (-((i + 1 : ℕ) : ℤ)) - J))
  · refine ciSup_le fun i => ((min_le_left _ _).trans ?_).trans (le_max_right 0 _)
    exact Finset.inf'_le (f := fun r : ℕ => H (-((r + 1 : ℕ) : ℤ))) (Finset.mem_range.mpr (Nat.succ_pos i))
  · rw [Real.iSup_of_not_bddAbove hbdd]; exact le_max_left 0 _

private lemma isFiniteMeasure_prod_restrict_width {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {W : α → ℝ} (hWm : Measurable W)
    (hWnn : ∀ x, 0 ≤ W x) (hWint : Integrable W μ) :
    IsFiniteMeasure ((μ.prod (volume : Measure ℝ)).restrict { p | 0 < p.2 ∧ p.2 < W p.1 }) := ⟨by
  have hSm : MeasurableSet { p : α × ℝ | 0 < p.2 ∧ p.2 < W p.1 } :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (hWm.comp measurable_fst))
  rw [Measure.restrict_apply_univ, Measure.prod_apply hSm]
  have hsl : ∀ x, (volume : Measure ℝ) (Prod.mk x ⁻¹' { p | 0 < p.2 ∧ p.2 < W p.1 }) = ENNReal.ofReal (W x) :=
    fun x => by rw [show Prod.mk x ⁻¹' { p : α × ℝ | 0 < p.2 ∧ p.2 < W p.1 } = Ioo 0 (W x) by ext u; simp,
      Real.volume_Ioo, sub_zero]
  simp_rw [hsl]; rw [← ofReal_integral_eq_lintegral_ofReal hWint (Eventually.of_forall hWnn)]
  exact ENNReal.ofReal_lt_top⟩

private lemma integrable_of_nonneg_le_max_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hfm : Measurable f) (hfnn : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ max 0 (g x)) (hg_sq : Integrable (fun x => (g x) ^ 2) μ) :
    Integrable f μ :=
  ((integrable_const (1 : ℝ)).add hg_sq).mono' hfm.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnn x)]; dsimp only [Pi.add_apply]
    have hsq : (max 0 (g x)) ^ 2 ≤ (g x) ^ 2 := by
      rcases le_total 0 (g x) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
    have h1 := hle x; nlinarith [sq_nonneg (max 0 (g x) - 1)])

private lemma integral_stage_prod_restrict_squash {d_plus d_minus h_mult b : ℝ → ℝ}
    {C : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC) (q : ℕ)
    {W : LiftState Torus → ℝ} (hWm : Measurable W) (hWnn : ∀ x, 0 ≤ W x) (hWint : Integrable W (L.SL q).ν)
    {φ : KLimPath × I1 → ℝ} (hφ : Continuous φ) :
    (∫ p, φ (liftToKLim h_mult F (ks (L.sub q)) p.1, squashToI1 p.2)
      ∂(((L.SL q).ν.prod (volume : Measure ℝ)).restrict { p | 0 < p.2 ∧ p.2 < W p.1 })) =
      ∫ ω, (∫ u in Ioo 0 (W (L.stgLift q ω)),
        φ (liftToKLim h_mult F (ks (L.sub q)) (L.stgLift q ω), squashToI1 u)) ∂L.ℙ_inf := by
  let _ : MeasurableSpace L.Ω_inf := L.mΩ_inf
  have _ : IsProbabilityMeasure L.ℙ_inf := L.isProb_inf
  have _ : IsProbabilityMeasure (L.SL q).ν := (L.SL q).isProb
  have : BorelSpace KLimStep := inferInstance
  have : BorelSpace KLimPath := Pi.borelSpace
  let S : Set (LiftState Torus × ℝ) := { p | 0 < p.2 ∧ p.2 < W p.1 }
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (hWm.comp measurable_fst))
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn (f := φ) hφ.continuousOn
  have : IsFiniteMeasure (((L.SL q).ν.prod (volume : Measure ℝ)).restrict S) :=
    isFiniteMeasure_prod_restrict_width hWm hWnn hWint
  have hind_int : Integrable (S.indicator fun p => φ (liftToKLim h_mult F (ks (L.sub q)) p.1, squashToI1 p.2))
      ((L.SL q).ν.prod (volume : Measure ℝ)) :=
    (integrable_indicator_iff hSm).mpr <| (integrable_const Mφ).mono'
      (hφ.measurable.comp (((measurable_liftToKLim h_mult F (ks (L.sub q))).comp measurable_fst).prodMk
        (continuous_squashToI1.measurable.comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p => hMφ _ (mem_univ _))
  rw [← integral_indicator hSm, integral_prod _ hind_int]
  have hinner : ∀ x : LiftState Torus,
      (∫ u, S.indicator (fun p => φ (liftToKLim h_mult F (ks (L.sub q)) p.1, squashToI1 p.2)) (x, u)) =
      ∫ u in Ioo 0 (W x), φ (liftToKLim h_mult F (ks (L.sub q)) x, squashToI1 u) := fun x => by
    rw [← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun u => by
      by_cases hu : 0 < u ∧ u < W x <;> simp [Set.indicator, S, hu])
  simp_rw [hinner]
  have houter_m := measurable_interval_integral_squash hφ hWm (measurable_liftToKLim h_mult F (ks (L.sub q)))
  rw [← (L.stgLift_mp q).map_eq, integral_map (L.measurable_stgLift q).aemeasurable houter_m.aestronglyMeasurable]

private lemma integral_normSel_le_of_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {Sel : Set (LiftState Torus × ℝ)} (hSel_mass : ENNReal.ofReal δ₀ ≤ highPairMeas SL J Sel)
    {ν_dom : Measure (LiftState Torus × ℝ)} [IsFiniteMeasure ν_dom]
    (hdom : highPairMeas SL J ≤ ν_dom)
    {f : LiftState Torus × ℝ → ℝ} (hfm : Measurable f) (hfnn : ∀ p, 0 ≤ f p)
    {M : ℝ} (hfb : ∀ p, ‖f p‖ ≤ M) :
    (∫ p, f p ∂(normSelMeas SL J Sel)) ≤ δ₀⁻¹ * ∫ p, f p ∂ν_dom := by
  have hSel_ne_top : highPairMeas SL J Sel ≠ ⊤ :=
    (lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (hdom univ)) (measure_lt_top ν_dom univ)).ne
  have hinv_le : ((highPairMeas SL J Sel)⁻¹).toReal ≤ δ₀⁻¹ := by
    rw [ENNReal.toReal_inv]
    exact inv_anti₀ hδ₀ ((ENNReal.ofReal_le_iff_le_toReal hSel_ne_top).mp hSel_mass)
  have h1 : Integrable f ν_dom := (integrable_const M).mono' hfm.aestronglyMeasurable (Eventually.of_forall hfb)
  have h3 : (∫ p, f p ∂((highPairMeas SL J).restrict Sel)) ≤ ∫ p, f p ∂ν_dom :=
    integral_mono_measure (Measure.restrict_le_self.trans hdom) (Eventually.of_forall hfnn) h1
  rw [normSelMeas, integral_smul_measure, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left h3 ENNReal.toReal_nonneg).trans
    (mul_le_mul_of_nonneg_right hinv_le (integral_nonneg hfnn))

private lemma tendsto_wK_lim_fwd (D_plus D_minus C₁ : ℝ) (w : KLimPath) :
    Tendsto (fun K : ℕ => max 0 ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
      (fun r => limH D_plus D_minus C₁ w ((r + 1 : ℕ) : ℤ)))) atTop
      (𝓝 (limWp D_plus D_minus C₁ w)) := by
  have hdec : Antitone (fun K : ℕ => (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
      (fun r => limH D_plus D_minus C₁ w ((r + 1 : ℕ) : ℤ))) := fun K₁ K₂ hle =>
    Finset.le_inf' Finset.nonempty_range_add_one _ fun r hr =>
      Finset.inf'_le (f := fun r : ℕ => limH D_plus D_minus C₁ w ((r + 1 : ℕ) : ℤ))
        (Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega))
  by_cases hbdd : BddBelow (range fun i : ℕ => limH D_plus D_minus C₁ w ((i : ℤ) + 1))
  · have hbdd' : BddBelow (range fun K : ℕ => (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun r => limH D_plus D_minus C₁ w ((r + 1 : ℕ) : ℤ))) := by
      obtain ⟨b, hb⟩ := hbdd; refine ⟨b, ?_⟩; rintro _ ⟨K, rfl⟩
      exact Finset.le_inf' _ _ fun r _ => by simpa [Nat.cast_add, Nat.cast_one] using hb ⟨r, rfl⟩
    have hinf_eq : (⨅ K : ℕ, (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun r => limH D_plus D_minus C₁ w ((r + 1 : ℕ) : ℤ))) =
        ⨅ i : ℕ, limH D_plus D_minus C₁ w ((i : ℤ) + 1) := le_antisymm
      (le_ciInf fun i => (ciInf_le hbdd' i).trans
        ((Finset.inf'_le (f := fun r : ℕ => limH D_plus D_minus C₁ w ((r + 1 : ℕ) : ℤ))
          (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans_eq (by push_cast; rfl)))
      (le_ciInf fun K => Finset.le_inf' _ _ fun r _ => by simpa [Nat.cast_add, Nat.cast_one] using ciInf_le hbdd r)
    have ht := tendsto_atTop_ciInf hdec hbdd'; rw [hinf_eq] at ht
    exact (continuous_const.max continuous_id).continuousAt.tendsto.comp ht
  · have hlim0 : limWp D_plus D_minus C₁ w = 0 := by unfold limWp; rw [Real.iInf_of_not_bddBelow hbdd, max_self]
    rw [hlim0]
    have hneg : ∃ i : ℕ, limH D_plus D_minus C₁ w ((i : ℤ) + 1) ≤ 0 := by
      by_contra hall; push Not at hall; exact hbdd ⟨0, by rintro _ ⟨i, rfl⟩; exact (hall i).le⟩
    obtain ⟨i₀, hi₀⟩ := hneg
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop i₀).mono fun K hK => (max_eq_left ?_).symm)
    exact (Finset.inf'_le (f := fun r : ℕ => limH D_plus D_minus C₁ w ((r + 1 : ℕ) : ℤ))
      (Finset.mem_range.mpr (by omega : i₀ < K + 1))).trans (by simpa [Nat.cast_add, Nat.cast_one] using hi₀)

private lemma pushforward_dom_unsquash {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {μ_K_c : Measure KLimPath} [IsProbabilityMeasure μ_K_c]
    {W : KLimPath → ℝ} (hWm : Measurable W) {δ₀ : ℝ}
    {rec : Ω → KLimPath × I1} (hrec_m : Measurable rec)
    (hdom : Measure.map rec ℙ ≤ ENNReal.ofReal δ₀⁻¹ •
      Measure.map (fun q : KLimPath × ℝ => (q.1, squashToI1 q.2))
        ((μ_K_c.prod (volume : Measure ℝ)).restrict { q | 0 < q.2 ∧ q.2 < W q.1 })) :
    Measure.map (fun ω => ((rec ω).1, unsquashReal ((rec ω).2 : ℝ))) ℙ ≤
      ENNReal.ofReal δ₀⁻¹ • ((μ_K_c.prod (volume : Measure ℝ)).restrict { q | 0 < q.2 ∧ q.2 < W q.1 }) ∧
    (∀ᵐ ω ∂ℙ, |((rec ω).2 : ℝ)| < 1 ∧ 0 < unsquashReal ((rec ω).2 : ℝ) ∧
      unsquashReal ((rec ω).2 : ℝ) < W (rec ω).1) := by
  let emb (q : KLimPath × ℝ) : KLimPath × I1 := (q.1, squashToI1 q.2)
  let unemb (z : KLimPath × I1) : KLimPath × ℝ := (z.1, unsquashReal (z.2 : ℝ))
  have hemb_m : Measurable emb := measurable_fst.prodMk (continuous_squashToI1.measurable.comp measurable_snd)
  have hunemb_m : Measurable unemb :=
    measurable_fst.prodMk (measurable_unsquashReal.comp (measurable_subtypeVal.comp measurable_snd))
  have hcomp : unemb ∘ emb = id := funext fun q => Prod.ext rfl (unsquashReal_squashToI1 q.2)
  have hpush : Measure.map (fun ω => unemb (rec ω)) ℙ ≤
      ENNReal.ofReal δ₀⁻¹ • ((μ_K_c.prod (volume : Measure ℝ)).restrict { q | 0 < q.2 ∧ q.2 < W q.1 }) := by
    have hmap_le : Measure.map unemb (Measure.map rec ℙ) ≤ Measure.map unemb (ENNReal.ofReal δ₀⁻¹ •
        Measure.map emb ((μ_K_c.prod (volume : Measure ℝ)).restrict { q | 0 < q.2 ∧ q.2 < W q.1 })) :=
      Measure.le_iff.mpr fun A hA => by
        rw [Measure.map_apply hunemb_m hA, Measure.map_apply hunemb_m hA]; exact hdom _
    rw [Measure.map_map hunemb_m hrec_m] at hmap_le
    refine hmap_le.trans_eq ?_
    ext A hA
    rw [Measure.map_apply hunemb_m hA, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply hemb_m (hA.preimage hunemb_m)]
    congr 2; ext q; simp [emb, unemb, unsquashReal_squashToI1]
  refine ⟨hpush, ?_⟩
  let Bad : Set (KLimPath × I1) := { z | ¬(|(z.2 : ℝ)| < 1 ∧ 0 < unsquashReal (z.2 : ℝ) ∧ unsquashReal (z.2 : ℝ) < W z.1) }
  have hBad_m : MeasurableSet Bad := MeasurableSet.compl <|
    (measurableSet_lt (measurable_subtypeVal.comp measurable_snd).abs measurable_const).inter <|
    (measurableSet_lt measurable_const (measurable_unsquashReal.comp (measurable_subtypeVal.comp measurable_snd))).inter
      (measurableSet_lt (measurable_unsquashReal.comp (measurable_subtypeVal.comp measurable_snd))
        (hWm.comp measurable_fst))
  have hpre_empty : emb ⁻¹' Bad ∩ { q | 0 < q.2 ∧ q.2 < W q.1 } = ∅ := by
    ext q; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hbad hq1 hq2; exact hbad ⟨abs_squashToI1_lt_one q.2, by simpa [emb, unsquashReal_squashToI1] using hq1,
      by simpa [emb, unsquashReal_squashToI1] using hq2⟩
  have hzero : Measure.map rec ℙ Bad = 0 := nonpos_iff_eq_zero.mp <| (hdom Bad).trans_eq <| by
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hemb_m hBad_m,
      Measure.restrict_apply (hBad_m.preimage hemb_m), hpre_empty, measure_empty, mul_zero]
  rw [Measure.map_apply hrec_m hBad_m] at hzero
  rw [ae_iff]; exact hzero

/-- Coupled positive-mass selection limit with simultaneous left/right endpoint domination and
compact auxiliary record convergence (`R04`, `R07`, `R12`). -/
structure CoupledSelectionLimit {d_plus d_minus : ℝ → ℝ} (h_mult b : ℝ → ℝ) (C : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (ks : ℕ → ℝ)
    (D_plus D_minus ℓ : ℝ) (hC : 0 < C)
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (sub' : ℕ → ℕ) (J_seq : ℕ → ℝ) (Sel : ℕ → Set (LiftState Torus × ℝ)) (δ₀ : ℝ)
    (K_aux : Type*) [MetricSpace K_aux] [CompactSpace K_aux] [MeasurableSpace K_aux] [BorelSpace K_aux]
    (auxRec : ℕ → LiftState Torus × ℝ → K_aux) where
  sub_s : ℕ → ℕ
  strictMono_sub_s : StrictMono sub_s
  Ω_s : Type
  mΩ_s : MeasurableSpace Ω_s
  ℙ_s : Measure Ω_s
  isProb_s : IsProbabilityMeasure ℙ_s
  stg : ℕ → Ω_s → LiftState Torus × ℝ
  measurable_stg : ∀ m, Measurable (stg m)
  stg_mp : ∀ m, MeasurePreserving (stg m) ℙ_s
    (normSelMeas (L.SL (sub' (sub_s m))) (J_seq (sub_s m)) (Sel (sub_s m)))
  w_L : Ω_s → KLimPath
  u_L : Ω_s → ℝ
  w_R : Ω_s → KLimPath
  u_R : Ω_s → ℝ
  z_aux : Ω_s → K_aux
  measurable_w_L : Measurable w_L
  measurable_u_L : Measurable u_L
  measurable_w_R : Measurable w_R
  measurable_u_R : Measurable u_R
  measurable_z_aux : Measurable z_aux
  ae_tendsto : ∀ᵐ ω ∂ℙ_s,
    Tendsto (fun m => liftToKLim h_mult F (ks (L.sub (sub' (sub_s m)))) (stg m ω).1) atTop (𝓝 (w_L ω)) ∧
    Tendsto (fun m => (stg m ω).2) atTop (𝓝 (u_L ω)) ∧
    Tendsto (fun m => liftToKLim h_mult F (ks (L.sub (sub' (sub_s m))))
      (toRightEnd (L.SL (sub' (sub_s m))) (stg m ω)).1) atTop (𝓝 (w_R ω)) ∧
    Tendsto (fun m => (toRightEnd (L.SL (sub' (sub_s m))) (stg m ω)).2) atTop (𝓝 (u_R ω)) ∧
    Tendsto (fun m => auxRec (sub_s m) (stg m ω)) atTop (𝓝 (z_aux ω)) ∧
    0 < u_L ω ∧ u_L ω < limWp D_plus D_minus L.C₁ (w_L ω) ∧
    0 < u_R ω ∧ u_R ω < limWm D_plus D_minus L.C₁ (w_R ω)
  left_dom : Measure.map (fun ω => (w_L ω, u_L ω)) ℙ_s ≤
    ENNReal.ofReal δ₀⁻¹ • (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
      { q | 0 < q.2 ∧ q.2 < limWp D_plus D_minus L.C₁ q.1 })
  right_dom : Measure.map (fun ω => (w_R ω, u_R ω)) ℙ_s ≤
    ENNReal.ofReal δ₀⁻¹ • (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
      { q | 0 < q.2 ∧ q.2 < limWm D_plus D_minus L.C₁ q.1 })
  weak_lim : ∀ φ : (KLimPath × I1) × (KLimPath × I1) × K_aux → ℝ, Continuous φ →
    Tendsto (fun m => ∫ p, φ ((liftToKLim h_mult F (ks (L.sub (sub' (sub_s m)))) p.1, squashToI1 p.2),
      (liftToKLim h_mult F (ks (L.sub (sub' (sub_s m)))) (toRightEnd (L.SL (sub' (sub_s m))) p).1,
        squashToI1 (toRightEnd (L.SL (sub' (sub_s m))) p).2),
      auxRec (sub_s m) p) ∂(normSelMeas (L.SL (sub' (sub_s m))) (J_seq (sub_s m)) (Sel (sub_s m))))
      atTop (𝓝 (∫ ω, φ ((w_L ω, squashToI1 (u_L ω)), (w_R ω, squashToI1 (u_R ω)), z_aux ω) ∂ℙ_s))

/-- Existence of a `CoupledSelectionLimit` for any positive-mass selection sequence along a
width-convergent subsequence `(sub', J_seq)`. -/
theorem exists_coupledSelectionLimit {d_plus d_minus h_mult b : ℝ → ℝ}
    {C : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    {sub' : ℕ → ℕ} (hsub'_mono : StrictMono sub')
    {J_seq : ℕ → ℝ} (hJ_pos : ∀ n, 0 < J_seq n) (hJ_top : Tendsto J_seq atTop atTop)
    (hwidth_L1 : Tendsto (fun n =>
      ∫ ω, |pairWidthBwd ((L.SL (sub' n)).H (L.stgLift (sub' n) ω)) (J_seq n) -
        limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf) atTop (𝓝 0))
    {Sel : ℕ → Set (LiftState Torus × ℝ)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hSel_mass : ∀ n, ENNReal.ofReal δ₀ ≤ highPairMeas (L.SL (sub' n)) (J_seq n) (Sel n))
    (K_aux : Type*) [MetricSpace K_aux] [CompactSpace K_aux] [Nonempty K_aux]
    [MeasurableSpace K_aux] [BorelSpace K_aux]
    (auxRec : ℕ → LiftState Torus × ℝ → K_aux) (haux_meas : ∀ n, Measurable (auxRec n)) :
    Nonempty (CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel δ₀ K_aux auxRec) := by
  let _ : MeasurableSpace L.Ω_inf := L.mΩ_inf
  have _ : IsProbabilityMeasure L.ℙ_inf := L.isProb_inf
  have _ : IsProbabilityMeasure L.μ_K := L.isProb_K
  have _ : ∀ m, IsProbabilityMeasure (L.SL m).ν := fun m => (L.SL m).isProb
  have : SecondCountableTopology KLimStep := inferInstance
  have : BorelSpace KLimStep := inferInstance
  have : BorelSpace KLimPath := Pi.borelSpace
  have hprob_sel : ∀ n, IsProbabilityMeasure (normSelMeas (L.SL (sub' n)) (J_seq n) (Sel n)) := fun n => ⟨by
    have hpos : 0 < highPairMeas (L.SL (sub' n)) (J_seq n) (Sel n) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ₀) (hSel_mass n)
    have hfin : highPairMeas (L.SL (sub' n)) (J_seq n) (Sel n) < ⊤ :=
      lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (highPairMeas_le_pairMeas (L.SL (sub' n)) (J_seq n) univ))
        (pairMeas_univ_lt_top (L.SL (sub' n)))
    rw [normSelMeas, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos.ne' hfin.ne]⟩
  let K_tot := (KLimPath × I1) × (KLimPath × I1) × K_aux
  have : BorelSpace K_tot := inferInstance
  let recTot (n : ℕ) (p : LiftState Torus × ℝ) : K_tot :=
    ((liftToKLim h_mult F (ks (L.sub (sub' n))) p.1, squashToI1 p.2),
     (liftToKLim h_mult F (ks (L.sub (sub' n))) (toRightEnd (L.SL (sub' n)) p).1,
       squashToI1 (toRightEnd (L.SL (sub' n)) p).2),
     auxRec n p)
  have hrecTot_m : ∀ n, Measurable (recTot n) := fun n =>
    (((measurable_liftToKLim h_mult F (ks (L.sub (sub' n)))).comp measurable_fst).prodMk
      (continuous_squashToI1.measurable.comp measurable_snd)).prodMk
    ((((measurable_liftToKLim h_mult F (ks (L.sub (sub' n)))).comp
        (measurable_fst.comp (measurable_toRightEnd (L.SL (sub' n))))).prodMk
      (continuous_squashToI1.measurable.comp
        (measurable_snd.comp (measurable_toRightEnd (L.SL (sub' n)))))).prodMk (haux_meas n))
  obtain ⟨sub_s, Ω_s, mΩ_s, ℙ_s, hsub_s_mono, hℙ_s_prob, stg, limTot,
      hstg_m, hlimTot_m, hstg_mp, hae_tot, hweak_tot⟩ :=
    exists_subseq_ae_coupled_restoration K_tot (fun _ => LiftState Torus × ℝ)
      (fun n => normSelMeas (L.SL (sub' n)) (J_seq n) (Sel n)) recTot hrecTot_m
  let _ : MeasurableSpace Ω_s := mΩ_s
  have _ : IsProbabilityMeasure ℙ_s := hℙ_s_prob
  have hΩs_ne : Nonempty Ω_s := by
    by_contra h; rw [not_nonempty_iff] at h
    have := measure_univ (μ := ℙ_s); rw [eq_empty_of_isEmpty univ, measure_empty] at this; exact zero_ne_one this
  obtain ⟨hae_canon_K, hWp_int, hWm_int⟩ := limWp_limWm_integrable_and_canon L
  have hWp_ae : ∀ᵐ w ∂L.μ_K, limWp D_plus D_minus L.C₁ (canonKLim w) = limWp D_plus D_minus L.C₁ w :=
    hae_canon_K.mono fun w hw => (canonKLim_preserves D_plus D_minus L.C₁ hw.1 hw.2).2.2.2.2.1
  have hWm_ae : ∀ᵐ w ∂L.μ_K, limWm D_plus D_minus L.C₁ (canonKLim w) = limWm D_plus D_minus L.C₁ w :=
    hae_canon_K.mono fun w hw => (canonKLim_preserves D_plus D_minus L.C₁ hw.1 hw.2).2.2.2.2.2
  have hlimRec_mp : MeasurePreserving L.limRec L.ℙ_inf L.μ_K := ⟨L.measurable_limRec, L.μ_K_eq.symm⟩
  obtain ⟨hνL_fin, hνL_int⟩ := finite_and_integral_prod_restrict_squash L
    (measurable_limWp D_plus D_minus L.C₁) (fun _ => le_max_left 0 _) hWp_ae hWp_int hδ₀
  obtain ⟨hνR_fin, hνR_int⟩ := finite_and_integral_prod_restrict_squash L
    (measurable_limWm D_plus D_minus L.C₁) (fun _ => le_max_left 0 _) hWm_ae hWm_int hδ₀
  have hH1_lim_int : Integrable (fun ω => max 0 (limH D_plus D_minus L.C₁ (L.limRec ω) 1)) L.ℙ_inf :=
    hlimRec_mp.integrable_comp_of_integrable <| integrable_of_nonneg_le_max_sq
      (measurable_const.max (measurable_limH D_plus D_minus L.C₁ 1)) (fun _ => le_max_left 0 _)
      (fun _ => le_rfl) L.integrable_H1_sq
  have hleft_dom_I1 : Measure.map (fun ω => (limTot ω).1) ℙ_s ≤
      ENNReal.ofReal δ₀⁻¹ • Measure.map (fun q : KLimPath × ℝ => (q.1, squashToI1 q.2))
        (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
          { q | 0 < q.2 ∧ q.2 < limWp D_plus D_minus L.C₁ q.1 }) := by
    have : IsProbabilityMeasure (Measure.map (fun ω => (limTot ω).1) ℙ_s) :=
      ⟨by rw [Measure.map_apply hlimTot_m.fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine measure_le_of_integral_cont_le fun φ hφ hφnn => ?_
    obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn (f := φ) hφ.continuousOn
    have hMnn : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ ((limTot (Classical.choice hΩs_ne)).1) (mem_univ _))
    have hweak_L : Tendsto (fun m => ∫ p, φ (recTot (sub_s m) p).1
        ∂(normSelMeas (L.SL (sub' (sub_s m))) (J_seq (sub_s m)) (Sel (sub_s m)))) atTop
        (𝓝 (∫ z, φ z ∂(Measure.map (fun ω => (limTot ω).1) ℙ_s))) := by
      rw [integral_map hlimTot_m.fst.aemeasurable hφ.aestronglyMeasurable]
      exact hweak_tot (fun t => φ t.1) (hφ.comp continuous_fst)
    have hfwd_ae : ∀ᵐ ω ∂L.ℙ_inf, ∀ (K : ℕ) (hK : 1 ≤ K), ∀ᶠ m in atTop,
        pairWidthFwd ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω)) (J_seq (sub_s m)) ≤
          max 0 ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr (by omega))
            (fun r => (L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) ((r + 1 : ℕ) : ℤ))) := by
      filter_upwards [L.ae_coupled] with ω hω K hK
      let hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      have hsup_t := tendsto_finset_sup' hne
        (fun m r => (L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) ((r + 1 : ℕ) : ℤ))
        (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ))
        fun r _ => (hω.2.2.2.2.2.2 ((r + 1 : ℕ) : ℤ)).2.2.2.2.1.comp (hsub'_mono.comp hsub_s_mono).tendsto_atTop
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsup_t 1 zero_lt_one
      let B := (Finset.range K).sup' hne (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ)) + 2
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((hJ_top.comp hsub_s_mono.tendsto_atTop).eventually_gt_atTop B)
      refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun m hm => ?_⟩
      have h1 := pairWidthFwd_le_finWindow_add ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω))
        (J_seq (sub_s m)) K hK
      have h2 := hN₁ m ((le_max_left _ _).trans hm); rw [Real.dist_eq] at h2
      have h3 : B < J_seq (sub_s m) := hN₂ m ((le_max_right _ _).trans hm)
      have hnot : ¬ (J_seq (sub_s m) < (Finset.range K).sup' hne
          (fun r => (L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) ((r + 1 : ℕ) : ℤ))) := by
        dsimp only [B] at h3; linarith [(abs_lt.mp h2).2]
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot, add_zero] at h1; exact h1
    have hle_K : ∀ K : ℕ, (∫ z, φ z ∂(Measure.map (fun ω => (limTot ω).1) ℙ_s)) ≤
        δ₀⁻¹ * ∫ ω, (∫ u in Ioo 0 (max 0 ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
          (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ)))),
          φ (canonKLim (L.limRec ω), squashToI1 u)) ∂L.ℙ_inf := fun K => by
      let g_m (m : ℕ) (ω : L.Ω_inf) : ℝ :=
        ∫ u in Ioo 0 (pairWidthFwd ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω)) (J_seq (sub_s m))),
          φ (liftToKLim h_mult F (ks (L.sub (sub' (sub_s m)))) (L.stgLift (sub' (sub_s m)) ω), squashToI1 u)
      let wK_stg (m : ℕ) (ω : L.Ω_inf) : ℝ :=
        max 0 ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
          (fun r => (L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) ((r + 1 : ℕ) : ℤ)))
      let h_m (m : ℕ) (ω : L.Ω_inf) : ℝ :=
        ∫ u in Ioo 0 (wK_stg m ω),
          φ (liftToKLim h_mult F (ks (L.sub (sub' (sub_s m)))) (L.stgLift (sub' (sub_s m)) ω), squashToI1 u)
      let e_m (m : ℕ) (ω : L.Ω_inf) : ℝ := max 0 (g_m m ω - h_m m ω)
      let h_inf (ω : L.Ω_inf) : ℝ :=
        ∫ u in Ioo 0 (max 0 ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
          (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ)))),
          φ (canonKLim (L.limRec ω), squashToI1 u)
      have hgm_m : ∀ m, Measurable (g_m m) := fun m =>
        measurable_interval_integral_squash hφ
          ((measurable_pairWidthFwd (L.SL (sub' (sub_s m))) (J_seq (sub_s m))).comp (L.measurable_stgLift _))
          ((measurable_liftToKLim h_mult F _).comp (L.measurable_stgLift _))
      have hwKm_m : ∀ m, Measurable (wK_stg m) := fun m =>
        measurable_const.max (measurable_finset_inf' Finset.nonempty_range_add_one fun r _ =>
          ((L.SL (sub' (sub_s m))).measurable_H ((r + 1 : ℕ) : ℤ)).comp (L.measurable_stgLift _))
      have hhm_m : ∀ m, Measurable (h_m m) := fun m =>
        measurable_interval_integral_squash hφ (hwKm_m m) ((measurable_liftToKLim h_mult F _).comp (L.measurable_stgLift _))
      have hem_m : ∀ m, Measurable (e_m m) := fun m => measurable_const.max ((hgm_m m).sub (hhm_m m))
      have hhinf_m : Measurable h_inf :=
        measurable_interval_integral_squash hφ
          (measurable_const.max (measurable_finset_inf' Finset.nonempty_range_add_one fun r _ =>
            (measurable_limH D_plus D_minus L.C₁ ((r + 1 : ℕ) : ℤ)).comp L.measurable_limRec))
          (measurable_canonKLim.comp L.measurable_limRec)
      have hH1_sq : ∀ m, Integrable (fun ω => ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1) ^ 2) L.ℙ_inf ∧
          ∫ ω, ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1) ^ 2 ∂L.ℙ_inf ≤ 4 + 24 * L.C₂ := fun m => by
        refine ⟨(L.stgLift_mp (sub' (sub_s m))).integrable_comp_of_integrable (L.SL (sub' (sub_s m))).integrable_H1_sq, ?_⟩
        have hmap : ∫ ω, ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1) ^ 2 ∂L.ℙ_inf =
            ∫ x, ((L.SL (sub' (sub_s m))).H x 1) ^ 2 ∂(L.SL (sub' (sub_s m))).ν := by
          rw [← (L.stgLift_mp (sub' (sub_s m))).map_eq, integral_map (L.measurable_stgLift (sub' (sub_s m))).aemeasurable
            (by rw [(L.stgLift_mp (sub' (sub_s m))).map_eq]; exact (L.SL (sub' (sub_s m))).integrable_H1_sq.aestronglyMeasurable)]
        exact hmap.le.trans (L.SL (sub' (sub_s m))).H1_sq_le
      have hgm_bnd : ∀ m ω, 0 ≤ g_m m ω ∧ g_m m ω ≤ Mφ * max 0 ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1) :=
        fun m ω => by
          have hb := interval_integral_squash_bounds hφ hφnn (fun z => hMφ z (mem_univ _))
            (liftToKLim h_mult F (ks (L.sub (sub' (sub_s m)))) (L.stgLift (sub' (sub_s m)) ω))
            (r := pairWidthFwd ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω)) (J_seq (sub_s m))) (le_max_left 0 _)
          exact ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left (pairWidthFwd_le_max_zero_H1 _ _) hMnn)⟩
      have hhm_bnd : ∀ m ω, 0 ≤ h_m m ω ∧ h_m m ω ≤ Mφ * max 0 ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1) :=
        fun m ω => by
          have hb := interval_integral_squash_bounds hφ hφnn (fun z => hMφ z (mem_univ _))
            (liftToKLim h_mult F (ks (L.sub (sub' (sub_s m)))) (L.stgLift (sub' (sub_s m)) ω))
            (r := wK_stg m ω) (le_max_left 0 _)
          refine ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left (max_le_max_left 0 ?_) hMnn)⟩
          exact Finset.inf'_le (f := fun r : ℕ => (L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) ((r + 1 : ℕ) : ℤ))
            (Finset.mem_range.mpr (Nat.succ_pos K))
      have hsq_of_bnd : ∀ (f : ℕ → L.Ω_inf → ℝ), (∀ m, Measurable (f m)) →
          (∀ m ω, 0 ≤ f m ω ∧ f m ω ≤ Mφ * max 0 ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1)) →
          ∀ m, Integrable (fun ω => (f m ω) ^ 2) L.ℙ_inf ∧
            ∫ ω, (f m ω) ^ 2 ∂L.ℙ_inf ≤ Mφ ^ 2 * (4 + 24 * L.C₂) := fun f hfm hfb m => by
        have hle_sq : ∀ ω, (f m ω) ^ 2 ≤ Mφ ^ 2 * ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1) ^ 2 := fun ω => by
          have h1 := pow_le_pow_left₀ (hfb m ω).1 (hfb m ω).2 2; rw [mul_pow] at h1
          have h2 : (max 0 ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1)) ^ 2 ≤
              ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1) ^ 2 := by
            rcases le_total 0 ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) 1) with h | h
            · rw [max_eq_right h]
            · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg Mφ))
        have hint : Integrable (fun ω => (f m ω) ^ 2) L.ℙ_inf :=
          ((hH1_sq m).1.const_mul (Mφ ^ 2)).mono' ((hfm m).pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle_sq ω)
        refine ⟨hint, (integral_mono hint ((hH1_sq m).1.const_mul (Mφ ^ 2)) hle_sq).trans ?_⟩
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hH1_sq m).2 (sq_nonneg Mφ)
      have hh_sq := hsq_of_bnd h_m hhm_m hhm_bnd
      have he_sq := hsq_of_bnd e_m hem_m fun m ω => ⟨le_max_left 0 _, max_le (mul_nonneg hMnn (le_max_left 0 _))
        (by linarith [(hgm_bnd m ω).2, (hhm_bnd m ω).1])⟩
      have hhm_tend : ∀ᵐ ω ∂L.ℙ_inf, Tendsto (fun m => h_m m ω) atTop (𝓝 (h_inf ω)) := by
        filter_upwards [L.ae_coupled, tendsto_liftToKLim_of_coupled L] with ω hω hK_t
        have hcomp_s : StrictMono (sub' ∘ sub_s) := hsub'_mono.comp hsub_s_mono
        have hw_t : Tendsto (fun m => wK_stg m ω) atTop
            (𝓝 (max 0 ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
              (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ))))) :=
          (continuous_const.max continuous_id).continuousAt.tendsto.comp <|
            tendsto_finset_inf' (s := Finset.range (K + 1)) Finset.nonempty_range_add_one
              (fun m r => (L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω) ((r + 1 : ℕ) : ℤ))
              (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ))
              fun r _ => (hω.2.2.2.2.2.2 ((r + 1 : ℕ) : ℤ)).2.2.2.2.1.comp hcomp_s.tendsto_atTop
        exact tendsto_interval_integral_squash hφ (hK_t.comp hcomp_s.tendsto_atTop) hw_t
      have hem_tend : ∀ᵐ ω ∂L.ℙ_inf, Tendsto (fun m => e_m m ω) atTop (𝓝 0) := by
        filter_upwards [hfwd_ae] with ω hω
        refine tendsto_const_nhds.congr' ((hω (K + 1) (Nat.succ_pos K)).mono fun m hm => (max_eq_left ?_).symm)
        have hfin : (volume : Measure ℝ) (Ioo 0 (wK_stg m ω)) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
        have hle_int : g_m m ω ≤ h_m m ω := setIntegral_mono_set
          ((integrableOn_const (C := Mφ) hfin.ne).mono'
            (hφ.comp (continuous_const.prodMk continuous_squashToI1)).aestronglyMeasurable
            (Eventually.of_forall fun _ => by simpa using hMφ _ (mem_univ _)))
          (Eventually.of_forall fun _ => hφnn _) (Eventually.of_forall (Ioo_subset_Ioo_right hm))
        linarith
      have hMsq_nn : 0 ≤ Mφ ^ 2 * (4 + 24 * L.C₂) := by have := L.hC₂_pos; positivity
      have hh_int_lim := (integrable_sq_and_tendsto_integral_of_ae_tendsto hMsq_nn
        (fun m => (hhm_m m).aestronglyMeasurable) hhinf_m.aestronglyMeasurable
        (fun m => (hh_sq m).1) (fun m => (hh_sq m).2) hhm_tend).2.2.2
      have he_int_lim : Tendsto (fun m => ∫ ω, e_m m ω ∂L.ℙ_inf) atTop (𝓝 0) := by
        simpa only [integral_zero] using (integrable_sq_and_tendsto_integral_of_ae_tendsto hMsq_nn
          (fun m => (hem_m m).aestronglyMeasurable) aestronglyMeasurable_const
          (fun m => (he_sq m).1) (fun m => (he_sq m).2) hem_tend).2.2.2
      have hrhs_lim : Tendsto (fun m => δ₀⁻¹ * ((∫ ω, h_m m ω ∂L.ℙ_inf) + ∫ ω, e_m m ω ∂L.ℙ_inf)) atTop
          (𝓝 (δ₀⁻¹ * ∫ ω, h_inf ω ∂L.ℙ_inf)) := by
        simpa only [add_zero] using (hh_int_lim.add he_int_lim).const_mul δ₀⁻¹
      refine le_of_tendsto_of_tendsto hweak_L hrhs_lim (Eventually.of_forall fun m => ?_)
      let q := sub' (sub_s m)
      have hpw_int : Integrable (fun x => pairWidthFwd ((L.SL q).H x) (J_seq (sub_s m))) (L.SL q).ν :=
        integrable_of_nonneg_le_max_sq (measurable_pairWidthFwd (L.SL q) _) (fun _ => le_max_left 0 _)
          (fun x => pairWidthFwd_le_max_zero_H1 _ _) (L.SL q).integrable_H1_sq
      have : IsFiniteMeasure (((L.SL q).ν.prod (volume : Measure ℝ)).restrict
          { p | 0 < p.2 ∧ p.2 < pairWidthFwd ((L.SL q).H p.1) (J_seq (sub_s m)) }) :=
        isFiniteMeasure_prod_restrict_width (measurable_pairWidthFwd (L.SL q) _) (fun _ => le_max_left 0 _) hpw_int
      have h1 := integral_normSel_le_of_le (L.SL q) hδ₀ (hSel_mass (sub_s m))
        (highPairMeas_left_le_and_right_eq (L.SD q) (L.SL q) (hJ_pos (sub_s m))).1
        (hφ.measurable.comp (((measurable_liftToKLim h_mult F (ks (L.sub q))).comp measurable_fst).prodMk
          (continuous_squashToI1.measurable.comp measurable_snd)))
        (fun _ => hφnn _) (fun _ => hMφ _ (mem_univ _))
      dsimp only [Function.comp_apply] at h1
      rw [integral_stage_prod_restrict_squash L q (measurable_pairWidthFwd (L.SL q) _)
        (fun _ => le_max_left 0 _) hpw_int hφ] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ₀.le))
      have hint_of_sq : ∀ {f : L.Ω_inf → ℝ}, Measurable f → Integrable (fun ω => (f ω) ^ 2) L.ℙ_inf → Integrable f L.ℙ_inf :=
        fun {f} hfm hsq => ((integrable_const (1 : ℝ)).add hsq).mono' hfm.aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)])
      have hgh_int := hint_of_sq (hgm_m m) (hsq_of_bnd g_m hgm_m hgm_bnd m).1
      have hh_int := hint_of_sq (hhm_m m) (hh_sq m).1
      have he_int := hint_of_sq (hem_m m) (he_sq m).1
      rw [← integral_add hh_int he_int]
      exact integral_mono hgh_int (hh_int.add he_int) fun ω => by dsimp only [Pi.add_apply, e_m]; linarith [le_max_right (0 : ℝ) (g_m m ω - h_m m ω)]
    have hK_lim : Tendsto (fun K : ℕ => δ₀⁻¹ * ∫ ω, (∫ u in Ioo 0 (max 0 ((Finset.range (K + 1)).inf'
        Finset.nonempty_range_add_one (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ)))),
        φ (canonKLim (L.limRec ω), squashToI1 u)) ∂L.ℙ_inf) atTop
        (𝓝 (δ₀⁻¹ * ∫ ω, (∫ u in Ioo 0 (limWp D_plus D_minus L.C₁ (L.limRec ω)),
          φ (canonKLim (L.limRec ω), squashToI1 u)) ∂L.ℙ_inf)) :=
      Tendsto.const_mul δ₀⁻¹ <| tendsto_integral_of_dominated_convergence
        (fun ω => Mφ * max 0 (limH D_plus D_minus L.C₁ (L.limRec ω) 1))
        (fun K => (measurable_interval_integral_squash hφ
          (measurable_const.max (measurable_finset_inf' Finset.nonempty_range_add_one fun r _ =>
            (measurable_limH D_plus D_minus L.C₁ ((r + 1 : ℕ) : ℤ)).comp L.measurable_limRec))
          (measurable_canonKLim.comp L.measurable_limRec)).aestronglyMeasurable)
        (hH1_lim_int.const_mul Mφ)
        (fun K => Eventually.of_forall fun ω => by
          have hb := interval_integral_squash_bounds hφ hφnn (fun z => hMφ z (mem_univ _))
            (canonKLim (L.limRec ω))
            (r := max 0 ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
              (fun r => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ)))) (le_max_left 0 _)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2.trans (mul_le_mul_of_nonneg_left (max_le_max_left 0
            (Finset.inf'_le (f := fun r : ℕ => limH D_plus D_minus L.C₁ (L.limRec ω) ((r + 1 : ℕ) : ℤ))
              (Finset.mem_range.mpr (Nat.succ_pos K)))) hMnn))
        (Eventually.of_forall fun ω => tendsto_interval_integral_squash hφ tendsto_const_nhds
          (tendsto_wK_lim_fwd D_plus D_minus L.C₁ (L.limRec ω)))
    rw [hνL_int hφ]; exact ge_of_tendsto hK_lim (Eventually.of_forall hle_K)
  have hright_dom_I1 : Measure.map (fun ω => (limTot ω).2.1) ℙ_s ≤
      ENNReal.ofReal δ₀⁻¹ • Measure.map (fun q : KLimPath × ℝ => (q.1, squashToI1 q.2))
        (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
          { q | 0 < q.2 ∧ q.2 < limWm D_plus D_minus L.C₁ q.1 }) := by
    have : IsProbabilityMeasure (Measure.map (fun ω => (limTot ω).2.1) ℙ_s) :=
      ⟨by rw [Measure.map_apply hlimTot_m.snd.fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine measure_le_of_integral_cont_le fun φ hφ hφnn => ?_
    obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn (f := φ) hφ.continuousOn
    have hMnn : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ ((limTot (Classical.choice hΩs_ne)).2.1) (mem_univ _))
    have hweak_R : Tendsto (fun m => ∫ p, φ (recTot (sub_s m) p).2.1
        ∂(normSelMeas (L.SL (sub' (sub_s m))) (J_seq (sub_s m)) (Sel (sub_s m)))) atTop
        (𝓝 (∫ z, φ z ∂(Measure.map (fun ω => (limTot ω).2.1) ℙ_s))) := by
      rw [integral_map hlimTot_m.snd.fst.aemeasurable hφ.aestronglyMeasurable]
      exact hweak_tot (fun t => φ t.2.1) (hφ.comp (continuous_fst.comp continuous_snd))
    have hWm_inf_int : Integrable (fun ω => limWm D_plus D_minus L.C₁ (L.limRec ω)) L.ℙ_inf :=
      hlimRec_mp.integrable_comp_of_integrable hWm_int
    let I_m (m : ℕ) (ω : L.Ω_inf) : ℝ :=
      ∫ u in Ioo 0 (limWm D_plus D_minus L.C₁ (L.limRec ω)),
        φ (liftToKLim h_mult F (ks (L.sub (sub' (sub_s m)))) (L.stgLift (sub' (sub_s m)) ω), squashToI1 u)
    have hIm_lim : Tendsto (fun m => ∫ ω, I_m m ω ∂L.ℙ_inf) atTop
        (𝓝 (∫ ω, (∫ u in Ioo 0 (limWm D_plus D_minus L.C₁ (L.limRec ω)),
          φ (canonKLim (L.limRec ω), squashToI1 u)) ∂L.ℙ_inf)) :=
      tendsto_integral_of_dominated_convergence
        (fun ω => Mφ * limWm D_plus D_minus L.C₁ (L.limRec ω))
        (fun m => (measurable_interval_integral_squash hφ
          ((measurable_limWm D_plus D_minus L.C₁).comp L.measurable_limRec)
          ((measurable_liftToKLim h_mult F _).comp (L.measurable_stgLift _))).aestronglyMeasurable)
        (hWm_inf_int.const_mul Mφ)
        (fun m => Eventually.of_forall fun ω => by
          dsimp only [I_m]
          have hb := interval_integral_squash_bounds hφ hφnn (fun z => hMφ z (mem_univ _))
            (liftToKLim h_mult F (ks (L.sub (sub' (sub_s m)))) (L.stgLift (sub' (sub_s m)) ω))
            (r := limWm D_plus D_minus L.C₁ (L.limRec ω)) (le_max_left 0 _)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
        ((tendsto_liftToKLim_of_coupled L).mono fun ω hω =>
          tendsto_interval_integral_squash hφ (hω.comp (hsub'_mono.comp hsub_s_mono).tendsto_atTop) tendsto_const_nhds)
    have hrhs_R : Tendsto (fun m => δ₀⁻¹ * ((∫ ω, I_m m ω ∂L.ℙ_inf) +
        Mφ * ∫ ω, |pairWidthBwd ((L.SL (sub' (sub_s m))).H (L.stgLift (sub' (sub_s m)) ω)) (J_seq (sub_s m)) -
          limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf)) atTop
        (𝓝 (∫ z, φ z ∂(ENNReal.ofReal δ₀⁻¹ • Measure.map (fun q : KLimPath × ℝ => (q.1, squashToI1 q.2))
          (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
            { q | 0 < q.2 ∧ q.2 < limWm D_plus D_minus L.C₁ q.1 })))) := by
      rw [hνR_int hφ]
      simpa only [Function.comp_apply, mul_zero, add_zero] using
        (hIm_lim.add ((hwidth_L1.comp hsub_s_mono.tendsto_atTop).const_mul Mφ)).const_mul δ₀⁻¹
    refine le_of_tendsto_of_tendsto hweak_R hrhs_R (Eventually.of_forall fun m => ?_)
    let q := sub' (sub_s m)
    have hHm1_sq : Integrable (fun x => ((L.SL q).H x (-1)) ^ 2) (L.SL q).ν := by
      have heq : (fun x : LiftState Torus => ((L.SL q).H x (-1)) ^ 2) =
          fun x => ((L.SL q).H (liftShiftZ (-1) x) 1) ^ 2 := funext fun x => by
        rw [H_shiftZ (L.SL q) (-1) 1 x, show (1 : ℤ) + -1 = 0 by omega, (L.SL q).H_zero, zero_sub, neg_sq]
      rw [heq]; exact (liftShiftZ_mp (L.SL q) (-1)).integrable_comp_of_integrable (L.SL q).integrable_H1_sq
    have hpb_int : Integrable (fun x => pairWidthBwd ((L.SL q).H x) (J_seq (sub_s m))) (L.SL q).ν :=
      integrable_of_nonneg_le_max_sq (measurable_pairWidthBwd (L.SL q) _) (fun _ => le_max_left 0 _)
        (fun x => pairWidthBwd_le_max_zero_Hm1 _ _) hHm1_sq
    have : IsFiniteMeasure (highPairMeas (L.SL q) (J_seq (sub_s m))) :=
      ⟨lt_of_le_of_lt (highPairMeas_le_pairMeas (L.SL q) _ univ) (pairMeas_univ_lt_top (L.SL q))⟩
    have h1 := integral_normSel_le_of_le (L.SL q) hδ₀ (hSel_mass (sub_s m)) le_rfl
      (hφ.measurable.comp (((measurable_liftToKLim h_mult F (ks (L.sub q))).comp
        (measurable_fst.comp (measurable_toRightEnd (L.SL q)))).prodMk
        (continuous_squashToI1.measurable.comp (measurable_snd.comp (measurable_toRightEnd (L.SL q))))))
      (fun _ => hφnn _) (fun _ => hMφ _ (mem_univ _))
    have hpush_R : (∫ p, φ (liftToKLim h_mult F (ks (L.sub q)) (toRightEnd (L.SL q) p).1,
        squashToI1 (toRightEnd (L.SL q) p).2) ∂(highPairMeas (L.SL q) (J_seq (sub_s m)))) =
        ∫ p, φ (liftToKLim h_mult F (ks (L.sub q)) p.1, squashToI1 p.2)
          ∂(((L.SL q).ν.prod (volume : Measure ℝ)).restrict
            { p | 0 < p.2 ∧ p.2 < pairWidthBwd ((L.SL q).H p.1) (J_seq (sub_s m)) }) := by
      rw [← (highPairMeas_left_le_and_right_eq (L.SD q) (L.SL q) (hJ_pos (sub_s m))).2.1,
        integral_map (f := fun p : LiftState Torus × ℝ => φ (liftToKLim h_mult F (ks (L.sub q)) p.1, squashToI1 p.2))
          (measurable_toRightEnd (L.SL q)).aemeasurable
          (hφ.measurable.comp (((measurable_liftToKLim h_mult F (ks (L.sub q))).comp measurable_fst).prodMk
            (continuous_squashToI1.measurable.comp measurable_snd))).aestronglyMeasurable]
    dsimp only [Function.comp_apply] at h1
    rw [hpush_R, integral_stage_prod_restrict_squash L q (measurable_pairWidthBwd (L.SL q) _)
      (fun _ => le_max_left 0 _) hpb_int hφ] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ₀.le))
    have hpb_inf : Integrable (fun ω => pairWidthBwd ((L.SL q).H (L.stgLift q ω)) (J_seq (sub_s m))) L.ℙ_inf :=
      (L.stgLift_mp q).integrable_comp_of_integrable hpb_int
    have hL_int : Integrable (fun ω => ∫ u in Ioo 0 (pairWidthBwd ((L.SL q).H (L.stgLift q ω)) (J_seq (sub_s m))),
        φ (liftToKLim h_mult F (ks (L.sub q)) (L.stgLift q ω), squashToI1 u)) L.ℙ_inf :=
      (hpb_inf.const_mul Mφ).mono'
        (measurable_interval_integral_squash hφ ((measurable_pairWidthBwd (L.SL q) _).comp (L.measurable_stgLift q))
          ((measurable_liftToKLim h_mult F _).comp (L.measurable_stgLift q))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          have hb := interval_integral_squash_bounds hφ hφnn (fun z => hMφ z (mem_univ _))
            (liftToKLim h_mult F (ks (L.sub q)) (L.stgLift q ω))
            (r := pairWidthBwd ((L.SL q).H (L.stgLift q ω)) (J_seq (sub_s m))) (le_max_left 0 _)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
    have hIm_int : Integrable (I_m m) L.ℙ_inf :=
      (hWm_inf_int.const_mul Mφ).mono'
        (measurable_interval_integral_squash hφ ((measurable_limWm D_plus D_minus L.C₁).comp L.measurable_limRec)
          ((measurable_liftToKLim h_mult F _).comp (L.measurable_stgLift q))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          dsimp only [I_m]
          have hb := interval_integral_squash_bounds hφ hφnn (fun z => hMφ z (mem_univ _))
            (liftToKLim h_mult F (ks (L.sub q)) (L.stgLift q ω))
            (r := limWm D_plus D_minus L.C₁ (L.limRec ω)) (le_max_left 0 _)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
    have hdiff_int : Integrable (fun ω => Mφ * |pairWidthBwd ((L.SL q).H (L.stgLift q ω)) (J_seq (sub_s m)) -
        limWm D_plus D_minus L.C₁ (L.limRec ω)|) L.ℙ_inf := (hpb_inf.sub hWm_inf_int).abs.const_mul Mφ
    rw [← integral_const_mul, ← integral_add hIm_int hdiff_int]
    exact integral_mono hL_int (hIm_int.add hdiff_int) fun ω => by
      dsimp only [Pi.add_apply, I_m]
      exact interval_integral_squash_le_add hφ hφnn (fun z => hMφ z (mem_univ _)) hMnn _ _ _
  have hμKc_prob : IsProbabilityMeasure (Measure.map canonKLim L.μ_K) :=
    ⟨by rw [Measure.map_apply measurable_canonKLim MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨hleft_dom, hae_L⟩ := pushforward_dom_unsquash (measurable_limWp D_plus D_minus L.C₁) hlimTot_m.fst hleft_dom_I1
  obtain ⟨hright_dom, hae_R⟩ := pushforward_dom_unsquash (measurable_limWm D_plus D_minus L.C₁) hlimTot_m.snd.fst hright_dom_I1
  refine ⟨⟨sub_s, hsub_s_mono, Ω_s, mΩ_s, ℙ_s, hℙ_s_prob, stg, hstg_m, hstg_mp,
    fun ω => (limTot ω).1.1, fun ω => unsquashReal ((limTot ω).1.2 : ℝ),
    fun ω => (limTot ω).2.1.1, fun ω => unsquashReal ((limTot ω).2.1.2 : ℝ),
    fun ω => (limTot ω).2.2,
    hlimTot_m.fst.fst, measurable_unsquashReal.comp (measurable_subtypeVal.comp hlimTot_m.fst.snd),
    hlimTot_m.snd.fst.fst, measurable_unsquashReal.comp (measurable_subtypeVal.comp hlimTot_m.snd.fst.snd),
    hlimTot_m.snd.snd, ?_, hleft_dom, hright_dom, ?_⟩⟩
  · filter_upwards [hae_tot, hae_L, hae_R] with ω hω hL hR
    have hL1 := (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hω
    have hL2 := (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).continuousAt.tendsto.comp hω
    have hR1 := (continuous_fst.comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hω
    have hR2 := (continuous_subtypeVal.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).continuousAt.tendsto.comp hω
    have hA := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hω
    exact ⟨hL1, ((continuousAt_unsquashReal hL.1).tendsto.comp hL2).congr fun m => unsquashReal_squashToI1 _,
      hR1, ((continuousAt_unsquashReal hR.1).tendsto.comp hR2).congr fun m => unsquashReal_squashToI1 _,
      hA, hL.2.1, hL.2.2, hR.2.1, hR.2.2⟩
  · intro φ hφ
    have hcongr : (∫ ω, φ (limTot ω) ∂ℙ_s) =
        ∫ ω, φ (((limTot ω).1.1, squashToI1 (unsquashReal ((limTot ω).1.2 : ℝ))),
          ((limTot ω).2.1.1, squashToI1 (unsquashReal ((limTot ω).2.1.2 : ℝ))), (limTot ω).2.2) ∂ℙ_s := by
      refine integral_congr_ae ?_
      filter_upwards [hae_L, hae_R] with ω hL hR
      have hsq : ∀ (y : I1), |(y : ℝ)| < 1 → squashToI1 (unsquashReal (y : ℝ)) = y := fun y hy => by
        ext; dsimp only [squashToI1, unsquashReal]
        have hpos : 0 < 1 - |(y : ℝ)| := sub_pos.mpr hy
        rw [abs_div, abs_of_pos hpos]; field_simp [hpos.ne']; ring
      rw [hsq _ hL.1, hsq _ hR.1]
    rw [← hcongr]; exact hweak_tot φ hφ

end SmallParameterStandardMap.TwoPeak.R18
