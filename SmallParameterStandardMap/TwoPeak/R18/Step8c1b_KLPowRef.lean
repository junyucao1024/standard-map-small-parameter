module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c1a_KLBasics

@[expose] public section

/-!
# `R18` Step 8c1b: Coordinate KL Subadditivity & Product Reference Change

Proves the two product-measure KL lemmas needed for `R13` Part 1:
1. `sum_klDiv_coord_le_measPow`:
   `∑ i : Fin m, D(L(a, y_i) ‖ L(a) × q) ≤ D(L(a, y) ‖ L(a) × q^⊗m)`.
2. `klDiv_change_ref_measPow_prod`:
   for any `μ_arr` on `(Fin m → R) × (Fin m → C)` with 1D marginals `p'` and `q'`,
   `D(μ_arr ‖ p^⊗m × q^⊗m) = D(μ_arr ‖ p'^⊗m × q'^⊗m) + m · D(p' ‖ p) + m · D(q' ‖ q)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **Coordinate subadditivity of conditional KL against an i.i.d. reference `measPow q m`**:
`∑ i, D(L(a, y_i) ‖ L(a) × q) ≤ D(L(a, y) ‖ L(a) × q^⊗m)`. -/
lemma sum_klDiv_coord_le_measPow {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (q : Measure β) [IsProbabilityMeasure q] :
    ∀ (m : ℕ) (μ_arr : Measure (α × (Fin m → β))) [IsProbabilityMeasure μ_arr],
      ∑ i : Fin m, klDiv (μ_arr.map (fun p => (p.1, p.2 i))) (μ_arr.fst.prod q) ≤
        klDiv μ_arr (μ_arr.fst.prod (measPow q m))
  | 0, _, _ => by simp
  | m + 1, μ_arr, _ => by
      let e : (α × (Fin (m + 1) → β)) ≃ᵐ ((α × β) × (Fin m → β)) :=
        ((MeasurableEquiv.refl α).prodCongr (finConsEquiv β m).symm).trans (MeasurableEquiv.prodAssoc).symm
      let μ' : Measure ((α × β) × (Fin m → β)) := μ_arr.map e
      have _hμ'P : IsProbabilityMeasure μ' := ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ]; exact measure_univ⟩
      have hμ'_fst : μ'.fst = μ_arr.map (fun p => (p.1, p.2 0)) := by
        rw [Measure.fst, Measure.map_map measurable_fst e.measurable]; rfl
      have hprod_map : (μ_arr.fst.prod (measPow q (m + 1))).map e =
          (μ_arr.fst.prod q) ⊗ₘ Kernel.const (α × β) (measPow q m) := by
        rw [Measure.compProd_const]
        ext s hs
        rw [Measure.map_apply e.measurable hs, Measure.prod_apply (e.measurable hs),
          Measure.prod_apply hs, lintegral_prod _ (measurable_measure_prodMk_left hs).aemeasurable]
        refine lintegral_congr fun a => ?_
        rw [measPow_succ, Measure.map_apply (finConsEquiv β m).measurable (measurable_prodMk_left (e.measurable hs)),
          Measure.prod_apply ((finConsEquiv β m).measurable (measurable_prodMk_left (e.measurable hs)))]
        rfl
      have hdisint : μ' = μ'.fst ⊗ₘ μ'.condKernel := (Measure.disintegrate μ' μ'.condKernel).symm
      have hstep : klDiv μ_arr (μ_arr.fst.prod (measPow q (m + 1))) =
          klDiv (μ_arr.map (fun p => (p.1, p.2 0))) (μ_arr.fst.prod q) +
          klDiv (μ'.fst ⊗ₘ μ'.condKernel) (μ'.fst ⊗ₘ Kernel.const (α × β) (measPow q m)) := by
        rw [← klDiv_map_measurableEquiv _ _ e, hprod_map]
        change klDiv μ' _ = _
        conv_lhs => rw [hdisint]
        rw [klDiv_compProd_eq_add, hμ'_fst]
      let proj : (α × β) × (Fin m → β) → α × (Fin m → β) := fun p => (p.1.1, p.2)
      have hproj_m : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
      have htail_m : Measurable fun p : α × (Fin (m + 1) → β) => (p.1, Fin.tail p.2) :=
        measurable_fst.prodMk ((measurable_pi_iff.mpr fun j : Fin m => measurable_pi_apply j.succ).comp measurable_snd)
      let μ_tail : Measure (α × (Fin m → β)) := μ_arr.map (fun p => (p.1, Fin.tail p.2))
      have _hμtP : IsProbabilityMeasure μ_tail := ⟨by rw [Measure.map_apply htail_m MeasurableSet.univ]; exact measure_univ⟩
      have hfst_tail : μ_tail.fst = μ_arr.fst := by
        rw [Measure.fst, Measure.map_map measurable_fst htail_m]; rfl
      have hmap1 : (μ'.fst ⊗ₘ μ'.condKernel).map proj = μ_tail := by
        rw [← hdisint, Measure.map_map hproj_m e.measurable]; rfl
      have hmap2 : (μ'.fst ⊗ₘ Kernel.const (α × β) (measPow q m)).map proj =
          μ_tail.fst.prod (measPow q m) := by
        rw [Measure.compProd_const, hfst_tail]
        have hfst' : μ'.fst.fst = μ_arr.fst := by
          rw [hμ'_fst, Measure.fst, Measure.map_map measurable_fst
            (f := fun p : α × (Fin (m + 1) → β) => (p.1, p.2 0))
            (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))]; rfl
        ext s hs
        rw [Measure.map_apply hproj_m hs, Measure.prod_apply (hproj_m hs), Measure.prod_apply hs]
        conv_rhs => rw [← hfst', Measure.fst, lintegral_map (measurable_measure_prodMk_left hs) measurable_fst]
        rfl
      have htail_le : klDiv μ_tail (μ_tail.fst.prod (measPow q m)) ≤
          klDiv (μ'.fst ⊗ₘ μ'.condKernel) (μ'.fst ⊗ₘ Kernel.const (α × β) (measPow q m)) := by
        rw [← hmap2, ← hmap1]; exact klDiv_map_le _ _ hproj_m
      have hih := sum_klDiv_coord_le_measPow q m μ_tail
      rw [Fin.sum_univ_succ, hstep]
      refine add_le_add le_rfl (le_trans ?_ (hih.trans htail_le))
      refine Finset.sum_le_sum fun j _ => le_of_eq ?_
      rw [hfst_tail, Measure.map_map (g := fun p : α × (Fin m → β) => (p.1, p.2 j))
        (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) htail_m]
      rfl

/-- Radon-Nikodym derivative of a product of two finite measures equals the product of their
Radon-Nikodym derivatives (under absolute continuity). -/
private lemma rnDeriv_prod_of_ac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (h1 : μ₁ ≪ ν₁) (h2 : μ₂ ≪ ν₂) :
    (μ₁.prod μ₂).rnDeriv (ν₁.prod ν₂) =ᵐ[ν₁.prod ν₂] fun p => μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2 := by
  have hm : Measurable fun p : α × β => μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2 :=
    ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul
      ((Measure.measurable_rnDeriv _ _).comp measurable_snd)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _) hm fun s hs _ => ?_
  rw [Measure.setLIntegral_rnDeriv (h1.prod h2) _, ← lintegral_indicator hs,
    lintegral_prod _ (hm.indicator hs).aemeasurable, Measure.prod_apply hs]
  have hinner : ∀ a : α, ∫⁻ b, s.indicator (fun p => μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2) (a, b) ∂ν₂ =
      μ₁.rnDeriv ν₁ a * μ₂ (Prod.mk a ⁻¹' s) := fun a => by
    have heq : (fun b => s.indicator (fun p => μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2) (a, b)) =
        fun b => μ₁.rnDeriv ν₁ a * (Prod.mk a ⁻¹' s).indicator (μ₂.rnDeriv ν₂) b := by
      ext b; by_cases hb : (a, b) ∈ s <;> simp [Set.indicator, hb]
    rw [heq, lintegral_const_mul _ ((Measure.measurable_rnDeriv _ _).indicator (measurable_prodMk_left hs)),
      lintegral_indicator (measurable_prodMk_left hs), Measure.setLIntegral_rnDeriv h2 _]
  simp_rw [hinner]
  have hmul := setLIntegral_rnDeriv_mul (μ := μ₁) (ν := ν₁) h1
    (measurable_measure_prodMk_left (ν := μ₂) hs).aemeasurable MeasurableSet.univ
  simpa only [setLIntegral_univ] using hmul.symm

private lemma measPow_ac_of_ac {β : Type*} [MeasurableSpace β]
    {p' p : Measure β} [IsProbabilityMeasure p'] [IsProbabilityMeasure p] (hac : p' ≪ p) :
    ∀ m : ℕ, measPow p' m ≪ measPow p m
  | 0 => Measure.AbsolutelyContinuous.rfl
  | m + 1 => by
      rw [measPow_succ, measPow_succ]
      exact (hac.prod (measPow_ac_of_ac hac m)).map (finConsEquiv β m).measurable

/-- Radon-Nikodym derivative of `measPow p' m` against `measPow p m`. -/
private lemma rnDeriv_measPow_of_ac {β : Type*} [MeasurableSpace β]
    {p' p : Measure β} [IsProbabilityMeasure p'] [IsProbabilityMeasure p] (hac : p' ≪ p) :
    ∀ m : ℕ, (measPow p' m).rnDeriv (measPow p m) =ᵐ[measPow p m]
      fun r => ∏ i : Fin m, p'.rnDeriv p (r i)
  | 0 => by
      have heq : measPow p' 0 = measPow p 0 := rfl
      rw [heq]; filter_upwards [(measPow p 0).rnDeriv_self] with r hr; simpa using hr
  | m + 1 => by
      have ih := rnDeriv_measPow_of_ac hac m
      have hac_m : measPow p' m ≪ measPow p m := measPow_ac_of_ac hac m
      have hm : Measurable fun r : Fin (m + 1) → β => ∏ i : Fin (m + 1), p'.rnDeriv p (r i) :=
        Finset.measurable_prod _ fun i _ => (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i)
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _) hm fun s hs _ => ?_
      rw [measPow_succ p' m, measPow_succ p m]
      rw [Measure.setLIntegral_rnDeriv ((hac.prod hac_m).map (finConsEquiv β m).measurable) _,
        ← lintegral_indicator hs, lintegral_map (hm.indicator hs) (finConsEquiv β m).measurable,
        Measure.map_apply (finConsEquiv β m).measurable hs]
      have hcongr : ∫⁻ x, s.indicator (fun r => ∏ i : Fin (m + 1), p'.rnDeriv p (r i)) (finConsEquiv β m x) ∂(p.prod (measPow p m)) =
          ∫⁻ x in finConsEquiv β m ⁻¹' s, (p'.prod (measPow p' m)).rnDeriv (p.prod (measPow p m)) x ∂(p.prod (measPow p m)) := by
        rw [← lintegral_indicator ((finConsEquiv β m).measurable hs)]
        refine lintegral_congr_ae ?_
        have hae2 : ∀ᵐ x ∂(p.prod (measPow p m)),
            (measPow p' m).rnDeriv (measPow p m) x.2 = ∏ j : Fin m, p'.rnDeriv p (x.2 j) :=
          ae_of_ae_map measurable_snd.aemeasurable
            (by rw [show (p.prod (measPow p m)).map Prod.snd = measPow p m from Measure.snd_prod]; exact ih)
        filter_upwards [rnDeriv_prod_of_ac hac hac_m, hae2] with ⟨b, r⟩ h1 h2
        by_cases hmem : finConsEquiv β m (b, r) ∈ s
        · simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem (mem_preimage.mpr hmem)]
          rw [h1, h2, Fin.prod_univ_succ]; rfl
        · simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (show (b, r) ∉ finConsEquiv β m ⁻¹' s from hmem)]
      rw [hcongr, Measure.setLIntegral_rnDeriv (hac.prod hac_m) _]

private lemma map_eval_measPow {β : Type*} [MeasurableSpace β]
    (p : Measure β) [IsProbabilityMeasure p] (m : ℕ) (i : Fin m) :
    (measPow p m).map (fun r : Fin m → β => r i) = p :=
  map_eval_kernelPow (Kernel.const Unit p) m i ()

/-- **Exact product reference change for `m × m` arrays**:
If `μ_arr` on `(Fin m → R) × (Fin m → C)` has 1D coordinate marginals `p'` and `q'`, then
`D(μ_arr ‖ p^⊗m × q^⊗m) = D(μ_arr ‖ p'^⊗m × q'^⊗m) + m · D(p' ‖ p) + m · D(q' ‖ q)`. -/
lemma klDiv_change_ref_measPow_prod {R C : Type*} [MeasurableSpace R] [MeasurableSpace C]
    {m : ℕ} (μ_arr : Measure ((Fin m → R) × (Fin m → C))) [IsProbabilityMeasure μ_arr]
    (p' p : Measure R) [IsProbabilityMeasure p'] [IsProbabilityMeasure p]
    (q' q : Measure C) [IsProbabilityMeasure q'] [IsProbabilityMeasure q]
    (hR : ∀ i : Fin m, μ_arr.map (fun rc => rc.1 i) = p')
    (hC : ∀ j : Fin m, μ_arr.map (fun rc => rc.2 j) = q') :
    klDiv μ_arr ((measPow p m).prod (measPow q m)) =
      klDiv μ_arr ((measPow p' m).prod (measPow q' m)) + (m : ℝ≥0∞) * klDiv p' p + (m : ℝ≥0∞) * klDiv q' q := by
  let π := (measPow p m).prod (measPow q m)
  let ν := (measPow p' m).prod (measPow q' m)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hsub_eq : ∀ μ₁ μ₂ : Measure ((Fin 0 → R) × (Fin 0 → C)),
        IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ → μ₁ = μ₂ := fun μ₁ μ₂ _ _ => by
      ext s _
      rcases eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have : s = univ := eq_univ_of_forall fun y => (Subsingleton.elim y x) ▸ hx
        rw [this, measure_univ, measure_univ]
    rw [hsub_eq μ_arr π inferInstance inferInstance, klDiv_self,
      hsub_eq π ν inferInstance inferInstance, klDiv_self]; simp
  have hllr_decomp : ∀ (hμν_ac : μ_arr ≪ ν) (hp_ac : p' ≪ p) (hq_ac : q' ≪ q),
      llr μ_arr π =ᵐ[μ_arr] fun rc =>
        llr μ_arr ν rc + (∑ i : Fin m, llr p' p (rc.1 i)) + (∑ j : Fin m, llr q' q (rc.2 j)) := by
    intro hμν_ac hp_ac hq_ac
    have hνπ_ac : ν ≪ π := (measPow_ac_of_ac hp_ac m).prod (measPow_ac_of_ac hq_ac m)
    have hμπ_ac : μ_arr ≪ π := hμν_ac.trans hνπ_ac
    have hpos_p : ∀ᵐ rc ∂μ_arr, ∀ i : Fin m, 0 < p'.rnDeriv p (rc.1 i) ∧ p'.rnDeriv p (rc.1 i) < ⊤ := by
      rw [ae_all_iff]; intro i
      have h1 : ∀ᵐ r ∂(μ_arr.map (fun rc => rc.1 i)), 0 < p'.rnDeriv p r ∧ p'.rnDeriv p r < ⊤ := by
        rw [hR i]; exact (Measure.rnDeriv_pos hp_ac).and (hp_ac.ae_le (Measure.rnDeriv_lt_top p' p))
      exact ae_of_ae_map ((measurable_pi_apply i).comp measurable_fst).aemeasurable h1
    have hpos_q : ∀ᵐ rc ∂μ_arr, ∀ j : Fin m, 0 < q'.rnDeriv q (rc.2 j) ∧ q'.rnDeriv q (rc.2 j) < ⊤ := by
      rw [ae_all_iff]; intro j
      have h1 : ∀ᵐ c ∂(μ_arr.map (fun rc => rc.2 j)), 0 < q'.rnDeriv q c ∧ q'.rnDeriv q c < ⊤ := by
        rw [hC j]; exact (Measure.rnDeriv_pos hq_ac).and (hq_ac.ae_le (Measure.rnDeriv_lt_top q' q))
      exact ae_of_ae_map ((measurable_pi_apply j).comp measurable_snd).aemeasurable h1
    have hae_fst : ∀ᵐ rc ∂π, (measPow p' m).rnDeriv (measPow p m) rc.1 = ∏ i : Fin m, p'.rnDeriv p (rc.1 i) :=
      ae_of_ae_map measurable_fst.aemeasurable
        (by rw [show π.map Prod.fst = measPow p m from Measure.fst_prod]; exact rnDeriv_measPow_of_ac hp_ac m)
    have hae_snd : ∀ᵐ rc ∂π, (measPow q' m).rnDeriv (measPow q m) rc.2 = ∏ j : Fin m, q'.rnDeriv q (rc.2 j) :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [show π.map Prod.snd = measPow q m from Measure.snd_prod]; exact rnDeriv_measPow_of_ac hq_ac m)
    filter_upwards [hμπ_ac.ae_le (Measure.rnDeriv_mul_rnDeriv (μ := μ_arr) (ν := ν) (κ := π) hμν_ac),
      hμπ_ac.ae_le (rnDeriv_prod_of_ac (measPow_ac_of_ac hp_ac m) (measPow_ac_of_ac hq_ac m)),
      hμπ_ac.ae_le hae_fst, hμπ_ac.ae_le hae_snd,
      Measure.rnDeriv_pos hμν_ac, hμν_ac.ae_le (Measure.rnDeriv_lt_top μ_arr ν),
      hpos_p, hpos_q] with rc h1 h2 h3 h4 hpos1 hlt1 hpp hqq
    simp only [llr, Pi.mul_apply] at h1 ⊢
    rw [← h1, h2, h3, h4, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
    have hne1 : (μ_arr.rnDeriv ν rc).toReal ≠ 0 := (ENNReal.toReal_pos hpos1.ne' hlt1.ne).ne'
    have hne_p : ∀ i : Fin m, (p'.rnDeriv p (rc.1 i)).toReal ≠ 0 := fun i =>
      (ENNReal.toReal_pos (hpp i).1.ne' (hpp i).2.ne).ne'
    have hne_q : ∀ j : Fin m, (q'.rnDeriv q (rc.2 j)).toReal ≠ 0 := fun j =>
      (ENNReal.toReal_pos (hqq j).1.ne' (hqq j).2.ne).ne'
    rw [Real.log_mul hne1 (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hne_p i)
        (Finset.prod_ne_zero_iff.mpr fun j _ => hne_q j)),
      Real.log_mul (Finset.prod_ne_zero_iff.mpr fun i _ => hne_p i)
        (Finset.prod_ne_zero_iff.mpr fun j _ => hne_q j),
      Real.log_prod (fun i _ => hne_p i), Real.log_prod (fun j _ => hne_q j), add_assoc]
  by_cases htop : klDiv μ_arr π = ⊤
  · rw [htop]; symm
    by_cases hp_top : klDiv p' p = ⊤
    · rw [hp_top, ENNReal.mul_top (Nat.cast_ne_zero.mpr hm_pos.ne'), add_top, top_add]
    · by_cases hq_top : klDiv q' q = ⊤
      · rw [hq_top, ENNReal.mul_top (Nat.cast_ne_zero.mpr hm_pos.ne'), add_top]
      · by_contra hne_top
        have hμν_ne : klDiv μ_arr ν ≠ ⊤ := fun h => by
          dsimp only [ν] at h; exact hne_top (by simp [h])
        obtain ⟨hμν_ac, hμν_int⟩ := klDiv_ne_top_iff.mp hμν_ne
        obtain ⟨hp_ac, hp_int⟩ := klDiv_ne_top_iff.mp hp_top
        obtain ⟨hq_ac, hq_int⟩ := klDiv_ne_top_iff.mp hq_top
        have hμπ_ac : μ_arr ≪ π := hμν_ac.trans ((measPow_ac_of_ac hp_ac m).prod (measPow_ac_of_ac hq_ac m))
        have hint_p : Integrable (fun rc : (Fin m → R) × (Fin m → C) => ∑ i : Fin m, llr p' p (rc.1 i)) μ_arr :=
          integrable_finsetSum _ fun i _ => by
            have h1 : Integrable (llr p' p) (μ_arr.map (fun rc => rc.1 i)) := by rw [hR i]; exact hp_int
            exact (integrable_map_measure (stronglyMeasurable_llr p' p).aestronglyMeasurable
              ((measurable_pi_apply i).comp measurable_fst).aemeasurable).mp h1
        have hint_q : Integrable (fun rc : (Fin m → R) × (Fin m → C) => ∑ j : Fin m, llr q' q (rc.2 j)) μ_arr :=
          integrable_finsetSum _ fun j _ => by
            have h1 : Integrable (llr q' q) (μ_arr.map (fun rc => rc.2 j)) := by rw [hC j]; exact hq_int
            exact (integrable_map_measure (stronglyMeasurable_llr q' q).aestronglyMeasurable
              ((measurable_pi_apply j).comp measurable_snd).aemeasurable).mp h1
        have hμπ_int : Integrable (llr μ_arr π) μ_arr :=
          (integrable_congr (hllr_decomp hμν_ac hp_ac hq_ac).symm).mp ((hμν_int.add hint_p).add hint_q)
        exact (klDiv_ne_top hμπ_ac hμπ_int) htop
  · obtain ⟨hμπ_ac, hμπ_int⟩ := klDiv_ne_top_iff.mp htop
    let i0 : Fin m := ⟨0, hm_pos⟩
    have hmap_p : π.map (fun rc => rc.1 i0) = p := by
      rw [← map_eval_measPow p m i0, ← Measure.fst_prod (μ := measPow p m) (ν := measPow q m),
        Measure.fst, Measure.map_map (measurable_pi_apply i0) measurable_fst]; rfl
    have hmap_q : π.map (fun rc => rc.2 i0) = q := by
      rw [← map_eval_measPow q m i0, ← Measure.snd_prod (μ := measPow p m) (ν := measPow q m),
        Measure.snd, Measure.map_map (measurable_pi_apply i0) measurable_snd]; rfl
    have hp_ne : klDiv p' p ≠ ⊤ := ne_top_of_le_ne_top htop (by
      rw [← hR i0, ← hmap_p]; exact klDiv_map_le μ_arr π ((measurable_pi_apply i0).comp measurable_fst))
    have hq_ne : klDiv q' q ≠ ⊤ := ne_top_of_le_ne_top htop (by
      rw [← hC i0, ← hmap_q]; exact klDiv_map_le μ_arr π ((measurable_pi_apply i0).comp measurable_snd))
    obtain ⟨hp_ac, hp_int⟩ := klDiv_ne_top_iff.mp hp_ne
    obtain ⟨hq_ac, hq_int⟩ := klDiv_ne_top_iff.mp hq_ne
    have hνπ_ac : ν ≪ π := (measPow_ac_of_ac hp_ac m).prod (measPow_ac_of_ac hq_ac m)
    have hμ_pos : ∀ᵐ rc ∂μ_arr, 0 < ν.rnDeriv π rc := by
      have hpos_p : ∀ᵐ rc ∂μ_arr, ∀ i : Fin m, 0 < p'.rnDeriv p (rc.1 i) := by
        rw [ae_all_iff]; intro i
        have h1 : ∀ᵐ r ∂(μ_arr.map (fun rc => rc.1 i)), 0 < p'.rnDeriv p r := by
          rw [hR i]; exact Measure.rnDeriv_pos hp_ac
        exact ae_of_ae_map ((measurable_pi_apply i).comp measurable_fst).aemeasurable h1
      have hpos_q : ∀ᵐ rc ∂μ_arr, ∀ j : Fin m, 0 < q'.rnDeriv q (rc.2 j) := by
        rw [ae_all_iff]; intro j
        have h1 : ∀ᵐ c ∂(μ_arr.map (fun rc => rc.2 j)), 0 < q'.rnDeriv q c := by
          rw [hC j]; exact Measure.rnDeriv_pos hq_ac
        exact ae_of_ae_map ((measurable_pi_apply j).comp measurable_snd).aemeasurable h1
      have hae_fst : ∀ᵐ rc ∂π, (measPow p' m).rnDeriv (measPow p m) rc.1 = ∏ i : Fin m, p'.rnDeriv p (rc.1 i) :=
        ae_of_ae_map measurable_fst.aemeasurable
          (by rw [show π.map Prod.fst = measPow p m from Measure.fst_prod]; exact rnDeriv_measPow_of_ac hp_ac m)
      have hae_snd : ∀ᵐ rc ∂π, (measPow q' m).rnDeriv (measPow q m) rc.2 = ∏ j : Fin m, q'.rnDeriv q (rc.2 j) :=
        ae_of_ae_map measurable_snd.aemeasurable
          (by rw [show π.map Prod.snd = measPow q m from Measure.snd_prod]; exact rnDeriv_measPow_of_ac hq_ac m)
      filter_upwards [hμπ_ac.ae_le (rnDeriv_prod_of_ac (measPow_ac_of_ac hp_ac m) (measPow_ac_of_ac hq_ac m)),
        hμπ_ac.ae_le hae_fst, hμπ_ac.ae_le hae_snd, hpos_p, hpos_q] with rc h1 h2 h3 hpp hqq
      rw [h1, h2, h3]
      exact ENNReal.mul_pos (Finset.prod_ne_zero_iff.mpr fun i _ => (hpp i).ne')
        (Finset.prod_ne_zero_iff.mpr fun j _ => (hqq j).ne')
    have hμν_ac : μ_arr ≪ ν := by
      intro s hs0
      obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs0
      have hint0 : ∫⁻ rc in t, ν.rnDeriv π rc ∂π = 0 := by rwa [Measure.setLIntegral_rnDeriv hνπ_ac _]
      have hzero_ae : ∀ᵐ rc ∂π, rc ∈ t → ν.rnDeriv π rc = 0 :=
        (ae_restrict_iff' htm).mp ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hint0)
      have hnull_pos : π (t ∩ { rc | 0 < ν.rnDeriv π rc }) = 0 :=
        measure_mono_null (fun rc ⟨h1, h2⟩ => by intro h; exact h2.ne' (h h1)) (ae_iff.mp hzero_ae)
      have hμ_t0 : μ_arr t = 0 :=
        measure_mono_null (fun rc hrc => by
          by_cases hp : 0 < ν.rnDeriv π rc; exact Or.inl ⟨hrc, hp⟩; exact Or.inr hp)
          (measure_union_null (hμπ_ac hnull_pos) (ae_iff.mp hμ_pos))
      exact measure_mono_null hst hμ_t0
    have hllr_eq := hllr_decomp hμν_ac hp_ac hq_ac
    have hint_p : Integrable (fun rc : (Fin m → R) × (Fin m → C) => ∑ i : Fin m, llr p' p (rc.1 i)) μ_arr :=
      integrable_finsetSum _ fun i _ => by
        have h1 : Integrable (llr p' p) (μ_arr.map (fun rc => rc.1 i)) := by rw [hR i]; exact hp_int
        exact (integrable_map_measure (stronglyMeasurable_llr p' p).aestronglyMeasurable
          ((measurable_pi_apply i).comp measurable_fst).aemeasurable).mp h1
    have hint_q : Integrable (fun rc : (Fin m → R) × (Fin m → C) => ∑ j : Fin m, llr q' q (rc.2 j)) μ_arr :=
      integrable_finsetSum _ fun j _ => by
        have h1 : Integrable (llr q' q) (μ_arr.map (fun rc => rc.2 j)) := by rw [hC j]; exact hq_int
        exact (integrable_map_measure (stronglyMeasurable_llr q' q).aestronglyMeasurable
          ((measurable_pi_apply j).comp measurable_snd).aemeasurable).mp h1
    have hμν_int : Integrable (llr μ_arr ν) μ_arr := by
      have hsub : llr μ_arr ν =ᵐ[μ_arr] fun rc =>
          llr μ_arr π rc - ((∑ i : Fin m, llr p' p (rc.1 i)) + (∑ j : Fin m, llr q' q (rc.2 j))) := by
        filter_upwards [hllr_eq] with rc hrc; linarith
      exact (integrable_congr hsub.symm).mp (hμπ_int.sub (hint_p.add hint_q))
    rw [klDiv_of_ac_of_integrable hμπ_ac hμπ_int, klDiv_of_ac_of_integrable hμν_ac hμν_int,
      klDiv_of_ac_of_integrable hp_ac hp_int, klDiv_of_ac_of_integrable hq_ac hq_int]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    have hnn1 : 0 ≤ ∫ rc, llr μ_arr ν rc ∂μ_arr := by
      simpa [measureReal_def] using integral_llr_add_sub_measure_univ_nonneg hμν_ac hμν_int
    have hnn2 : 0 ≤ ∫ r, llr p' p r ∂p' := by
      simpa [measureReal_def] using integral_llr_add_sub_measure_univ_nonneg hp_ac hp_int
    have hnn3 : 0 ≤ ∫ c, llr q' q c ∂q' := by
      simpa [measureReal_def] using integral_llr_add_sub_measure_univ_nonneg hq_ac hq_int
    rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
      ← ENNReal.ofReal_add hnn1 (mul_nonneg (Nat.cast_nonneg m) hnn2),
      ← ENNReal.ofReal_add (add_nonneg hnn1 (mul_nonneg (Nat.cast_nonneg m) hnn2))
        (mul_nonneg (Nat.cast_nonneg m) hnn3)]
    congr 1
    have hint_pi : ∀ i : Fin m, Integrable (fun rc : (Fin m → R) × (Fin m → C) => llr p' p (rc.1 i)) μ_arr := fun i => by
      have h1 : Integrable (llr p' p) (μ_arr.map (fun rc => rc.1 i)) := by rw [hR i]; exact hp_int
      exact (integrable_map_measure (stronglyMeasurable_llr p' p).aestronglyMeasurable
        ((measurable_pi_apply i).comp measurable_fst).aemeasurable).mp h1
    have hint_qj : ∀ j : Fin m, Integrable (fun rc : (Fin m → R) × (Fin m → C) => llr q' q (rc.2 j)) μ_arr := fun j => by
      have h1 : Integrable (llr q' q) (μ_arr.map (fun rc => rc.2 j)) := by rw [hC j]; exact hq_int
      exact (integrable_map_measure (stronglyMeasurable_llr q' q).aestronglyMeasurable
        ((measurable_pi_apply j).comp measurable_snd).aemeasurable).mp h1
    rw [integral_congr_ae hllr_eq,
      integral_add (f := fun rc => llr μ_arr ν rc + ∑ i : Fin m, llr p' p (rc.1 i)) (hμν_int.add hint_p) hint_q,
      integral_add (f := llr μ_arr ν) hμν_int hint_p,
      integral_finsetSum _ (fun i _ => hint_pi i),
      integral_finsetSum _ (fun j _ => hint_qj j)]
    have hsum_p : ∑ i : Fin m, ∫ rc, llr p' p (rc.1 i) ∂μ_arr = (m : ℝ) * ∫ r, llr p' p r ∂p' := by
      have hterm : ∀ i : Fin m, ∫ rc, llr p' p (rc.1 i) ∂μ_arr = ∫ r, llr p' p r ∂p' := fun i => by
        have h1 := integral_map (μ := μ_arr) (φ := fun rc : (Fin m → R) × (Fin m → C) => rc.1 i)
          ((measurable_pi_apply i).comp measurable_fst).aemeasurable
          (stronglyMeasurable_llr p' p).aestronglyMeasurable
        rw [hR i] at h1; exact h1.symm
      simp [hterm]
    have hsum_q : ∑ j : Fin m, ∫ rc, llr q' q (rc.2 j) ∂μ_arr = (m : ℝ) * ∫ c, llr q' q c ∂q' := by
      have hterm : ∀ j : Fin m, ∫ rc, llr q' q (rc.2 j) ∂μ_arr = ∫ c, llr q' q c ∂q' := fun j => by
        have h1 := integral_map (μ := μ_arr) (φ := fun rc : (Fin m → R) × (Fin m → C) => rc.2 j)
          ((measurable_pi_apply j).comp measurable_snd).aemeasurable
          (stronglyMeasurable_llr q' q).aestronglyMeasurable
        rw [hC j] at h1; exact h1.symm
      simp [hterm]
    rw [hsum_p, hsum_q]

end

end SmallParameterStandardMap.TwoPeak.R18
