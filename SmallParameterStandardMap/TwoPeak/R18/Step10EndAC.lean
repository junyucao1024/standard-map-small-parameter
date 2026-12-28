module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2a_StageProbeLaw
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section

/-!
# R18 Step 10. Endpoint laws of the trimmed valley coupling

At both offset scales, saturation compares the prelimit record law to the normalized
whole high-pair law up to a vanishing error. A further subsequence of that reference
law admits a coupled selection limit. Domination passes to the original coupled limit,
giving regular endpoints, absolutely continuous action and crossing laws, and absence
of height ties for each fixed real shift.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal Topology

noncomputable section

/-- A uniform setwise bound with a vanishing additive error passes to coupled limits.
Use a compact inner approximation and an open outer approximation so that indicators
need only stabilize on the two separated regions. -/
lemma map_le_smul_of_ae_tendsto_error {K Ω Ω' : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : ℕ → Ω → K} {g : ℕ → Ω' → K} {F : Ω → K} {G : Ω' → K}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hF : Measurable F) (hG : Measurable G)
    (htf : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (htg : ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    {c : ℝ} (hc : 0 ≤ c) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ B : Set K, MeasurableSet B →
      (μ (f n ⁻¹' B)).toReal ≤ c * (ν (g n ⁻¹' B)).toReal + ε n) :
    μ.map F ≤ ENNReal.ofReal c • ν.map G := by
  have : IsFiniteMeasure (ENNReal.ofReal c • ν.map G) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [hA.measure_eq_iSup_isCompact (μ := μ.map F)]
  refine iSup₂_le fun T hTA => iSup_le fun hT => le_trans ?_ (measure_mono hTA)
  rw [hT.measure_eq_iInf_isOpen (μ := ENNReal.ofReal c • ν.map G)]
  refine le_iInf₂ fun U hTU => le_iInf fun hU => ?_
  obtain ⟨V, hV, hTV, hVU⟩ := hT.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hTU)
  let s (n : ℕ) := F ⁻¹' T ∩ f n ⁻¹' V
  let t (n : ℕ) := G ⁻¹' U ∪ g n ⁻¹' V
  have hs : Tendsto (fun n => μ (s n)) atTop (𝓝 (μ (F ⁻¹' T))) := by
    have hm := hT.measurableSet.preimage hF
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hm
      (fun n => hm.inter (hV.measurableSet.preimage (hf n))) ?_
    filter_upwards [htf] with x hx
    by_cases hxT : F x ∈ T
    · exact (hx.eventually (hV.mem_nhds (hTV hxT))).mono fun _ h' =>
        ⟨fun h'' => h''.1, fun _ => ⟨hxT, h'⟩⟩
    · exact Eventually.of_forall fun _ => ⟨fun h' => h'.1, fun h' => (hxT h').elim⟩
  have ht : Tendsto (fun n => ν (t n)) atTop (𝓝 (ν (G ⁻¹' U))) := by
    have hm := hU.measurableSet.preimage hG
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hm
      (fun n => hm.union (hV.measurableSet.preimage (hg n))) ?_
    filter_upwards [htg] with x hx
    by_cases hxU : G x ∈ U
    · exact Eventually.of_forall fun _ => ⟨fun _ => hxU, Or.inl⟩
    · have hxV : G x ∈ (closure V)ᶜ := fun h' => hxU (hVU h')
      exact (hx.eventually (isClosed_closure.isOpen_compl.mem_nhds hxV)).mono fun _ h' =>
        ⟨fun h'' => h''.elim id (fun hv => (h' (subset_closure hv)).elim), Or.inl⟩
  rw [Measure.map_apply hF hT.measurableSet, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hG hU.measurableSet, ← ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  have hlim := ((ENNReal.tendsto_toReal (measure_ne_top ν (G ⁻¹' U))).comp ht).const_mul c
  rw [← add_zero (c * _)]
  refine le_of_tendsto_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hs)
    (hlim.add hε) ?_
  filter_upwards [h] with n hn
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_right)).trans
    ((hn V hV.measurableSet).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono subset_union_right)) hc) _))

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
  {Ω : Type} [MeasurableSpace Ω] {π : Measure Ω}

/-- The error in the unnormalized lower-pair comparison, before division by retained mass. -/
def endSaturationError (S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap)
    (i : ℕ) : ℝ :=
  2 * (S.J_seq i * (5 + 24 * L.C₂) / S.D_seq i) +
    2 * (highPairMeas (L.SL (S.sub' i)) (S.J_seq i)
      { p | valleyCount (L.SL (S.sub' i)) 1 (S.D_seq i) p = 0 }).toReal

lemma AsymptoticMainArraySeq.trimLaw_scale_le (A : AsymptoticMainArraySeq L SD_all S)
    (n : ℕ) {δ q : ℝ} (hδ : 0 < δ) (hZ : δ ≤ (A.Zact n).toReal)
    (hq : q = 1 ∨ q = 99 / 100)
    {B : Set (LiftState Torus × ℝ)} (hB : MeasurableSet B) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let D := S.D_seq (A.sub₀ n)
    (A.trimLaw n { p | (p.1, q * p.2) ∈ B }).toReal ≤
      (100 / 99 * δ⁻¹) * (valleyMeas SL D B).toReal := by
  intro SL D
  have hZp := hδ.trans_le hZ
  have hZn : A.Zact n ≠ 0 := fun h => by rw [h, ENNReal.toReal_zero] at hZp; exact lt_irrefl _ hZp
  have hD : 0 < D := zero_lt_one.trans_le (A.hD1 n)
  have hμ : highPairMeas SL 1 univ < ⊤ :=
    lt_of_le_of_lt (highPairMeas_le_pairMeas SL 1 univ) (pairMeas_univ_lt_top SL)
  have hν : valleyMeas SL D B < ⊤ := (measure_mono (subset_univ B)).trans_lt
    ((map_upperPairMap_le_and_total_mass_le SL L.hC₂_pos zero_lt_one hD).2.2.trans_lt
      (ENNReal.add_lt_top.mpr ⟨hμ, ENNReal.ofReal_lt_top⟩))
  have hle : A.trimLaw n { p | (p.1, q * p.2) ∈ B } ≤
      ENNReal.ofReal (100 / 99) * (A.Zact n)⁻¹ * valleyMeas SL D B := by
    rcases hq with rfl | rfl
    · simp only [one_mul]
      refine (A.trimLaw_dom n hB).1.trans (mul_le_mul_left ?_ _)
      exact le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (100 / 99))
    · exact (A.trimLaw_dom n hB).2
  have hle' := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hZn)) hν.ne) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 100 / 99)] at hle'
  exact hle'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inv_anti₀ hδ hZ) (by norm_num)) ENNReal.toReal_nonneg)

private lemma AsymptoticMainArraySeq.trimLaw_lower_le (A : AsymptoticMainArraySeq L SD_all S)
    (n : ℕ) {δ q : ℝ} (hδ : 0 < δ) (hZ : δ ≤ (A.Zact n).toReal)
    (hq : q = 1 ∨ q = 99 / 100)
    (hJ : 0 < S.J_seq (A.sub₀ n)) (hJD : S.J_seq (A.sub₀ n) ≤ S.D_seq (A.sub₀ n))
    (hmass : 0 < highPairMeas (L.SL (S.sub' (A.sub₀ n))) (S.J_seq (A.sub₀ n)) univ)
    {B : Set (LiftState Torus × ℝ)} (hB : MeasurableSet B) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let J := S.J_seq (A.sub₀ n)
    (A.trimLaw n { p | lowerPairMap SL (p.1, q * p.2) ∈ B }).toReal ≤
      (100 / 99 * δ⁻¹) * (5 + 24 * L.C₂) * (normSelMeas SL J univ B).toReal +
      (100 / 99 * δ⁻¹) * endSaturationError S (A.sub₀ n) := by
  intro SL J
  have hμ : highPairMeas SL J univ ≤ pairMeas SL univ :=
    highPairMeas_le_pairMeas SL J univ
  have hμf := (hμ.trans_lt (pairMeas_univ_lt_top SL)).ne
  have heq : (highPairMeas SL J B).toReal =
      (highPairMeas SL J univ).toReal * (normSelMeas SL J univ B).toReal := by
    rw [normSelMeas, Measure.restrict_univ, Measure.smul_apply, smul_eq_mul, ← ENNReal.toReal_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel hmass.ne' hμf, one_mul]
  have hμb := ENNReal.toReal_le_of_le_ofReal (by linarith [L.hC₂_pos] : 0 ≤ 5 + 24 * L.C₂)
    (hμ.trans (pairMeas_univ_le_five_add SL))
  have hs := (stage_saturation_bounds SL L.hC₂_pos hJ hJD).2.2.2.2.1 B hB
  have h1 := sub_le_iff_le_add'.mp (abs_le.mp hs.1).2
  rw [heq] at h1
  refine (A.trimLaw_scale_le n hδ hZ hq (hB.preimage (measurable_lowerPairMap SL))).trans ?_
  rw [mul_assoc (100 / 99 * δ⁻¹) (5 + 24 * L.C₂), ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (h1.trans (add_le_add_left (mul_le_mul_of_nonneg_right hμb ENNReal.toReal_nonneg) _))
    (by positivity)

/-- A marginal dominated by the canonical path law times Lebesgue measure has
absolutely continuous action and no ties at any fixed translated height. -/
private lemma end_action_ac_notie {W : Ω → KLimPath} {U : Ω → ℝ}
    (hW : Measurable W) (hU : Measurable U)
    (hAC : π.map (fun ω => (W ω, U ω)) ≪ (L.μ_K.map canonKLim).prod (volume : Measure ℝ)) :
    π.map (fun ω => (limX (W ω) 0).1) ≪ (volume : Measure ℝ) ∧
    ∀ r : ℝ, ∀ᵐ ω ∂π, ∀ t : ℤ, limH D_plus D_minus L.C₁ (W ω) t ≠ U ω - r := by
  have _ := L.isProb_K
  constructor
  · apply limitingAction_ac ((measurable_limX 0).comp hW)
    have hw := hAC.map measurable_fst
    rw [Measure.map_map measurable_fst (hW.prodMk hU), Measure.map_fst_prod] at hw
    have hw' : π.map W ≪ L.μ_K.map canonKLim := hw.trans Measure.smul_absolutelyContinuous
    have hx := hw'.map (measurable_limX 0)
    rw [Measure.map_map (measurable_limX 0) hW, Measure.map_map (measurable_limX 0) measurable_canonKLim,
      show (fun w => limX w 0) ∘ canonKLim = fun w => limX w 0 from
        funext fun _ => unsqFast_sqFast _, L.marg_zero] at hx
    exact hx
  · intro r
    refine ae_all_iff.mpr fun t => ?_
    let B : Set (KLimPath × ℝ) := { p | limH D_plus D_minus L.C₁ p.1 t = p.2 - r }
    have hB : MeasurableSet B := measurableSet_eq_fun
      ((measurable_limH D_plus D_minus L.C₁ t).comp measurable_fst) (measurable_snd.sub measurable_const)
    have h0 : ((L.μ_K.map canonKLim).prod (volume : Measure ℝ)) B = 0 := by
      rw [Measure.prod_apply hB]
      have hs : ∀ w, volume (Prod.mk w ⁻¹' B) = 0 := fun w => by
        rw [show Prod.mk w ⁻¹' B = {limH D_plus D_minus L.C₁ w t + r} by
          ext u; simp only [B, mem_preimage, mem_ofPred_eq, mem_singleton_iff]; constructor <;> intro h <;> linarith]
        exact Real.volume_singleton
      simp_rw [hs]; simp
    have h := hAC h0
    rw [Measure.map_apply (hW.prodMk hU) hB] at h
    rw [ae_iff]; simp only [not_not]; exact h

/-- Transfer the conditional crossing-volume criterion along absolute continuity
of the endpoint record laws. -/
private lemma end_crossing_ac_of_map_ac {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {E : Ω → EndRecSpace} {E' : Ω' → EndRecSpace} {γ : ℝ} {X : EndRecSpace → LabeledCrossing γ}
    (hE : Measurable E) (hE' : Measurable E') (h : π.map E ≪ ν.map E')
    (hX : MeasurableCrossingRV X) (hAC : IsCrossingVolumeAC ν (fun ω => X (E' ω))) :
    IsCrossingVolumeAC π (fun ω => X (E ω)) := by
  intro N hN hnull
  let B := { e : EndRecSpace | ((X e).label.schedule.isAlternating, (X e).label.scale,
    (X e).label.multiplier, (X e).point.1.val, (X e).point.2, Real.log (norm2 (X e).Y)) ∈ N }
  have hB : MeasurableSet B := by
    unfold MeasurableCrossingRV at hX
    have hY := hX.snd.snd.snd.snd.snd.snd
    exact hN.preimage (hX.fst.prodMk (hX.snd.fst.prodMk (hX.snd.snd.fst.prodMk
      (hX.snd.snd.snd.fst.prodMk (hX.snd.snd.snd.snd.fst.prodMk
        (Real.measurable_log.comp (((hY.fst.pow_const 2).add (hY.snd.pow_const 2)).sqrt)))))))
  change π (E ⁻¹' B) = 0
  rw [← Measure.map_apply hE hB]
  apply h
  rw [Measure.map_apply hE' hB]
  exact hAC N hN hnull

private lemma end_law_of_selection_ac (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {δ : ℝ}
    (CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq
      (fun _ => univ) δ Unit (fun _ _ => ()))
    {E : Ω → EndRecSpace} (hE : Measurable E)
    (h : let _ := CS.mΩ_s
      π.map E ≪ CS.ℙ_s.map (fun ω =>
      ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω))))) :
    (∀ r : ℝ, ∀ᵐ ω ∂π,
      (∀ t : ℤ, limH D_plus D_minus L.C₁ (E ω).1.1 t ≠ unsquashReal (E ω).1.2 - r) ∧
      (∀ t : ℤ, limH D_plus D_minus L.C₁ (E ω).2.1 t ≠ unsquashReal (E ω).2.2 - r)) ∧
    (∀ᵐ ω ∂π, E ω ∈ GoodEndRecSet D_plus D_minus L.C₁ hC) ∧
    π.map (fun ω => (limX (E ω).1.1 0).1) ≪ (volume : Measure ℝ) ∧
    π.map (fun ω => (limX (E ω).2.1 0).1) ≪ (volume : Measure ℝ) ∧
    ∀ side : Bool, IsCrossingVolumeAC π (fun ω => endCrossing hDp hDm hC side (E ω)) := by
  let _ := CS.mΩ_s
  let E' : CS.Ω_s → EndRecSpace := fun ω =>
      ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)))
  have hE' : Measurable E' :=
    (CS.measurable_w_L.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_L)).prodMk
    (CS.measurable_w_R.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_R))
  have hside : ∀ {P : EndRecSpace → KLimPath × I1} (hP : Measurable P)
      {w : CS.Ω_s → KLimPath} {u : CS.Ω_s → ℝ}
      (heq : ∀ ω, P (E' ω) = (w ω, squashToI1 (u ω))) {B : Set (KLimPath × ℝ)},
      CS.ℙ_s.map (fun ω => (w ω, u ω)) ≤ ENNReal.ofReal δ⁻¹ •
        ((L.μ_K.map canonKLim).prod (volume : Measure ℝ)).restrict B →
      π.map (fun ω => ((P (E ω)).1, unsquashReal (P (E ω)).2)) ≪
        (L.μ_K.map canonKLim).prod (volume : Measure ℝ) := by
    intro P hP w u heq B hdom
    let g (e : EndRecSpace) := ((P e).1, unsquashReal (P e).2)
    have hg : Measurable g :=
      hP.fst.prodMk (measurable_unsquashReal.comp (measurable_subtypeVal.comp hP.snd))
    have hgE : g ∘ E' = fun ω => (w ω, u ω) := funext fun ω => by
      simp only [Function.comp_apply, g, heq, unsquashReal_squashToI1]
    have hmap : (π.map E).map g ≪ (CS.ℙ_s.map E').map g := h.map hg
    rw [Measure.map_map hg hE, Measure.map_map hg hE', hgE] at hmap
    exact hmap.trans ((Measure.absolutelyContinuous_of_le_smul hdom).trans
      Measure.restrict_le_self.absolutelyContinuous)
  obtain ⟨haL, htL⟩ := end_action_ac_notie hE.fst.fst
    (measurable_unsquashReal.comp (measurable_subtypeVal.comp hE.fst.snd))
    (hside measurable_fst (fun _ => rfl) CS.left_dom)
  obtain ⟨haR, htR⟩ := end_action_ac_notie hE.snd.fst
    (measurable_unsquashReal.comp (measurable_subtypeVal.comp hE.snd.snd))
    (hside measurable_snd (fun _ => rfl) CS.right_dom)
  refine ⟨fun r => (htL r).and (htR r), ?_, haL, haR, fun side => ?_⟩
  · have hgood : ∀ᵐ e ∂CS.ℙ_s.map E', e ∈ GoodEndRecSet D_plus D_minus L.C₁ hC :=
      (ae_map_iff hE'.aemeasurable (measurableSet_GoodEndRecSet _ _ _ _)).mpr
        (ae_mem_GoodEndRecSet hDp hDm L hℓ_nn hℓ_lt CS)
    exact ae_of_ae_map hE.aemeasurable (h.ae_le hgood)
  · refine end_crossing_ac_of_map_ac hE hE' h (measurableCrossingRV_endCrossing hDp hDm hC side) ?_
    obtain ⟨_, _, _, hL, hR, _⟩ :=
      coupledSelectionLimit_crossings hDp hDm L hℓ_nn hℓ_lt CS (D_exc := ∅) countable_empty
    cases side
    · simpa only [endCrossing, E', Bool.false_eq_true, ↓reduceIte, unsquashReal_squashToI1] using hR
    · simpa only [endCrossing, E', ↓reduceIte, unsquashReal_squashToI1] using hL

/-- Positivity of the common lower bound on the normalizing masses of the trimmed laws. -/
lemma trim_mass_lower_pos (hC : 0 < C) (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    0 < (25 / 64 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2) := by
  have h := ENNReal.toReal_strict_mono (limitingMeanExponent_lt_top D_plus D_minus hC).ne hℓ_lt
  rw [ENNReal.toReal_ofReal hℓ_nn] at h
  linarith

variable [IsProbabilityMeasure π]

/-- Compare any coupled endpoint limit at a trimmed offset to the whole high-pair
limit. The comparison also gives a separate full-measure non-tie event for every
fixed real height translation. -/
theorem AsymptoticMainArraySeq.trimLaw_end_ac_notie
    (A : AsymptoticMainArraySeq L SD_all S)
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    {v : ℕ → Ω → LiftState Torus × ℝ} (hv : ∀ m, MeasurePreserving (v m) π (A.trimLaw (sub m)))
    {q : ℝ} (hq : q = 1 ∨ q = 99 / 100)
    {E : Ω → EndRecSpace} (hE : Measurable E)
    (ht : ∀ᵐ ω ∂π, Tendsto (fun m => stageEndRec L (S.sub' ∘ A.sub₀) (sub m)
      (lowerPairMap (L.SL (S.sub' (A.sub₀ (sub m)))) ((v m ω).1, q * (v m ω).2))) atTop (𝓝 (E ω))) :
    (∀ r : ℝ, ∀ᵐ ω ∂π,
      (∀ t : ℤ, limH D_plus D_minus L.C₁ (E ω).1.1 t ≠ unsquashReal (E ω).1.2 - r) ∧
      (∀ t : ℤ, limH D_plus D_minus L.C₁ (E ω).2.1 t ≠ unsquashReal (E ω).2.2 - r)) ∧
    (∀ᵐ ω ∂π, E ω ∈ GoodEndRecSet D_plus D_minus L.C₁ hC) ∧
    π.map (fun ω => (limX (E ω).1.1 0).1) ≪ (volume : Measure ℝ) ∧
    π.map (fun ω => (limX (E ω).2.1 0).1) ≪ (volume : Measure ℝ) ∧
    ∀ side : Bool, IsCrossingVolumeAC π (fun ω => endCrossing hDp hDm hC side (E ω)) := by
  let M := ((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2
  let δ := (25 / 64 : ℝ) * M
  have hδ : 0 < δ := trim_mass_lower_pos hC hℓ_nn hℓ_lt
  have hδM : δ < M := by dsimp only [δ] at *; linarith
  have hev : ∀ᶠ i in atTop, 0 < S.J_seq i ∧ S.J_seq i ≤ S.D_seq i ∧
      ENNReal.ofReal δ ≤ highPairMeas (L.SL (S.sub' i)) (S.J_seq i) univ := by
    filter_upwards [S.tendsto_J.eventually_gt_atTop 0, S.tendsto_D.eventually_gt_atTop 0,
      S.tendsto_J_div_D.eventually (gt_mem_nhds zero_lt_one),
      S.tendsto_highMass.eventually (lt_mem_nhds hδM)] with i hJ hD hdiv hm
    exact ⟨hJ, ((div_lt_one hD).mp hdiv).le, ENNReal.ofReal_le_of_le_toReal hm.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((A.hsub₀_mono.comp hsub).tendsto_atTop.eventually hev)
  have hadd : StrictMono (fun n : ℕ => n + N) := fun _ _ h => Nat.add_lt_add_right h N
  let i (n : ℕ) := A.sub₀ (sub (n + N))
  have hi : StrictMono i := A.hsub₀_mono.comp (hsub.comp hadd)
  have hp : ∀ n, 0 < S.J_seq (i n) ∧ S.J_seq (i n) ≤ S.D_seq (i n) ∧
      ENNReal.ofReal δ ≤ highPairMeas (L.SL (S.sub' (i n))) (S.J_seq (i n)) univ :=
    fun n => hN (n + N) (Nat.le_add_left _ _)
  obtain ⟨CS⟩ := exists_coupledSelectionLimit L (S.strictMono_sub'.comp hi)
    (J_seq := S.J_seq ∘ i) (fun n => (hp n).1) (S.tendsto_J.comp hi.tendsto_atTop)
    (S.tendsto_width_L1.comp hi.tendsto_atTop) (Sel := fun _ => univ)
    hδ (fun n => (hp n).2.2) Unit (fun _ _ => ()) (fun _ => measurable_const)
  let _ := CS.mΩ_s
  have _ := CS.isProb_s
  let E' : CS.Ω_s → EndRecSpace := fun ω =>
      ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)))
  let m (n : ℕ) := CS.sub_s n + N
  let R (n : ℕ) := stageEndRec L (S.sub' ∘ A.sub₀) (sub (m n))
  let SL (n : ℕ) := L.SL (S.sub' (i (CS.sub_s n)))
  let f (n : ℕ) (ω : Ω) := R n (lowerPairMap (SL n) ((v (m n) ω).1, q * (v (m n) ω).2))
  let g (n : ℕ) (ω : CS.Ω_s) := R n (CS.stg n ω)
  have hm : StrictMono m := hadd.comp CS.strictMono_sub_s
  have hR : ∀ n, Measurable (R n) := fun _ => measurable_stageEndRec _ _ _
  have hf : ∀ n, Measurable (f n) := fun n => (hR n).comp <|
    (measurable_lowerPairMap (SL n)).comp <| (hv (m n)).measurable.fst.prodMk
      (measurable_const.mul (hv (m n)).measurable.snd)
  have hg : ∀ n, Measurable (g n) := fun n => (hR n).comp (CS.measurable_stg n)
  have hE' : Measurable E' :=
    (CS.measurable_w_L.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_L)).prodMk
    (CS.measurable_w_R.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_R))
  have htf : ∀ᵐ ω ∂π, Tendsto (fun n => f n ω) atTop (𝓝 (E ω)) :=
    ht.mono fun _ h => h.comp hm.tendsto_atTop
  have htg : ∀ᵐ ω ∂CS.ℙ_s, Tendsto (fun n => g n ω) atTop (𝓝 (E' ω)) := by
    filter_upwards [CS.ae_tendsto] with ω h
    exact (h.1.prodMk_nhds (continuous_squashToI1.continuousAt.tendsto.comp h.2.1)).prodMk_nhds
      (h.2.2.1.prodMk_nhds (continuous_squashToI1.continuousAt.tendsto.comp h.2.2.2.1))
  have herr : Tendsto (endSaturationError S) atTop (𝓝 0) :=
    (saturation_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
      L L.hC₂_pos hℓ_nn hℓ_lt SD_all S hRP hVLR).1
  have hε := (herr.comp (hi.comp CS.strictMono_sub_s).tendsto_atTop).const_mul (100 / 99 * δ⁻¹)
  rw [mul_zero] at hε
  have hc : 0 ≤ (100 / 99 * δ⁻¹) * (5 + 24 * L.C₂) :=
    mul_nonneg (by positivity) (by linarith [L.hC₂_pos])
  have _ : BorelSpace KLimStep := inferInstance
  have _ : BorelSpace KLimPath := Pi.borelSpace
  refine end_law_of_selection_ac hDp hDm hℓ_nn hℓ_lt CS hE
    (Measure.absolutelyContinuous_of_le_smul
      (map_le_smul_of_ae_tendsto_error hf hg hE hE' htf htg hc hε ?_))
  refine Eventually.of_forall fun n B hB => ?_
  let T := R n ⁻¹' B
  let P := { p : LiftState Torus × ℝ | lowerPairMap (SL n) (p.1, q * p.2) ∈ T }
  have hT : MeasurableSet T := hB.preimage (hR n)
  have hP : MeasurableSet P := hT.preimage ((measurable_lowerPairMap (SL n)).comp
    (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
  rw [show f n ⁻¹' B = v (m n) ⁻¹' P from rfl, show g n ⁻¹' B = CS.stg n ⁻¹' T from rfl,
    (hv _).measure_preimage hP.nullMeasurableSet, (CS.stg_mp _).measure_preimage hT.nullMeasurableSet]
  obtain ⟨hJ, hJD, hmass⟩ := hp (CS.sub_s n)
  exact A.trimLaw_lower_le (sub (m n)) hδ (A.hZ_ge _) hq hJ hJD
    ((ENNReal.ofReal_pos.mpr hδ).trans_le hmass) hT

/-- Regularity and absolute continuity of both limiting actions and inward crossings
at either the main offset or the reduced probe offset. -/
theorem AsymptoticMainArraySeq.trimLaw_end_ac
    (A : AsymptoticMainArraySeq L SD_all S)
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    {v : ℕ → Ω → LiftState Torus × ℝ} (hv : ∀ m, MeasurePreserving (v m) π (A.trimLaw (sub m)))
    {q : ℝ} (hq : q = 1 ∨ q = 99 / 100)
    {E : Ω → EndRecSpace} (hE : Measurable E)
    (ht : ∀ᵐ ω ∂π, Tendsto (fun m => stageEndRec L (S.sub' ∘ A.sub₀) (sub m)
      (lowerPairMap (L.SL (S.sub' (A.sub₀ (sub m)))) ((v m ω).1, q * (v m ω).2))) atTop (𝓝 (E ω))) :
    (∀ᵐ ω ∂π, E ω ∈ GoodEndRecSet D_plus D_minus L.C₁ hC) ∧
    π.map (fun ω => (limX (E ω).1.1 0).1) ≪ (volume : Measure ℝ) ∧
    π.map (fun ω => (limX (E ω).2.1 0).1) ≪ (volume : Measure ℝ) ∧
    ∀ side : Bool, IsCrossingVolumeAC π (fun ω => endCrossing hDp hDm hC side (E ω)) :=
  (A.trimLaw_end_ac_notie hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    hℓ_nn hℓ_lt hRP hVLR hsub hv hq hE ht).2

end

end SmallParameterStandardMap.TwoPeak.R18
