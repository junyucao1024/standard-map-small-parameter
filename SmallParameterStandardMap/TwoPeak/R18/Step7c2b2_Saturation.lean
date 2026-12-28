module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c2a2_UncutExclusion
public import SmallParameterStandardMap.TwoPeak.R18.Step7c2b1_ValleyMaps

@[expose] public section

/-!
# `R18` Step 7c2b2: `R12` Saturation & Dyadic Straddling Bounds

Proves the single-stage and `N_{1, D_n} = 0` saturation machinery (`R12` L90–96):
1. `uncut_one_tendsto_zero`: `μ_n(N_{1, D_n} = 0) → 0` from `uncut_selection_tendsto_zero` and
   `lintegral_valleyCount_diff_le`.
2. `ae_valley_upper_lower_heights`: `ω`-a.e., `pairHeight (upperPairMap SL q) = b - x` and on
   finite lower pairs `b + x ≤ pairHeight (lowerPairMap SL q)`.
3. `stage_saturation_bounds`: single-stage missing lower mass, excess count `∫ (N - 1)_+ dμ`,
   `μ(N ≠ 1)`, `ω(¬fin ∨ N(lower) ≠ 1)`, uniform total-variation bounds for both `lowerPairMap`
   and `upperPairMap`, total mass comparison `|ω(1) - μ(1)|`, and uniform dyadic straddling
   `ω{ s ≤ b ≤ 2 s } ≤ 4 * err` for every `s > 0`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. `μ(N_{1, D_n} = 0) → 0`, Total-Variation Saturation & Dyadic Straddling -/

/-- `R12` L90: `μ_n(N_{1, D_n} = 0) → 0` from `uncut_selection_tendsto_zero` and the band difference
estimate `lintegral_valleyCount_diff_le`. -/
theorem uncut_one_tendsto_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hC₂ : 0 < L.C₂) (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    (SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n)))
    {R_cap : ℕ → ℝ} (S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap)
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp) :
    Tendsto (fun n => (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
      { p | valleyCount (L.SL (S.sub' n)) 1 (S.D_seq n) p = 0 }).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := 5 + 24 * L.C₂
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  let a : ℝ := 1 + ε / (2 * M)
  have ha : 1 < a := by dsimp only [a]; linarith [div_pos hε (by linarith : 0 < 2 * M)]
  have hunc := uncut_selection_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR ha
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hunc (ε / 2) (by linarith)
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  set SL := L.SL (S.sub' n)
  set J := S.J_seq n
  set D := S.D_seq n
  have hunc_n : (highPairMeas SL J { p | valleyCount SL a D p = 0 }).toReal < ε / 2 := by
    have h := hN₀ n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
  have hdiff_le : highPairMeas SL J { p | valleyCount SL 1 D p = 0 ∧ valleyCount SL a D p ≠ 0 } ≤
      ENNReal.ofReal ((a - 1) * M) := by
    have hle_pair : highPairMeas SL J { p | valleyCount SL 1 D p = 0 ∧ valleyCount SL a D p ≠ 0 } ≤
        pairMeas SL { p | 1 ≤ valleyCount SL a D p - valleyCount SL 1 D p } := by
      have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } :=
        (measurableSet_le measurable_const (measurable_pairLag SL)).inter
          (measurableSet_le measurable_const (measurable_pairHeight SL))
      rw [highPairMeas, Measure.restrict_apply' hdom_m, pairMeas,
        Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL))]
      exact measure_mono fun p ⟨⟨h1, ha'⟩, hlag, _⟩ =>
        ⟨show 1 ≤ valleyCount SL a D p - valleyCount SL 1 D p by rw [h1, Nat.sub_zero]; exact Nat.pos_of_ne_zero ha', hlag⟩
    have hmarkov : pairMeas SL { p | 1 ≤ valleyCount SL a D p - valleyCount SL 1 D p } ≤
        ∫⁻ p, ((valleyCount SL a D p - valleyCount SL 1 D p : ℕ) : ℝ≥0∞) ∂(pairMeas SL) := by
      have hmeas : Measurable fun p : LiftState Torus × ℝ => ((valleyCount SL a D p - valleyCount SL 1 D p : ℕ) : ℝ≥0∞) :=
        (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
          ((measurable_valleyCount SL a D).sub (measurable_valleyCount SL 1 D))
      have h1 := mul_meas_ge_le_lintegral₀ (μ := pairMeas SL) hmeas.aemeasurable 1
      rw [one_mul] at h1
      exact (measure_mono fun p hp => by change (1 : ℝ≥0∞) ≤ _; exact_mod_cast hp).trans h1
    have hint := lintegral_valleyCount_diff_le SL (P_val := fun x => ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2)
      (measurableSet_lt measurable_const (measurable_valleySmallerRise SL)) zero_le_one ha.le
    have hnu_le : ∫⁻ x in { x | ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 },
        valleySmallerRise (SL.H x) x.2.2 ∂SL.ν ≤ ENNReal.ofReal M :=
      (setLIntegral_le_lintegral _ _).trans
        ((map_upperPeakMap_le_and_lintegral_valleySmallerRise_le SL).2.trans (pairMeas_univ_le_five_add SL))
    refine hle_pair.trans (hmarkov.trans (hint.trans ((mul_le_mul_of_nonneg_left hnu_le bot_le).trans ?_)))
    rw [← ENNReal.ofReal_mul (by linarith)]
  have hsplit : highPairMeas SL J { p | valleyCount SL 1 D p = 0 } ≤
      highPairMeas SL J { p | valleyCount SL a D p = 0 } +
      highPairMeas SL J { p | valleyCount SL 1 D p = 0 ∧ valleyCount SL a D p ≠ 0 } :=
    (measure_mono fun p hp => by
      by_cases ha0 : valleyCount SL a D p = 0; exact Or.inl ha0; exact Or.inr ⟨hp, ha0⟩).trans (measure_union_le _ _)
  have hfin1 : highPairMeas SL J { p | valleyCount SL a D p = 0 } ≠ ⊤ := by
    have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } :=
      (measurableSet_le measurable_const (measurable_pairLag SL)).inter
        (measurableSet_le measurable_const (measurable_pairHeight SL))
    have hle : highPairMeas SL J { p | valleyCount SL a D p = 0 } ≤ pairMeas SL univ := by
      rw [highPairMeas, Measure.restrict_apply' hdom_m, pairMeas, Measure.restrict_apply_univ]
      exact measure_mono fun p hp => hp.2.1
    exact (lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)).ne
  have htot : (highPairMeas SL J { p | valleyCount SL 1 D p = 0 }).toReal ≤
      (highPairMeas SL J { p | valleyCount SL a D p = 0 }).toReal + (a - 1) * M := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, ENNReal.ofReal_ne_top⟩)
      (hsplit.trans (add_le_add le_rfl hdiff_le))
    rwa [ENNReal.toReal_add hfin1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h1
  have haM : (a - 1) * M = ε / 2 := by dsimp only [a]; field_simp [hM_pos.ne']; ring
  linarith

/-- `ω`-a.e., `b < ∞`, ranks are injective, neither lower nor upper offset hits a height tie,
`pairHeight (upperPairMap SL q) = b - x`, and on finite lower pairs
`b + x ≤ pairHeight (lowerPairMap SL q)`. -/
theorem ae_valley_upper_lower_heights {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᵐ q ∂(valleyMeas SL D),
      q ∈ valleyDom SL D ∧
      valleySmallerRise (SL.H q.1) q.1.2.2 ≠ ⊤ ∧
      Function.Injective q.1.2.2 ∧
      (∀ t : ℤ, SL.H q.1 t ≠ -q.2) ∧
      (∀ t : ℤ, SL.H (upperPeakMap SL q).1 t ≠ -(upperPeakMap SL q).2) ∧
      pairHeight (SL.H (upperPairMap SL q).1) (upperPairMap SL q).2 =
        (valleySmallerRise (SL.H q.1) q.1.2.2).toReal - q.2 ∧
      (lowerPairFinite SL q →
        (valleySmallerRise (SL.H q.1) q.1.2.2).toReal + q.2 ≤
          pairHeight (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2) := by
  obtain ⟨_, hnull_inj, hm_tie, hnull_tie⟩ := prod_null_tie_and_inj SL
  have hnull_inj_v : valleyMeas SL D { q | ¬ Function.Injective q.1.2.2 } = 0 := by
    rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
    exact measure_mono_null inter_subset_left hnull_inj
  have hnull_tie_v : valleyMeas SL D { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } = 0 := by
    rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
    exact measure_mono_null inter_subset_left hnull_tie
  have hnull_fin_b : valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } = 0 := by
    rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
    have h0 : SL.ν { x | valleySmallerRise (SL.H x) x.2.2 = ⊤ } = 0 := by
      simpa only [not_ne_iff] using ae_iff.mp (ae_firstLowerDist_left_pos SL).2
    refine measure_mono_null inter_subset_left ?_
    rw [show { q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } =
      { x | valleySmallerRise (SL.H x) x.2.2 = ⊤ } ×ˢ univ by ext q; simp, Measure.prod_prod, h0, zero_mul]
  have hnull_up_tie : valleyMeas SL D { q | ∃ t : ℤ, SL.H (upperPeakMap SL q).1 t = -(upperPeakMap SL q).2 } = 0 := by
    have hup := (map_upperPeakMap_le_and_lintegral_valleySmallerRise_le SL).1
    have h1 : valleyMeas SL D { q | ∃ t : ℤ, SL.H (upperPeakMap SL q).1 t = -(upperPeakMap SL q).2 } ≤
        Measure.map (upperPeakMap SL) ((SL.ν.prod (volume : Measure ℝ)).restrict
          { p | 0 < p.2 ∧ ENNReal.ofReal p.2 < valleySmallerRise (SL.H p.1) p.1.2.2 })
          { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } := by
      rw [Measure.map_apply (measurable_upperPeakMap SL) hm_tie,
        Measure.restrict_apply (hm_tie.preimage (measurable_upperPeakMap SL)),
        valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D)]
      exact measure_mono fun q ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩
    have h3 : Measure.map (toPeakEnd SL) (pairMeas SL) { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } = 0 := by
      rw [(map_toPeakEnd_pairMeas_and_highPairMeas SL).1, Measure.restrict_apply hm_tie]
      exact measure_mono_null inter_subset_left hnull_tie
    exact le_antisymm ((h1.trans (Measure.le_iff'.mp hup _)).trans_eq h3) bot_le
  have hae_dom : ∀ᵐ q ∂(valleyMeas SL D), q ∈ valleyDom SL D := by
    rw [valleyMeas, ae_restrict_iff' (measurableSet_valleyDom SL D)]; exact Eventually.of_forall fun _ h => h
  filter_upwards [hae_dom,
    show ∀ᵐ q ∂(valleyMeas SL D), Function.Injective q.1.2.2 by rw [ae_iff]; exact hnull_inj_v,
    show ∀ᵐ q ∂(valleyMeas SL D), ∀ t : ℤ, SL.H q.1 t ≠ -q.2 by
      rw [ae_iff]; simpa only [not_forall, not_ne_iff] using hnull_tie_v,
    show ∀ᵐ q ∂(valleyMeas SL D), valleySmallerRise (SL.H q.1) q.1.2.2 ≠ ⊤ by
      rw [ae_iff]; simpa only [not_ne_iff] using hnull_fin_b,
    show ∀ᵐ q ∂(valleyMeas SL D), ∀ t : ℤ, SL.H (upperPeakMap SL q).1 t ≠ -(upperPeakMap SL q).2 by
      rw [ae_iff]; simpa only [not_forall, not_ne_iff] using hnull_up_tie]
    with q hq_dom hrinj hno_lo hfin_b hno_up
  set b₀ : ℝ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
  have hb_eq : valleySmallerRise (SL.H q.1) q.1.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hfin_b).symm
  have hq2_lt_b : q.2 < b₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq_dom.2.1.le).mp (hb_eq ▸ hq_dom.2.2)
  let dirQ := valleyQDir (SL.H q.1) q.1.2.2
  have hdirQ : dirQ = -1 ∨ dirQ = 1 := valleyQDir_eq_neg_one_or_one _ _
  have hsrQ : sideRise (SL.H q.1) q.1.2.2 dirQ = valleySmallerRise (SL.H q.1) q.1.2.2 := by
    unfold dirQ valleyQDir valleySmallerRise; split_ifs with h1 h2
    · exact (min_eq_left h1.le).symm
    · exact (min_eq_right h2.le).symm
    · have heq := le_antisymm (not_lt.mp h2) (not_lt.mp h1); simp [heq]
    · have heq := le_antisymm (not_lt.mp h2) (not_lt.mp h1); simp [heq]
  have hdQ2 : 2 ≤ firstLowerDist (SL.H q.1) q.1.2.2 dirQ := by
    by_contra hlt; push Not at hlt
    rcases (by omega : firstLowerDist (SL.H q.1) q.1.2.2 dirQ = 0 ∨ firstLowerDist (SL.H q.1) q.1.2.2 dirQ = 1) with h0 | h1
    · have : sideRise (SL.H q.1) q.1.2.2 dirQ = ⊤ := by unfold sideRise; simp [h0]
      rw [hsrQ] at this; exact hfin_b this
    · have : sideRise (SL.H q.1) q.1.2.2 dirQ = 0 := by unfold sideRise; simp [h1]
      rw [hsrQ] at this; exact not_lt_of_ge bot_le (this ▸ (ENNReal.ofReal_pos.mpr hq_dom.2.1).trans hq_dom.2.2)
  have hpkQ := sidePeakDate_spec hdirQ hrinj (SL.H_zero q.1) hdQ2
  have hHQ_eq : SL.H q.1 (valleyQDate (SL.H q.1) q.1.2.2) = b₀ := by
    have h1 : ENNReal.ofReal (SL.H q.1 (valleyQDate (SL.H q.1) q.1.2.2)) = valleySmallerRise (SL.H q.1) q.1.2.2 := by
      rw [← hsrQ]; exact hpkQ.2.1
    dsimp only [b₀]; rw [← h1, ENNReal.toReal_ofReal (show 0 ≤ SL.H q.1 (valleyQDate (SL.H q.1) q.1.2.2) from hpkQ.2.2.1)]
  have hup2_eq : (upperPeakMap SL q).2 = b₀ - q.2 := by unfold upperPeakMap; dsimp only; rw [hHQ_eq]
  have hper : ENNReal.ofReal (upperPeakMap SL q).2 < peakPersist (SL.H (upperPeakMap SL q).1) (upperPeakMap SL q).1.2.2 := by
    obtain ⟨sQ, hsQ1, hsQlt, hsQeq⟩ := hpkQ.1
    have hsQeq' : valleyQDate (SL.H q.1) q.1.2.2 = dirQ * (sQ : ℤ) := hsQeq
    have hq2_pos : 0 < q.2 := hq_dom.2.1
    have hfirstQ := firstLowerDist_spec (rfl : firstLowerDist (SL.H q.1) q.1.2.2 dirQ = _) (by omega)
    have hpersist_side : ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
        ENNReal.ofReal (upperPeakMap SL q).2 < peakPersistSide (SL.H (upperPeakMap SL q).1) (upperPeakMap SL q).1.2.2 dir := by
      intro dir hdir; unfold peakPersistSide upperPeakMap; dsimp only; rw [hHQ_eq]
      by_cases hsame : dir = dirQ
      · let d := firstLowerDist (SL.H q.1) q.1.2.2 dirQ
        refine lt_iSup_iff.mpr ⟨d - sQ - 1, ?_⟩
        have hcond : ∀ m ∈ Finset.range (d - sQ - 1 + 1),
            lexLt (SL.H (liftShiftZ (valleyQDate (SL.H q.1) q.1.2.2) q.1))
              (liftShiftZ (valleyQDate (SL.H q.1) q.1.2.2) q.1).2.2 (dir * ((m + 1 : ℕ) : ℤ)) 0 := fun m hm => by
          rw [Finset.mem_range] at hm; rw [lexLt_shiftZ, zero_add]
          by_cases hlt : sQ + (m + 1) < d
          · rw [show dir * ((m + 1 : ℕ) : ℤ) + valleyQDate (SL.H q.1) q.1.2.2 = dirQ * ((sQ + (m + 1) : ℕ) : ℤ) by rw [hsame, hsQeq']; push_cast; ring]
            exact hpkQ.2.2.2 (sQ + (m + 1)) (by omega) hlt (by rw [hsQeq]; rcases hdirQ with h | h <;> rw [h] <;> omega)
          · rw [show dir * ((m + 1 : ℕ) : ℤ) + valleyQDate (SL.H q.1) q.1.2.2 = dirQ * (d : ℤ) by
              rw [hsame, hsQeq']; rcases hdirQ with h | h <;> rw [h] <;> omega]
            exact lexLt_trans hfirstQ.1 (Or.inl (by rw [SL.H_zero, hHQ_eq]; linarith))
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), H_shiftZ,
          show dir * ((d - sQ - 1 + 1 : ℕ) : ℤ) + valleyQDate (SL.H q.1) q.1.2.2 = dirQ * (d : ℤ) by
            rw [hsame, hsQeq']; rcases hdirQ with h | h <;> rw [h] <;> omega, hHQ_eq]
        have hHd_le : SL.H q.1 (dirQ * (d : ℤ)) ≤ 0 := by
          rcases hfirstQ.1 with h | ⟨h, _⟩ <;> [rw [SL.H_zero] at h; rw [SL.H_zero] at h] <;> linarith
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      · have hopp : dir = -dirQ := by rcases hdir with rfl | rfl <;> rcases hdirQ with h | h <;> simp_all
        refine lt_iSup_iff.mpr ⟨sQ - 1, ?_⟩
        have hcond : ∀ m ∈ Finset.range (sQ - 1 + 1),
            lexLt (SL.H (liftShiftZ (valleyQDate (SL.H q.1) q.1.2.2) q.1))
              (liftShiftZ (valleyQDate (SL.H q.1) q.1.2.2) q.1).2.2 (dir * ((m + 1 : ℕ) : ℤ)) 0 := fun m hm => by
          rw [Finset.mem_range] at hm; rw [lexLt_shiftZ, zero_add]
          by_cases hlt : m + 1 < sQ
          · rw [show dir * ((m + 1 : ℕ) : ℤ) + valleyQDate (SL.H q.1) q.1.2.2 = dirQ * ((sQ - (m + 1) : ℕ) : ℤ) by
              rw [hopp, hsQeq']; rcases hdirQ with h | h <;> rw [h] <;> omega]
            exact hpkQ.2.2.2 (sQ - (m + 1)) (by omega) (by omega) (by rw [hsQeq]; rcases hdirQ with h | h <;> rw [h] <;> omega)
          · rw [show dir * ((m + 1 : ℕ) : ℤ) + valleyQDate (SL.H q.1) q.1.2.2 = 0 by
              rw [hopp, hsQeq']; rcases hdirQ with h | h <;> rw [h] <;> omega]
            exact Or.inl (by rw [SL.H_zero, hHQ_eq]; linarith)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), H_shiftZ,
          show dir * ((sQ - 1 + 1 : ℕ) : ℤ) + valleyQDate (SL.H q.1) q.1.2.2 = 0 by
            rw [hopp, hsQeq']; rcases hdirQ with h | h <;> rw [h] <;> omega, SL.H_zero, hHQ_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact lt_min (hpersist_side (-1) (Or.inl rfl)) (hpersist_side 1 (Or.inr rfl))
  have hup_H : pairHeight (SL.H (upperPairMap SL q).1) (upperPairMap SL q).2 = b₀ - q.2 := by
    have hrinj_up : Function.Injective (upperPeakMap SL q).1.2.2 := fun t₁ t₂ h => by have := hrinj h; omega
    have hsp_up := fromPeakEnd_spec SL hrinj_up hno_up (by rw [hup2_eq]; linarith) hper
    change pairHeight (SL.H (fromPeakEnd SL (upperPeakMap SL q)).1) (fromPeakEnd SL (upperPeakMap SL q)).2 = b₀ - q.2
    rw [hsp_up.2.2.2.2.1, hup2_eq]
  have hlo_H : lowerPairFinite SL q → b₀ + q.2 ≤ pairHeight (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 := by
    intro hfin
    have hsp_lo := lowerPairMap_spec SL hD hq_dom hfin hno_lo; dsimp only at hsp_lo
    obtain ⟨sQ, hsQ1, hsQlt, hsQeq⟩ := hpkQ.1
    have hsQeq' : valleyQDate (SL.H q.1) q.1.2.2 = dirQ * (sQ : ℤ) := hsQeq
    set l := firstDropSide (SL.H q.1) (-1) q.2
    have hQ_in_lo : ∃ iQ : ℕ, 1 ≤ iQ ∧ iQ < pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 ∧
        (iQ : ℤ) - (l : ℤ) = valleyQDate (SL.H q.1) q.1.2.2 := by
      rcases hdirQ with hdir' | hdir'
      · have := hsp_lo.2.2.2.2.2.1 sQ hsQ1 (hdir' ▸ hsQlt)
        exact ⟨l - sQ, by omega, by have := hsp_lo.2.1; omega, by rw [hsQeq', hdir']; omega⟩
      · have := hsp_lo.2.2.2.2.2.2.1 sQ hsQ1 (hdir' ▸ hsQlt)
        exact ⟨l + sQ, by omega, by have := hsp_lo.1; omega, by rw [hsQeq', hdir']; omega⟩
    obtain ⟨iQ, hiQ1, hiQ_lt, hiQ_eq⟩ := hQ_in_lo
    have hlag2 : 2 ≤ pairLag (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 := by
      have := hsp_lo.1; have := hsp_lo.2.1; omega
    have hle_sup : SL.H (lowerPairMap SL q).1 (iQ : ℤ) - (lowerPairMap SL q).2 ≤
        pairHeight (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 := by
      unfold pairHeight; simp only [hlag2]
      exact Finset.le_sup' (f := fun i : ℕ => SL.H (lowerPairMap SL q).1 (i : ℤ) - (lowerPairMap SL q).2)
        (Finset.mem_Ioo.mpr ⟨hiQ1, hiQ_lt⟩)
    have hH_rel : SL.H (lowerPairMap SL q).1 (iQ : ℤ) - (lowerPairMap SL q).2 = b₀ + q.2 := by
      have h1 : SL.H (lowerPairMap SL q).1 (iQ : ℤ) - (lowerPairMap SL q).2 =
          SL.H q.1 ((iQ : ℤ) - (l : ℤ)) + q.2 := by simp only [lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring
      rw [h1, hiQ_eq, hHQ_eq]
    linarith
  exact ⟨hq_dom, hfin_b, hrinj, hno_lo, hno_up, hup_H, hlo_H⟩

/-- Pointwise saturation total-variation & mass balance at a single stage `0 < J ≤ D` (`R12` L91–96). -/
theorem stage_saturation_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (hC₂ : 0 < C₂)
    {J D : ℝ} (hJ : 0 < J) (hJD : J ≤ D) :
    let e : ℝ := J * (5 + 24 * C₂) / D
    let p : ℝ := (highPairMeas SL J { q | valleyCount SL 1 D q = 0 }).toReal
    let err : ℝ := 2 * e + 2 * p
    (valleyMeas SL D { q | ¬ lowerPairFinite SL q }).toReal ≤ e + p ∧
    (∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J)).toReal ≤ e + p ∧
    (highPairMeas SL J { q | valleyCount SL 1 D q ≠ 1 }).toReal ≤ e + 2 * p ∧
    (valleyMeas SL D { q | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 }).toReal ≤ 3 * e + 3 * p ∧
    (∀ A : Set (LiftState Torus × ℝ), MeasurableSet A →
      |(valleyMeas SL D (lowerPairMap SL ⁻¹' A)).toReal - (highPairMeas SL J A).toReal| ≤ err ∧
      |(valleyMeas SL D (upperPairMap SL ⁻¹' A)).toReal - (highPairMeas SL J A).toReal| ≤ err) ∧
    (∀ s : ℝ, 0 < s →
      (valleyMeas SL D { q | ENNReal.ofReal s ≤ valleySmallerRise (SL.H q.1) q.1.2.2 ∧
        valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (2 * s) }).toReal ≤ 4 * err) := by
  have := SL.isProb
  have hD : 0 < D := lt_of_lt_of_le hJ hJD
  let e : ℝ := J * (5 + 24 * C₂) / D
  have he_nn : 0 ≤ e := by dsimp only [e]; positivity
  let p_val : ℝ := (highPairMeas SL J { q | valleyCount SL 1 D q = 0 }).toReal
  have hp_nn : 0 ≤ p_val := ENNReal.toReal_nonneg
  let LowU : Set (LiftState Torus × ℝ) := { q | (valleySmallerRise (SL.H q.1) q.1.2.2).toReal - q.2 < J }
  have hLowU_m : MeasurableSet LowU :=
    measurableSet_lt ((ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)).sub measurable_snd)
      measurable_const
  obtain ⟨hLow_le, hUpMap_le, hω_le_μe⟩ := map_upperPairMap_le_and_total_mass_le SL hC₂ hJ hD
  have hLoMap := map_lowerPairMap_eq_withDensity SL hJ hJD
  have hμ_lt_top : highPairMeas SL J univ < ⊤ := by
    have hdom_m : MeasurableSet { q : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H q.1) q.2 ∧ J ≤ pairHeight (SL.H q.1) q.2 } :=
      (measurableSet_le measurable_const (measurable_pairLag SL)).inter
        (measurableSet_le measurable_const (measurable_pairHeight SL))
    have hle : highPairMeas SL J univ ≤ pairMeas SL univ := by
      rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]
      exact measure_mono fun q hq => hq.1
    exact lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)
  have hω_lt_top : valleyMeas SL D univ < ⊤ :=
    lt_of_le_of_lt hω_le_μe (ENNReal.add_lt_top.mpr ⟨hμ_lt_top, ENNReal.ofReal_lt_top⟩)
  -- Exact mass identity for `lowerPairMap`:
  -- `ω(fin) = ∫⁻ N dμ = μ(N ≥ 1) + ∫⁻ (N - 1) dμ = μ(univ) - μ(N = 0) + ∫⁻ (N - 1) dμ`!
  have hω_fin_eq : valleyMeas SL D { q | lowerPairFinite SL q } =
      ∫⁻ q, (valleyCount SL 1 D q : ℝ≥0∞) ∂(highPairMeas SL J) := by
    have h1 := congrArg (fun ν => ν univ) hLoMap
    rw [Measure.map_apply (measurable_lowerPairMap SL) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hN_split : (∫⁻ q, (valleyCount SL 1 D q : ℝ≥0∞) ∂(highPairMeas SL J)) +
      highPairMeas SL J { q | valleyCount SL 1 D q = 0 } =
      highPairMeas SL J univ + ∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J) := by
    have hmeasN : Measurable fun q : LiftState Torus × ℝ => (valleyCount SL 1 D q : ℝ≥0∞) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_valleyCount SL 1 D)
    have hmeasEx : Measurable fun q : LiftState Torus × ℝ => ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp ((measurable_valleyCount SL 1 D).sub measurable_const)
    have hZ_m : MeasurableSet { q : LiftState Torus × ℝ | valleyCount SL 1 D q = 0 } :=
      (measurableSet_singleton 0).preimage (measurable_valleyCount SL 1 D)
    rw [← lintegral_indicator_one hZ_m, ← lintegral_add_left hmeasN,
      ← lintegral_one (μ := highPairMeas SL J), ← lintegral_add_left measurable_const]
    refine lintegral_congr fun q => ?_
    by_cases h0 : valleyCount SL 1 D q = 0
    · rw [Set.indicator_of_mem (show q ∈ { q | valleyCount SL 1 D q = 0 } from h0), h0]; simp
    · rw [Set.indicator_of_notMem (show q ∉ { q | valleyCount SL 1 D q = 0 } from h0), add_zero]
      have h1 : 1 ≤ valleyCount SL 1 D q := Nat.pos_of_ne_zero h0
      have hnat : valleyCount SL 1 D q = 1 + (valleyCount SL 1 D q - 1) := by omega
      exact_mod_cast hnat
  have hω_split : valleyMeas SL D univ =
      valleyMeas SL D { q | lowerPairFinite SL q } + valleyMeas SL D { q | ¬ lowerPairFinite SL q } := by
    have hm := measurableSet_lowerPairFinite SL
    rw [show { q : LiftState Torus × ℝ | ¬ lowerPairFinite SL q } = { q | lowerPairFinite SL q }ᶜ from rfl,
      ← measure_union disjoint_compl_right hm.compl, union_compl_self]
  -- Real-valued balance: `ω_miss + I_excess = ω_mass - μ_mass + p_val ≤ e + p_val`!
  have hEx_lt_top : (∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J)) < ⊤ := by
    have h1 : (∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J)) ≤
        ∫⁻ q, (valleyCount SL 1 D q : ℝ≥0∞) ∂(highPairMeas SL J) :=
      lintegral_mono fun q => Nat.cast_le.mpr (Nat.sub_le (valleyCount SL 1 D q) 1)
    rw [← hω_fin_eq] at h1
    exact lt_of_le_of_lt h1 (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top)
  have hbal : (valleyMeas SL D { q | ¬ lowerPairFinite SL q }).toReal +
      (∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J)).toReal =
      (valleyMeas SL D univ).toReal - (highPairMeas SL J univ).toReal + p_val := by
    have hfin_fin : valleyMeas SL D { q | lowerPairFinite SL q } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have hmiss_fin : valleyMeas SL D { q | ¬ lowerPairFinite SL q } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have hp_fin : highPairMeas SL J { q | valleyCount SL 1 D q = 0 } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_lt_top).ne
    have h1 := congrArg ENNReal.toReal hω_split
    rw [ENNReal.toReal_add hfin_fin hmiss_fin, hω_fin_eq] at h1
    have h2 := congrArg ENNReal.toReal hN_split
    rw [ENNReal.toReal_add (hω_fin_eq ▸ hfin_fin) hp_fin, ENNReal.toReal_add hμ_lt_top.ne hEx_lt_top.ne] at h2
    linarith
  have hω_ub : (valleyMeas SL D univ).toReal ≤ (highPairMeas SL J univ).toReal + e := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμ_lt_top.ne, ENNReal.ofReal_ne_top⟩) hω_le_μe
    rwa [ENNReal.toReal_add hμ_lt_top.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he_nn] at h1
  have hsum_le : (valleyMeas SL D { q | ¬ lowerPairFinite SL q }).toReal +
      (∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J)).toReal ≤ e + p_val := by linarith
  have hmiss_le : (valleyMeas SL D { q | ¬ lowerPairFinite SL q }).toReal ≤ e + p_val := by
    linarith [ENNReal.toReal_nonneg (a := ∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J))]
  have hex_le : (∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J)).toReal ≤ e + p_val := by
    linarith [ENNReal.toReal_nonneg (a := valleyMeas SL D { q | ¬ lowerPairFinite SL q })]
  have hμ_ge2_le : (highPairMeas SL J { q | 2 ≤ valleyCount SL 1 D q }).toReal ≤ e + p_val := by
    have hmeasEx : Measurable fun q : LiftState Torus × ℝ => ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp ((measurable_valleyCount SL 1 D).sub measurable_const)
    have h1 := mul_meas_ge_le_lintegral₀ (μ := highPairMeas SL J) hmeasEx.aemeasurable 1
    rw [one_mul] at h1
    have hle : highPairMeas SL J { q | 2 ≤ valleyCount SL 1 D q } ≤
        ∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J) :=
      (measure_mono (s := { q | 2 ≤ valleyCount SL 1 D q })
        (t := { q | (1 : ℝ≥0∞) ≤ ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) })
        fun q hq => by
        change 2 ≤ valleyCount SL 1 D q at hq
        change (1 : ℝ≥0∞) ≤ _; exact_mod_cast (show 1 ≤ valleyCount SL 1 D q - 1 by omega)).trans h1
    exact (ENNReal.toReal_mono hEx_lt_top.ne hle).trans hex_le
  have hμ_ne1 : (highPairMeas SL J { q | valleyCount SL 1 D q ≠ 1 }).toReal ≤ e + 2 * p_val := by
    have hsub : { q : LiftState Torus × ℝ | valleyCount SL 1 D q ≠ 1 } ⊆
        { q | valleyCount SL 1 D q = 0 } ∪ { q | 2 ≤ valleyCount SL 1 D q } := fun q (hq : valleyCount SL 1 D q ≠ 1) => by
      change valleyCount SL 1 D q = 0 ∨ 2 ≤ valleyCount SL 1 D q; omega
    have hle : highPairMeas SL J { q | valleyCount SL 1 D q ≠ 1 } ≤
        highPairMeas SL J { q | valleyCount SL 1 D q = 0 } + highPairMeas SL J { q | 2 ≤ valleyCount SL 1 D q } :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hf1 : highPairMeas SL J { q | valleyCount SL 1 D q = 0 } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_lt_top).ne
    have hf2 : highPairMeas SL J { q | 2 ≤ valleyCount SL 1 D q } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_lt_top).ne
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hle
    rw [ENNReal.toReal_add hf1 hf2] at h2; linarith
  -- Bound `ω { ¬ fin ∨ N(lower) ≠ 1 }`: on `fin ∧ N(lower) ≠ 1`, `N(lower) ≥ 2` (`N ≥ 1` on range of `lower`),
  -- and `∫_{N ≥ 2} N dμ ≤ 2 ∫ (N - 1) dμ ≤ 2 (e + p)`!
  have hω_bad : (valleyMeas SL D { q | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 }).toReal ≤
      3 * e + 3 * p_val := by
    let B2 : Set (LiftState Torus × ℝ) := { p | valleyCount SL 1 D p ≠ 1 }
    have hB2m : MeasurableSet B2 := ((measurableSet_singleton 1).preimage (measurable_valleyCount SL 1 D)).compl
    have hB2_eq : valleyMeas SL D (lowerPairMap SL ⁻¹' B2 ∩ { q | lowerPairFinite SL q }) =
        ∫⁻ p in B2, (valleyCount SL 1 D p : ℝ≥0∞) ∂(highPairMeas SL J) := by
      have h1 := congrArg (fun ν => ν B2) hLoMap
      rw [Measure.map_apply (measurable_lowerPairMap SL) hB2m,
        Measure.restrict_apply (hB2m.preimage (measurable_lowerPairMap SL)), withDensity_apply _ hB2m] at h1
      exact h1
    have hB2_le : (∫⁻ p in B2, (valleyCount SL 1 D p : ℝ≥0∞) ∂(highPairMeas SL J)) ≤
        2 * ∫⁻ p, ((valleyCount SL 1 D p - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J) := by
      rw [← lintegral_indicator hB2m, ← lintegral_const_mul' 2 _ (by simp)]
      refine lintegral_mono fun p => ?_
      by_cases hp : p ∈ B2
      · rw [Set.indicator_of_mem hp]
        by_cases h0 : valleyCount SL 1 D p = 0
        · rw [h0]; simp
        · have h2 : 2 ≤ valleyCount SL 1 D p := by have : valleyCount SL 1 D p ≠ 1 := hp; omega
          have hnat : valleyCount SL 1 D p ≤ 2 * (valleyCount SL 1 D p - 1) := by omega
          exact (Nat.cast_le.mpr hnat).trans_eq (by push_cast; rfl)
      · rw [Set.indicator_of_notMem hp]; exact bot_le
    have hsub : { q : LiftState Torus × ℝ | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 } ⊆
        { q | ¬ lowerPairFinite SL q } ∪ (lowerPairMap SL ⁻¹' B2 ∩ { q | lowerPairFinite SL q }) := fun q hq => by
      by_cases hf : lowerPairFinite SL q
      · exact Or.inr ⟨hq.resolve_left (not_not.mpr hf), hf⟩
      · exact Or.inl hf
    have hle : valleyMeas SL D { q | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 } ≤
        valleyMeas SL D { q | ¬ lowerPairFinite SL q } + valleyMeas SL D (lowerPairMap SL ⁻¹' B2 ∩ { q | lowerPairFinite SL q }) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hB2_eq] at hle
    have hf1 : valleyMeas SL D { q | ¬ lowerPairFinite SL q } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ⊤) hEx_lt_top.ne⟩)
      (hle.trans (add_le_add le_rfl hB2_le))
    rw [ENNReal.toReal_add hf1 (ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ⊤) hEx_lt_top.ne), ENNReal.toReal_mul] at h2
    simp only [ENNReal.toReal_ofNat] at h2; linarith
  -- Uniform total-variation bounds for BOTH `lowerPairMap` and `upperPairMap` on every measurable `A`!
  have hTV : ∀ A : Set (LiftState Torus × ℝ), MeasurableSet A →
      |(valleyMeas SL D (lowerPairMap SL ⁻¹' A)).toReal - (highPairMeas SL J A).toReal| ≤ 2 * e + 2 * p_val ∧
      |(valleyMeas SL D (upperPairMap SL ⁻¹' A)).toReal - (highPairMeas SL J A).toReal| ≤ 2 * e + 2 * p_val := by
    intro A hA
    have hμA_fin : highPairMeas SL J A ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_lt_top).ne
    have hω_fin_A : valleyMeas SL D (lowerPairMap SL ⁻¹' A ∩ { q | lowerPairFinite SL q }) =
        ∫⁻ p in A, (valleyCount SL 1 D p : ℝ≥0∞) ∂(highPairMeas SL J) := by
      have h1 := congrArg (fun ν => ν A) hLoMap
      rw [Measure.map_apply (measurable_lowerPairMap SL) hA,
        Measure.restrict_apply (hA.preimage (measurable_lowerPairMap SL)), withDensity_apply _ hA] at h1
      exact h1
    constructor
    · -- Lower TV: `ω(lower⁻¹ A) - μ(A) ∈ [-p_val, ω(miss) + ∫ (N - 1) dμ]`!
      have hlo_ub : (valleyMeas SL D (lowerPairMap SL ⁻¹' A)).toReal ≤ (highPairMeas SL J A).toReal + (e + p_val) := by
        have h1 : valleyMeas SL D (lowerPairMap SL ⁻¹' A) ≤
            valleyMeas SL D (lowerPairMap SL ⁻¹' A ∩ { q | lowerPairFinite SL q }) +
            valleyMeas SL D { q | ¬ lowerPairFinite SL q } :=
          (measure_mono fun q hq => by by_cases hf : lowerPairFinite SL q; exact Or.inl ⟨hq, hf⟩; exact Or.inr hf).trans
            (measure_union_le _ _)
        rw [hω_fin_A] at h1
        have h2 : (∫⁻ p in A, (valleyCount SL 1 D p : ℝ≥0∞) ∂(highPairMeas SL J)) ≤
            highPairMeas SL J A + ∫⁻ p, ((valleyCount SL 1 D p - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J) := by
          have hpt : ∀ p, (valleyCount SL 1 D p : ℝ≥0∞) ≤ 1 + ((valleyCount SL 1 D p - 1 : ℕ) : ℝ≥0∞) := fun p => by
            by_cases h0 : valleyCount SL 1 D p = 0
            · simp [h0]
            · have hnat : valleyCount SL 1 D p = 1 + (valleyCount SL 1 D p - 1) := by omega
              exact_mod_cast hnat.le
          refine (lintegral_mono hpt).trans ?_
          rw [lintegral_add_left measurable_const, lintegral_one, Measure.restrict_apply_univ]
          exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)
        have hf_miss : valleyMeas SL D { q | ¬ lowerPairFinite SL q } ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
        have h3 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hμA_fin, hEx_lt_top.ne⟩, hf_miss⟩)
          (h1.trans (add_le_add h2 le_rfl))
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hμA_fin, hEx_lt_top.ne⟩) hf_miss,
          ENNReal.toReal_add hμA_fin hEx_lt_top.ne] at h3
        linarith
      have hlo_lb : (highPairMeas SL J A).toReal - p_val ≤ (valleyMeas SL D (lowerPairMap SL ⁻¹' A)).toReal := by
        have h1 : highPairMeas SL J A ≤ highPairMeas SL J { p | valleyCount SL 1 D p = 0 } +
            ∫⁻ p in A, (valleyCount SL 1 D p : ℝ≥0∞) ∂(highPairMeas SL J) := by
          have hsub : A ⊆ { p | valleyCount SL 1 D p = 0 } ∪ (A ∩ { p | 1 ≤ valleyCount SL 1 D p }) := fun p hp => by
            by_cases h0 : valleyCount SL 1 D p = 0; exact Or.inl h0; exact Or.inr ⟨hp, Nat.pos_of_ne_zero h0⟩
          refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
          have hA1m : MeasurableSet (A ∩ { p | 1 ≤ valleyCount SL 1 D p }) :=
            hA.inter (measurableSet_le measurable_const (measurable_valleyCount SL 1 D))
          rw [← lintegral_indicator_one hA1m]
          refine (lintegral_mono fun p => ?_).trans (by rw [lintegral_indicator hA])
          by_cases hp : p ∈ A ∩ { p | 1 ≤ valleyCount SL 1 D p }
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.1]
            change (1 : ℝ≥0∞) ≤ _; exact_mod_cast (show 1 ≤ valleyCount SL 1 D p from hp.2)
          · rw [Set.indicator_of_notMem hp]; exact bot_le
        rw [← hω_fin_A] at h1
        have hle := h1.trans (add_le_add le_rfl (measure_mono inter_subset_left))
        have hf_p : highPairMeas SL J { p | valleyCount SL 1 D p = 0 } ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_lt_top).ne
        have hf_ωA : valleyMeas SL D (lowerPairMap SL ⁻¹' A) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_p, hf_ωA⟩) hle
        rw [ENNReal.toReal_add hf_p hf_ωA] at h2; linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · -- Upper TV: on `LowUᶜ`, `map upperPairMap ≤ μ`, and total mass gap is `μ(univ) - ω(LowUᶜ) ≤ e + p_val`!
      have hup_ub : ∀ B : Set (LiftState Torus × ℝ), MeasurableSet B →
          (valleyMeas SL D (upperPairMap SL ⁻¹' B)).toReal ≤ (highPairMeas SL J B).toReal + e := fun B hB => by
        have h1 : valleyMeas SL D (upperPairMap SL ⁻¹' B) ≤
            valleyMeas SL D (upperPairMap SL ⁻¹' B ∩ LowUᶜ) + valleyMeas SL D LowU :=
          (measure_mono fun q hq => by by_cases h : q ∈ LowU; exact Or.inr h; exact Or.inl ⟨hq, h⟩).trans (measure_union_le _ _)
        have h2 : valleyMeas SL D (upperPairMap SL ⁻¹' B ∩ LowUᶜ) ≤ highPairMeas SL J B := by
          have h := Measure.le_iff'.mp hUpMap_le B
          rwa [Measure.map_apply (measurable_upperPairMap SL) hB,
            Measure.restrict_apply (hB.preimage (measurable_upperPairMap SL))] at h
        have hfB : highPairMeas SL J B ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_lt_top).ne
        have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfB, ENNReal.ofReal_ne_top⟩)
          (h1.trans (add_le_add h2 hLow_le))
        rwa [ENNReal.toReal_add hfB ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he_nn] at h3
      have hup_A := hup_ub A hA
      have hup_Ac := hup_ub Aᶜ hA.compl
      have hμ_compl : (highPairMeas SL J A).toReal + (highPairMeas SL J Aᶜ).toReal = (highPairMeas SL J univ).toReal := by
        have hfAc : highPairMeas SL J Aᶜ ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_lt_top).ne
        rw [← ENNReal.toReal_add hμA_fin hfAc, ← measure_union disjoint_compl_right hA.compl, union_compl_self]
      have hω_compl : (valleyMeas SL D (upperPairMap SL ⁻¹' A)).toReal + (valleyMeas SL D (upperPairMap SL ⁻¹' Aᶜ)).toReal =
          (valleyMeas SL D univ).toReal := by
        have hf1 : valleyMeas SL D (upperPairMap SL ⁻¹' A) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
        have hf2 : valleyMeas SL D (upperPairMap SL ⁻¹' Aᶜ) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
        rw [← ENNReal.toReal_add hf1 hf2, ← measure_union (disjoint_compl_right.preimage _) (hA.compl.preimage (measurable_upperPairMap SL)),
          ← preimage_union, union_compl_self, preimage_univ]
      have hω_lb : (highPairMeas SL J univ).toReal - p_val ≤ (valleyMeas SL D univ).toReal := by
        linarith [ENNReal.toReal_nonneg (a := valleyMeas SL D { q | ¬ lowerPairFinite SL q }),
          ENNReal.toReal_nonneg (a := ∫⁻ q, ((valleyCount SL 1 D q - 1 : ℕ) : ℝ≥0∞) ∂(highPairMeas SL J))]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Dyadic straddling `R12` L96: on `s ≤ b ≤ 2 s` and `b / 2 < x < b`, upper height `< s` and lower height `> s`!
  refine ⟨hmiss_le, hex_le, hμ_ne1, hω_bad, hTV, fun s hs => ?_⟩
  let Band : Set (LiftState Torus × ℝ) :=
    { q | ENNReal.ofReal s ≤ valleySmallerRise (SL.H q.1) q.1.2.2 ∧
      valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (2 * s) }
  let HalfBand : Set (LiftState Torus × ℝ) :=
    { q | q ∈ Band ∧ (valleySmallerRise (SL.H q.1) q.1.2.2).toReal / 2 < q.2 }
  have hBand_m : MeasurableSet Band :=
    (measurableSet_le measurable_const ((measurable_valleySmallerRise SL).comp measurable_fst)).inter
      (measurableSet_le ((measurable_valleySmallerRise SL).comp measurable_fst) measurable_const)
  have hHalf_m : MeasurableSet HalfBand :=
    hBand_m.inter (measurableSet_lt ((ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)).div_const 2) measurable_snd)
  -- `valleyMeas SL D Band = 2 * valleyMeas SL D HalfBand` by fiberwise integration!
  have hBand_eq_2 : valleyMeas SL D Band = 2 * valleyMeas SL D HalfBand := by
    rw [valleyMeas, Measure.restrict_apply hBand_m, Measure.restrict_apply hHalf_m,
      Measure.prod_apply (hBand_m.inter (measurableSet_valleyDom SL D)),
      Measure.prod_apply (hHalf_m.inter (measurableSet_valleyDom SL D)),
      ← lintegral_const_mul' 2 _ (by simp)]
    refine lintegral_congr fun x => ?_
    by_cases hx : ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 ∧
        ENNReal.ofReal s ≤ valleySmallerRise (SL.H x) x.2.2 ∧
        valleySmallerRise (SL.H x) x.2.2 ≤ ENNReal.ofReal (2 * s)
    · have hfin : valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := (lt_of_le_of_lt hx.2.2 ENNReal.ofReal_lt_top).ne
      set b₀ : ℝ := (valleySmallerRise (SL.H x) x.2.2).toReal
      have hb_eq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hfin).symm
      have hb_pos : 0 < b₀ := lt_of_lt_of_le hs ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (hb_eq ▸ hx.2.1))
      have h1 : Prod.mk x ⁻¹' (Band ∩ valleyDom SL D) = Ioo 0 b₀ := by
        ext u; simp only [mem_preimage, mem_inter_iff, Band, valleyDom, mem_ofPred_eq, mem_Ioo, hb_eq]
        exact ⟨fun ⟨_, _, hu0, hub⟩ => ⟨hu0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0.le).mp hub⟩,
          fun ⟨hu0, hub⟩ => ⟨⟨hb_eq ▸ hx.2.1, hb_eq ▸ hx.2.2⟩, hb_eq ▸ hx.1, hu0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0.le).mpr hub⟩⟩
      have h2 : Prod.mk x ⁻¹' (HalfBand ∩ valleyDom SL D) = Ioo (b₀ / 2) b₀ := by
        ext u; simp only [mem_preimage, mem_inter_iff, HalfBand, Band, valleyDom, mem_ofPred_eq, mem_Ioo]
        change ((ENNReal.ofReal s ≤ valleySmallerRise (SL.H x) x.2.2 ∧ valleySmallerRise (SL.H x) x.2.2 ≤ ENNReal.ofReal (2 * s)) ∧
            b₀ / 2 < u) ∧ (ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 ∧ 0 < u ∧
            ENNReal.ofReal u < valleySmallerRise (SL.H x) x.2.2) ↔ b₀ / 2 < u ∧ u < b₀
        rw [hb_eq]
        exact ⟨fun ⟨⟨_, hhalf⟩, _, hu0, hub⟩ => ⟨hhalf, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0.le).mp hub⟩,
          fun ⟨hhalf, hub⟩ => ⟨⟨hb_eq ▸ hx.2.1, hb_eq ▸ hx.2.2⟩, hhalf⟩ |> fun h => ⟨h, hb_eq ▸ hx.1, by linarith,
            (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mpr hub⟩⟩
      rw [h1, h2, Real.volume_Ioo, Real.volume_Ioo, sub_zero, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1; ring
    · have h1 : Prod.mk x ⁻¹' (Band ∩ valleyDom SL D) = ∅ := by
        ext u; simp only [mem_preimage, mem_inter_iff, Band, valleyDom, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, hD', _, _⟩; exact hx ⟨hD', h1, h2⟩
      have h2 : Prod.mk x ⁻¹' (HalfBand ∩ valleyDom SL D) = ∅ := by
        ext u; simp only [mem_preimage, mem_inter_iff, HalfBand, Band, valleyDom, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨h1, h2⟩, _⟩, hD', _, _⟩; exact hx ⟨hD', h1, h2⟩
      rw [h1, h2, measure_empty, mul_zero]
  -- On `HalfBand ∩ fin`, `pairHeight (upperPairMap q) < s < pairHeight (lowerPairMap q)` a.e.,
  -- and on `fin`, `pairHeight (upperPairMap q) < pairHeight (lowerPairMap q)` a.e.
  let A_lt : Set (LiftState Torus × ℝ) := { p | pairHeight (SL.H p.1) p.2 < s }
  have hAlt_m : MeasurableSet A_lt := measurableSet_lt (measurable_pairHeight SL) measurable_const
  have hae_hl := ae_valley_upper_lower_heights SL hD.le
  have hHalf_le : (valleyMeas SL D HalfBand).toReal ≤ 2 * e + 2 * p_val := by
    have hdisj_ae : valleyMeas SL D (HalfBand ∩ { q | lowerPairFinite SL q }) +
        valleyMeas SL D (lowerPairMap SL ⁻¹' A_lt ∩ { q | lowerPairFinite SL q }) ≤
        valleyMeas SL D (upperPairMap SL ⁻¹' A_lt) := by
      have hm2 : MeasurableSet (lowerPairMap SL ⁻¹' A_lt ∩ { q | lowerPairFinite SL q }) :=
        (hAlt_m.preimage (measurable_lowerPairMap SL)).inter (measurableSet_lowerPairFinite SL)
      have h0 : valleyMeas SL D ((HalfBand ∩ { q | lowerPairFinite SL q }) ∩
          (lowerPairMap SL ⁻¹' A_lt ∩ { q | lowerPairFinite SL q })) = 0 := by
        rw [show ((HalfBand ∩ { q | lowerPairFinite SL q }) ∩
            (lowerPairMap SL ⁻¹' A_lt ∩ { q | lowerPairFinite SL q })) =
            { q | ¬ (q ∉ (HalfBand ∩ { q | lowerPairFinite SL q }) ∩
            (lowerPairMap SL ⁻¹' A_lt ∩ { q | lowerPairFinite SL q })) } by ext q; simp only [mem_ofPred_eq, not_not], ← ae_iff]
        filter_upwards [hae_hl] with q ⟨hq_dom, hfin_b, _, _, _, _, hlo_H⟩ ⟨⟨hqH, hfin⟩, hlo, _⟩
        set b₀ : ℝ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
        have hb_eq : valleySmallerRise (SL.H q.1) q.1.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hfin_b).symm
        have hsb : s ≤ b₀ := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (hb_eq ▸ hqH.1.1)
        have hlo_lt : pairHeight (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 < s := hlo
        have := hlo_H hfin
        linarith [hqH.2, hq_dom.2.1]
      have hunion_le : valleyMeas SL D ((HalfBand ∩ { q | lowerPairFinite SL q }) ∪
          (lowerPairMap SL ⁻¹' A_lt ∩ { q | lowerPairFinite SL q })) ≤
          valleyMeas SL D (upperPairMap SL ⁻¹' A_lt) := by
        refine measure_mono_ae ?_
        filter_upwards [hae_hl] with q ⟨hq_dom, hfin_b, _, _, _, hup_H, hlo_H⟩ hmem
        change pairHeight (SL.H (upperPairMap SL q).1) (upperPairMap SL q).2 < s
        rw [hup_H]
        set b₀ : ℝ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
        have hb_eq : valleySmallerRise (SL.H q.1) q.1.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hfin_b).symm
        rcases hmem with ⟨hqH, _⟩ | ⟨hlo, hfin⟩
        · have hb2s : b₀ ≤ 2 * s := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (hb_eq ▸ hqH.1.2)
          have hqH2 : b₀ / 2 < q.2 := hqH.2
          linarith
        · have hlo_lt : pairHeight (SL.H (lowerPairMap SL q).1) (lowerPairMap SL q).2 < s := hlo
          have := hlo_H hfin
          linarith [hq_dom.2.1]
      have hadd := measure_union_add_inter (μ := valleyMeas SL D) (HalfBand ∩ { q | lowerPairFinite SL q }) hm2
      rw [h0, add_zero] at hadd
      rw [← hadd]; exact hunion_le
    have hfin_lt : ∀ S : Set (LiftState Torus × ℝ), valleyMeas SL D S ≠ ⊤ := fun S =>
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have h1 := ENNReal.toReal_mono (hfin_lt _) hdisj_ae
    rw [ENNReal.toReal_add (hfin_lt _) (hfin_lt _)] at h1
    have h2 : (valleyMeas SL D HalfBand).toReal ≤ (valleyMeas SL D (HalfBand ∩ { q | lowerPairFinite SL q })).toReal +
        (valleyMeas SL D { q | ¬ lowerPairFinite SL q }).toReal := by
      have hle : valleyMeas SL D HalfBand ≤ valleyMeas SL D (HalfBand ∩ { q | lowerPairFinite SL q }) +
          valleyMeas SL D { q | ¬ lowerPairFinite SL q } :=
        (measure_mono fun q hq => by by_cases hf : lowerPairFinite SL q; exact Or.inl ⟨hq, hf⟩; exact Or.inr hf).trans (measure_union_le _ _)
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_lt _, hfin_lt _⟩) hle
      rwa [ENNReal.toReal_add (hfin_lt _) (hfin_lt _)] at this
    have hup_A_ub : (valleyMeas SL D (upperPairMap SL ⁻¹' A_lt)).toReal ≤ (highPairMeas SL J A_lt).toReal + e := by
      have h1' : valleyMeas SL D (upperPairMap SL ⁻¹' A_lt) ≤
          valleyMeas SL D (upperPairMap SL ⁻¹' A_lt ∩ LowUᶜ) + valleyMeas SL D LowU :=
        (measure_mono fun q hq => by by_cases h : q ∈ LowU; exact Or.inr h; exact Or.inl ⟨hq, h⟩).trans (measure_union_le _ _)
      have h2' : valleyMeas SL D (upperPairMap SL ⁻¹' A_lt ∩ LowUᶜ) ≤ highPairMeas SL J A_lt := by
        have h := Measure.le_iff'.mp hUpMap_le A_lt
        rwa [Measure.map_apply (measurable_upperPairMap SL) hAlt_m,
          Measure.restrict_apply (hAlt_m.preimage (measurable_upperPairMap SL))] at h
      have hfA : highPairMeas SL J A_lt ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_lt_top).ne
      have h3' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfA, ENNReal.ofReal_ne_top⟩)
        (h1'.trans (add_le_add h2' hLow_le))
      rwa [ENNReal.toReal_add hfA ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he_nn] at h3'
    have hlo_A_lb : (highPairMeas SL J A_lt).toReal - p_val ≤
        (valleyMeas SL D (lowerPairMap SL ⁻¹' A_lt ∩ { q | lowerPairFinite SL q })).toReal := by
      have hω_fin_Alt : valleyMeas SL D (lowerPairMap SL ⁻¹' A_lt ∩ { q | lowerPairFinite SL q }) =
          ∫⁻ p in A_lt, (valleyCount SL 1 D p : ℝ≥0∞) ∂(highPairMeas SL J) := by
        have h1' := congrArg (fun ν => ν A_lt) hLoMap
        rw [Measure.map_apply (measurable_lowerPairMap SL) hAlt_m,
          Measure.restrict_apply (hAlt_m.preimage (measurable_lowerPairMap SL)), withDensity_apply _ hAlt_m] at h1'
        exact h1'
      have h1' : highPairMeas SL J A_lt ≤ highPairMeas SL J { p | valleyCount SL 1 D p = 0 } +
          ∫⁻ p in A_lt, (valleyCount SL 1 D p : ℝ≥0∞) ∂(highPairMeas SL J) := by
        have hsub : A_lt ⊆ { p | valleyCount SL 1 D p = 0 } ∪ (A_lt ∩ { p | 1 ≤ valleyCount SL 1 D p }) := fun p hp => by
          by_cases h0 : valleyCount SL 1 D p = 0; exact Or.inl h0; exact Or.inr ⟨hp, Nat.pos_of_ne_zero h0⟩
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
        have hA1m : MeasurableSet (A_lt ∩ { p | 1 ≤ valleyCount SL 1 D p }) :=
          hAlt_m.inter (measurableSet_le measurable_const (measurable_valleyCount SL 1 D))
        rw [← lintegral_indicator_one hA1m]
        refine (lintegral_mono fun p => ?_).trans (by rw [lintegral_indicator hAlt_m])
        by_cases hp : p ∈ A_lt ∩ { p | 1 ≤ valleyCount SL 1 D p }
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.1]
          change (1 : ℝ≥0∞) ≤ _; exact_mod_cast (show 1 ≤ valleyCount SL 1 D p from hp.2)
        · rw [Set.indicator_of_notMem hp]; exact bot_le
      rw [← hω_fin_Alt] at h1'
      have hf_p : highPairMeas SL J { p | valleyCount SL 1 D p = 0 } ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (subset_univ _)) hμ_lt_top).ne
      have h2' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_p, hfin_lt _⟩) h1'
      rw [ENNReal.toReal_add hf_p (hfin_lt _)] at h2'; linarith
    linarith
  have hBand_toReal : (valleyMeas SL D Band).toReal = 2 * (valleyMeas SL D HalfBand).toReal := by
    rw [hBand_eq_2, ENNReal.toReal_mul]; simp
  linarith [he_nn, hp_nn]

end

end SmallParameterStandardMap.TwoPeak.R18
