module

public import SmallParameterStandardMap.TwoPeak.R18.Step7c2b3_PieceShape

@[expose] public section

/-!
# `R18` Step 7c2b4: Sequence Saturation Limits & Level-Independent Side Shape `(7a)` (`R12` L96–103)

1. `saturation_tendsto_zero`: sequence-level saturation error `err_n → 0`, total valley mass
   `ω_n(1) → (limitingMeanExponent - ℓ) / 2`, small-valley mass `ω_n{ b ≤ K D_n } → 0` for all
   `K > 0`, and intermediate-band count `valleyCountBand SL a d D_n ≠ 0` has arbitrarily small
   `μ_n`- and `ω_n`-mass for large `d` (`R12` L96–98).
2. `HasSideShape7a`, `measurableSet_hasSideShape7a`, and `valley_side_shape_7a_tendsto_zero`:
   level-independent side shape `h_i ≤ 2 min_{J to i} h + b / 20` (`R12` eq. (7a), L100–103) holds
   off vanishing `ω_n`-mass.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Sequence-Level Saturation, `D_n / b → 0`, and Band-Count Tail Limits -/

/-- Sequence-level saturation limits (`R12` L90–98):
1. Saturation error `err_n := 2 * (J_n * (5 + 24 C₂) / D_n) + 2 * μ_n(N_{1, D_n} = 0) → 0`.
2. Total valley mass `ω_n(univ) → (limitingMeanExponent - ℓ) / 2`.
3. For every `K > 0`, `ω_n{ b ≤ K * D_n } → 0`.
4. For every `a ≥ 1` and `ε > 0`, there is `d₀` such that for all `d ≥ d₀`, eventually both
   `μ_n{ N_{a, (d, D_n]} ≠ 0 } < ε` and `ω_n{ ¬fin ∨ N_{a, (d, D_n]}(lower) ≠ 0 } < ε`. -/
theorem saturation_tendsto_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
    let err_seq : ℕ → ℝ := fun n =>
      2 * (S.J_seq n * (5 + 24 * L.C₂) / S.D_seq n) +
      2 * (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
        { p | valleyCount (L.SL (S.sub' n)) 1 (S.D_seq n) p = 0 }).toReal
    Tendsto err_seq atTop (𝓝 0) ∧
    Tendsto (fun n => (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) univ).toReal) atTop
      (𝓝 (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2)) ∧
    (∀ K : ℝ, 0 < K → Tendsto (fun n => (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
      { q | valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2 ≤ ENNReal.ofReal (K * S.D_seq n) }).toReal)
      atTop (𝓝 0)) ∧
    (∀ a : ℝ, 1 ≤ a → ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ᶠ n in atTop,
      (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
        { p | valleyCountBand (L.SL (S.sub' n)) a (d : ℝ) (S.D_seq n) p ≠ 0 }).toReal < ε ∧
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
        { q | ¬ lowerPairFinite (L.SL (S.sub' n)) q ∨
          valleyCountBand (L.SL (S.sub' n)) a (d : ℝ) (S.D_seq n)
            (lowerPairMap (L.SL (S.sub' n)) q) ≠ 0 }).toReal < ε) := by
  intro err_seq
  have hp_lim := uncut_one_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  have he_lim : Tendsto (fun n => S.J_seq n * (5 + 24 * L.C₂) / S.D_seq n) atTop (𝓝 0) := by
    have h := S.tendsto_J_div_D.mul_const (5 + 24 * L.C₂)
    rw [zero_mul] at h
    exact h.congr fun n => by ring
  have herr_lim : Tendsto err_seq atTop (𝓝 0) := by
    have h := (he_lim.const_mul 2).add (hp_lim.const_mul 2)
    simpa only [mul_zero, add_zero] using h
  have hJD_ev : ∀ᶠ n in atTop, 0 < S.J_seq n ∧ S.J_seq n ≤ S.D_seq n := by
    filter_upwards [S.tendsto_J.eventually_gt_atTop 0, S.tendsto_D.eventually_gt_atTop 0,
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp S.tendsto_J_div_D 1 zero_lt_one)] with n hJ hD hdiv
    rw [Real.dist_eq, sub_zero] at hdiv
    exact ⟨hJ, ((div_lt_one hD).mp (abs_lt.mp hdiv).2).le⟩
  -- 2. Total valley mass `ω_n(univ) → L`.
  have hω_lim : Tendsto (fun n => (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) univ).toReal) atTop
      (𝓝 (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2)) := by
    have hdiff : Tendsto (fun n => (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) univ).toReal -
        (highPairMeas (L.SL (S.sub' n)) (S.J_seq n) univ).toReal) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr_lim
      filter_upwards [hJD_ev] with n ⟨hJ, hJD⟩
      have hsat := stage_saturation_bounds (L.SL (S.sub' n)) hC₂ hJ hJD
      have hTVu := (hsat.2.2.2.2.1 univ MeasurableSet.univ).1
      rw [preimage_univ] at hTVu
      exact hTVu
    have h := hdiff.add S.tendsto_highMass
    rw [zero_add] at h
    exact h.congr fun n => by ring
  -- 3. `ω_n{ b ≤ K * D_n } → 0` by covering `(D_n, K D_n]` with `m` dyadic bands!
  have hsmall_b : ∀ K : ℝ, 0 < K → Tendsto (fun n => (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
      { q | valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2 ≤ ENNReal.ofReal (K * S.D_seq n) }).toReal)
      atTop (𝓝 0) := by
    intro K hK
    obtain ⟨m, hm⟩ : ∃ m : ℕ, K ≤ (2 : ℝ) ^ m := by
      obtain ⟨m, hm⟩ := exists_nat_gt K
      refine ⟨m, hm.le.trans ?_⟩
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
      (by simpa only [mul_zero] using herr_lim.const_mul (4 * (m : ℝ)))
    filter_upwards [hJD_ev] with n ⟨hJ, hJD⟩
    have hD : 0 < S.D_seq n := lt_of_lt_of_le hJ hJD
    have hsat := stage_saturation_bounds (L.SL (S.sub' n)) hC₂ hJ hJD
    set SL := L.SL (S.sub' n)
    set D := S.D_seq n
    let Bandk : ℕ → Set (LiftState Torus × ℝ) := fun k =>
      { q | ENNReal.ofReal ((2 : ℝ) ^ k * D) ≤ valleySmallerRise (SL.H q.1) q.1.2.2 ∧
        valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ k * D)) }
    have hcov : valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (K * D) } ≤
        ∑ k ∈ Finset.range m, valleyMeas SL D (Bandk k) := by
      have hsub : { q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (K * D) } ∩
          valleyDom SL D ⊆ ⋃ k ∈ Finset.range m, Bandk k := by
        intro q ⟨hbK, hD_lt, _, _⟩
        have hfin_b : valleySmallerRise (SL.H q.1) q.1.2.2 ≠ ⊤ := (lt_of_le_of_lt hbK ENNReal.ofReal_lt_top).ne
        set b₀ : ℝ := (valleySmallerRise (SL.H q.1) q.1.2.2).toReal
        have hb_eq : valleySmallerRise (SL.H q.1) q.1.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hfin_b).symm
        have hDb : D < b₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD.le).mp (hb_eq ▸ hD_lt)
        have hbK' : b₀ ≤ (2 : ℝ) ^ m * D :=
          ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hb_eq ▸ hbK)).trans
            (mul_le_mul_of_nonneg_right hm hD.le)
        have hex : ∃ k < m, (2 : ℝ) ^ k * D ≤ b₀ ∧ b₀ ≤ 2 * ((2 : ℝ) ^ k * D) := by
          have hm_pos : 0 < m := by
            by_contra hm0; push Not at hm0
            have hm0' : m = 0 := Nat.eq_zero_of_le_zero hm0
            rw [hm0', pow_zero, one_mul] at hbK'; linarith
          let S_k := (Finset.range m).filter fun k => (2 : ℝ) ^ k * D ≤ b₀
          have h0_mem : 0 ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, by rw [pow_zero, one_mul]; linarith⟩
          let k := S_k.max' ⟨0, h0_mem⟩
          have hk_mem := Finset.max'_mem S_k ⟨0, h0_mem⟩
          have hk_lt : k < m := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
          have hk_le : (2 : ℝ) ^ k * D ≤ b₀ := (Finset.mem_filter.mp hk_mem).2
          refine ⟨k, hk_lt, hk_le, ?_⟩
          by_cases hsucc : k + 1 < m
          · by_contra hgt; push Not at hgt
            have hk1_mem : k + 1 ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc, by
              rw [pow_succ']; linarith⟩
            have := Finset.le_max' S_k (k + 1) hk1_mem; omega
          · have hkm : k + 1 = m := by omega
            rw [show 2 * ((2 : ℝ) ^ k * D) = (2 : ℝ) ^ m * D by rw [← hkm, pow_succ']; ring]
            exact hbK'
        obtain ⟨k, hkm, hk1, hk2⟩ := hex
        exact mem_biUnion (Finset.mem_range.mpr hkm) ⟨hb_eq ▸ ENNReal.ofReal_le_ofReal hk1,
          hb_eq ▸ ENNReal.ofReal_le_ofReal hk2⟩
      have h1 : valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (K * D) } ≤
          valleyMeas SL D (⋃ k ∈ Finset.range m, Bandk k) := by
        rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom SL D),
          Measure.restrict_apply' (measurableSet_valleyDom SL D)]
        exact measure_mono fun q hq => ⟨hsub hq, hq.2⟩
      exact h1.trans (measure_biUnion_finset_le _ _)
    have hω_lt_top : valleyMeas SL D univ < ⊤ := by
      have hup := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ hD).2.2
      have hμ_lt : highPairMeas SL (S.J_seq n) univ < ⊤ := by
        have hle : highPairMeas SL (S.J_seq n) univ ≤ pairMeas SL univ := by
          rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]
          exact measure_mono fun q hq => hq.1
        exact lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)
      exact lt_of_le_of_lt hup (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
    have hfin_k : ∀ k ∈ Finset.range m, valleyMeas SL D (Bandk k) ≠ ⊤ := fun k _ =>
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have hsum_le : (valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (K * D) }).toReal ≤
        ∑ k ∈ Finset.range m, (valleyMeas SL D (Bandk k)).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin_k) hcov
      rwa [ENNReal.toReal_sum hfin_k] at h1
    refine hsum_le.trans ?_
    have hterm : ∀ k ∈ Finset.range m, (valleyMeas SL D (Bandk k)).toReal ≤ 4 * err_seq n := fun k _ =>
      hsat.2.2.2.2.2 ((2 : ℝ) ^ k * D) (by positivity)
    calc ∑ k ∈ Finset.range m, (valleyMeas SL D (Bandk k)).toReal
        ≤ ∑ _k ∈ Finset.range m, (4 * err_seq n) := Finset.sum_le_sum hterm
      _ = 4 * (m : ℝ) * err_seq n := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- 4. Intermediate band count `valleyCountBand SL a d D_n ≠ 0` has small `μ_n` & `ω_n` mass!
  have hband_tail : ∀ a : ℝ, 1 ≤ a → ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ᶠ n in atTop,
      (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
        { p | valleyCountBand (L.SL (S.sub' n)) a (d : ℝ) (S.D_seq n) p ≠ 0 }).toReal < ε ∧
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
        { q | ¬ lowerPairFinite (L.SL (S.sub' n)) q ∨
          valleyCountBand (L.SL (S.sub' n)) a (d : ℝ) (S.D_seq n)
            (lowerPairMap (L.SL (S.sub' n)) q) ≠ 0 }).toReal < ε := by
    intro a ha ε hε
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    obtain ⟨d₀, hd₀⟩ := S.valley_bin_tail (ε / (4 * a)) (by positivity)
    refine ⟨d₀, fun d hd => ?_⟩
    filter_upwards [hd₀ d hd, hJD_ev,
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp herr_lim (ε / 4) (by linarith))] with n hbin ⟨hJ, hJD⟩ herr_lt
    set SL := L.SL (S.sub' n)
    set J := S.J_seq n
    set D := S.D_seq n
    have hsat := stage_saturation_bounds SL hC₂ hJ hJD
    have herr_lt' : err_seq n < ε / 4 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have hD : 0 < D := lt_of_lt_of_le hJ hJD
        have : 0 ≤ J * (5 + 24 * L.C₂) / D := by positivity
        linarith [ENNReal.toReal_nonneg (a := highPairMeas SL J { p | valleyCount SL 1 D p = 0 })])] at herr_lt
      exact herr_lt
    let BandA : Set (LiftState Torus × ℝ) := { p | valleyCountBand SL a (d : ℝ) D p ≠ 0 }
    have hBandA_m : MeasurableSet BandA :=
      ((measurableSet_singleton 0).preimage (measurable_valleyCountBand SL a (d : ℝ) D)).compl
    have hμ_band_le : highPairMeas SL J BandA ≤ ENNReal.ofReal (ε / 4) := by
      have hle_pair : highPairMeas SL J BandA ≤ pairMeas SL BandA := by
        have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } :=
          (measurableSet_le measurable_const (measurable_pairLag SL)).inter
            (measurableSet_le measurable_const (measurable_pairHeight SL))
        rw [highPairMeas, Measure.restrict_apply' hdom_m, pairMeas,
          Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL))]
        exact measure_mono fun p ⟨h1, h2, _⟩ => ⟨h1, h2⟩
      have hmarkov : pairMeas SL BandA ≤
          ∫⁻ p, (valleyCountBand SL a (d : ℝ) D p : ℝ≥0∞) ∂(pairMeas SL) := by
        have hm : Measurable fun p => (valleyCountBand SL a (d : ℝ) D p : ℝ≥0∞) :=
          (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_valleyCountBand SL a (d : ℝ) D)
        have h1 := mul_meas_ge_le_lintegral₀ (μ := pairMeas SL) hm.aemeasurable 1
        rw [one_mul] at h1
        exact (measure_mono (s := BandA)
          (t := {p | (1 : ℝ≥0∞) ≤ (valleyCountBand SL a (d : ℝ) D p : ℝ≥0∞)})
          fun p hp => by
          change valleyCountBand SL a (d : ℝ) D p ≠ 0 at hp
          change (1 : ℝ≥0∞) ≤ _; exact_mod_cast Nat.pos_of_ne_zero hp).trans h1
      let Pband : LiftState Torus → Prop := fun x =>
        ENNReal.ofReal (d : ℝ) < valleySmallerRise (SL.H x) x.2.2 ∧
        valleySmallerRise (SL.H x) x.2.2 ≤ ENNReal.ofReal D
      have hPband_m : MeasurableSet { x | Pband x } :=
        (measurableSet_lt measurable_const (measurable_valleySmallerRise SL)).inter
          (measurableSet_le (measurable_valleySmallerRise SL) measurable_const)
      have hint := lintegral_valleyCountPred_le SL hPband_m ha_pos.le
      have hsub_bin : { x : LiftState Torus | Pband x } ⊆
          { x : LiftState Torus | (d : ℝ) < (valleySmallerRise (SL.H x) x.2.2).toReal ∧
            (valleySmallerRise (SL.H x) x.2.2).toReal ≤ D } := fun x ⟨h1, h2⟩ => by
        have hfin : valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top).ne
        have heq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal (valleySmallerRise (SL.H x) x.2.2).toReal :=
          (ENNReal.ofReal_toReal hfin).symm
        exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg d)).mp (heq ▸ h1),
          (ENNReal.ofReal_le_ofReal_iff (lt_of_lt_of_le hJ hJD).le).mp (heq ▸ h2)⟩
      have hnu_le : ∫⁻ x in { x | Pband x }, valleySmallerRise (SL.H x) x.2.2 ∂SL.ν ≤
          ENNReal.ofReal (ε / (4 * a)) := (setLIntegral_mono' hPband_m (fun _ _ => le_rfl)).trans
        ((lintegral_mono_set hsub_bin).trans hbin)
      refine hle_pair.trans (hmarkov.trans (hint.trans ((mul_le_mul_of_nonneg_left hnu_le bot_le).trans ?_)))
      rw [← ENNReal.ofReal_mul ha_pos.le]
      exact ENNReal.ofReal_le_ofReal (by field_simp [ha_pos.ne']; rfl)
    have hμ_real : (highPairMeas SL J BandA).toReal ≤ ε / 4 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_band_le
      rwa [ENNReal.toReal_ofReal (by linarith)] at h1
    refine ⟨by linarith, ?_⟩
    have hTV_lo := (hsat.2.2.2.2.1 BandA hBandA_m).1
    have hω_pre_le : (valleyMeas SL D (lowerPairMap SL ⁻¹' BandA)).toReal ≤ (highPairMeas SL J BandA).toReal + err_seq n :=
      by linarith [(abs_le.mp hTV_lo).2]
    have hsub_ω : { q : LiftState Torus × ℝ | ¬ lowerPairFinite SL q ∨ valleyCountBand SL a (d : ℝ) D (lowerPairMap SL q) ≠ 0 } ⊆
        { q | ¬ lowerPairFinite SL q } ∪ (lowerPairMap SL ⁻¹' BandA) := fun q hq => hq
    have hω_lt_top : valleyMeas SL D univ < ⊤ := by
      have hup := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ (lt_of_lt_of_le hJ hJD)).2.2
      have hμ_lt : highPairMeas SL J univ < ⊤ := by
        have hle : highPairMeas SL J univ ≤ pairMeas SL univ := by
          rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]
          exact measure_mono fun q hq => hq.1
        exact lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)
      exact lt_of_le_of_lt hup (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
    have hf1 : valleyMeas SL D { q | ¬ lowerPairFinite SL q } ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have hf2 : valleyMeas SL D (lowerPairMap SL ⁻¹' BandA) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
    have htot := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) ((measure_mono hsub_ω).trans (measure_union_le _ _))
    rw [ENNReal.toReal_add hf1 hf2] at htot
    have hmiss_le : (valleyMeas SL D { q | ¬ lowerPairFinite SL q }).toReal ≤ err_seq n / 2 := by
      have := hsat.1; dsimp only [err_seq]; linarith
    linarith
  exact ⟨herr_lim, hω_lim, hsmall_b, hband_tail⟩

/-! ## 2. Level-Independent Side Shape `(7a)` (`R12` L100–103) -/

/-- Level-independent side shape `(7a)` (`R12` L102): on both defining sides `dir ∈ {-1, 1}`,
for every `0 ≤ t < firstLowerDist ... dir` (including `z` at `t = 0`) and every `s` between
`|sidePeakDate ... dir|` and `t`, `H(dir * t) ≤ 2 * H(dir * s) + b₀ / 20`. -/
def HasSideShape7a {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (x : LiftState Torus) : Prop :=
  ∀ dir : ℤ, (dir = -1 ∨ dir = 1) →
    ∀ t : ℕ, t < firstLowerDist (SL.H x) x.2.2 dir →
    ∀ s : ℕ, min (sidePeakDate (SL.H x) x.2.2 dir).natAbs t ≤ s →
      s ≤ max (sidePeakDate (SL.H x) x.2.2 dir).natAbs t →
      SL.H x (dir * (t : ℤ)) ≤
        2 * SL.H x (dir * (s : ℤ)) + (valleySmallerRise (SL.H x) x.2.2).toReal / 20

lemma measurableSet_hasSideShape7a {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    MeasurableSet { x : LiftState Torus | HasSideShape7a SL x } := by
  have hdir_m : ∀ dir : ℤ, MeasurableSet { x : LiftState Torus |
      ∀ t : ℕ, t < firstLowerDist (SL.H x) x.2.2 dir →
      ∀ s : ℕ, min (sidePeakDate (SL.H x) x.2.2 dir).natAbs t ≤ s →
        s ≤ max (sidePeakDate (SL.H x) x.2.2 dir).natAbs t →
        SL.H x (dir * (t : ℤ)) ≤
          2 * SL.H x (dir * (s : ℤ)) + (valleySmallerRise (SL.H x) x.2.2).toReal / 20 } := fun dir => by
    have heq : { x : LiftState Torus |
        ∀ t : ℕ, t < firstLowerDist (SL.H x) x.2.2 dir →
        ∀ s : ℕ, min (sidePeakDate (SL.H x) x.2.2 dir).natAbs t ≤ s →
          s ≤ max (sidePeakDate (SL.H x) x.2.2 dir).natAbs t →
          SL.H x (dir * (t : ℤ)) ≤
            2 * SL.H x (dir * (s : ℤ)) + (valleySmallerRise (SL.H x) x.2.2).toReal / 20 } =
        ⋂ t : ℕ, ⋂ s : ℕ, ({ x | t < firstLowerDist (SL.H x) x.2.2 dir } ∩
          { x | min (sidePeakDate (SL.H x) x.2.2 dir).natAbs t ≤ s } ∩
          { x | s ≤ max (sidePeakDate (SL.H x) x.2.2 dir).natAbs t })ᶜ ∪
          { x | SL.H x (dir * (t : ℤ)) ≤
            2 * SL.H x (dir * (s : ℤ)) + (valleySmallerRise (SL.H x) x.2.2).toReal / 20 } := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff]
      constructor
      · intro h t s; by_cases hc : (t < firstLowerDist (SL.H x) x.2.2 dir ∧
            min (sidePeakDate (SL.H x) x.2.2 dir).natAbs t ≤ s) ∧
            s ≤ max (sidePeakDate (SL.H x) x.2.2 dir).natAbs t
        · exact Or.inr (h t hc.1.1 s hc.1.2 hc.2)
        · exact Or.inl hc
      · intro h t ht s hlo hhi
        exact (h t s).resolve_left (not_not.mpr ⟨⟨ht, hlo⟩, hhi⟩)
    rw [heq]
    refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun s => MeasurableSet.union ?_ ?_
    · have hm_pk : Measurable fun x : LiftState Torus => (sidePeakDate (SL.H x) x.2.2 dir).natAbs :=
        (measurable_of_countable Int.natAbs).comp (measurable_sidePeakDate SL dir)
      exact (((measurableSet_lt measurable_const (measurable_firstLowerDist SL dir)).inter
        (measurableSet_le (hm_pk.min measurable_const) measurable_const)).inter
        (measurableSet_le measurable_const (hm_pk.max measurable_const))).compl
    · exact measurableSet_le (SL.measurable_H _)
        (((SL.measurable_H _).const_mul 2).add
          ((ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL)).div_const 20))
  have heq : { x : LiftState Torus | HasSideShape7a SL x } =
      { x | ∀ t : ℕ, t < firstLowerDist (SL.H x) x.2.2 (-1) →
          ∀ s : ℕ, min (sidePeakDate (SL.H x) x.2.2 (-1)).natAbs t ≤ s →
            s ≤ max (sidePeakDate (SL.H x) x.2.2 (-1)).natAbs t →
            SL.H x ((-1) * (t : ℤ)) ≤
              2 * SL.H x ((-1) * (s : ℤ)) + (valleySmallerRise (SL.H x) x.2.2).toReal / 20 } ∩
      { x | ∀ t : ℕ, t < firstLowerDist (SL.H x) x.2.2 1 →
          ∀ s : ℕ, min (sidePeakDate (SL.H x) x.2.2 1).natAbs t ≤ s →
            s ≤ max (sidePeakDate (SL.H x) x.2.2 1).natAbs t →
            SL.H x ((1 : ℤ) * (t : ℤ)) ≤
              2 * SL.H x ((1 : ℤ) * (s : ℤ)) + (valleySmallerRise (SL.H x) x.2.2).toReal / 20 } := by
    ext x; simp only [HasSideShape7a, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun h => ⟨h (-1) (Or.inl rfl), h 1 (Or.inr rfl)⟩,
      fun ⟨h1, h2⟩ dir hdir => by rcases hdir with rfl | rfl; exact h1; exact h2⟩
  rw [heq]; exact (hdir_m (-1)).inter (hdir_m 1)

/-- **`R12` eq. (7a), L100–103**: `ω_n{ q | ¬ HasSideShape7a (SL n) q.1 } → 0` by averaging an
auxiliary offset `x₀ ∈ (b / 100, b / 50)` with `D_n < b / 50`. -/
theorem valley_side_shape_7a_tendsto_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
    Tendsto (fun n => (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
      { q | ¬ HasSideShape7a (L.SL (S.sub' n)) q.1 }).toReal) atTop (𝓝 0) := by
  obtain ⟨herr_lim, _, hsmall_b, _⟩ := saturation_tendsto_zero hDp hDm hks_pos hks_lim hh_lim
    hDp_lim hDm_lim L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  let bound : ℕ → ℝ := fun n =>
    (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
      { q | valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2 ≤ ENNReal.ofReal (50 * S.D_seq n) }).toReal +
    150 * (2 * (S.J_seq n * (5 + 24 * L.C₂) / S.D_seq n) +
      2 * (highPairMeas (L.SL (S.sub' n)) (S.J_seq n)
        { p | valleyCount (L.SL (S.sub' n)) 1 (S.D_seq n) p = 0 }).toReal)
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    have h := (hsmall_b 50 (by norm_num)).add (herr_lim.const_mul 150)
    simpa only [mul_zero, add_zero] using h
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hbound_lim
  filter_upwards [S.tendsto_J.eventually_gt_atTop 0, S.tendsto_D.eventually_gt_atTop 0,
    Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp S.tendsto_J_div_D 1 zero_lt_one)] with n hJ hD hdiv
  rw [Real.dist_eq, sub_zero] at hdiv
  have hJD : S.J_seq n ≤ S.D_seq n := ((div_lt_one hD).mp (abs_lt.mp hdiv).2).le
  set SL := L.SL (S.sub' n)
  set D := S.D_seq n
  have hsat := stage_saturation_bounds SL hC₂ hJ hJD
  let SmallB : Set (LiftState Torus × ℝ) := { q | valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (50 * D) }
  let BigBad : Set (LiftState Torus × ℝ) :=
    { q | ¬ HasSideShape7a SL q.1 ∧ ENNReal.ofReal (50 * D) < valleySmallerRise (SL.H q.1) q.1.2.2 }
  let BadV : Set (LiftState Torus × ℝ) :=
    { q | ¬ lowerPairFinite SL q ∨ valleyCount SL 1 D (lowerPairMap SL q) ≠ 1 }
  have hBigBad_m : MeasurableSet BigBad :=
    ((measurableSet_hasSideShape7a SL).compl.preimage measurable_fst).inter
      (measurableSet_lt measurable_const ((measurable_valleySmallerRise SL).comp measurable_fst))
  have hBadV_m : MeasurableSet BadV :=
    (measurableSet_lowerPairFinite SL).compl.union
      (((measurableSet_singleton 1).preimage ((measurable_valleyCount SL 1 D).comp (measurable_lowerPairMap SL))).compl)
  have hBig_le : valleyMeas SL D BigBad ≤ 100 * valleyMeas SL D BadV := by
    obtain ⟨_, hnull_inj, _, _⟩ := prod_null_tie_and_inj SL
    have hae_inj : ∀ᵐ x ∂SL.ν, Function.Injective x.2.2 := by
      have h0 : SL.ν { x | ¬ Function.Injective x.2.2 } = 0 := by
        by_contra hne
        have h1 : (SL.ν.prod (volume : Measure ℝ)) ({ x | ¬ Function.Injective x.2.2 } ×ˢ Ioo (0 : ℝ) 1) = 0 :=
          measure_mono_null (fun q hq => hq.1) hnull_inj
        rw [Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one] at h1
        exact hne h1
      rw [ae_iff]; exact h0
    have hae_fin : ∀ᵐ x ∂SL.ν, valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := (ae_firstLowerDist_left_pos SL).2
    rw [valleyMeas, Measure.restrict_apply hBigBad_m, Measure.restrict_apply hBadV_m,
      Measure.prod_apply (hBigBad_m.inter (measurableSet_valleyDom SL D)),
      Measure.prod_apply (hBadV_m.inter (measurableSet_valleyDom SL D)),
      ← lintegral_const_mul' 100 _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_inj, hae_fin] with x hrinj hfin_b
    by_cases hx : ¬ HasSideShape7a SL x ∧ ENNReal.ofReal (50 * D) < valleySmallerRise (SL.H x) x.2.2
    · set b₀ : ℝ := (valleySmallerRise (SL.H x) x.2.2).toReal
      have hb_eq : valleySmallerRise (SL.H x) x.2.2 = ENNReal.ofReal b₀ := (ENNReal.ofReal_toReal hfin_b).symm
      have h50D : 50 * D < b₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp (hb_eq ▸ hx.2)
      have hT_null : (volume : Measure ℝ) { u : ℝ | ∃ t : ℤ, SL.H x t = -u } = 0 := by
        have heq : { u : ℝ | ∃ t : ℤ, SL.H x t = -u } = ⋃ t : ℤ, { -SL.H x t } := by
          ext u; simp only [mem_ofPred_eq, mem_iUnion, mem_singleton_iff]; constructor
          · rintro ⟨t, ht⟩; exact ⟨t, by linarith⟩
          · rintro ⟨t, ht⟩; exact ⟨t, by linarith⟩
        rw [heq]; exact measure_iUnion_null fun t => Real.volume_singleton
      have hsub_u : Ioo (b₀ / 100) (b₀ / 50) \ { u : ℝ | ∃ t : ℤ, SL.H x t = -u } ⊆
          Prod.mk x ⁻¹' (BadV ∩ valleyDom SL D) := by
        intro u ⟨⟨hu_lo, hu_hi⟩, hu_notie⟩
        have hdom_u : (x, u) ∈ valleyDom SL D := ⟨hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith),
          by linarith, hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)⟩
        refine ⟨?_, hdom_u⟩
        by_contra hgood
        have hfin_u : lowerPairFinite SL (x, u) := by by_contra hnf; exact hgood (Or.inl hnf)
        have hN1_u : valleyCount SL 1 D (lowerPairMap SL (x, u)) = 1 := by by_contra hne; exact hgood (Or.inr hne)
        have hno_u : ∀ t : ℤ, SL.H x t ≠ -u := fun t ht => hu_notie ⟨t, ht⟩
        have hpk := lowerPair_peaks_and_piece_shape SL hD.le hdom_u hrinj hfin_u hno_u hN1_u
        dsimp only at hpk
        have hBand0 : valleyCountBand SL 1 D D (lowerPairMap SL (x, u)) = 0 := by
          refine (valleyCountPred_eq_zero_iff SL _ 1 _).mpr fun z _ _ hpred => ?_
          exact not_lt_of_ge hpred.1.2 hpred.1.1
        have hsh := hpk.2.2.2.2.2 le_rfl hD.le le_rfl hN1_u hBand0
        apply hx.1
        intro dir hdir t ht s hlo hhi
        set p := lowerPairMap SL (x, u)
        set l := firstDropSide (SL.H x) (-1) u
        have hH_rel : ∀ i : ℕ, SL.H p.1 (i : ℤ) - p.2 = SL.H x ((i : ℤ) - (l : ℤ)) + u := fun i => by
          simp only [p, lowerPairMap, reroot, H_shiftZ, sub_eq_add_neg]; ring
        rcases hdir with rfl | rfl
        · have hlt_l : t < l := lt_of_lt_of_le ht hpk.1.2
          have hpk_le : (sidePeakDate (SL.H x) x.2.2 (-1)).natAbs ≤ l := by have := hpk.2.2.1.1; omega
          have h1 := hsh.1 (l - t) (by omega) (by omega) (l - s) (by omega) (by omega)
          rw [hH_rel, hH_rel, show ((l - t : ℕ) : ℤ) - (l : ℤ) = (-1 : ℤ) * (t : ℤ) by omega,
            show ((l - s : ℕ) : ℤ) - (l : ℤ) = (-1 : ℤ) * (s : ℤ) by omega] at h1
          have hb0_def : (valleySmallerRise (SL.H x) x.2.2).toReal = b₀ := rfl
          rw [hb0_def, neg_one_mul, neg_one_mul]; norm_num at h1; linarith
        · have hsp_u := lowerPairMap_spec SL hD.le hdom_u hfin_u hno_u; dsimp only at hsp_u
          have hlt_r : t < firstDropSide (SL.H x) 1 u := lt_of_lt_of_le ht hpk.2.1.2
          have h1 := hsh.2 (l + t) (by omega) (by rw [hsp_u.2.2.1]; omega) (l + s) (by omega) (by omega)
          rw [hH_rel, hH_rel, show ((l + t : ℕ) : ℤ) - (l : ℤ) = (1 : ℤ) * (t : ℤ) by omega,
            show ((l + s : ℕ) : ℤ) - (l : ℤ) = (1 : ℤ) * (s : ℤ) by omega] at h1
          have hb0_def : (valleySmallerRise (SL.H x) x.2.2).toReal = b₀ := rfl
          rw [hb0_def, one_mul, one_mul]; norm_num at h1; linarith
      have hLHS : (volume : Measure ℝ) (Prod.mk x ⁻¹' (BigBad ∩ valleyDom SL D)) ≤ ENNReal.ofReal b₀ := by
        have hsub1 : Prod.mk x ⁻¹' (BigBad ∩ valleyDom SL D) ⊆ Ioo 0 b₀ := fun u ⟨_, _, hu0, hub⟩ =>
          ⟨hu0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0.le).mp (hb_eq ▸ hub)⟩
        exact (measure_mono hsub1).trans_eq (by rw [Real.volume_Ioo, sub_zero])
      have hRHS : ENNReal.ofReal (b₀ / 100) ≤ (volume : Measure ℝ) (Prod.mk x ⁻¹' (BadV ∩ valleyDom SL D)) := by
        have hvol_diff : (volume : Measure ℝ) (Ioo (b₀ / 100) (b₀ / 50) \ { u : ℝ | ∃ t : ℤ, SL.H x t = -u }) =
            ENNReal.ofReal (b₀ / 100) := by
          rw [measure_sdiff_null hT_null, Real.volume_Ioo]; congr 1; ring
        exact hvol_diff.symm.le.trans (measure_mono hsub_u)
      refine hLHS.trans ?_
      calc ENNReal.ofReal b₀ = 100 * ENNReal.ofReal (b₀ / 100) := by
              rw [show (100 : ℝ≥0∞) = ENNReal.ofReal 100 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
        _ ≤ 100 * (volume : Measure ℝ) (Prod.mk x ⁻¹' (BadV ∩ valleyDom SL D)) :=
              mul_le_mul_of_nonneg_left hRHS bot_le
    · have hemp : Prod.mk x ⁻¹' (BigBad ∩ valleyDom SL D) = ∅ := by
        ext u; simp only [mem_preimage, mem_inter_iff, BigBad, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, _⟩; exact hx h1
      rw [hemp, measure_empty]; exact bot_le
  have hsub : { q : LiftState Torus × ℝ | ¬ HasSideShape7a SL q.1 } ⊆ SmallB ∪ BigBad := fun q hq => by
    by_cases hb : valleySmallerRise (SL.H q.1) q.1.2.2 ≤ ENNReal.ofReal (50 * D)
    · exact Or.inl hb
    · exact Or.inr ⟨hq, not_le.mp hb⟩
  have hω_lt_top : valleyMeas SL D univ < ⊤ := by
    have hup := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ hD).2.2
    have hμ_lt : highPairMeas SL (S.J_seq n) univ < ⊤ := by
      have hle : highPairMeas SL (S.J_seq n) univ ≤ pairMeas SL univ := by
        rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]
        exact measure_mono fun q hq => hq.1
      exact lt_of_le_of_lt hle (pairMeas_univ_lt_top SL)
    exact lt_of_le_of_lt hup (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
  have hf1 : valleyMeas SL D SmallB ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have hf2 : valleyMeas SL D BadV ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne
  have htot := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, ENNReal.mul_ne_top (by simp : (100 : ℝ≥0∞) ≠ ⊤) hf2⟩)
    (((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add le_rfl hBig_le))
  rw [ENNReal.toReal_add hf1 (ENNReal.mul_ne_top (by simp : (100 : ℝ≥0∞) ≠ ⊤) hf2), ENNReal.toReal_mul] at htot
  simp only [ENNReal.toReal_ofNat] at htot
  have hbad_le : (valleyMeas SL D BadV).toReal ≤
      3 * (S.J_seq n * (5 + 24 * L.C₂) / D) + 3 * (highPairMeas SL (S.J_seq n) { p | valleyCount SL 1 D p = 0 }).toReal :=
    hsat.2.2.2.1
  dsimp only [bound]
  linarith

end

end SmallParameterStandardMap.TwoPeak.R18
