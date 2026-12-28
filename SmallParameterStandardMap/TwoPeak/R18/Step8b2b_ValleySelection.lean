module

public import SmallParameterStandardMap.TwoPeak.R18.Step8b2a_ValleyAveraging

@[expose] public section

/-!
# `R18` Step 8b2b: Master Level-Independent Valley Selection & Side Pigeonhole (`R16` Part 1)

Proves `exists_goodValleySelection_and_pOnLeft`, combining `Step8b2a_ValleyAveraging` with
`R16.retained_valley_mass_and_side_pigeonhole` at `δ = 1/32, ε = L/8`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Master `R16` Part 1 level-independent valley selection theorem: produces stage-independent
constants, `β_seq → 0`, and eventually a common reference fraction `ρ_n ∈ [1/512, 1/384]` and
measurable `GoodDisk` such that `GoodValleySelection` restricted to `TrimmedOffsetDom` retains
mass `≥ (13/16) L`, admits a temporal side `pOnLeft` with mass `≥ (13/32) L`, and has simultaneous
`(x, (99/100) x)` failure mass `< ε_bad`. -/
theorem exists_goodValleySelection_and_pOnLeft {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp)
    (M_idx : ℕ) {ε_bad : ℝ} (hε_bad : 0 < ε_bad) :
    let L_loss : ℝ := ((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2
    ∃ (C_B C_T C₃ C₄ : ℝ) (L_cut m₀ : ℕ) (β_seq : ℕ → ℝ),
      6 ≤ C_B ∧ 2 ≤ C_T ∧ 2 ≤ (L_cut : ℝ) ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 2 ≤ m₀ ∧
      (∀ n, 0 < β_seq n) ∧ Tendsto β_seq atTop (𝓝 0) ∧
      (∀ m ≥ m₀,
        C₃ ≤ ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) ∧
        2 * ((2 ^ m : ℕ) : ℝ) ^ (3 / 4 : ℝ) < (((2 ^ m / 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B - C₃) ∧
      ∀ᶠ n in atTop,
        ∃ (GoodDisk : Set Torus) (ρ_n : ℝ),
          MeasurableSet GoodDisk ∧ GoodDisk ⊆ F.goodCarrier (ks (L.sub (S.sub' n))) ∧
          ρ_n ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ) ∧
          (∀ z₀ ∈ GoodDisk,
            HasScaleTransferDisks F (ks (L.sub (S.sub' n)))
              (goodOrb F (ks (L.sub (S.sub' n))) z₀) 0 ((M_idx + 1 : ℕ) : ℝ) (L_cut : ℝ)) ∧
          let SL := L.SL (S.sub' n)
          let SD := SD_all (S.sub' n)
          let D := S.D_seq n
          let ValSel := GoodValleySelection SD SL D GoodDisk C_B C₃ C₄ m₀ ρ_n (β_seq n)
          let RetDom := { q : LiftState Torus × ℝ | q.1 ∈ ValSel } ∩ TrimmedOffsetDom SL
          (13 / 16 : ℝ) * L_loss ≤ (valleyMeas SL D RetDom).toReal ∧
          (∃ pOnLeft : Bool,
            (13 / 32 : ℝ) * L_loss ≤
              (valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = pOnLeft })).toReal) ∧
          (valleyMeas SL D (RetDom ∩
            { q | q ∉ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ ∨
              (q.1, (99 / 100 : ℝ) * q.2) ∉ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ })).toReal < ε_bad := by
  intro L_loss
  have hL_pos : 0 < L_loss := by
    have hlt_top := limitingMeanExponent_lt_top D_plus D_minus hC
    have hlt := ENNReal.toReal_strict_mono hlt_top.ne hℓ_lt
    rw [ENNReal.toReal_ofReal hℓ_nn] at hlt; dsimp only [L_loss]; linarith
  -- Choose tight offset error budget `ε_off` so `30000 * ε_off < L_loss / 64` AND `3 * ε_off < ε_bad`.
  let ε_off : ℝ := min (L_loss / (64 * 30000)) (ε_bad / 3)
  have hε_off : 0 < ε_off := lt_min (by positivity) (by positivity)
  obtain ⟨C_B, C_T, C₃, C₄, L_cut, m₀, hCB6, hCT2, hL2, hC3, hC4, hm₀2, hm_gap, hGO_ev⟩ :=
    exists_goodOffsetSet_tight hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
      L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR M_idx hε_off
  obtain ⟨β_seq, hβ_pos, hβ_lim, hAng_lim⟩ :=
    exists_slow_angle_cutoff hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
      L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  refine ⟨C_B, C_T, C₃, C₄, L_cut, m₀, β_seq, hCB6, hCT2, hL2, hC3, hC4, hm₀2, hβ_pos, hβ_lim, hm_gap, ?_⟩
  have hsat := saturation_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  have h7a := valley_side_shape_7a_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
    L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR
  have htot_ev : ∀ᶠ n in atTop, (63 / 64 : ℝ) * L_loss ≤ (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) univ).toReal ∧
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) univ).toReal ≤ 2 * L_loss := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hsat.2.1 (L_loss / 64) (by positivity))] with n h
    rw [Real.dist_eq] at h; have := abs_lt.mp h; dsimp only [L_loss] at *; constructor <;> linarith
  have h7a_ev : ∀ᶠ n in atTop,
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n) { q | ¬ HasSideShape7a (L.SL (S.sub' n)) q.1 }).toReal < L_loss / 256 := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp h7a (L_loss / 256) (by positivity))] with n h
    rw [Real.dist_eq, sub_zero] at h; exact (abs_lt.mp h).2
  have hang_ev : ∀ᶠ n in atTop,
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
        { q | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
          (Real.sqrt (dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) +
            β_seq n * dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) / 10 <
          |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| }).toReal < L_loss / 256 := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hAng_lim (L_loss / 256) (by positivity))] with n h
    rw [Real.dist_eq, sub_zero] at h; exact (abs_lt.mp h).2
  filter_upwards [hGO_ev, htot_ev, h7a_ev, hang_ev, S.tendsto_J.eventually_gt_atTop 0,
    S.tendsto_D.eventually_ge_atTop 1000] with n ⟨GoodDisk, hGDm, hGDsub, hGDdisk, hGO_le⟩
      ⟨htot_lo, htot_hi⟩ h7a_le hang_le hJ_pos hD1000
  set SL := L.SL (S.sub' n)
  set SD := SD_all (S.sub' n)
  set D := S.D_seq n
  have hD_pos : 0 < D := by linarith
  have hω_fin : valleyMeas SL D univ < ⊤ := by
    have h1 := (map_upperPairMap_le_and_total_mass_le SL hC₂ hJ_pos hD_pos).2.2
    have hμ_lt : highPairMeas SL (S.J_seq n) univ < ⊤ :=
      lt_of_le_of_lt (by rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]; exact measure_mono fun q hq => hq.1)
        (pairMeas_univ_lt_top _)
    exact lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
  let Good := GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀
  have hGood_m : MeasurableSet Good := measurableSet_goodOffsetSet SD SL hGDm C_B C₃ C₄ m₀
  obtain ⟨ρ_n, hρ_mem, hρ_fail⟩ := exists_common_ref_fraction SL (by linarith : 1 ≤ D) hGood_m hω_fin
  refine ⟨GoodDisk, ρ_n, hGDm, hGDsub, hρ_mem, hGDdisk, ?_⟩
  let ValSel := GoodValleySelection SD SL D GoodDisk C_B C₃ C₄ m₀ ρ_n (β_seq n)
  let RetDom := { q : LiftState Torus × ℝ | q.1 ∈ ValSel } ∩ TrimmedOffsetDom SL
  have hValSel_m : MeasurableSet ValSel := measurableSet_goodValleySelection SD SL hGDm C_B C₃ C₄ m₀ ρ_n (β_seq n)
  -- Null set `{ q | valleySmallerRise = ⊤ }` has `valleyMeas = 0` since `valleyMeas univ < ⊤`.
  have htop_null : valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } = 0 := by
    have := SL.isProb
    have hm_top : MeasurableSet { q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } :=
      (measurableSet_singleton ⊤).preimage ((measurable_valleySmallerRise SL).comp measurable_fst)
    rw [valleyMeas, Measure.restrict_apply hm_top, Measure.prod_apply (hm_top.inter (measurableSet_valleyDom SL D))]
    have hν0 : SL.ν { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ } = 0 := by
      by_contra hne0
      have hpos : 0 < SL.ν { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ } := pos_iff_ne_zero.mpr hne0
      have hinf : valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } = ⊤ := by
        rw [valleyMeas, Measure.restrict_apply hm_top, Measure.prod_apply (hm_top.inter (measurableSet_valleyDom SL D))]
        have hge : ∀ x ∈ { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ },
            (⊤ : ℝ≥0∞) ≤ volume (Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D)) := fun x hx => by
          have hsec : Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D) = Ioi 0 := by
            change valleySmallerRise (SL.H x) x.2.2 = ⊤ at hx
            ext t; simp [valleyDom, hx, ENNReal.ofReal_lt_top]
          rw [hsec, Real.volume_Ioi]
        have hm_x : MeasurableSet { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ } :=
          (measurableSet_singleton ⊤).preimage (measurable_valleySmallerRise SL)
        have h1 : (⊤ : ℝ≥0∞) * SL.ν { x : LiftState Torus | valleySmallerRise (SL.H x) x.2.2 = ⊤ } ≤
            ∫⁻ x, volume (Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D)) ∂SL.ν := by
          rw [← setLIntegral_const]; exact (setLIntegral_mono' hm_x hge).trans (setLIntegral_le_lintegral _ _)
        rw [ENNReal.top_mul hne0] at h1; exact top_le_iff.mp h1
      exact hω_fin.ne (top_le_iff.mp (hinf ▸ measure_mono (subset_univ _)))
    have hae : ∀ᵐ x ∂SL.ν, valleySmallerRise (SL.H x) x.2.2 ≠ ⊤ := by
      rw [ae_iff]; simpa using hν0
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left (hm_top.inter (measurableSet_valleyDom SL D))) |>.mpr ?_
    filter_upwards [hae] with x hx
    have hemp : Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∩ valleyDom SL D) = ∅ := by
      ext t; simp [hx]
    rw [hemp, measure_empty]; rfl
  -- Bound `valleyMeas SL D RetDomᶜ` by summing the selection losses + trimming loss!
  have hAuxFail_le : (valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
      volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < t ∧
        t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ (q.1, t) ∈ Good } = 0 }).toReal ≤
      25600 * (valleyMeas SL D Goodᶜ).toReal := by
    let SB : Set (LiftState Torus) := { x | valleySmallerRise (SL.H x) x.2.2 < ⊤ ∧
      volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal < t ∧
        t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal ∧ (x, t) ∈ Good } = 0 }
    have hS_aux_m : MeasurableSet { q : LiftState Torus × ℝ |
        (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < q.2 ∧
        q.2 < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ q ∈ Good } := by
      have hb_m : Measurable fun q : LiftState Torus × ℝ => (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
        ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)
      exact (measurableSet_lt (measurable_const.mul hb_m) measurable_snd).inter
        ((measurableSet_lt measurable_snd (measurable_const.mul hb_m)).inter hGood_m)
    have hSB_m : MeasurableSet SB :=
      (measurableSet_lt (measurable_valleySmallerRise SL) measurable_const).inter
        ((measurableSet_singleton 0).preimage (measurable_measure_prodMk_left hS_aux_m))
    have hle := valleyMeas_slice_fail_le SL hD_pos (α := 1 / 25600) (by norm_num) hGood_m hSB_m
      (fun x hx => hx.1.ne) fun x hx hxD hxTop => by
        set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
        have hb_pos : 0 < b₀ := by
          have h1 := ENNReal.toReal_strict_mono hxTop.ne hxD; rw [ENNReal.toReal_ofReal hD_pos.le] at h1; linarith
        let Iaux : Set ℝ := Ioo ((1 - 3 / 25600 : ℝ) * b₀) ((1 - 1 / 12800 : ℝ) * b₀)
        have hIaux_sub : Iaux ⊆ { t | 0 < t ∧ t < b₀ ∧ (x, t) ∉ Good } ∪
            { t | (1 - 3 / 25600 : ℝ) * b₀ < t ∧ t < (1 - 1 / 12800 : ℝ) * b₀ ∧ (x, t) ∈ Good } := by
          intro t ht
          by_cases hG : (x, t) ∈ Good
          · exact Or.inr ⟨ht.1, ht.2, hG⟩
          · exact Or.inl ⟨by nlinarith [ht.1], by nlinarith [ht.2], hG⟩
        have hvol_Iaux : volume Iaux = ENNReal.ofReal ((1 / 25600 : ℝ) * b₀) := by
          dsimp only [Iaux]; rw [Real.volume_Ioo]; congr 1; ring
        rw [← hvol_Iaux]
        have hu : volume Iaux ≤ volume { t | 0 < t ∧ t < b₀ ∧ (x, t) ∉ Good } +
            volume { t | (1 - 3 / 25600 : ℝ) * b₀ < t ∧ t < (1 - 1 / 12800 : ℝ) * b₀ ∧ (x, t) ∈ Good } :=
          (measure_mono hIaux_sub).trans (measure_union_le _ _)
        have hzero : volume { t | (1 - 3 / 25600 : ℝ) * b₀ < t ∧ t < (1 - 1 / 12800 : ℝ) * b₀ ∧ (x, t) ∈ Good } = 0 := hx.2
        rw [hzero, add_zero] at hu; exact hu
    have hne : ENNReal.ofReal (1 / 25600 : ℝ)⁻¹ * valleyMeas SL D Goodᶜ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have h1 := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
    simpa only [SB, Set.mem_ofPred_eq, show ((1 / 25600 : ℝ)⁻¹) = 25600 by norm_num] using h1
  have h910Fail_le : (valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
      ¬ ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ≤
        volume { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
          lowerPairFinite SL (q.1, t) ∧ valleyCount SL 1 D (lowerPairMap SL (q.1, t)) = 1 } }).toReal ≤
      10 * (valleyMeas SL D Goodᶜ).toReal := by
    let SB : Set (LiftState Torus) := { x | valleySmallerRise (SL.H x) x.2.2 < ⊤ ∧
      ¬ ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal) ≤
        volume { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H x) x.2.2).toReal ∧
          lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } }
    have hS910_m : MeasurableSet { q : LiftState Torus × ℝ |
        0 < q.2 ∧ q.2 < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
        lowerPairFinite SL q ∧ valleyCount SL 1 D (lowerPairMap SL q) = 1 } := by
      have hb_m : Measurable fun q : LiftState Torus × ℝ => (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
        ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)
      exact (measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd hb_m).inter ((measurableSet_lowerPairFinite SL).inter
          (((measurableSet_singleton 1).preimage (measurable_valleyCount SL 1 D)).preimage (measurable_lowerPairMap SL))))
    have hSB_m : MeasurableSet SB := by
      have hb_m : Measurable fun x : LiftState Torus => (valleySmallerRise (SL.H x) x.2.2).toReal :=
        ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL)
      exact (measurableSet_lt (measurable_valleySmallerRise SL) measurable_const).inter
        (measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const.mul hb_m))
          (measurable_measure_prodMk_left hS910_m)).compl
    have hle := valleyMeas_slice_fail_le SL hD_pos (α := 1 / 10) (by norm_num) hGood_m hSB_m
      (fun x hx => hx.1.ne) fun x hx hxD hxTop => by
        set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
        have hb_pos : 0 < b₀ := by
          have h1 := ENNReal.toReal_strict_mono hxTop.ne hxD; rw [ENNReal.toReal_ofReal hD_pos.le] at h1; linarith
        have hcov : Ioo 0 b₀ ⊆ { t | 0 < t ∧ t < b₀ ∧ lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } ∪
            { t | 0 < t ∧ t < b₀ ∧ (x, t) ∉ Good } := by
          intro t ht
          by_cases hG : (x, t) ∈ Good
          · exact Or.inl ⟨ht.1, ht.2, hG.1, hG.2.1⟩
          · exact Or.inr ⟨ht.1, ht.2, hG⟩
        have hlt : volume { t | 0 < t ∧ t < b₀ ∧ lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } <
            ENNReal.ofReal ((9 / 10 : ℝ) * b₀) := lt_of_not_ge hx.2
        have hu : volume (Ioo 0 b₀) ≤
            volume { t | 0 < t ∧ t < b₀ ∧ lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } +
            volume { t | 0 < t ∧ t < b₀ ∧ (x, t) ∉ Good } :=
          (measure_mono hcov).trans (measure_union_le _ _)
        rw [Real.volume_Ioo, sub_zero] at hu
        have hsplit : ENNReal.ofReal b₀ = ENNReal.ofReal ((9 / 10 : ℝ) * b₀) + ENNReal.ofReal ((1 / 10 : ℝ) * b₀) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        rw [hsplit] at hu
        by_contra hlt2; push Not at hlt2
        have hsum_lt := ENNReal.add_lt_add hlt hlt2
        exact not_lt.mpr hu hsum_lt
    have hne : ENNReal.ofReal (1 / 10 : ℝ)⁻¹ * valleyMeas SL D Goodᶜ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have h1 := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
    simpa only [SB, Set.mem_ofPred_eq, show ((1 / 10 : ℝ)⁻¹) = 10 by norm_num] using h1
  -- Trim loss: on `valleyDom` with `b₀ > D ≥ 1000` (`b₀ < ⊤`), `TrimmedOffsetDomᶜ` has slice fraction `≤ 1/16 + 1/500`.
  have hTrim_le : (valleyMeas SL D (TrimmedOffsetDom SL)ᶜ).toReal ≤ (1 / 16 + 1 / 500 : ℝ) * (valleyMeas SL D univ).toReal := by
    have := SL.isProb
    have hle_enn : valleyMeas SL D (TrimmedOffsetDom SL)ᶜ ≤
        ENNReal.ofReal (1 / 16 + 1 / 500 : ℝ) * valleyMeas SL D univ +
        valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } := by
      have hm_top : MeasurableSet { q : LiftState Torus × ℝ | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } :=
        (measurableSet_singleton ⊤).preimage ((measurable_valleySmallerRise SL).comp measurable_fst)
      have hsub1 : (TrimmedOffsetDom SL)ᶜ ⊆ ((TrimmedOffsetDom SL)ᶜ ∩ { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ }) ∪
          { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } := fun q hq => by
        by_cases htop : valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤
        · exact Or.inr htop
        · exact Or.inl ⟨hq, lt_top_iff_ne_top.mpr htop⟩
      refine (measure_mono hsub1).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
      have hAm : MeasurableSet ((TrimmedOffsetDom SL)ᶜ ∩ { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ }) :=
        (measurableSet_trimmedOffsetDom SL).compl.inter
          (measurableSet_lt ((measurable_valleySmallerRise SL).comp measurable_fst) measurable_const)
      rw [valleyMeas, Measure.restrict_apply hAm, Measure.prod_apply (hAm.inter (measurableSet_valleyDom SL D)),
        Measure.restrict_apply_univ, Measure.prod_apply (measurableSet_valleyDom SL D),
        ← lintegral_const_mul _ (measurable_measure_prodMk_left (measurableSet_valleyDom SL D))]
      refine lintegral_mono fun x => ?_
      by_cases hx : ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 ∧ valleySmallerRise (SL.H x) x.2.2 < ⊤
      · set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
        have hb_gt : D < b₀ := by
          have h1 := ENNReal.toReal_strict_mono hx.2.ne hx.1; rwa [ENNReal.toReal_ofReal hD_pos.le] at h1
        have hb1 : 1 ≤ b₀ := by linarith
        have hDb := dyadicBand_spec hb1
        have hbe := lowerBinEdge_spec hb1
        have hsec_univ : Prod.mk x ⁻¹' valleyDom SL D = Ioo 0 b₀ := by
          ext t; simp only [mem_preimage, valleyDom, mem_Ioo]
          constructor
          · rintro ⟨_, ht0, ht1⟩; refine ⟨ht0, ?_⟩
            have := ENNReal.toReal_strict_mono hx.2.ne ht1; rwa [ENNReal.toReal_ofReal ht0.le] at this
          · rintro ⟨ht0, ht1⟩; refine ⟨hx.1, ht0, ?_⟩
            rw [← ENNReal.ofReal_toReal hx.2.ne]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ht1
        have hsec_sub : Prod.mk x ⁻¹' (((TrimmedOffsetDom SL)ᶜ ∩ { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ }) ∩ valleyDom SL D) ⊆
            Ioc 0 ((1 / 32 : ℝ) * dyadicBand b₀) ∪ Ico (lowerBinEdge b₀ - (1 / 32 : ℝ) * dyadicBand b₀) b₀ := by
          intro t ⟨⟨ht_not, _⟩, _, ht0, ht1⟩
          have ht_lt : t < b₀ := by
            have := ENNReal.toReal_strict_mono hx.2.ne ht1; rwa [ENNReal.toReal_ofReal ht0.le] at this
          simp only [TrimmedOffsetDom, mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt] at ht_not
          rcases ht_not with hL | hR
          · exact Or.inl ⟨ht0, hL⟩
          · exact Or.inr ⟨hR, ht_lt⟩
        rw [hsec_univ, Real.volume_Ioo, sub_zero]
        refine (measure_mono hsec_sub).trans ((measure_union_le _ _).trans ?_)
        rw [Real.volume_Ioc, Real.volume_Ico, sub_zero,
          ← ENNReal.ofReal_add (by linarith [hDb.1]) (by nlinarith [hbe.2, hDb.1])]
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : (dyadicBand b₀)⁻¹ ≤ (1 / 500 : ℝ) * b₀ := by
          have hDb_gt : 500 < dyadicBand b₀ := by linarith [hDb.2.2.1]
          have h1 : (dyadicBand b₀)⁻¹ ≤ 1 / 500 := by rw [one_div]; exact inv_anti₀ (by norm_num) hDb_gt.le
          nlinarith only [h1, hb1]
        linarith [hDb.2.1, hbe.1]
      · have hemp : Prod.mk x ⁻¹' (((TrimmedOffsetDom SL)ᶜ ∩ { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ }) ∩ valleyDom SL D) = ∅ := by
          ext t; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, valleyDom, mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, htop⟩, hDlt, _, _⟩; exact hx ⟨hDlt, htop⟩
        rw [hemp, measure_empty]; exact zero_le
    rw [htop_null, add_zero] at hle_enn
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω_fin.ne) hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
  -- Combine all bad pieces to lower bound `(valleyMeas SL D RetDom).toReal ≥ (13/16) L_loss`!
  obtain ⟨_, hnull_inj, _, _⟩ := prod_null_tie_and_inj SL
  have hRet_compl_sub : RetDomᶜ ⊆
      { q | ¬ Function.Injective q.1.2.2 } ∪
      { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∪
      { q | ¬ HasSideShape7a SL q.1 } ∪
      { q | valleyTransverseDet SL q.1 = 0 ∨
        (Real.sqrt (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) +
          β_seq n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) / 10 <
        |Real.log (|valleyTransverseDet SL q.1|)| } ∪
      { q | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧ valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        (q.1, ρ_n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∉ Good } ∪
      { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < t ∧
          t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ (q.1, t) ∈ Good } = 0 } ∪
      { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        ¬ ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ≤
          volume { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
            lowerPairFinite SL (q.1, t) ∧ valleyCount SL 1 D (lowerPairMap SL (q.1, t)) = 1 } } ∪
      (TrimmedOffsetDom SL)ᶜ ∪ (valleyDom SL D)ᶜ := by
    intro q hq
    by_contra hnot
    simp only [mem_union, not_or, mem_compl_iff, mem_ofPred_eq, not_not, not_and] at hnot
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hnot
    have hD100 : max D 100 = D := max_eq_left (by linarith)
    have hlt_top : valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ := lt_top_iff_ne_top.mpr h2
    have haux_pos : 0 < volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < t ∧
        t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ (q.1, t) ∈ Good } :=
      pos_iff_ne_zero.mpr (h6 hlt_top)
    have h910_ge := h7 hlt_top
    have href_in : (q.1, ρ_n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∈ Good := h5 h9.1 hlt_top
    exact hq ⟨⟨h1, hD100.symm ▸ h9.1, hlt_top, h3, h4.1, le_of_not_gt h4.2, href_in, haux_pos, h910_ge⟩, h8⟩
  have hRet_compl_le : (valleyMeas SL D RetDomᶜ).toReal ≤
      L_loss / 256 + L_loss / 256 + (3072 + 25600 + 10 : ℝ) * (valleyMeas SL D Goodᶜ).toReal +
      (1 / 16 + 1 / 500 : ℝ) * (valleyMeas SL D univ).toReal := by
    have hnull_dom : valleyMeas SL D (valleyDom SL D)ᶜ = 0 := by
      rw [valleyMeas, Measure.restrict_apply (measurableSet_valleyDom SL D).compl, compl_inter_self, measure_empty]
    have hnull_i : valleyMeas SL D { q | ¬ Function.Injective q.1.2.2 } = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq hnull_inj)) bot_le
    have hfin : ∀ S : Set (LiftState Torus × ℝ), valleyMeas SL D S ≠ ⊤ := fun S =>
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have hsub_toR : ∀ A B : Set (LiftState Torus × ℝ),
        (valleyMeas SL D (A ∪ B)).toReal ≤ (valleyMeas SL D A).toReal + (valleyMeas SL D B).toReal := fun A B => by
      rw [← ENNReal.toReal_add (hfin A) (hfin B)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin A, hfin B⟩) (measure_union_le A B)
    have h0a : (valleyMeas SL D (valleyDom SL D)ᶜ).toReal = 0 := by rw [hnull_dom, ENNReal.toReal_zero]
    have h0b : (valleyMeas SL D { q | ¬ Function.Injective q.1.2.2 }).toReal = 0 := by rw [hnull_i, ENNReal.toReal_zero]
    have h0c : (valleyMeas SL D { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ }).toReal = 0 := by rw [htop_null, ENNReal.toReal_zero]
    refine (ENNReal.toReal_mono (hfin _) (measure_mono hRet_compl_sub)).trans ?_
    refine (hsub_toR _ _).trans ?_
    have h8 := hsub_toR ({ q | ¬ Function.Injective q.1.2.2 } ∪ { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∪
      { q | ¬ HasSideShape7a SL q.1 } ∪
      { q | valleyTransverseDet SL q.1 = 0 ∨
        (Real.sqrt (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) +
          β_seq n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) / 10 <
        |Real.log (|valleyTransverseDet SL q.1|)| } ∪
      { q | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧ valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        (q.1, ρ_n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∉ Good } ∪
      { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < t ∧
          t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ (q.1, t) ∈ Good } = 0 } ∪
      { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        ¬ ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ≤
          volume { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
            lowerPairFinite SL (q.1, t) ∧ valleyCount SL 1 D (lowerPairMap SL (q.1, t)) = 1 } }) (TrimmedOffsetDom SL)ᶜ
    have h7 := hsub_toR ({ q | ¬ Function.Injective q.1.2.2 } ∪ { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∪
      { q | ¬ HasSideShape7a SL q.1 } ∪
      { q | valleyTransverseDet SL q.1 = 0 ∨
        (Real.sqrt (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) +
          β_seq n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) / 10 <
        |Real.log (|valleyTransverseDet SL q.1|)| } ∪
      { q | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧ valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        (q.1, ρ_n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∉ Good } ∪
      { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < t ∧
          t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ (q.1, t) ∈ Good } = 0 })
      { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        ¬ ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ≤
          volume { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
            lowerPairFinite SL (q.1, t) ∧ valleyCount SL 1 D (lowerPairMap SL (q.1, t)) = 1 } }
    have h6 := hsub_toR ({ q | ¬ Function.Injective q.1.2.2 } ∪ { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∪
      { q | ¬ HasSideShape7a SL q.1 } ∪
      { q | valleyTransverseDet SL q.1 = 0 ∨
        (Real.sqrt (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) +
          β_seq n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) / 10 <
        |Real.log (|valleyTransverseDet SL q.1|)| } ∪
      { q | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧ valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        (q.1, ρ_n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∉ Good })
      { q | valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        volume { t : ℝ | (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < t ∧
          t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧ (q.1, t) ∈ Good } = 0 }
    have h5 := hsub_toR ({ q | ¬ Function.Injective q.1.2.2 } ∪ { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∪
      { q | ¬ HasSideShape7a SL q.1 } ∪
      { q | valleyTransverseDet SL q.1 = 0 ∨
        (Real.sqrt (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) +
          β_seq n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) / 10 <
        |Real.log (|valleyTransverseDet SL q.1|)| })
      { q | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧ valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        (q.1, ρ_n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∉ Good }
    have h4 := hsub_toR ({ q | ¬ Function.Injective q.1.2.2 } ∪ { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ } ∪
      { q | ¬ HasSideShape7a SL q.1 })
      { q | valleyTransverseDet SL q.1 = 0 ∨
        (Real.sqrt (dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) +
          β_seq n * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) / 10 <
        |Real.log (|valleyTransverseDet SL q.1|)| }
    have h3 := hsub_toR ({ q | ¬ Function.Injective q.1.2.2 } ∪ { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ })
      { q | ¬ HasSideShape7a SL q.1 }
    have h2 := hsub_toR { q | ¬ Function.Injective q.1.2.2 } { q | valleySmallerRise (SL.H q.1) q.1.2.2 = ⊤ }
    linarith only [h2, h3, h4, h5, h6, h7, h8, h0a, h0b, h0c, h7a_le, hang_le, hρ_fail, hAuxFail_le, h910Fail_le, hTrim_le]
  have hRet_ge : (13 / 16 : ℝ) * L_loss ≤ (valleyMeas SL D RetDom).toReal := by
    have hRet_m : MeasurableSet RetDom := (hValSel_m.preimage measurable_fst).inter (measurableSet_trimmedOffsetDom SL)
    have hadd : valleyMeas SL D RetDom + valleyMeas SL D RetDomᶜ = valleyMeas SL D univ := by
      rw [← measure_union disjoint_compl_right hRet_m.compl, union_compl_self]
    have hfin1 : valleyMeas SL D RetDom ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have hfin2 : valleyMeas SL D RetDomᶜ ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have hsumR : (valleyMeas SL D RetDom).toReal + (valleyMeas SL D RetDomᶜ).toReal = (valleyMeas SL D univ).toReal := by
      rw [← ENNReal.toReal_add hfin1 hfin2, hadd]
    have hε1 : ε_off ≤ L_loss / (64 * 30000) := min_le_left _ _
    nlinarith only [hsumR, hRet_compl_le, htot_lo, htot_hi, hGO_le, hε1]
  -- Split `RetDom` by `pOnLeft : Bool` (`valleyPDir = -1` vs `1`) via `R16.retained_valley_mass_and_side_pigeonhole`!
  have hSide_ex : ∃ pOnLeft : Bool,
      (13 / 32 : ℝ) * L_loss ≤
        (valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = pOnLeft })).toReal := by
    let ZL := (valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true })).toReal
    let ZR := (valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false })).toReal
    have hmL : MeasurableSet { q : LiftState Torus × ℝ | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true } := by
      have heq : { q : LiftState Torus × ℝ | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true } =
          { q | valleyPDir (SL.H q.1) q.1.2.2 = -1 } := by ext q; simp
      rw [heq]; exact (measurableSet_singleton (-1 : ℤ)).preimage ((measurable_valleyPDir SL).comp measurable_fst)
    have hmR : MeasurableSet { q : LiftState Torus × ℝ | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false } := by
      have heq : { q : LiftState Torus × ℝ | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false } =
          { q | valleyPDir (SL.H q.1) q.1.2.2 = -1 }ᶜ := by ext q; simp
      rw [heq]; exact ((measurableSet_singleton (-1 : ℤ)).preimage ((measurable_valleyPDir SL).comp measurable_fst)).compl
    have hRet_m : MeasurableSet RetDom := (hValSel_m.preimage measurable_fst).inter (measurableSet_trimmedOffsetDom SL)
    have hdisj : Disjoint (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true })
        (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false }) :=
      Set.disjoint_left.mpr fun q h1 h2 => Bool.noConfusion (h1.2.symm.trans h2.2)
    have hunion : (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true }) ∪
        (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false }) = RetDom := by
      ext q; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases decide (valleyPDir (SL.H q.1) q.1.2.2 = -1) <;> [exact Or.inr ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩]
    have hsum : ZL + ZR = (valleyMeas SL D RetDom).toReal := by
      have hfin1 : valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = true }) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
      have hfin2 : valleyMeas SL D (RetDom ∩ { q | (decide (valleyPDir (SL.H q.1) q.1.2.2 = -1)) = false }) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
      dsimp only [ZL, ZR]
      rw [← ENNReal.toReal_add hfin1 hfin2, ← measure_union hdisj (hRet_m.inter hmR), hunion]
    obtain ⟨_, _, pOnLeft, hp_ge, _⟩ := retained_valley_mass_and_side_pigeonhole (Z_left := ZL) (Z_right := ZR) hL_pos
      (by linarith only [hsum, hRet_ge])
    refine ⟨pOnLeft, ?_⟩
    cases pOnLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp_ge; exact hp_ge
    · simp only [↓reduceIte] at hp_ge; exact hp_ge
  -- Simultaneous `(x, (99/100) x)` failure mass on `RetDom` is `< ε_bad`!
  have hSim_lt : (valleyMeas SL D (RetDom ∩
      { q | q ∉ Good ∨ (q.1, (99 / 100 : ℝ) * q.2) ∉ Good })).toReal < ε_bad := by
    have hsub : RetDom ∩ { q | q ∉ Good ∨ (q.1, (99 / 100 : ℝ) * q.2) ∉ Good } ⊆
        Goodᶜ ∪ { q | (q.1, (99 / 100 : ℝ) * q.2) ∈ Goodᶜ } := by
      rintro q ⟨_, h1 | h2⟩; exact Or.inl h1; exact Or.inr h2
    have hsc := valleyMeas_scale_offset_le SL (D := D) (c := 99 / 100) (by norm_num) (by norm_num) hGood_m.compl
    have hle_enn : valleyMeas SL D (RetDom ∩ { q | q ∉ Good ∨ (q.1, (99 / 100 : ℝ) * q.2) ∉ Good }) ≤
        (1 + ENNReal.ofReal (99 / 100 : ℝ)⁻¹) * valleyMeas SL D Goodᶜ := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [add_mul, one_mul]; exact add_le_add le_rfl hsc
    have hne : (1 + ENNReal.ofReal (99 / 100 : ℝ)⁻¹) * valleyMeas SL D Goodᶜ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
        (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have h1 := ENNReal.toReal_mono hne hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num)] at h1
    have hε2 : ε_off ≤ ε_bad / 3 := min_le_right _ _
    have hnn : 0 ≤ (valleyMeas SL D Goodᶜ).toReal := ENNReal.toReal_nonneg
    nlinarith only [h1, hGO_le, hε2, hnn]
  exact ⟨hRet_ge, hSide_ex, hSim_lt⟩

end

end SmallParameterStandardMap.TwoPeak.R18
