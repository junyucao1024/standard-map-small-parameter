module

public import SmallParameterStandardMap.TwoPeak.R18.Step8b1_ValleyGoodEvent
public import SmallParameterStandardMap.TwoPeak.R16

@[expose] public section

/-!
# `R18` Step 8b2: Level-Independent Valley Selection & Common Reference Fraction (`R16` Part 1)

Constructs the level-independent measurable valley selection `GoodValleySelection` (`R16` L19–25
& L76–95) with:
- common reference fraction `ρ_n ∈ [1/512, 1/384]` (`x₀ = ρ_n * dyadicBand b₀` in `GoodOffsetSet`),
- `9/10` good lower-offset fraction (`R14`/`R15` uniqueness),
- positive-measure auxiliary `x_aux ∈ ((1 - 3/25600) b₀, (1 - 1/12800) b₀)` in `GoodOffsetSet`,
- `HasSideShape7a` and transverse angle `|log |σ|| ≤ (√D_band + β_n * D_band) / 10`,
- retained `valleyMeas` mass `Z_tot ≥ (13 / 16) * L` on `(1/32) D_band < x < lowerBinEdge b₀ - (1/32) D_band`,
- temporal-side pigeonhole `pOnLeft : Bool` with side mass `≥ (13 / 32) * L > 0`,
- and `o(1)` failure mass for simultaneous goodness at both `x` and `X = (99 / 100) * x`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Level-Independent Valley Selection Definition & Measurability -/

/-- Level-independent valley selection `ValSel` (`R16` L76–88): every selected valley `x` has
`b₀ > max D 100`, `HasSideShape7a`, `|log |σ|| ≤ (√D_band + β * D_band) / 10`, at least `9/10` of
`(0, b₀)` finite with `N = 1`, common reference `x₀ = ρ * D_band` in `GoodOffsetSet`, and a
positive-measure set of auxiliary offsets `x_aux ∈ ((1 - 3/25600) b₀, (1 - 1/12800) b₀)` in
`GoodOffsetSet`. -/
def GoodValleySelection {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (D : ℝ) (GoodDisk : Set Torus) (C_B C₃ C₄ : ℝ) (m₀ : ℕ) (ρ β : ℝ) : Set (LiftState Torus) :=
  { x | Function.Injective x.2.2 ∧
    ENNReal.ofReal (max D 100) < valleySmallerRise (SL.H x) x.2.2 ∧
    valleySmallerRise (SL.H x) x.2.2 < ⊤ ∧
    HasSideShape7a SL x ∧
    valleyTransverseDet SL x ≠ 0 ∧
    |Real.log (|valleyTransverseDet SL x|)| ≤
      (Real.sqrt (dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) +
        β * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) / 10 ∧
    (x, ρ * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) ∈
      GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ ∧
    0 < (volume : Measure ℝ) { t : ℝ |
      (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal < t ∧
      t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal ∧
      (x, t) ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ } ∧
    ENNReal.ofReal ((9 / 10 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal) ≤
      (volume : Measure ℝ) { t : ℝ |
        0 < t ∧ t < (valleySmallerRise (SL.H x) x.2.2).toReal ∧
        lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } }

/-- Trimmed valley-offset window `δ D_band < x < lowerBinEdge b₀ - δ D_band` at `δ = 1 / 32`. -/
def TrimmedOffsetDom {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) : Set (LiftState Torus × ℝ) :=
  { q | (1 / 32 : ℝ) * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < q.2 ∧
    q.2 < lowerBinEdge (valleySmallerRise (SL.H q.1) q.1.2.2).toReal -
      (1 / 32 : ℝ) * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal }

lemma measurableSet_trimmedOffsetDom {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    MeasurableSet (TrimmedOffsetDom SL) := by
  have hb_m : Measurable fun q : LiftState Torus × ℝ => (valleySmallerRise (SL.H q.1) q.1.2.2).toReal :=
    ENNReal.measurable_toReal.comp ((measurable_valleySmallerRise SL).comp measurable_fst)
  exact (measurableSet_lt (measurable_const.mul (measurable_dyadicBand.comp hb_m)) measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_lowerBinEdge.comp hb_m).sub
      (measurable_const.mul (measurable_dyadicBand.comp hb_m))))

lemma measurableSet_goodValleySelection {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {D : ℝ} {GoodDisk : Set Torus} (hGDm : MeasurableSet GoodDisk)
    (C_B C₃ C₄ : ℝ) (m₀ : ℕ) (ρ β : ℝ) :
    MeasurableSet (GoodValleySelection SD SL D GoodDisk C_B C₃ C₄ m₀ ρ β) := by
  obtain ⟨hm_inj, _, _, _⟩ := prod_null_tie_and_inj SL
  have hrise_m : Measurable fun x : LiftState Torus => valleySmallerRise (SL.H x) x.2.2 :=
    measurable_valleySmallerRise SL
  have hb_m : Measurable fun x : LiftState Torus => (valleySmallerRise (SL.H x) x.2.2).toReal :=
    ENNReal.measurable_toReal.comp hrise_m
  have hD_m : Measurable fun x : LiftState Torus => dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal :=
    measurable_dyadicBand.comp hb_m
  have hdet_m : Measurable fun x : LiftState Torus => valleyTransverseDet SL x :=
    measurable_valleyTransverseDet SL
  have hGO_m := measurableSet_goodOffsetSet SD SL (D := D) hGDm C_B C₃ C₄ m₀
  have hS_aux_m : MeasurableSet { q : LiftState Torus × ℝ |
      (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal < q.2 ∧
      q.2 < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
      q ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ } :=
    (measurableSet_lt (measurable_const.mul (hb_m.comp measurable_fst)) measurable_snd).inter
      ((measurableSet_lt measurable_snd (measurable_const.mul (hb_m.comp measurable_fst))).inter hGO_m)
  have hS_910_m : MeasurableSet { q : LiftState Torus × ℝ |
      0 < q.2 ∧ q.2 < (valleySmallerRise (SL.H q.1) q.1.2.2).toReal ∧
      lowerPairFinite SL q ∧ valleyCount SL 1 D (lowerPairMap SL q) = 1 } :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd (hb_m.comp measurable_fst)).inter
        ((measurableSet_lowerPairFinite SL).inter
          (((measurableSet_singleton 1).preimage (measurable_valleyCount SL 1 D)).preimage
            (measurable_lowerPairMap SL))))
  have h_aux_meas : Measurable fun x : LiftState Torus => (volume : Measure ℝ) { t : ℝ |
      (1 - 3 / 25600 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal < t ∧
      t < (1 - 1 / 12800 : ℝ) * (valleySmallerRise (SL.H x) x.2.2).toReal ∧
      (x, t) ∈ GoodOffsetSet SD SL D GoodDisk C_B C₃ C₄ m₀ } :=
    measurable_measure_prodMk_left hS_aux_m
  have h_910_meas : Measurable fun x : LiftState Torus => (volume : Measure ℝ) { t : ℝ |
      0 < t ∧ t < (valleySmallerRise (SL.H x) x.2.2).toReal ∧
      lowerPairFinite SL (x, t) ∧ valleyCount SL 1 D (lowerPairMap SL (x, t)) = 1 } :=
    measurable_measure_prodMk_left hS_910_m
  exact hm_inj.inter
    ((measurableSet_lt measurable_const hrise_m).inter
      ((measurableSet_lt hrise_m measurable_const).inter
        ((measurableSet_hasSideShape7a SL).inter
          (((measurableSet_singleton (0 : ℝ)).preimage hdet_m).compl.inter
            ((measurableSet_le (Real.measurable_log.comp hdet_m.abs).abs
              (((Real.continuous_sqrt.measurable.comp hD_m).add (measurable_const.mul hD_m)).div_const 10)).inter
              ((hGO_m.preimage (measurable_id.prodMk (measurable_const.mul hD_m))).inter
                ((measurableSet_lt measurable_const h_aux_meas).inter
                  (measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const.mul hb_m)) h_910_meas))))))))

/-! ## 2. Fubini / Markov Averaging Lemmas (`R16` L78–86) -/

/-- Weighted `b₀ dν`-mass of valleys failing a measurable offset set `Good` at `ρ * dyadicBand b₀`,
averaged over `ρ ∈ [1/512, 1/384]`, yields a common `ρ₀ ∈ [1/512, 1/384]` (`R16` L80–81). -/
lemma exists_common_ref_fraction {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D : ℝ} (hD : 1 ≤ D)
    {Good : Set (LiftState Torus × ℝ)} (hGood_m : MeasurableSet Good)
    (hω_fin : valleyMeas SL D univ < ⊤) :
    ∃ ρ₀ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ),
      (valleyMeas SL D { q | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧
        valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
        (q.1, ρ₀ * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∉ Good }).toReal ≤
        3072 * (valleyMeas SL D Goodᶜ).toReal := by
  classical
  have := SL.isProb
  let I₀ : Set ℝ := Icc (1 / 512 : ℝ) (1 / 384 : ℝ)
  let V_dom : Set (LiftState Torus) :=
    { x | ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 ∧ valleySmallerRise (SL.H x) x.2.2 < ⊤ }
  have hV_m : MeasurableSet V_dom :=
    (measurableSet_lt measurable_const (measurable_valleySmallerRise SL)).inter
      (measurableSet_lt (measurable_valleySmallerRise SL) measurable_const)
  let bOf (x : LiftState Torus) : ℝ := (valleySmallerRise (SL.H x) x.2.2).toReal
  have hb_m : Measurable bOf := ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL)
  -- Express `valleyMeas SL D { q | q.1 ∈ V_dom ∧ (q.1, ρ * dyadicBand (bOf q.1)) ∉ Good }` as a `bOf dν` integral.
  let fail (ρ : ℝ) : ℝ :=
    (∫⁻ x in V_dom,
      if (x, ρ * dyadicBand (bOf x)) ∉ Good then ENNReal.ofReal (bOf x) else 0 ∂SL.ν).toReal
  have hfail_eq : ∀ ρ : ℝ,
      (valleyMeas SL D { q | q.1 ∈ V_dom ∧ (q.1, ρ * dyadicBand (bOf q.1)) ∉ Good }).toReal = fail ρ := fun ρ => by
    congr 1
    have hS_m : MeasurableSet { q : LiftState Torus × ℝ | q.1 ∈ V_dom ∧ (q.1, ρ * dyadicBand (bOf q.1)) ∉ Good } :=
      (hV_m.preimage measurable_fst).inter
        (hGood_m.compl.preimage (measurable_fst.prodMk (measurable_const.mul (measurable_dyadicBand.comp (hb_m.comp measurable_fst)))))
    rw [valleyMeas, Measure.restrict_apply hS_m, Measure.prod_apply (hS_m.inter (measurableSet_valleyDom SL D)),
      ← lintegral_indicator hV_m]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ V_dom
    · simp only [indicator_of_mem hx]
      have hb_pos : 0 < bOf x := by
        have h1 := ENNReal.toReal_strict_mono hx.2.ne hx.1
        rw [ENNReal.toReal_ofReal (by linarith)] at h1; linarith
      by_cases hbad : (x, ρ * dyadicBand (bOf x)) ∉ Good
      · simp only [hbad, not_false_eq_true, ↓reduceIte]
        have hsec : Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | q.1 ∈ V_dom ∧ (q.1, ρ * dyadicBand (bOf q.1)) ∉ Good } ∩
            valleyDom SL D) = Ioo 0 (bOf x) := by
          ext t; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, valleyDom, mem_Ioo]
          constructor
          · rintro ⟨_, _, ht0, ht1⟩
            refine ⟨ht0, ?_⟩
            have := ENNReal.toReal_strict_mono hx.2.ne ht1
            rwa [ENNReal.toReal_ofReal ht0.le] at this
          · rintro ⟨ht0, ht1⟩
            refine ⟨⟨hx, hbad⟩, hx.1, ht0, ?_⟩
            rw [← ENNReal.ofReal_toReal hx.2.ne]; exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr ht1
        rw [hsec, Real.volume_Ioo, sub_zero]
      · simp only [hbad, ↓reduceIte]
        have hsec : Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | q.1 ∈ V_dom ∧ (q.1, ρ * dyadicBand (bOf q.1)) ∉ Good } ∩
            valleyDom SL D) = ∅ := by ext t; simp [hbad]
        rw [hsec, measure_empty]
    · simp only [indicator_of_notMem hx]
      have hsec : Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | q.1 ∈ V_dom ∧ (q.1, ρ * dyadicBand (bOf q.1)) ∉ Good } ∩
          valleyDom SL D) = ∅ := by ext t; simp [hx]
      rw [hsec, measure_empty]
  -- Bound `∫⁻ ρ in I₀, ∫⁻ x in V_dom, 1_{(x, ρ * D_band) ∉ Good} * bOf x dν dρ ≤ 2 * valleyMeas SL D Goodᶜ`.
  have hF_m : Measurable fun p : ℝ × LiftState Torus =>
      if p.2 ∈ V_dom ∧ (p.2, p.1 * dyadicBand (bOf p.2)) ∉ Good then ENNReal.ofReal (bOf p.2) else 0 := by
    have hpred : MeasurableSet { p : ℝ × LiftState Torus | p.2 ∈ V_dom ∧ (p.2, p.1 * dyadicBand (bOf p.2)) ∉ Good } :=
      (hV_m.preimage measurable_snd).inter
        (hGood_m.compl.preimage (measurable_snd.prodMk (measurable_fst.mul (measurable_dyadicBand.comp (hb_m.comp measurable_snd)))))
    exact Measurable.ite hpred (ENNReal.measurable_ofReal.comp (hb_m.comp measurable_snd)) measurable_const
  have hlint_le : ∫⁻ ρ in I₀, (∫⁻ x in V_dom,
        if (x, ρ * dyadicBand (bOf x)) ∉ Good then ENNReal.ofReal (bOf x) else 0 ∂SL.ν) ≤
      2 * valleyMeas SL D Goodᶜ := by
    have hrew : ∀ ρ : ℝ,
        (∫⁻ x in V_dom, if (x, ρ * dyadicBand (bOf x)) ∉ Good then ENNReal.ofReal (bOf x) else 0 ∂SL.ν) =
        ∫⁻ x, (if x ∈ V_dom ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good then ENNReal.ofReal (bOf x) else 0) ∂SL.ν := fun ρ => by
      rw [← lintegral_indicator hV_m]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ V_dom <;> simp [hx]
    simp_rw [hrew]
    rw [lintegral_lintegral_swap hF_m.aemeasurable]
    rw [valleyMeas, Measure.restrict_apply hGood_m.compl, Measure.prod_apply (hGood_m.compl.inter (measurableSet_valleyDom SL D)),
      ← lintegral_const_mul _ (measurable_measure_prodMk_left (hGood_m.compl.inter (measurableSet_valleyDom SL D)))]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ V_dom
    · have hb_ge1 : 1 ≤ bOf x := by
        have h1 := ENNReal.toReal_strict_mono hx.2.ne hx.1
        rw [ENNReal.toReal_ofReal (by linarith)] at h1; linarith
      have hDb := dyadicBand_spec hb_ge1
      have hDb_pos : 0 < dyadicBand (bOf x) := by linarith
      let Sx : Set ℝ := { t : ℝ | (x, t) ∈ Goodᶜ ∩ valleyDom SL D }
      have hsub_ρ : { ρ : ℝ | ρ ∈ I₀ ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good } ⊆
          (fun ρ => ρ * dyadicBand (bOf x)) ⁻¹' Sx := by
        intro ρ ⟨hρI, hρbad⟩
        have ht_pos : 0 < ρ * dyadicBand (bOf x) := mul_pos (by linarith [hρI.1]) hDb_pos
        have ht_lt : ρ * dyadicBand (bOf x) < bOf x := by nlinarith [hρI.2, hDb.2.1]
        refine ⟨hρbad, hx.1, ht_pos, ?_⟩
        rw [← ENNReal.ofReal_toReal hx.2.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ht_lt
      have h_eq_ind : (∫⁻ ρ in I₀, if x ∈ V_dom ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good then ENNReal.ofReal (bOf x) else 0) =
          ENNReal.ofReal (bOf x) * (volume : Measure ℝ) { ρ : ℝ | ρ ∈ I₀ ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good } := by
        rw [← lintegral_indicator measurableSet_Icc]
        have hfun : ∀ ρ, I₀.indicator (fun ρ => if x ∈ V_dom ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good then ENNReal.ofReal (bOf x) else 0) ρ =
            ({ ρ : ℝ | ρ ∈ I₀ ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good }).indicator (fun _ => ENNReal.ofReal (bOf x)) ρ := fun ρ => by
          by_cases h1 : ρ ∈ I₀ <;> by_cases h2 : (x, ρ * dyadicBand (bOf x)) ∉ Good <;> simp [h1, h2, hx]
        rw [lintegral_congr hfun]
        have hm_set : MeasurableSet { ρ : ℝ | ρ ∈ I₀ ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good } :=
          measurableSet_Icc.inter
            (hGood_m.compl.preimage ((measurable_const.prodMk (measurable_id.mul measurable_const))))
        rw [lintegral_indicator hm_set, setLIntegral_const]
      rw [h_eq_ind]
      calc ENNReal.ofReal (bOf x) * volume { ρ : ℝ | ρ ∈ I₀ ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good }
          ≤ ENNReal.ofReal (bOf x) * volume ((fun ρ => ρ * dyadicBand (bOf x)) ⁻¹' Sx) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub_ρ) zero_le
        _ = ENNReal.ofReal (bOf x) * (ENNReal.ofReal (dyadicBand (bOf x))⁻¹ * volume Sx) := by
            rw [Real.volume_preimage_mul_right hDb_pos.ne', abs_of_pos (inv_pos.mpr hDb_pos)]
        _ = ENNReal.ofReal (bOf x / dyadicBand (bOf x)) * volume Sx := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), div_eq_mul_inv]
        _ ≤ 2 * volume Sx := by
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
            exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hDb_pos).mpr (by linarith [hDb.2.2.1]))
    · have h0 : ∀ ρ, (if x ∈ V_dom ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good then ENNReal.ofReal (bOf x) else 0) = 0 := fun ρ => by simp [hx]
      simp_rw [h0]; simp
  -- Convert ENNReal integral bound to real `∫ ρ in I₀, fail ρ ≤ 2 * (valleyMeas SL D Goodᶜ).toReal` and apply `R16`.
  have hfail_bd : ∀ ρ : ℝ, fail ρ ≤ (valleyMeas SL D univ).toReal := fun ρ => by
    rw [← hfail_eq ρ]
    exact ENNReal.toReal_mono hω_fin.ne (measure_mono (subset_univ _))
  have hfail_m : Measurable fail := by
    refine ENNReal.measurable_toReal.comp ?_
    have hfun : (fun ρ : ℝ => ∫⁻ x in V_dom, if (x, ρ * dyadicBand (bOf x)) ∉ Good then ENNReal.ofReal (bOf x) else 0 ∂SL.ν) =
        fun ρ => ∫⁻ x, (if x ∈ V_dom ∧ (x, ρ * dyadicBand (bOf x)) ∉ Good then ENNReal.ofReal (bOf x) else 0) ∂SL.ν := funext fun ρ => by
      rw [← lintegral_indicator hV_m]; exact lintegral_congr fun x => by by_cases hx : x ∈ V_dom <;> simp [hx]
    rw [hfun]; exact hF_m.lintegral_prod_right'
  have hvol_I0 : volume I₀ < ⊤ := by dsimp only [I₀]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hfail_int : IntegrableOn fail I₀ volume := by
    refine Integrable.mono' (integrableOn_const hvol_I0.ne : IntegrableOn (fun _ => (valleyMeas SL D univ).toReal) I₀ volume)
      hfail_m.aestronglyMeasurable (ae_of_all _ fun ρ => ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hfail_bd ρ
  have havg : ∫ ρ in I₀, fail ρ ≤ 2 * (valleyMeas SL D Goodᶜ).toReal := by
    have h_ofReal : ∫⁻ ρ in I₀, ENNReal.ofReal (fail ρ) ≤ 2 * valleyMeas SL D Goodᶜ := by
      refine (lintegral_mono fun ρ => ?_).trans hlint_le
      exact ENNReal.ofReal_toReal_le
    have h_eq := ofReal_integral_eq_lintegral_ofReal hfail_int (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    have hne : 2 * valleyMeas SL D Goodᶜ ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_fin).ne
    have hle := ENNReal.toReal_mono hne (h_eq ▸ h_ofReal)
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg), ENNReal.toReal_mul,
      ENNReal.toReal_ofNat] at hle
    exact hle
  have hI0_eq : I₀ = Icc ((1 / 32 : ℝ) / 16) ((1 / 32 : ℝ) / 12) := by dsimp only [I₀]; norm_num
  rw [hI0_eq] at hfail_int havg
  obtain ⟨ρ₀, hρ₀I, hρ₀_le⟩ := common_reference_fraction_averaging (δ := 1 / 32) (by norm_num) fail hfail_int havg
  refine ⟨ρ₀, ⟨by linarith [hρ₀I.1], by linarith [hρ₀I.2]⟩, ?_⟩
  have hset_eq : { q : LiftState Torus × ℝ | ENNReal.ofReal D < valleySmallerRise (SL.H q.1) q.1.2.2 ∧
      valleySmallerRise (SL.H q.1) q.1.2.2 < ⊤ ∧
      (q.1, ρ₀ * dyadicBand (valleySmallerRise (SL.H q.1) q.1.2.2).toReal) ∉ Good } =
      { q | q.1 ∈ V_dom ∧ (q.1, ρ₀ * dyadicBand (bOf q.1)) ∉ Good } := by
    ext q; simp [V_dom, bOf, and_assoc]
  rw [hset_eq, hfail_eq ρ₀]
  have heq : (96 : ℝ) / (1 / 32 : ℝ) = 3072 := by norm_num
  rwa [heq] at hρ₀_le

/-- Markov bound on `valleyMeas SL D` for valleys failing a slice-volume lower bound:
if `SliceFail = { x | volume { t ∈ subInt x | (x, t) ∉ Good } ≥ α * bOf x }` where `subInt x ⊆ (0, bOf x)`,
then `valleyMeas SL D { q | q.1 ∈ SliceFail } ≤ α⁻¹ * valleyMeas SL D Goodᶜ`. -/
lemma valleyMeas_slice_fail_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D α : ℝ} (hD : 0 < D) (hα : 0 < α)
    {Good : Set (LiftState Torus × ℝ)} (hGood_m : MeasurableSet Good)
    {SliceBad : Set (LiftState Torus)} (hSB_m : MeasurableSet SliceBad)
    (hSB_fin : ∀ x ∈ SliceBad, valleySmallerRise (SL.H x) x.2.2 ≠ ⊤)
    (hSlice : ∀ x ∈ SliceBad, ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 →
      valleySmallerRise (SL.H x) x.2.2 < ⊤ →
      ENNReal.ofReal (α * (valleySmallerRise (SL.H x) x.2.2).toReal) ≤
        (volume : Measure ℝ) { t : ℝ | 0 < t ∧ t < (valleySmallerRise (SL.H x) x.2.2).toReal ∧ (x, t) ∉ Good }) :
    valleyMeas SL D { q | q.1 ∈ SliceBad } ≤ ENNReal.ofReal α⁻¹ * valleyMeas SL D Goodᶜ := by
  have := SL.isProb
  rw [valleyMeas, show { q : LiftState Torus × ℝ | q.1 ∈ SliceBad } = Prod.fst ⁻¹' SliceBad from rfl,
    Measure.restrict_apply (hSB_m.preimage measurable_fst),
    Measure.prod_apply ((hSB_m.preimage measurable_fst).inter (measurableSet_valleyDom SL D)),
    Measure.restrict_apply hGood_m.compl, Measure.prod_apply (hGood_m.compl.inter (measurableSet_valleyDom SL D)),
    ← lintegral_const_mul _ (measurable_measure_prodMk_left (hGood_m.compl.inter (measurableSet_valleyDom SL D)))]
  refine lintegral_mono fun x => ?_
  by_cases hdom : x ∈ SliceBad ∧ ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2 ∧ valleySmallerRise (SL.H x) x.2.2 < ⊤
  · obtain ⟨hxS, hxD, hxTop⟩ := hdom
    set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
    have hb_pos : 0 < b₀ := by
      have h1 := ENNReal.toReal_strict_mono hxTop.ne hxD
      rw [ENNReal.toReal_ofReal hD.le] at h1; linarith
    have hL_le : volume (Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | q.1 ∈ SliceBad } ∩ valleyDom SL D)) ≤
        ENNReal.ofReal b₀ := by
      have hsub : Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | q.1 ∈ SliceBad } ∩ valleyDom SL D) ⊆ Ioo 0 b₀ := by
        intro t ⟨_, _, ht0, ht1⟩
        refine ⟨ht0, ?_⟩
        have := ENNReal.toReal_strict_mono hxTop.ne ht1
        rwa [ENNReal.toReal_ofReal ht0.le] at this
      exact (measure_mono hsub).trans (by rw [Real.volume_Ioo, sub_zero])
    have hR_ge : { t : ℝ | 0 < t ∧ t < b₀ ∧ (x, t) ∉ Good } ⊆ Prod.mk x ⁻¹' (Goodᶜ ∩ valleyDom SL D) := by
      intro t ⟨ht0, ht1, htG⟩
      refine ⟨htG, hxD, ht0, ?_⟩
      rw [← ENNReal.ofReal_toReal hxTop.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr ht1
    have h1 := (hSlice x hxS hxD hxTop).trans (measure_mono hR_ge)
    calc volume (Prod.mk x ⁻¹' ({ q : LiftState Torus × ℝ | q.1 ∈ SliceBad } ∩ valleyDom SL D))
        ≤ ENNReal.ofReal b₀ := hL_le
      _ = ENNReal.ofReal α⁻¹ * ENNReal.ofReal (α * b₀) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      _ ≤ ENNReal.ofReal α⁻¹ * volume (Prod.mk x ⁻¹' (Goodᶜ ∩ valleyDom SL D)) := mul_le_mul_of_nonneg_left h1 zero_le
  · by_cases hxS : x ∈ SliceBad
    · by_cases hxD : ENNReal.ofReal D < valleySmallerRise (SL.H x) x.2.2
      · have htop : valleySmallerRise (SL.H x) x.2.2 = ⊤ := by
          by_contra hne; exact hdom ⟨hxS, hxD, lt_top_iff_ne_top.mpr hne⟩
        exfalso; exact hSB_fin x hxS htop
      · have hemp : Prod.mk x ⁻¹' (Prod.fst ⁻¹' SliceBad ∩ valleyDom SL D) = ∅ := by
          ext t; simp [valleyDom, hxD]
        rw [hemp, measure_empty]; exact zero_le
    · have hemp : Prod.mk x ⁻¹' (Prod.fst ⁻¹' SliceBad ∩ valleyDom SL D) = ∅ := by
        ext t; simp [hxS]
      rw [hemp, measure_empty]; exact zero_le

/-! ## 3. Master Level-Independent Valley Selection Theorem (`R16` Part 1, L19–25) -/

private def strictMonoMajorant (N₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => N₀ 0
  | k + 1 => max (strictMonoMajorant N₀ k + 1) (N₀ (k + 1))

private lemma strictMono_majorant (N₀ : ℕ → ℕ) : StrictMono (strictMonoMajorant N₀) :=
  strictMono_nat_of_lt_succ fun k => by simp [strictMonoMajorant]

private lemma le_strictMonoMajorant (N₀ : ℕ → ℕ) (k : ℕ) : N₀ k ≤ strictMonoMajorant N₀ k := by
  cases k with
  | zero => exact le_rfl
  | succ k => simp [strictMonoMajorant]

private def maxIdxBelow (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun j => N j ≤ n)).sup id

/-- Slowly vanishing sequence `β_seq n → 0` for the transverse-angle cutoff `L_D = √D + β_n D`
(`R16` L81–84). -/
lemma exists_slow_angle_cutoff {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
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
    ∃ β_seq : ℕ → ℝ, (∀ n, 0 < β_seq n) ∧ Tendsto β_seq atTop (𝓝 0) ∧
      Tendsto (fun n => (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
        { q | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
          (Real.sqrt (dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) +
            β_seq n * dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) / 10 <
          |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| }).toReal) atTop (𝓝 0) := by
  -- For each `k : ℕ`, choose `N k` such that for all `n ≥ N k`, `ω_n`-angle-bad at `ε_k = 1 / (20 * (k + 1))` is `< 1 / (k + 1)`.
  have hchoose : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
        { q | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
          (1 / (20 * ((k : ℝ) + 1))) * (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal <
            |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| }).toReal < 1 / ((k : ℝ) + 1) ∧
      0 < S.J_seq n ∧ 1 ≤ S.D_seq n := fun k => by
    have hlim := valley_transverse_angle_tendsto_zero hDp hDm hks_pos hks_lim hh_lim hDp_lim hDm_lim
      L hC₂ hℓ_nn hℓ_lt SD_all S hRP hVLR (ε := 1 / (20 * ((k : ℝ) + 1))) (by positivity)
    have h1 : ∀ᶠ n in atTop,
        (valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
          { q | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
            (1 / (20 * ((k : ℝ) + 1))) * (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal <
              |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| }).toReal < 1 / ((k : ℝ) + 1) := by
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim (1 / ((k : ℝ) + 1)) (by positivity))] with n hn
      rw [Real.dist_eq, sub_zero] at hn; exact (abs_lt.mp hn).2
    exact Filter.eventually_atTop.mp (h1.and ((S.tendsto_J.eventually_gt_atTop 0).and (S.tendsto_D.eventually_ge_atTop 1)))
  choose N₀ hN₀ using hchoose
  -- Make a strictly increasing threshold sequence `N : ℕ → ℕ`.
  let N : ℕ → ℕ := strictMonoMajorant N₀
  have hN_mono : StrictMono N := strictMono_majorant N₀
  have hN_ge : ∀ k, N₀ k ≤ N k := le_strictMonoMajorant N₀
  -- At index `n`, pick the largest `k ≤ n` with `N k ≤ n` (or `0` if none), and set `β_seq n = 1 / (k + 1)`.
  let idx : ℕ → ℕ := maxIdxBelow N
  have hidx_ge_of : ∀ {K n : ℕ}, N K ≤ n → K ≤ idx n := fun {K n} hn => by
    have hK_le : K ≤ n := (hN_mono.id_le K).trans hn
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩)
  have hN_idx_le : ∀ {K n : ℕ}, N K ≤ n → N (idx n) ≤ n := fun {K n} hn => by
    have hK_le : K ≤ n := (hN_mono.id_le K).trans hn
    have hne : ((Finset.range (n + 1)).filter (fun j => N j ≤ n)).Nonempty :=
      ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩⟩
    obtain ⟨j₀, hj₀, hsup_eq⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [show idx n = j₀ from hsup_eq]
    exact (Finset.mem_filter.mp hj₀).2
  refine ⟨fun n => 1 / ((idx n : ℝ) + 1), fun n => by positivity, ?_, ?_⟩
  · -- `β_seq n → 0`
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
    refine ⟨N K, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hidx_ge : K ≤ idx n := hidx_ge_of hn
    have h1 : (K : ℝ) < ((idx n : ℝ) + 1) := by exact_mod_cast (by omega : K < idx n + 1)
    rw [one_div]; exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by
      have := (inv_lt_iff_one_lt_mul₀ hε).mp (hK.trans h1); linarith)
  · -- Failure `valleyMeas → 0`
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
    refine ⟨N K, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    let k := idx n
    have hk_ge_K : K ≤ k := hidx_ge_of hn
    have hNk_le : N k ≤ n := hN_idx_le hn
    have hbd := hN₀ k n ((hN_ge k).trans hNk_le)
    -- On `valleyDom`, `b₀ > D_n ≥ 1`, so `dyadicBand b₀ > b₀ / 2`, hence `(1 / (20 (k+1))) * b₀ ≤ (√D_band + β_n * D_band) / 10`.
    have hsub : { q : LiftState Torus × ℝ | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
          (Real.sqrt (dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) +
            (1 / ((k : ℝ) + 1)) * dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) / 10 <
          |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| } ∩ valleyDom (L.SL (S.sub' n)) (S.D_seq n) ⊆
        { q | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
          (1 / (20 * ((k : ℝ) + 1))) * (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal <
            |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| } ∩ valleyDom (L.SL (S.sub' n)) (S.D_seq n) := by
      rintro q ⟨h0 | hgt, hqD⟩
      · exact ⟨Or.inl h0, hqD⟩
      · refine ⟨Or.inr ?_, hqD⟩
        by_cases htop : valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2 = ⊤
        · rw [htop, ENNReal.toReal_top, mul_zero]
          have hnn : 0 ≤ (Real.sqrt (dyadicBand 0) + (1 / ((k : ℝ) + 1)) * dyadicBand 0) / 10 := by
            have : 0 ≤ dyadicBand 0 := by unfold dyadicBand; positivity
            positivity
          rw [htop, ENNReal.toReal_top] at hgt; linarith
        · have hb1 : 1 ≤ (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal := by
            have h1 := ENNReal.toReal_strict_mono htop hqD.1
            rw [ENNReal.toReal_ofReal (by linarith [hbd.2.2])] at h1; linarith [hbd.2.2]
          have hDb := (dyadicBand_spec hb1).2.2.1
          have hsq : 0 ≤ Real.sqrt (dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) :=
            Real.sqrt_nonneg _
          have h1 : (1 / (20 * ((k : ℝ) + 1))) * (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal ≤
              ((1 / ((k : ℝ) + 1)) * dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) / 10 := by
            have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hmul : (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal / (20 * ((k : ℝ) + 1)) ≤
                dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal / (10 * ((k : ℝ) + 1)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
            have hL : (1 / (20 * ((k : ℝ) + 1))) * (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal =
                (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal / (20 * ((k : ℝ) + 1)) := by ring
            have hR : ((1 / ((k : ℝ) + 1)) * dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) / 10 =
                dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal / (10 * ((k : ℝ) + 1)) := by
              field_simp [hkpos.ne']
            linarith
          linarith
    have hω_lt_top : valleyMeas (L.SL (S.sub' n)) (S.D_seq n) univ < ⊤ := by
      have h1 := (map_upperPairMap_le_and_total_mass_le (L.SL (S.sub' n)) hC₂ hbd.2.1 (by linarith [hbd.2.2])).2.2
      have hμ_lt : highPairMeas (L.SL (S.sub' n)) (S.J_seq n) univ < ⊤ :=
        lt_of_le_of_lt (by rw [highPairMeas, Measure.restrict_apply_univ, pairMeas, Measure.restrict_apply_univ]; exact measure_mono fun q hq => hq.1)
          (pairMeas_univ_lt_top _)
      exact lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨hμ_lt, ENNReal.ofReal_lt_top⟩)
    have hmono : valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
          { q | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
            (Real.sqrt (dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) +
              (1 / ((k : ℝ) + 1)) * dyadicBand (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal) / 10 <
            |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| } ≤
        valleyMeas (L.SL (S.sub' n)) (S.D_seq n)
          { q | valleyTransverseDet (L.SL (S.sub' n)) q.1 = 0 ∨
            (1 / (20 * ((k : ℝ) + 1))) * (valleySmallerRise ((L.SL (S.sub' n)).H q.1) q.1.2.2).toReal <
              |Real.log (|valleyTransverseDet (L.SL (S.sub' n)) q.1|)| } := by
      rw [valleyMeas, Measure.restrict_apply' (measurableSet_valleyDom _ _),
        Measure.restrict_apply' (measurableSet_valleyDom _ _)]
      exact measure_mono hsub
    have h1 := (ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono (subset_univ _)) hω_lt_top).ne hmono).trans_lt hbd.1
    have h2 : 1 / ((k : ℝ) + 1) < ε := by
      have hK_lt : (K : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : K < k + 1)
      rw [one_div]; exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by
        have := (inv_lt_iff_one_lt_mul₀ hε).mp (hK.trans hK_lt); linarith)
    exact h1.trans h2

end

end SmallParameterStandardMap.TwoPeak.R18
