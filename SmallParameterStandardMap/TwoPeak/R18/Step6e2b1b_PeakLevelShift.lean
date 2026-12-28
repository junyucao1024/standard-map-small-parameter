module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2b1a_PeakBijection

@[expose] public section

/-!
# `R18` Step 6e2b1b: Peak-Preserving Height Shift `Φ_r` & Total-Variation Bound (`R04` L114)

Defines `peakLevelShift SL r` and proves `highPairMeas_peakLevelShift_tv_and_coords`:
1. `|(highPairMeas SL J A).toReal - (highPairMeas SL J (peakLevelShift SL r ⁻¹' A)).toReal| ≤ 4 |r| (pairMeas SL univ).toReal / J`
   for every `J > 0`, `|r| ≤ J / 2`, and measurable set `A`.
2. Outside the same error mass, `peakLevelShift SL r` simultaneously shifts both the left and
   right endpoints by integer re-rooting + level shift `-r`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-- Peak-preserving level shift `(x, u) ↦ fromPeakEnd (toPeakEnd (x, u) + (0, r))`
(shifts absolute level by `-r`, raising peak height `Δ ↦ Δ + r`). -/
noncomputable def peakLevelShift {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (r : ℝ) (p : LiftState Torus × ℝ) :
    LiftState Torus × ℝ :=
  let q := toPeakEnd SL p
  fromPeakEnd SL (q.1, q.2 + r)

lemma measurable_peakLevelShift {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (r : ℝ) :
    Measurable (peakLevelShift SL r) :=
  (measurable_fromPeakEnd SL).comp
    ((measurable_fst.comp (measurable_toPeakEnd SL)).prodMk
      ((measurable_snd.comp (measurable_toPeakEnd SL)).add measurable_const))

/-- Finite total mass of `pairMeas SL` (`≤ ∫ max 0 (H 1) < ∞`). -/
lemma pairMeas_univ_lt_top {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    pairMeas SL univ < ⊤ := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  have hH1_int : Integrable (fun x => max 0 (SL.H x 1)) SL.ν :=
    ((integrable_const (1 : ℝ)).add SL.integrable_H1_sq).mono'
      (measurable_const.max (SL.measurable_H 1)).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]; dsimp only [Pi.add_apply]
        have hsq : (max 0 (SL.H x 1)) ^ 2 ≤ (SL.H x 1) ^ 2 := by
          rcases le_total 0 (SL.H x 1) with h | h
          · rw [max_eq_right h]
          · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
        nlinarith [sq_nonneg (max 0 (SL.H x 1) - 1)])
  have hS_m : MeasurableSet { p : LiftState Torus × ℝ | 0 < p.2 ∧ p.2 < max 0 (SL.H p.1 1) } :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_const.max (SL.measurable_H 1)).comp measurable_fst))
  have hle : pairMeas SL univ ≤ μP { p | 0 < p.2 ∧ p.2 < max 0 (SL.H p.1 1) } := by
    rw [pairMeas, Measure.restrict_apply_univ]
    refine measure_mono fun p hlag => ⟨(isFinitePair_pairLag hlag).2.1, ?_⟩
    have h2 : 2 ≤ pairLag (SL.H p.1) p.2 := hlag
    exact ((isFinitePair_pairLag h2).2.2.2 1 Nat.zero_lt_one (by omega)).trans_le (le_max_right 0 _)
  have hfin : μP { p | 0 < p.2 ∧ p.2 < max 0 (SL.H p.1 1) } < ⊤ := by
    rw [Measure.prod_apply hS_m]
    have hslice : ∀ x, (volume : Measure ℝ) (Prod.mk x ⁻¹' { p | 0 < p.2 ∧ p.2 < max 0 (SL.H p.1 1) }) =
        ENNReal.ofReal (max 0 (SL.H x 1)) := fun x => by
      rw [show Prod.mk x ⁻¹' { p : LiftState Torus × ℝ | 0 < p.2 ∧ p.2 < max 0 (SL.H p.1 1) } =
        Ioo 0 (max 0 (SL.H x 1)) by ext u; simp, Real.volume_Ioo, sub_zero]
    simp_rw [hslice]
    rw [← ofReal_integral_eq_lintegral_ofReal hH1_int (Eventually.of_forall fun _ => le_max_left 0 _)]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt hle hfin

/-- On `highPairMeas SL J` (`J > 0`), `peakLevelShift SL r` changes any measurable
event by at most `4 * |r| * (pairMeas SL univ).toReal / J`, and outside the same error mass it
acts simultaneously on the left and right endpoints by integer date re-rooting + level shift `-r`. -/
theorem highPairMeas_peakLevelShift_tv_and_coords {d_plus d_minus h_mult b : ℝ → ℝ}
    {C C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J r : ℝ} (hJ : 0 < J) :
    let err : ℝ := 4 * |r| * (pairMeas SL univ).toReal / J
    (∀ A : Set (LiftState Torus × ℝ), MeasurableSet A →
      |(highPairMeas SL J A).toReal - (highPairMeas SL J (peakLevelShift SL r ⁻¹' A)).toReal| ≤ err) ∧
    (highPairMeas SL J { p | ¬ ∃ k_L k_R : ℤ,
        peakLevelShift SL r p = (liftShiftZ k_L p.1, p.2 - r - SL.H p.1 k_L) ∧
        toRightEnd SL (peakLevelShift SL r p) =
          (liftShiftZ k_R (toRightEnd SL p).1, (toRightEnd SL p).2 - r - SL.H (toRightEnd SL p).1 k_R) } ≤
      ENNReal.ofReal err) := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  obtain ⟨_, hmap_high, hlint_eq⟩ := map_toPeakEnd_pairMeas_and_highPairMeas SL
  obtain ⟨hm_inj, hnull_inj, hm_tie, hnull_tie⟩ := prod_null_tie_and_inj SL
  have hpair_lt_top := pairMeas_univ_lt_top SL
  have hhigh_lt_top : highPairMeas SL J univ < ⊤ :=
    lt_of_le_of_lt (by
      rw [highPairMeas, pairMeas, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact measure_mono fun p hp => hp.1) hpair_lt_top
  let S_J : Set (LiftState Torus × ℝ) := { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 }
  let sh (q : LiftState Torus × ℝ) : LiftState Torus × ℝ := (q.1, q.2 + r)
  have hsh_mp : MeasurePreserving sh μP μP :=
    (MeasurePreserving.id SL.ν).prod ⟨measurable_add_const r, map_add_right_eq_self volume r⟩
  let Bad_q : Set (LiftState Torus × ℝ) := (S_J \ (sh ⁻¹' S_J)) ∪ ((sh ⁻¹' S_J) \ S_J)
  have hS_J_meas : MeasurableSet S_J :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((measurable_peakPersist SL).comp measurable_fst))
  have hBad_meas : MeasurableSet Bad_q :=
    (hS_J_meas.diff (hS_J_meas.preimage hsh_mp.measurable)).union
      ((hS_J_meas.preimage hsh_mp.measurable).diff hS_J_meas)
  let E_half : Set (LiftState Torus) := { x | ENNReal.ofReal (J / 2) ≤ peakPersist (SL.H x) x.2.2 }
  have hE_meas : MeasurableSet E_half := measurableSet_le measurable_const (measurable_peakPersist SL)
  have hmarkov : SL.ν E_half ≤ ENNReal.ofReal (2 * (pairMeas SL univ).toReal / J) := by
    have hmul := mul_meas_ge_le_lintegral₀ (μ := SL.ν) (measurable_peakPersist SL).aemeasurable (ENNReal.ofReal (J / 2))
    rw [hlint_eq, mul_comm] at hmul
    have hpos : ENNReal.ofReal (J / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hdiv : SL.ν E_half ≤ pairMeas SL univ / ENNReal.ofReal (J / 2) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).mpr hmul
    refine hdiv.trans_eq ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal hpair_lt_top.ne]
    rw [← ENNReal.ofReal_div_of_pos (by linarith : 0 < J / 2)]
    congr 1; ring
  have hBad_le : μP Bad_q ≤ ENNReal.ofReal (4 * |r| * (pairMeas SL univ).toReal / J) := by
    rw [Measure.prod_apply hBad_meas]
    have hslice : ∀ x : LiftState Torus,
        (volume : Measure ℝ) (Prod.mk x ⁻¹' Bad_q) ≤
          E_half.indicator (fun _ => ENNReal.ofReal (2 * |r|)) x := fun x => by
      by_cases hge : x ∈ E_half
      · rw [Set.indicator_of_mem hge]
        have hsub : Prod.mk x ⁻¹' Bad_q ⊆
            (if r ≥ 0 then Ico (J - r) J else Ico J (J - r)) ∪
            (if peakPersist (SL.H x) x.2.2 = ⊤ then ∅
              else if r ≥ 0 then Ico ((peakPersist (SL.H x) x.2.2).toReal - r) (peakPersist (SL.H x) x.2.2).toReal
              else Ico (peakPersist (SL.H x) x.2.2).toReal ((peakPersist (SL.H x) x.2.2).toReal - r)) := by
          intro u hu
          rcases hu with ⟨⟨huJ, huP⟩, hnot⟩ | ⟨⟨huJ, huP⟩, hnot⟩
          · by_cases hJ' : J ≤ u + r
            · right
              cases hPx : peakPersist (SL.H x) x.2.2 with
              | top => exfalso; exact hnot ⟨hJ', by dsimp only [sh]; rw [hPx]; exact ENNReal.ofReal_lt_top⟩
              | coe a =>
                simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]
                have h1 : u < (a : ℝ) := by
                  rw [hPx, ← ENNReal.ofReal_coe_nnreal,
                    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)] at huP; exact huP
                have h2 : (a : ℝ) ≤ u + r := by
                  have hgeP : peakPersist (SL.H x) x.2.2 ≤ ENNReal.ofReal (u + r) :=
                    not_lt.mp fun hlt => hnot ⟨hJ', hlt⟩
                  rw [hPx, ← ENNReal.ofReal_coe_nnreal,
                    ENNReal.ofReal_le_ofReal_iff (by linarith)] at hgeP; exact hgeP
                split_ifs with hr0
                · exact ⟨by linarith, h1⟩
                · linarith
            · left; split_ifs with hr0
              · linarith
              · exact ⟨huJ, by linarith⟩
          · by_cases hJ' : J ≤ u
            · right
              cases hPx : peakPersist (SL.H x) x.2.2 with
              | top => exfalso; exact hnot ⟨hJ', by dsimp only [sh]; rw [hPx]; exact ENNReal.ofReal_lt_top⟩
              | coe a =>
                simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]
                have h1 : u + r < (a : ℝ) := by
                  rw [hPx, ← ENNReal.ofReal_coe_nnreal,
                    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)] at huP; exact huP
                have h2 : (a : ℝ) ≤ u := by
                  have hgeP : peakPersist (SL.H x) x.2.2 ≤ ENNReal.ofReal u :=
                    not_lt.mp fun hlt => hnot ⟨hJ', hlt⟩
                  rw [hPx, ← ENNReal.ofReal_coe_nnreal,
                    ENNReal.ofReal_le_ofReal_iff (by linarith)] at hgeP; exact hgeP
                split_ifs with hr0
                · linarith
                · exact ⟨h2, by linarith⟩
            · left; split_ifs with hr0
              · exact ⟨by linarith, not_le.mp hJ'⟩
              · linarith
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        have hv1 : (volume : Measure ℝ) (if r ≥ 0 then Ico (J - r) J else Ico J (J - r)) ≤ ENNReal.ofReal |r| := by
          split_ifs with hr0
          · rw [Real.volume_Ico, abs_of_nonneg hr0]; apply ENNReal.ofReal_le_ofReal; linarith
          · rw [Real.volume_Ico, abs_of_neg (not_le.mp hr0)]; apply ENNReal.ofReal_le_ofReal; linarith
        have hv2 : (volume : Measure ℝ) (if peakPersist (SL.H x) x.2.2 = ⊤ then ∅
              else if r ≥ 0 then Ico ((peakPersist (SL.H x) x.2.2).toReal - r) (peakPersist (SL.H x) x.2.2).toReal
              else Ico (peakPersist (SL.H x) x.2.2).toReal ((peakPersist (SL.H x) x.2.2).toReal - r)) ≤
            ENNReal.ofReal |r| := by
          split_ifs with htop hr0
          · simp
          · rw [Real.volume_Ico, abs_of_nonneg hr0]; apply ENNReal.ofReal_le_ofReal; linarith
          · rw [Real.volume_Ico, abs_of_neg (not_le.mp hr0)]; apply ENNReal.ofReal_le_ofReal; linarith
        calc _ ≤ ENNReal.ofReal |r| + ENNReal.ofReal |r| := add_le_add hv1 hv2
          _ = ENNReal.ofReal (2 * |r|) := by rw [← ENNReal.ofReal_add (abs_nonneg r) (abs_nonneg r), two_mul]
      · rw [Set.indicator_of_notMem hge]
        have hempty : Prod.mk x ⁻¹' Bad_q = ∅ := by
          ext u; simp only [mem_preimage, mem_empty_iff_false, iff_false]
          rintro (⟨⟨huJ, huP⟩, _⟩ | ⟨⟨huJ, huP⟩, _⟩)
          · exact hge ((ENNReal.ofReal_le_ofReal (by linarith)).trans huP.le)
          · exact hge ((ENNReal.ofReal_le_ofReal (by linarith)).trans huP.le)
        rw [hempty, measure_empty]
    refine (lintegral_mono hslice).trans ?_
    rw [lintegral_indicator hE_meas, setLIntegral_const]
    calc ENNReal.ofReal (2 * |r|) * SL.ν E_half
        ≤ ENNReal.ofReal (2 * |r|) * ENNReal.ofReal (2 * (pairMeas SL univ).toReal / J) :=
          mul_le_mul_of_nonneg_left hmarkov zero_le
      _ = ENNReal.ofReal (4 * |r| * (pairMeas SL univ).toReal / J) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  constructor
  · intro A hA
    let B : Set (LiftState Torus × ℝ) := fromPeakEnd SL ⁻¹' A
    have hB_meas : MeasurableSet B := hA.preimage (measurable_fromPeakEnd SL)
    have h1 : highPairMeas SL J A = μP (B ∩ S_J) := by
      have hmapA : highPairMeas SL J (toPeakEnd SL ⁻¹' B) = μP (B ∩ S_J) := by
        rw [← Measure.map_apply (measurable_toPeakEnd SL) hB_meas, hmap_high J hJ,
          Measure.restrict_apply hB_meas]
      rw [← hmapA]; refine measure_congr ?_
      have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧
          J ≤ pairHeight (SL.H p.1) p.2 } :=
        (measurableSet_le measurable_const (measurable_pairLag SL)).inter
          (measurableSet_le measurable_const (measurable_pairHeight SL))
      have hae_inj : ∀ᵐ p ∂highPairMeas SL J, Function.Injective p.1.2.2 := by
        rw [ae_iff, highPairMeas, Measure.restrict_apply' hdom_m]
        exact measure_mono_null inter_subset_left hnull_inj
      have hae_lag : ∀ᵐ p ∂highPairMeas SL J, 2 ≤ pairLag (SL.H p.1) p.2 := by
        rw [ae_iff, highPairMeas, Measure.restrict_apply' hdom_m]
        exact measure_mono_null (fun p ⟨h1, h2⟩ => h1 h2.1) measure_empty
      filter_upwards [hae_inj, hae_lag] with p hrp hlag
      simp only [mem_preimage, B, (toPeakEnd_spec SL hrp hlag).2.2.2.2.2]
    have h2 : highPairMeas SL J (peakLevelShift SL r ⁻¹' A) = μP ((sh ⁻¹' B) ∩ S_J) := by
      have heq : peakLevelShift SL r ⁻¹' A = toPeakEnd SL ⁻¹' (sh ⁻¹' B) := by ext p; rfl
      rw [heq, ← Measure.map_apply (measurable_toPeakEnd SL) (hB_meas.preimage hsh_mp.measurable),
        hmap_high J hJ, Measure.restrict_apply (hB_meas.preimage hsh_mp.measurable)]
    have hsh_eq : μP (B ∩ S_J) = μP ((sh ⁻¹' B) ∩ (sh ⁻¹' S_J)) := by
      rw [← preimage_inter, hsh_mp.measure_preimage (hB_meas.inter hS_J_meas).nullMeasurableSet]
    have hfin1 : μP (B ∩ S_J) ≠ ⊤ := by
      rw [← h1]; exact (lt_of_le_of_lt (measure_mono (subset_univ _)) hhigh_lt_top).ne
    have hfin2 : μP ((sh ⁻¹' B) ∩ S_J) ≠ ⊤ := by
      rw [← h2]; exact (lt_of_le_of_lt (measure_mono (subset_univ _)) hhigh_lt_top).ne
    have hBad_fin : μP Bad_q ≠ ⊤ := (lt_of_le_of_lt hBad_le ENNReal.ofReal_lt_top).ne
    have hdiff1 : μP (B ∩ S_J) ≤ μP ((sh ⁻¹' B) ∩ S_J) + μP Bad_q := by
      rw [hsh_eq]
      calc μP ((sh ⁻¹' B) ∩ (sh ⁻¹' S_J))
          ≤ μP (((sh ⁻¹' B) ∩ S_J) ∪ Bad_q) := measure_mono fun q ⟨hqB, hqS⟩ => by
            by_cases h : q ∈ S_J; exact Or.inl ⟨hqB, h⟩; exact Or.inr (Or.inr ⟨hqS, h⟩)
        _ ≤ μP ((sh ⁻¹' B) ∩ S_J) + μP Bad_q := measure_union_le _ _
    have hdiff2 : μP ((sh ⁻¹' B) ∩ S_J) ≤ μP (B ∩ S_J) + μP Bad_q := by
      rw [hsh_eq]
      calc μP ((sh ⁻¹' B) ∩ S_J)
          ≤ μP (((sh ⁻¹' B) ∩ (sh ⁻¹' S_J)) ∪ Bad_q) := measure_mono fun q ⟨hqB, hqS⟩ => by
            by_cases h : q ∈ sh ⁻¹' S_J; exact Or.inl ⟨hqB, h⟩; exact Or.inr (Or.inl ⟨hqS, h⟩)
        _ ≤ μP ((sh ⁻¹' B) ∩ (sh ⁻¹' S_J)) + μP Bad_q := measure_union_le _ _
    rw [h1, h2, abs_le]
    have hle1 : (μP (B ∩ S_J)).toReal ≤ (μP ((sh ⁻¹' B) ∩ S_J)).toReal + (μP Bad_q).toReal := by
      rw [← ENNReal.toReal_add hfin2 hBad_fin]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin2, hBad_fin⟩) hdiff1
    have hle2 : (μP ((sh ⁻¹' B) ∩ S_J)).toReal ≤ (μP (B ∩ S_J)).toReal + (μP Bad_q).toReal := by
      rw [← ENNReal.toReal_add hfin1 hBad_fin]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hBad_fin⟩) hdiff2
    have hBad_real : (μP Bad_q).toReal ≤ 4 * |r| * (pairMeas SL univ).toReal / J :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hBad_le
    constructor <;> linarith
  · let N_q : Set (LiftState Torus × ℝ) :=
      { q | ¬ Function.Injective q.1.2.2 } ∪ { q | ∃ t : ℤ, SL.H q.1 t = -q.2 } ∪
        (sh ⁻¹' { q | ∃ t : ℤ, SL.H q.1 t = -q.2 })
    have hNq_meas : MeasurableSet N_q :=
      ((hm_inj.compl.preimage measurable_fst).union hm_tie).union (hm_tie.preimage hsh_mp.measurable)
    have hNq_zero : μP N_q = 0 := by
      have h1 : μP (sh ⁻¹' { q : LiftState Torus × ℝ | ∃ t : ℤ, SL.H q.1 t = -q.2 }) = 0 := by
        rw [hsh_mp.measure_preimage hm_tie.nullMeasurableSet]; exact hnull_tie
      exact measure_union_null (measure_union_null hnull_inj hnull_tie) h1
    have hdom_m : MeasurableSet { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 ∧
        J ≤ pairHeight (SL.H p.1) p.2 } :=
      (measurableSet_le measurable_const (measurable_pairLag SL)).inter
        (measurableSet_le measurable_const (measurable_pairHeight SL))
    have hsub : { p : LiftState Torus × ℝ | ¬ ∃ k_L k_R : ℤ,
        peakLevelShift SL r p = (liftShiftZ k_L p.1, p.2 - r - SL.H p.1 k_L) ∧
        toRightEnd SL (peakLevelShift SL r p) =
          (liftShiftZ k_R (toRightEnd SL p).1, (toRightEnd SL p).2 - r - SL.H (toRightEnd SL p).1 k_R) } ∩
        { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } ⊆
        toPeakEnd SL ⁻¹' (Bad_q ∪ N_q) ∩
        { p | 2 ≤ pairLag (SL.H p.1) p.2 ∧ J ≤ pairHeight (SL.H p.1) p.2 } := by
      intro p ⟨hfail, hlag, hht⟩
      refine ⟨?_, hlag, hht⟩
      by_contra hnot
      simp only [mem_preimage, mem_union, not_or] at hnot
      have hnotBad := hnot.1
      have hnotN := hnot.2
      simp only [N_q, mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hnotN
      have hrq_inj : Function.Injective (toPeakEnd SL p).1.2.2 := hnotN.1.1
      have hrp : Function.Injective p.1.2.2 := fun t₁ t₂ heq => by
        have h' := @hrq_inj (t₁ - (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ))
          (t₂ - (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ)) (by
            dsimp only [toPeakEnd, liftShiftZ]; simpa only [sub_add_cancel] using heq)
        omega
      have hspec := toPeakEnd_spec SL hrp hlag
      have hq_S : toPeakEnd SL p ∈ S_J := ⟨hspec.2.1.symm ▸ hht, hspec.2.2.1⟩
      have hshq_S : sh (toPeakEnd SL p) ∈ S_J := by
        by_contra hno; exact hnotBad (Or.inl ⟨hq_S, hno⟩)
      have hnotie_sh : ∀ t : ℤ, SL.H (sh (toPeakEnd SL p)).1 t ≠ -(sh (toPeakEnd SL p)).2 := fun t h =>
        hnotN.2 ⟨t, h⟩
      have hspec_sh := fromPeakEnd_spec SL (q := sh (toPeakEnd SL p)) hrq_inj hnotie_sh
        (lt_of_lt_of_le hJ hshq_S.1) hshq_S.2
      set pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
      set j := pairLag (SL.H p.1) p.2
      set l_new := firstDropSide (SL.H (toPeakEnd SL p).1) (-1) ((toPeakEnd SL p).2 + r)
      set r_new := firstDropSide (SL.H (toPeakEnd SL p).1) 1 ((toPeakEnd SL p).2 + r)
      have hsh_eq_p : peakLevelShift SL r p =
          (liftShiftZ ((pk : ℤ) - (l_new : ℤ)) p.1, p.2 - r - SL.H p.1 ((pk : ℤ) - (l_new : ℤ))) := by
        change (liftShiftZ (-(l_new : ℤ)) (liftShiftZ (pk : ℤ) p.1),
          -((SL.H p.1 (pk : ℤ) - p.2) + r) - SL.H (liftShiftZ (pk : ℤ) p.1) (-(l_new : ℤ))) = _
        refine Prod.ext (by dsimp only; rw [liftShiftZ_add]; congr 1; ring) (by
          dsimp only; rw [H_shiftZ, show -(l_new : ℤ) + (pk : ℤ) = (pk : ℤ) - (l_new : ℤ) by ring]; ring)
      have hlag_sh : pairLag (SL.H (peakLevelShift SL r p).1) (peakLevelShift SL r p).2 = l_new + r_new :=
        (pairLag_eq_iff hspec_sh.2.2.1.1).mpr hspec_sh.2.2.1
      apply hfail
      refine ⟨(pk : ℤ) - (l_new : ℤ), (pk : ℤ) + (r_new : ℤ) - (j : ℤ), hsh_eq_p, ?_⟩
      dsimp only [toRightEnd]; rw [hlag_sh, hsh_eq_p]
      change (liftShiftZ ((l_new + r_new : ℕ) : ℤ) (liftShiftZ ((pk : ℤ) - (l_new : ℤ)) p.1),
        (p.2 - r - SL.H p.1 ((pk : ℤ) - (l_new : ℤ))) -
          SL.H (liftShiftZ ((pk : ℤ) - (l_new : ℤ)) p.1) ((l_new + r_new : ℕ) : ℤ)) =
        (liftShiftZ ((pk : ℤ) + (r_new : ℤ) - (j : ℤ)) (liftShiftZ (j : ℤ) p.1),
          (p.2 - SL.H p.1 (j : ℤ)) - r - SL.H (liftShiftZ (j : ℤ) p.1) ((pk : ℤ) + (r_new : ℤ) - (j : ℤ)))
      refine Prod.ext (by dsimp only; rw [liftShiftZ_add, liftShiftZ_add]; congr 1; push_cast; ring) (by
        dsimp only; rw [H_shiftZ, H_shiftZ,
          show ((l_new + r_new : ℕ) : ℤ) + ((pk : ℤ) - (l_new : ℤ)) = (pk : ℤ) + (r_new : ℤ) by push_cast; ring,
          show ((pk : ℤ) + (r_new : ℤ) - (j : ℤ)) + (j : ℤ) = (pk : ℤ) + (r_new : ℤ) by ring]
        ring)
    calc highPairMeas SL J { p | ¬ ∃ k_L k_R : ℤ,
            peakLevelShift SL r p = (liftShiftZ k_L p.1, p.2 - r - SL.H p.1 k_L) ∧
            toRightEnd SL (peakLevelShift SL r p) =
              (liftShiftZ k_R (toRightEnd SL p).1, (toRightEnd SL p).2 - r - SL.H (toRightEnd SL p).1 k_R) }
        ≤ highPairMeas SL J (toPeakEnd SL ⁻¹' (Bad_q ∪ N_q)) := by
          rw [highPairMeas, Measure.restrict_apply' hdom_m, Measure.restrict_apply' hdom_m]
          exact measure_mono hsub
      _ = μP ((Bad_q ∪ N_q) ∩ S_J) := by
          rw [← Measure.map_apply (measurable_toPeakEnd SL) (hBad_meas.union hNq_meas),
            hmap_high J hJ, Measure.restrict_apply (hBad_meas.union hNq_meas)]
      _ ≤ μP (Bad_q ∪ N_q) := measure_mono inter_subset_left
      _ ≤ μP Bad_q + μP N_q := measure_union_le _ _
      _ = μP Bad_q := by rw [hNq_zero, add_zero]
      _ ≤ ENNReal.ofReal (4 * |r| * (pairMeas SL univ).toReal / J) := hBad_le

end SmallParameterStandardMap.TwoPeak.R18
