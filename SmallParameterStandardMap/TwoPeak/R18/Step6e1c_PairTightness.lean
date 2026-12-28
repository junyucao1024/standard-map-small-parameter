module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e1b_PairBijection
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# `R18` Step 6e1c: Cauchy–Schwarz End Domination & Uniform Pair Tightness (`R04` Item 2)

Proves `pairMeas_left_event_le`, `pairMeas_right_event_le`, and stage-independent tightness
`pairMeas_tight_bounds` (end overshoots, polynomial step bounds, and `(4/5)` depth lower bound).
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

private lemma setIntegral_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ} {M : ℝ} {E : Set α}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ) (hg2_int : Integrable (fun x => (g x) ^ 2) μ)
    (hM_nn : 0 ≤ M) (hM : ∫ x, (g x) ^ 2 ∂μ ≤ M) :
    ∫ x in E, g x ∂μ ≤ Real.sqrt M * Real.sqrt (μ E).toReal := by
  have hcs : (∫ x in E, g x ∂μ) ^ 2 ≤ M * (μ E).toReal := by
    by_cases hE0 : μ E = 0
    · rw [Measure.restrict_eq_zero.mpr hE0, integral_zero_measure, zero_pow two_ne_zero, hE0,
        ENNReal.toReal_zero, mul_zero]
    · have hμE_pos : 0 < (μ E).toReal := ENNReal.toReal_pos hE0 (measure_ne_top _ _)
      set c := (∫ y in E, g y ∂μ) / (μ E).toReal
      have hvar : 0 ≤ ∫ x in E, (g x - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hexp : ∫ x in E, (g x - c) ^ 2 ∂μ =
          (∫ x in E, (g x) ^ 2 ∂μ) - 2 * c * (∫ x in E, g x ∂μ) + c ^ 2 * (μ E).toReal := by
        have h1 : (fun x => (g x - c) ^ 2) = fun x => ((g x) ^ 2 - (2 * c) * g x) + c ^ 2 :=
          funext fun x => by ring
        rw [h1, integral_add (f := fun x => (g x) ^ 2 - (2 * c) * g x) (g := fun _ => c ^ 2)
          (hg2_int.restrict.sub (hg_int.restrict.const_mul (2 * c))) (integrable_const _),
          integral_sub (f := fun x => (g x) ^ 2) (g := fun x => (2 * c) * g x)
          hg2_int.restrict (hg_int.restrict.const_mul (2 * c)),
          integral_const_mul, setIntegral_const, Measure.real, smul_eq_mul, mul_comm _ (c ^ 2)]
      rw [hexp] at hvar
      have hmul : (∫ x in E, g x ∂μ) ^ 2 ≤ (∫ x in E, (g x) ^ 2 ∂μ) * (μ E).toReal := by
        have hstep : 0 ≤ ((∫ x in E, (g x) ^ 2 ∂μ) - 2 * c * (∫ x in E, g x ∂μ) +
            c ^ 2 * (μ E).toReal) * (μ E).toReal := mul_nonneg hvar hμE_pos.le
        have hsimp : ((∫ x in E, (g x) ^ 2 ∂μ) - 2 * c * (∫ x in E, g x ∂μ) +
            c ^ 2 * (μ E).toReal) * (μ E).toReal =
            (∫ x in E, (g x) ^ 2 ∂μ) * (μ E).toReal - (∫ x in E, g x ∂μ) ^ 2 := by
          dsimp only [c]; field_simp [hμE_pos.ne']; ring
        linarith
      exact hmul.trans (mul_le_mul_of_nonneg_right
        ((setIntegral_le_integral hg2_int (Eventually.of_forall fun _ => sq_nonneg _)).trans hM)
        ENNReal.toReal_nonneg)
  calc ∫ x in E, g x ∂μ ≤ Real.sqrt ((∫ x in E, g x ∂μ) ^ 2) := by
        rw [Real.sqrt_sq (integral_nonneg hg_nn)]
    _ ≤ Real.sqrt (M * (μ E).toReal) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt M * Real.sqrt (μ E).toReal := Real.sqrt_mul hM_nn _

/-- Cauchy–Schwarz domination of `pairMeas` on a left-path event `E ⊆ LiftState Torus`. -/
lemma pairMeas_left_event_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (hC₂ : 0 < C₂)
    {E : Set (LiftState Torus)} (hE : MeasurableSet E) :
    pairMeas SL { p | p.1 ∈ E } ≤
      ENNReal.ofReal (Real.sqrt (4 + 24 * C₂) * Real.sqrt (SL.ν E).toReal) := by
  have := SL.isProb
  let g (x : LiftState Torus) : ℝ := max 0 (SL.H x 1)
  have hg_meas : Measurable g := measurable_const.max (SL.measurable_H 1)
  have hsub : pairMeas SL { p | p.1 ∈ E } ≤ ∫⁻ x in E, ENNReal.ofReal (g x) ∂SL.ν := by
    rw [pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL))]
    have hinc : { p : LiftState Torus × ℝ | p.1 ∈ E } ∩ { p | 2 ≤ pairLag (SL.H p.1) p.2 } ⊆
        { p | p.1 ∈ E ∧ 0 < p.2 ∧ p.2 < g p.1 } := fun p ⟨hpE, hlag⟩ => by
      have hp := isFinitePair_pairLag hlag
      exact ⟨hpE, hp.2.1, lt_of_lt_of_le (hp.2.2.2 1 (by omega) hlag) (le_max_right 0 _)⟩
    have hm : MeasurableSet { p : LiftState Torus × ℝ | p.1 ∈ E ∧ 0 < p.2 ∧ p.2 < g p.1 } :=
      (hE.preimage measurable_fst).inter ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (hg_meas.comp measurable_fst)))
    refine (measure_mono hinc).trans ?_
    rw [Measure.prod_apply hm, ← lintegral_indicator hE]
    refine le_of_eq (lintegral_congr fun x => ?_)
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' { p : LiftState Torus × ℝ | p.1 ∈ E ∧ 0 < p.2 ∧ p.2 < g p.1 } =
          Ioo 0 (g x) := by ext u; simp [hx]
      rw [this, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' { p : LiftState Torus × ℝ | p.1 ∈ E ∧ 0 < p.2 ∧ p.2 < g p.1 } = ∅ := by
        ext u; simp [hx]
      rw [this, measure_empty]
  refine hsub.trans ?_
  have hg_sq_le : ∀ x, (g x) ^ 2 ≤ (SL.H x 1) ^ 2 := fun x => by
    dsimp only [g]; rcases le_total 0 (SL.H x 1) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
  have hg2_int : Integrable (fun x => (g x) ^ 2) SL.ν :=
    SL.integrable_H1_sq.mono' (hg_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_sq_le x)
  have hg_int : Integrable g SL.ν :=
    ((integrable_const (1 : ℝ)).add hg2_int).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (g x - 1)])
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int.restrict (Eventually.of_forall fun _ => le_max_left 0 _)]
  exact ENNReal.ofReal_le_ofReal (setIntegral_le_sqrt_mul_sqrt (fun _ => le_max_left 0 _) hg_int hg2_int
    (by linarith) ((integral_mono hg2_int SL.integrable_H1_sq hg_sq_le).trans SL.H1_sq_le))

/-- Cauchy–Schwarz domination of `pairMeas` on a right-path event `E ⊆ LiftState Torus`. -/
lemma pairMeas_right_event_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (hC₂ : 0 < C₂)
    {E : Set (LiftState Torus)} (hE : MeasurableSet E) :
    pairMeas SL { p | (toRightEnd SL p).1 ∈ E } ≤
      ENNReal.ofReal (Real.sqrt (4 + 24 * C₂) * Real.sqrt (SL.ν E).toReal) := by
  have := SL.isProb
  let μP := SL.ν.prod (volume : Measure ℝ)
  let g (x : LiftState Torus) : ℝ := max 0 (SL.H x (-1))
  have hg_meas : Measurable g := measurable_const.max (SL.measurable_H (-1))
  have hmap_sub : pairMeas SL { p | (toRightEnd SL p).1 ∈ E } ≤
      μP { q | q.1 ∈ E ∧ 0 < q.2 ∧ q.2 < g q.1 } := by
    rw [pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL))]
    let R (j : ℕ) : Set (LiftState Torus × ℝ) := { q | q.1 ∈ E ∧ IsFinitePairRev (SL.H q.1) j q.2 }
    have hR_meas : ∀ j : ℕ, MeasurableSet (R j) := fun j => by
      have heq : R j = { q | q.1 ∈ E } ∩ ({ _q | 2 ≤ j } ∩ ({ q | 0 < q.2 } ∩
          ({ q | SL.H q.1 (-(j : ℤ)) < q.2 } ∩
            ⋂ i ∈ Finset.Ioo 0 j, { q | q.2 < SL.H q.1 (-(i : ℤ)) }))) := by
        ext q; simp [R, IsFinitePairRev, Finset.mem_Ioo]
      rw [heq]
      exact (hE.preimage measurable_fst).inter ((MeasurableSet.const _).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          ((measurableSet_lt ((SL.measurable_H (-(j : ℤ))).comp measurable_fst) measurable_snd).inter
            (Finset.measurableSet_biInter _ fun i _ =>
              measurableSet_lt measurable_snd ((SL.measurable_H (-(i : ℤ))).comp measurable_fst)))))
    have hpre_eq : { p : LiftState Torus × ℝ | (toRightEnd SL p).1 ∈ E } ∩
        { p | 2 ≤ pairLag (SL.H p.1) p.2 } = ⋃ j : ℕ, reroot SL (j : ℤ) ⁻¹' R j := by
      ext p; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_preimage, R]
      constructor
      · rintro ⟨hpE, hlag⟩
        exact ⟨pairLag (SL.H p.1) p.2, hpE,
          (isFinitePair_iff_rev_reroot SL _ p.1 p.2).mp (isFinitePair_pairLag hlag)⟩
      · rintro ⟨j, hpE, hrev⟩
        have hfp := (isFinitePair_iff_rev_reroot SL j p.1 p.2).mpr hrev
        have hlag := (pairLag_eq_iff hfp.1).mpr hfp
        exact ⟨by simpa only [toRightEnd, hlag] using hpE, hlag ▸ hfp.1⟩
    have hdisj_R : Pairwise fun j₁ j₂ : ℕ => Disjoint (R j₁) (R j₂) := fun j₁ j₂ hne =>
      Set.disjoint_left.mpr fun q h1 h2 => hne (h1.2.unique h2.2)
    have hdisj_pre : Pairwise fun j₁ j₂ : ℕ =>
        Disjoint (reroot SL (j₁ : ℤ) ⁻¹' R j₁) (reroot SL (j₂ : ℤ) ⁻¹' R j₂) :=
      fun j₁ j₂ hne => Set.disjoint_left.mpr fun p h1 h2 =>
        hne (((isFinitePair_iff_rev_reroot SL j₁ p.1 p.2).mpr h1.2).unique
          ((isFinitePair_iff_rev_reroot SL j₂ p.1 p.2).mpr h2.2))
    rw [hpre_eq, measure_iUnion hdisj_pre (fun j => (hR_meas j).preimage (measurable_reroot SL (j : ℤ))),
      tsum_congr fun j : ℕ => (reroot_mp SL (j : ℤ)).measure_preimage (hR_meas j).nullMeasurableSet,
      ← measure_iUnion hdisj_R hR_meas]
    exact measure_mono (iUnion_subset fun j q ⟨hqE, hrev⟩ =>
      ⟨hqE, hrev.2.1, lt_of_lt_of_le (hrev.2.2.2 1 (by omega) hrev.1) (le_max_right 0 _)⟩)
  refine hmap_sub.trans ?_
  have hm : MeasurableSet { q : LiftState Torus × ℝ | q.1 ∈ E ∧ 0 < q.2 ∧ q.2 < g q.1 } :=
    (hE.preimage measurable_fst).inter ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hg_meas.comp measurable_fst)))
  have hHm1_sq : Integrable (fun x => (SL.H x (-1)) ^ 2) SL.ν ∧
      ∫ x, (SL.H x (-1)) ^ 2 ∂SL.ν ≤ 4 + 24 * C₂ := by
    have heq : (fun x => (SL.H x (-1)) ^ 2) = fun x => (SL.H (liftShiftZ (-1) x) 1) ^ 2 :=
      funext fun x => by
        rw [H_shiftZ SL (-1) 1 x, show (1 : ℤ) + -1 = 0 by omega, SL.H_zero, zero_sub, neg_sq]
    rw [heq]
    exact ⟨(liftShiftZ_mp SL (-1)).integrable_comp_of_integrable SL.integrable_H1_sq,
      (integral_comp_measurePreserving (g := fun x => (SL.H x 1) ^ 2) (liftShiftZ_mp SL (-1))
        SL.integrable_H1_sq.aestronglyMeasurable).le.trans SL.H1_sq_le⟩
  have hg_sq_le : ∀ x, (g x) ^ 2 ≤ (SL.H x (-1)) ^ 2 := fun x => by
    dsimp only [g]; rcases le_total 0 (SL.H x (-1)) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
  have hg2_int : Integrable (fun x => (g x) ^ 2) SL.ν :=
    hHm1_sq.1.mono' (hg_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_sq_le x)
  have hg_int : Integrable g SL.ν :=
    ((integrable_const (1 : ℝ)).add hg2_int).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (g x - 1)])
  have hlin : μP { q | q.1 ∈ E ∧ 0 < q.2 ∧ q.2 < g q.1 } = ENNReal.ofReal (∫ x in E, g x ∂SL.ν) := by
    rw [Measure.prod_apply hm, ofReal_integral_eq_lintegral_ofReal hg_int.restrict
      (Eventually.of_forall fun _ => le_max_left 0 _), ← lintegral_indicator hE]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' { q : LiftState Torus × ℝ | q.1 ∈ E ∧ 0 < q.2 ∧ q.2 < g q.1 } =
          Ioo 0 (g x) := by ext u; simp [hx]
      rw [this, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' { q : LiftState Torus × ℝ | q.1 ∈ E ∧ 0 < q.2 ∧ q.2 < g q.1 } = ∅ := by
        ext u; simp [hx]
      rw [this, measure_empty]
  rw [hlin]
  exact ENNReal.ofReal_le_ofReal (setIntegral_le_sqrt_mul_sqrt (fun _ => le_max_left 0 _) hg_int hg2_int
    (by linarith) ((integral_mono hg2_int hHm1_sq.1 hg_sq_le).trans hHm1_sq.2))

private lemma markov_H1_and_Hm1 {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {C_B : ℝ} (hCB : 0 < C_B) :
    (SL.ν { x | C_B < SL.H x 1 }).toReal ≤ (4 + 24 * C₂) / C_B ^ 2 ∧
    (SL.ν { x | C_B < SL.H x (-1) }).toReal ≤ (4 + 24 * C₂) / C_B ^ 2 := by
  have := SL.isProb
  have hgen : ∀ (S : Set (LiftState Torus)), MeasurableSet S →
      (∀ x ∈ S, C_B ^ 2 ≤ (SL.H x 1) ^ 2) → (SL.ν S).toReal ≤ (4 + 24 * C₂) / C_B ^ 2 := fun S hS hle => by
    have h1 : ∫ _x in S, C_B ^ 2 ∂SL.ν ≤ ∫ x in S, (SL.H x 1) ^ 2 ∂SL.ν :=
      setIntegral_mono_on (integrable_const _) SL.integrable_H1_sq.restrict hS hle
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at h1
    have h2 := h1.trans ((setIntegral_le_integral SL.integrable_H1_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).trans SL.H1_sq_le)
    exact (le_div_iff₀ (sq_pos_of_pos hCB)).mpr (by linarith)
  refine ⟨hgen _ (measurableSet_lt measurable_const (SL.measurable_H 1)) fun x hx => by
    nlinarith [show C_B < SL.H x 1 from hx], ?_⟩
  have heq : { x : LiftState Torus | C_B < SL.H x (-1) } =
      liftShiftZ (-1) ⁻¹' { x | C_B < -SL.H x 1 } := by
    ext x; simp only [mem_preimage, mem_ofPred_eq]
    rw [H_shiftZ SL (-1) 1 x, show (1 : ℤ) + -1 = 0 by omega, SL.H_zero, zero_sub, neg_neg]
  have hms : MeasurableSet { x : LiftState Torus | C_B < -SL.H x 1 } :=
    measurableSet_lt measurable_const (SL.measurable_H 1).neg
  rw [heq, (liftShiftZ_mp SL (-1)).measure_preimage hms.nullMeasurableSet]
  exact hgen _ hms fun x hx => by nlinarith [show C_B < -SL.H x 1 from hx]

private lemma stepBound_shift_tail_prob {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k) {C_B : ℝ} (hCB : 6 ≤ C_B) (m : ℤ) :
    (SL.ν { x | C_B * (2 + (m.natAbs : ℝ)) ^ (6 : ℕ) < (F.sec k).stepBound (x.1 m) }).toReal ≤
      C₂ / (C_B * (2 + (m.natAbs : ℝ)) ^ (6 : ℕ)) := by
  let T_val : ℝ := C_B * (2 + (m.natAbs : ℝ)) ^ (6 : ℕ)
  have hT_gt1 : 1 < T_val := by
    dsimp only [T_val]
    have : (1 : ℝ) ≤ (2 + (m.natAbs : ℝ)) ^ (6 : ℕ) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m.natAbs])
    nlinarith
  have hT_pos : 0 < T_val := by linarith
  have h1 : { x : LiftState Torus | T_val < (F.sec k).stepBound (x.1 m) } =
      liftShiftZ m ⁻¹' { x | T_val < (F.sec k).stepBound (x.1 0) } := by
    ext x; simp [liftShiftZ, T_val]
  have hms0 : MeasurableSet { x : LiftState Torus | T_val < (F.sec k).stepBound (x.1 0) } :=
    measurableSet_lt measurable_const ((F.sec k).measurable_stepBound.comp
      ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst))
  have hm0 : Measurable (fun ω : LiftState Torus => ω.1 0) :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
  have hmlog : MeasurableSet { z | Real.log T_val < Real.log ((F.sec k).stepBound z) } :=
    measurableSet_lt measurable_const (Real.measurable_log.comp (F.sec k).measurable_stepBound)
  have := isProbabilityMeasure_sec_prob (F.sec k)
  have hshift : SL.ν { x | T_val < (F.sec k).stepBound (x.1 m) } ≤
      (F.sec k).prob { z | Real.log T_val < Real.log ((F.sec k).stepBound z) } := by
    rw [h1, (liftShiftZ_mp SL m).measure_preimage hms0.nullMeasurableSet, ← SL.marg_zero,
      Measure.map_apply hm0 hmlog]
    exact measure_mono fun x hlt => Real.log_lt_log hT_pos hlt
  calc (SL.ν { x | T_val < (F.sec k).stepBound (x.1 m) }).toReal
      ≤ ((F.sec k).prob { z | Real.log T_val < Real.log ((F.sec k).stepBound z) }).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hshift
    _ ≤ C₂ * Real.exp (-Real.log T_val) := SD.stepBound_log_tail (Real.log T_val) (Real.log_nonneg hT_gt1.le)
    _ = C₂ / T_val := by rw [Real.exp_neg, Real.exp_log hT_pos, div_eq_mul_inv]

private lemma pairMeas_tight_bounds_at {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k ε C_B : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hC₂ : 0 < C₂) (hε : 0 < ε) (n₀ : ℕ)
    (hsum_dyad : Summable fun n : ℕ => ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)))
    (hdyad_tail : ∑' m : ℕ, ((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤ ε / 4)
    (hsum_int : Summable fun t : ℤ => (((2 + (t.natAbs : ℝ)) ^ 3)⁻¹))
    (hCB6 : 6 ≤ C_B) (hCB_2n : ((2 ^ n₀ : ℕ) : ℝ) ≤ C_B)
    (hCB_end : 4 * (4 + 24 * C₂) / ε ≤ C_B)
    (hCB_step : (8 * Real.sqrt (4 + 24 * C₂) * Real.sqrt C₂ *
      (∑' t : ℤ, (((2 + (t.natAbs : ℝ)) ^ 3)⁻¹)) / ε) ^ 2 + 1 ≤ C_B)
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k) :
    pairMeas SL { p | ¬ (|p.2| ≤ C_B ∧
      |p.2 - SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ)| ≤ C_B ∧
      (∀ t : ℤ, (F.sec k).stepBound (p.1.1 t) ≤
        C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B) ∧
      (∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 →
        ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
          SL.H p.1 (i : ℤ) - p.2)) } ≤ ENNReal.ofReal ε := by
  have := SL.isProb
  set M_sq : ℝ := Real.sqrt (4 + 24 * C₂)
  set S_int : ℝ := ∑' t : ℤ, (((2 + (t.natAbs : ℝ)) ^ 3)⁻¹)
  have hM_pos : 0 < M_sq := Real.sqrt_pos.mpr (by linarith)
  have hS_nn : 0 ≤ S_int := tsum_nonneg fun _ => by positivity
  have hCB_pos : 0 < C_B := by linarith
  let H1_set : Set (LiftState Torus) := { x | C_B < SL.H x 1 }
  let Hm1_set : Set (LiftState Torus) := { x | C_B < SL.H x (-1) }
  have hH1_m : MeasurableSet H1_set := measurableSet_lt measurable_const (SL.measurable_H 1)
  have hHm1_m : MeasurableSet Hm1_set := measurableSet_lt measurable_const (SL.measurable_H (-1))
  obtain ⟨hmarkov_H1, hmarkov_Hm1⟩ := markov_H1_and_Hm1 SL hCB_pos
  have hE1 : pairMeas SL { p | p.1 ∈ H1_set } ≤ ENNReal.ofReal (ε / 4) := by
    refine (pairMeas_left_event_le SL hC₂ hH1_m).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : Real.sqrt (SL.ν H1_set).toReal ≤ M_sq / C_B := by
      refine (Real.sqrt_le_sqrt hmarkov_H1).trans_eq ?_
      rw [Real.sqrt_div (by linarith), Real.sqrt_sq hCB_pos.le]
    calc M_sq * Real.sqrt (SL.ν H1_set).toReal ≤ M_sq * (M_sq / C_B) :=
          mul_le_mul_of_nonneg_left hsq hM_pos.le
      _ = (4 + 24 * C₂) / C_B := by
          rw [← mul_div_assoc, Real.mul_self_sqrt (by linarith)]
      _ ≤ ε / 4 := by
          rw [div_le_div_iff₀ hCB_pos (by norm_num : (0 : ℝ) < 4)]
          have := (div_le_iff₀ hε).mp hCB_end; linarith
  have hE2 : pairMeas SL { p | (toRightEnd SL p).1 ∈ Hm1_set } ≤ ENNReal.ofReal (ε / 4) := by
    refine (pairMeas_right_event_le SL hC₂ hHm1_m).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : Real.sqrt (SL.ν Hm1_set).toReal ≤ M_sq / C_B := by
      refine (Real.sqrt_le_sqrt hmarkov_Hm1).trans_eq ?_
      rw [Real.sqrt_div (by linarith), Real.sqrt_sq hCB_pos.le]
    calc M_sq * Real.sqrt (SL.ν Hm1_set).toReal ≤ M_sq * (M_sq / C_B) :=
          mul_le_mul_of_nonneg_left hsq hM_pos.le
      _ = (4 + 24 * C₂) / C_B := by
          rw [← mul_div_assoc, Real.mul_self_sqrt (by linarith)]
      _ ≤ ε / 4 := by
          rw [div_le_div_iff₀ hCB_pos (by norm_num : (0 : ℝ) < 4)]
          have := (div_le_iff₀ hε).mp hCB_end; linarith
  let St (m : ℤ) : Set (LiftState Torus) :=
    { x | C_B * (2 + (m.natAbs : ℝ)) ^ (6 : ℕ) < (F.sec k).stepBound (x.1 m) }
  have hSt_m : ∀ m : ℤ, MeasurableSet (St m) := fun m =>
    measurableSet_lt measurable_const ((F.sec k).measurable_stepBound.comp
      ((measurable_pi_apply (X := fun _ : ℤ => Torus) m).comp measurable_fst))
  have hSt_prob : ∀ m : ℤ, (SL.ν (St m)).toReal ≤
      C₂ / (C_B * (2 + (m.natAbs : ℝ)) ^ (6 : ℕ)) := fun m => stepBound_shift_tail_prob SD SL hCB6 m
  have hSt_term : ∀ m : ℤ, M_sq * Real.sqrt (SL.ν (St m)).toReal ≤
      (M_sq * Real.sqrt C₂ / Real.sqrt C_B) * (((2 + (m.natAbs : ℝ)) ^ 3)⁻¹) := fun m => by
    have hbase : 0 < 2 + (m.natAbs : ℝ) := by positivity
    have hsq : Real.sqrt (SL.ν (St m)).toReal ≤
        Real.sqrt C₂ / Real.sqrt C_B * (((2 + (m.natAbs : ℝ)) ^ 3)⁻¹) := by
      refine (Real.sqrt_le_sqrt (hSt_prob m)).trans_eq ?_
      rw [Real.sqrt_div hC₂.le, Real.sqrt_mul hCB_pos.le,
        show (2 + (m.natAbs : ℝ)) ^ (6 : ℕ) = ((2 + (m.natAbs : ℝ)) ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity), div_mul_eq_div_div, div_eq_mul_inv]
    calc M_sq * Real.sqrt (SL.ν (St m)).toReal
        ≤ M_sq * (Real.sqrt C₂ / Real.sqrt C_B * (((2 + (m.natAbs : ℝ)) ^ 3)⁻¹)) :=
          mul_le_mul_of_nonneg_left hsq hM_pos.le
      _ = (M_sq * Real.sqrt C₂ / Real.sqrt C_B) * (((2 + (m.natAbs : ℝ)) ^ 3)⁻¹) := by ring
  have hcoeff_le : (M_sq * Real.sqrt C₂ / Real.sqrt C_B) * S_int ≤ ε / 8 := by
    have hrt : 8 * M_sq * Real.sqrt C₂ * S_int / ε ≤ Real.sqrt C_B := by
      have h1 : (8 * M_sq * Real.sqrt C₂ * S_int / ε) ^ 2 ≤ C_B := by linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * M_sq * Real.sqrt C₂ * S_int / ε)]
      exact Real.sqrt_le_sqrt h1
    have hrt_pos : 0 < Real.sqrt C_B := Real.sqrt_pos.mpr hCB_pos
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hrt_pos (by norm_num : (0 : ℝ) < 8)]
    have := (div_le_iff₀ hε).mp hrt; linarith
  have hE3L : pairMeas SL (⋃ m : ℤ, { p | p.1 ∈ St m }) ≤ ENNReal.ofReal (ε / 8) := by
    calc pairMeas SL (⋃ m : ℤ, { p | p.1 ∈ St m })
        ≤ ∑' m : ℤ, pairMeas SL { p | p.1 ∈ St m } := measure_iUnion_le _
      _ ≤ ∑' m : ℤ, ENNReal.ofReal ((M_sq * Real.sqrt C₂ / Real.sqrt C_B) *
            (((2 + (m.natAbs : ℝ)) ^ 3)⁻¹)) :=
          ENNReal.tsum_le_tsum fun m =>
            (pairMeas_left_event_le SL hC₂ (hSt_m m)).trans (ENNReal.ofReal_le_ofReal (hSt_term m))
      _ = ENNReal.ofReal (∑' m : ℤ, (M_sq * Real.sqrt C₂ / Real.sqrt C_B) *
            (((2 + (m.natAbs : ℝ)) ^ 3)⁻¹)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum_int.mul_left _)).symm
      _ = ENNReal.ofReal ((M_sq * Real.sqrt C₂ / Real.sqrt C_B) * S_int) := by rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal (ε / 8) := ENNReal.ofReal_le_ofReal hcoeff_le
  have hE3R : pairMeas SL (⋃ m : ℤ, { p | (toRightEnd SL p).1 ∈ St m }) ≤ ENNReal.ofReal (ε / 8) := by
    calc pairMeas SL (⋃ m : ℤ, { p | (toRightEnd SL p).1 ∈ St m })
        ≤ ∑' m : ℤ, pairMeas SL { p | (toRightEnd SL p).1 ∈ St m } := measure_iUnion_le _
      _ ≤ ∑' m : ℤ, ENNReal.ofReal ((M_sq * Real.sqrt C₂ / Real.sqrt C_B) *
            (((2 + (m.natAbs : ℝ)) ^ 3)⁻¹)) :=
          ENNReal.tsum_le_tsum fun m =>
            (pairMeas_right_event_le SL hC₂ (hSt_m m)).trans (ENNReal.ofReal_le_ofReal (hSt_term m))
      _ = ENNReal.ofReal ((M_sq * Real.sqrt C₂ / Real.sqrt C_B) * S_int) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum_int.mul_left _),
            tsum_mul_left]
      _ ≤ ENNReal.ofReal (ε / 8) := ENNReal.ofReal_le_ofReal hcoeff_le
  let Dbad (m : ℕ) : Set (LiftState Torus × ℝ) :=
    { p | ∃ i : ℕ, 2 ^ (n₀ + m) ≤ i ∧ i + 2 ^ (n₀ + m) ≤ pairLag (SL.H p.1) p.2 ∧
      SL.H p.1 (i : ℤ) - p.2 ≤ ((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (4 / 5 : ℝ) }
  have hE4 : pairMeas SL (⋃ m : ℕ, Dbad m) ≤ ENNReal.ofReal (ε / 4) := by
    calc pairMeas SL (⋃ m : ℕ, Dbad m)
        ≤ ∑' m : ℕ, pairMeas SL (Dbad m) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))) :=
          ENNReal.tsum_le_tsum fun m => pairMeas_depth_block_bad_le SL Nat.one_le_two_pow
      _ = ENNReal.ofReal (∑' m : ℕ, ((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (hsum_dyad.comp_injective (add_right_injective n₀))).symm
      _ ≤ ENNReal.ofReal (ε / 4) := ENNReal.ofReal_le_ofReal hdyad_tail
  have hcov : { p : LiftState Torus × ℝ | 2 ≤ pairLag (SL.H p.1) p.2 } ∩
      { p | ¬ (|p.2| ≤ C_B ∧ |p.2 - SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ)| ≤ C_B ∧
        (∀ t : ℤ, (F.sec k).stepBound (p.1.1 t) ≤
          C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B) ∧
        (∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 →
          ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
            SL.H p.1 (i : ℤ) - p.2)) } ⊆
      { p | p.1 ∈ H1_set } ∪ { p | (toRightEnd SL p).1 ∈ Hm1_set } ∪
        (⋃ m : ℤ, { p | p.1 ∈ St m }) ∪ (⋃ m : ℤ, { p | (toRightEnd SL p).1 ∈ St m }) ∪
        (⋃ m : ℕ, Dbad m) := by
    intro p ⟨hlag, hnot⟩
    by_contra hnone
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hnone
    obtain ⟨⟨⟨⟨h1, h2⟩, h3L⟩, h3R⟩, h4⟩ := hnone
    have hp := isFinitePair_pairLag hlag
    have hrev := (isFinitePair_iff_rev_reroot SL _ p.1 p.2).mp hp
    have hu_le : |p.2| ≤ C_B := by
      rw [abs_of_pos hp.2.1]; exact le_trans (hp.2.2.2 1 (by omega) hlag).le (not_lt.mp h1)
    have hr_le : |p.2 - SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ)| ≤ C_B := by
      rw [abs_of_pos (sub_pos.mpr hp.2.2.1)]
      exact le_trans (hrev.2.2.2 1 (by omega) hrev.1).le (not_lt.mp h2)
    apply hnot; refine ⟨hu_le, hr_le, fun t => ?_, fun i hi => ?_⟩
    · let j := pairLag (SL.H p.1) p.2
      have hpow : ∀ n : ℕ, (2 + (n : ℝ)) ^ (6 : ℕ) ≤ (2 + (n : ℝ)) ^ C_B := fun n => by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num; linarith)
      by_cases hle : t.natAbs ≤ (t - (j : ℤ)).natAbs
      · rw [min_eq_left (by exact_mod_cast hle : (t.natAbs : ℝ) ≤ ((t - (j : ℤ)).natAbs : ℝ))]
        exact (not_lt.mp (h3L t)).trans (mul_le_mul_of_nonneg_left (hpow t.natAbs) hCB_pos.le)
      · rw [min_eq_right (by exact_mod_cast le_of_not_ge hle : ((t - (j : ℤ)).natAbs : ℝ) ≤ (t.natAbs : ℝ))]
        have htr : (F.sec k).stepBound ((toRightEnd SL p).1.1 (t - (j : ℤ))) ≤
            C_B * (2 + ((t - (j : ℤ)).natAbs : ℝ)) ^ (6 : ℕ) := not_lt.mp (h3R (t - (j : ℤ)))
        dsimp only [toRightEnd, reroot, liftShiftZ] at htr
        rw [sub_add_cancel] at htr
        exact htr.trans (mul_le_mul_of_nonneg_left (hpow (t - (j : ℤ)).natAbs) hCB_pos.le)
    · let j := pairLag (SL.H p.1) p.2
      let d := min i (j - i)
      have hd_cast : min (i : ℝ) ((pairLag (SL.H p.1) p.2 : ℝ) - (i : ℝ)) = (d : ℝ) := by
        dsimp only [d, j]; rw [Nat.cast_min, Nat.cast_sub hi]
      rw [hd_cast]
      by_cases hd0 : d = 0
      · rw [hd0, Nat.cast_zero, Real.zero_rpow (by norm_num), zero_div, zero_sub]
        rcases min_eq_iff.mp hd0 with ⟨rfl, _⟩ | ⟨hji, _⟩
        · rw [Nat.cast_zero, SL.H_zero, zero_sub]; linarith [(abs_le.mp hu_le).2]
        · have hij : i = j := by omega
          rw [hij]; linarith [(abs_le.mp hr_le).2]
      · have hi_int : 0 < i ∧ i < j := ⟨by omega, by omega⟩
        have hpos_Δ : 0 < SL.H p.1 (i : ℤ) - p.2 := sub_pos.mpr (hp.2.2.2 i hi_int.1 hi_int.2)
        by_cases hd_lt : d < 2 ^ n₀
        · have hd_rpow : (d : ℝ) ^ (4 / 5 : ℝ) ≤ (d : ℝ) := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
            exact (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
          have hle0 : (d : ℝ) ^ (4 / 5 : ℝ) / C_B - C_B ≤ 0 := by
            have hdle : (d : ℝ) ≤ C_B := (by exact_mod_cast hd_lt.le : (d : ℝ) ≤ (2 ^ n₀ : ℕ)).trans hCB_2n
            have : (d : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ 1 := (div_le_one hCB_pos).mpr (hd_rpow.trans hdle)
            linarith
          linarith
        · push Not at hd_lt
          have hex : ∃ m : ℕ, d < 2 ^ (n₀ + (m + 1)) := by
            obtain ⟨N, hN⟩ := exists_nat_gt d
            refine ⟨N, lt_of_lt_of_le hN ?_⟩
            calc N ≤ 2 ^ N := Nat.lt_two_pow_self.le
              _ ≤ 2 ^ (n₀ + (N + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
          classical
          let m := Nat.find hex
          have hhi : d < 2 ^ (n₀ + m + 1) := by simpa [Nat.add_assoc] using Nat.find_spec hex
          have hlo : 2 ^ (n₀ + m) ≤ d := by
            cases hm : m with
            | zero => simpa using hd_lt
            | succ m' =>
              have hlt' : m' < Nat.find hex := by change m' < m; rw [hm]; exact Nat.lt_succ_self m'
              exact not_lt.mp (Nat.find_min hex hlt')
          have hnot_bad := h4 m
          simp only [Dbad, mem_ofPred_eq, not_exists, not_and, not_le] at hnot_bad
          have hgt := hnot_bad i (hlo.trans (min_le_left _ _))
            (by have := hlo.trans (min_le_right i (j - i)); omega)
          have h2q : (d : ℝ) ≤ 2 * ((2 ^ (n₀ + m) : ℕ) : ℝ) := by
            exact_mod_cast (show d ≤ 2 * 2 ^ (n₀ + m) by
              have : 2 ^ (n₀ + m + 1) = 2 * 2 ^ (n₀ + m) := by ring
              omega)
          have hratio : (d : ℝ) ^ (4 / 5 : ℝ) / C_B ≤ ((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (4 / 5 : ℝ) := by
            have h1 : (d : ℝ) ^ (4 / 5 : ℝ) ≤ 2 * ((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (4 / 5 : ℝ) := by
              calc (d : ℝ) ^ (4 / 5 : ℝ)
                  ≤ (2 * ((2 ^ (n₀ + m) : ℕ) : ℝ)) ^ (4 / 5 : ℝ) :=
                    Real.rpow_le_rpow (Nat.cast_nonneg _) h2q (by norm_num)
                _ = (2 : ℝ) ^ (4 / 5 : ℝ) * ((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (4 / 5 : ℝ) :=
                    Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
                _ ≤ 2 * ((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (4 / 5 : ℝ) :=
                    mul_le_mul_of_nonneg_right
                      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq
                        (Real.rpow_one 2)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            rw [div_le_iff₀ hCB_pos]
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ (n₀ + m))) (4 / 5 : ℝ)]
          linarith
  have hres : pairMeas SL { p | ¬ (|p.2| ≤ C_B ∧ |p.2 - SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ)| ≤ C_B ∧
      (∀ t : ℤ, (F.sec k).stepBound (p.1.1 t) ≤
        C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B) ∧
      (∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 →
        ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
          SL.H p.1 (i : ℤ) - p.2)) } ≤
      pairMeas SL ({ p | p.1 ∈ H1_set } ∪ { p | (toRightEnd SL p).1 ∈ Hm1_set } ∪
        (⋃ m : ℤ, { p | p.1 ∈ St m }) ∪ (⋃ m : ℤ, { p | (toRightEnd SL p).1 ∈ St m }) ∪
        (⋃ m : ℕ, Dbad m)) := by
    rw [pairMeas, Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL)),
      Measure.restrict_apply' (measurableSet_le measurable_const (measurable_pairLag SL))]
    refine measure_mono fun p ⟨h1, h2⟩ => ⟨hcov ⟨h2, h1⟩, h2⟩
  have hsum_eps : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 8) +
      ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 4) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact hres.trans (((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hE1 hE2)) hE3L)) hE3R)) hE4)).trans_eq hsum_eps)

/-- Uniform stage-independent tightness of end overshoots, polynomial step bounds, and the `(4/5)`
depth lower bound on `pairMeas SL` (`R04` item 2, `R12` eq. (7)). -/
theorem pairMeas_tight_bounds {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hC₂ : 0 < C₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_B : ℝ, 6 ≤ C_B ∧
      ∀ (k : ℝ), SectionStageData h_mult b C F M₀ M_area C₁ C₂ k →
        ∀ (SL : SectionStationaryLift h_mult b C F C₂ k),
        pairMeas SL { p | ¬ (|p.2| ≤ C_B ∧
          |p.2 - SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ)| ≤ C_B ∧
          (∀ t : ℤ, (F.sec k).stepBound (p.1.1 t) ≤
            C_B * (2 + (min t.natAbs (t - (pairLag (SL.H p.1) p.2 : ℤ)).natAbs : ℝ)) ^ C_B) ∧
          (∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 →
            ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤
              SL.H p.1 (i : ℤ) - p.2)) } ≤ ENNReal.ofReal ε := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 5 : ℝ))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr_pow : ∀ n : ℕ, ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) = r ^ n := fun n => by
    dsimp only [r]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hsum_dyad : Summable fun n : ℕ => ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).congr fun n => (hr_pow n).symm
  have htend_tail : Tendsto (fun n : ℕ => r ^ n * (1 - r)⁻¹) atTop (𝓝 (0 * (1 - r)⁻¹)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).mul_const _
  rw [zero_mul] at htend_tail
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp htend_tail (ε / 4) (by linarith))
  have hdyad_tail : ∑' m : ℕ, ((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤ ε / 4 := by
    have h1 := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr_nn _)
      (inv_nonneg.mpr (sub_pos.mpr hr_lt1).le))] at h1
    have hts : (∑' m : ℕ, ((2 ^ (n₀ + m) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))) = r ^ n₀ * (1 - r)⁻¹ := by
      simp_rw [hr_pow, pow_add, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
    linarith
  have hsum_nat : Summable fun n : ℕ => (((2 + (n : ℝ)) ^ 3)⁻¹) := by
    have h1 : Summable fun n : ℕ => ((n : ℝ) ^ (3 : ℕ))⁻¹ := by
      have h0 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)
      exact h0.congr fun n => by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (h1.comp_injective (add_left_injective 2)).congr fun n => by
      dsimp only [Function.comp_apply]; push_cast; rw [add_comm]
  have hsum_int : Summable fun t : ℤ => (((2 + (t.natAbs : ℝ)) ^ 3)⁻¹) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨hsum_nat.congr fun n => by simp only [Int.natAbs_natCast],
       hsum_nat.congr fun n => by simp only [Int.natAbs_neg, Int.natAbs_natCast]⟩
  set C_B : ℝ := max (max 6 ((2 ^ n₀ : ℕ) : ℝ))
    (max (4 * (4 + 24 * C₂) / ε)
      ((8 * Real.sqrt (4 + 24 * C₂) * Real.sqrt C₂ * (∑' t : ℤ, (((2 + (t.natAbs : ℝ)) ^ 3)⁻¹)) / ε) ^ 2 + 1))
  exact ⟨C_B, (le_max_left 6 _).trans (le_max_left _ _), fun _ SD SL =>
    pairMeas_tight_bounds_at hC₂ hε n₀ hsum_dyad hdyad_tail hsum_int
      ((le_max_left 6 _).trans (le_max_left _ _))
      ((le_max_right 6 _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) SD SL⟩

end SmallParameterStandardMap.TwoPeak.R18
