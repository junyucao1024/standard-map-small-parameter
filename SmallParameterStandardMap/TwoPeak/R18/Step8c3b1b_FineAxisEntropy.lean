module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c3a2_AxisEntBounds
public import SmallParameterStandardMap.TwoPeak.R18.Step8c3a3_AxisCondEnt
public import SmallParameterStandardMap.TwoPeak.R18.Step8c3b1a_ValleyMultiplicity

@[expose] public section

/-!
# `R18` Step 8c3b1b: Signed-Axis Area Dominance & `R14` Part 1 Fine-Axis Entropy Theorem (`R14` L28–34, L58–103)

1. `signedAxisCoord`, `sheetRectMeas`, `sheetRectMeas_total_le_two`, and
   `map_signedAxisCoord_le_sheetRectMeas`: pushforward of any `μ ≤ SL.ν` restricted to a sheet
   `sh : Bool` under the signed coordinate axis `s : Fin 4` is dominated by the integer-endpoint
   planar rectangle measure `sheetRectMeas SD s` of total mass `≤ 2`.
2. `exists_dominated_densities` and `exists_monotone_dominated_densities`: pointwise `[0, 1]`
   Radon–Nikodym densities respecting finite tag sums and decreasing envelopes.
3. `axisSubLaw`, `condFinEnt_axisSubLaw_eq_axisEnt_diff`: bridges `axisEnt` increments to
   conditional sub-cell entropy deficiency under `SL.ν` normalized on any tagged selection slice.
4. `r14_lowerPeak_entropy_bound` and `r14_higherPeak_entropy_bound`: exact quantitative `R14`
   Part 1 fine-axis conditional entropy deficiency bounds at both `Q` and `P`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Signed-Axis Coordinates & Integer-Endpoint Rectangle Area Dominance -/

/-- Signed axis coordinate pair `(y, w)` on `Torus` for sector `s : Fin 4`:
`y = unitSectorSign s * sheetActiveCoord F k s z`, `w = sheetTransCoord F k s z`. -/
def signedAxisCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (s : Fin 4) (z : Torus) : ℝ × ℝ :=
  (unitSectorSign s * sheetActiveCoord F k s z, sheetTransCoord F k s z)

lemma measurable_signedAxisCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (s : Fin 4) :
    Measurable (signedAxisCoord F k s) :=
  (measurable_const.mul (measurable_sheetActiveCoord F k s)).prodMk (measurable_sheetTransCoord F k s)

/-- Integer radius `⌈C / h_mult k + M₀⌉` bounding the energy coordinate. -/
def sheetEnergyIntRad {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (_SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) : ℤ :=
  Int.ceil (C / h_mult k + M₀)

/-- Integer rectangle endpoints `(Y_lo, Y_hi, W_lo, W_hi)` for sector `s : Fin 4`
(matching `unitSectorSign`: `s = 0` is `+energy`, `s = 1` is `-energy`, `s = 2` is `-phase`, `s = 3` is `+phase`). -/
def sheetRectYLo {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) : ℤ :=
  if s = 0 ∨ s = 1 then -sheetEnergyIntRad SD else if s = 3 then 0 else -1

def sheetRectYHi {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) : ℤ :=
  if s = 0 ∨ s = 1 then sheetEnergyIntRad SD else if s = 3 then 1 else 0

def sheetRectWLo {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) : ℤ :=
  if s = 0 ∨ s = 1 then 0 else -sheetEnergyIntRad SD

def sheetRectWHi {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) : ℤ :=
  if s = 0 ∨ s = 1 then 1 else sheetEnergyIntRad SD

/-- Planar area reference measure on the integer-endpoint rectangle for sector `s : Fin 4`. -/
def sheetRectMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) : Measure (ℝ × ℝ) :=
  rectAreaMeas (sheetRectYLo SD s) (sheetRectYHi SD s) (sheetRectWLo SD s) (sheetRectWHi SD s)
    (sheetAreaCoeff SD)

lemma sheetRectMeas_total_le_two {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) :
    (sheetRectMeas SD s univ).toReal ≤ 2 := by
  have hc := sheetAreaCoeff_bounds SD
  have hRw_nn : 0 ≤ C / h_mult k + M₀ := add_nonneg (div_nonneg SD.hC_pos.le SD.hh_pos.le) SD.hM₀_nn
  set R_int : ℤ := sheetEnergyIntRad SD
  have hR_ge : C / h_mult k + M₀ ≤ (R_int : ℝ) := Int.le_ceil _
  have hR_lt : (R_int : ℝ) < C / h_mult k + M₀ + 1 := Int.ceil_lt_add_one _
  have hR_nn : (0 : ℝ) ≤ (R_int : ℝ) := hRw_nn.trans hR_ge
  have hsmall : M₀ + 2 ≤ C / (12 * h_mult k) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) SD.hh_pos)]
    linarith [SD.hh_small_chart]
  have hprod_le : sheetAreaCoeff SD * (2 * (R_int : ℝ)) ≤ 2 := by
    have h1 : sheetAreaCoeff SD * (C / h_mult k + M₀ + 1) ≤ 13 / 24 := by
      calc sheetAreaCoeff SD * (C / h_mult k + M₀ + 1)
          ≤ (h_mult k / (2 * C)) * (C / h_mult k + C / (12 * h_mult k)) :=
            mul_le_mul hc.2 (by linarith) (by linarith) (div_nonneg SD.hh_pos.le (by linarith [SD.hC_pos]))
        _ = 13 / 24 := by have := SD.hC_pos; have := SD.hh_pos; field_simp; ring
    nlinarith [hc.1]
  unfold sheetRectMeas rectAreaMeas
  rw [Measure.smul_apply, smul_eq_mul, show (univ : Set (ℝ × ℝ)) = univ ×ˢ univ by ext; simp,
    Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Real.volume_Ico, Real.volume_Ico]
  have hvol_eq : ((sheetRectYHi SD s : ℝ) - (sheetRectYLo SD s : ℝ)) *
      ((sheetRectWHi SD s : ℝ) - (sheetRectWLo SD s : ℝ)) = 2 * (R_int : ℝ) := by
    fin_cases s <;>
      simp only [sheetRectYLo, sheetRectYHi, sheetRectWLo, sheetRectWHi, R_int] <;>
      norm_num <;> ring
  have hR_nn_int : (0 : ℤ) ≤ sheetEnergyIntRad SD := by exact_mod_cast hR_nn
  have hnn1 : 0 ≤ (sheetRectYHi SD s : ℝ) - (sheetRectYLo SD s : ℝ) := by
    fin_cases s <;> simp only [sheetRectYLo, sheetRectYHi] <;> norm_num <;> linarith
  have hnn2 : 0 ≤ (sheetRectWHi SD s : ℝ) - (sheetRectWLo SD s : ℝ) := by
    fin_cases s <;> simp only [sheetRectWLo, sheetRectWHi] <;> norm_num <;> linarith
  rw [← ENNReal.ofReal_mul hnn1, hvol_eq, ← ENNReal.ofReal_mul hc.1.le,
    ENNReal.toReal_ofReal (mul_nonneg hc.1.le (by linarith))]
  exact hprod_le

/-- Base-point rectangular area dominance (`R14` L13): for any `μ ≤ SL.ν`, sheet `sh : Bool`,
and signed coordinate axis `s : Fin 4`, the pushforward of `μ` restricted to sheet `sh` under
`x ↦ signedAxisCoord F k s (x.1 0)` is bounded above by `sheetRectMeas SD s`. -/
theorem map_signedAxisCoord_le_sheetRectMeas {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {μ : Measure (LiftState Torus)} (hμ_le : μ ≤ SL.ν) (sh : Bool) (s : Fin 4) :
    Measure.map (fun x : LiftState Torus => signedAxisCoord F k s (x.1 0))
      (μ.restrict { x | (F.sec k).sheet (x.1 0) = sh }) ≤ sheetRectMeas SD s := by
  have hm0 : Measurable fun x : LiftState Torus => x.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
  have hsh_m : MeasurableSet { z : Torus | (F.sec k).sheet z = sh } :=
    (F.sec k).measurable_sheet (measurableSet_singleton sh)
  have hm_c0 : Measurable fun x : LiftState Torus => signedAxisCoord F k s (x.1 0) :=
    (measurable_signedAxisCoord F k s).comp hm0
  have hstep1 : Measure.map (fun x : LiftState Torus => signedAxisCoord F k s (x.1 0))
      (μ.restrict { x | (F.sec k).sheet (x.1 0) = sh }) ≤
      Measure.map (signedAxisCoord F k s) ((F.sec k).prob.restrict { z | (F.sec k).sheet z = sh }) := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply hm_c0 hA,
      Measure.map_apply (measurable_signedAxisCoord F k s) hA,
      Measure.restrict_apply (hm_c0 hA),
      Measure.restrict_apply ((measurable_signedAxisCoord F k s) hA), ← SL.marg_zero,
      Measure.map_apply hm0 (((measurable_signedAxisCoord F k s) hA).inter hsh_m)]
    exact hμ_le _
  refine hstep1.trans (Measure.le_iff.mpr fun A hA => ?_)
  rw [Measure.map_apply (measurable_signedAxisCoord F k s) hA,
    Measure.restrict_apply ((measurable_signedAxisCoord F k s) hA)]
  have hprob : IsProbabilityMeasure (F.sec k).prob := isProbabilityMeasure_sec_prob (F.sec k)
  have hcar : (F.sec k).prob (F.sec k).carrier = 1 := by
    dsimp only [ReturnSection.prob]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (F.sec k).measurable_carrier, inter_self]
    have hlt : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
    exact ENNReal.inv_mul_cancel (F.sec k).area_pos.ne' hlt.ne
  have hae : ∀ᵐ z ∂(F.sec k).prob, z ∈ F.goodCarrier k ∧ z ∈ (F.sec k).carrier :=
    (ae_goodCarrier_of_prob_one F SD.prob_goodCarrier).and (by
      rw [ae_iff]
      have hadd := measure_add_measure_compl (μ := (F.sec k).prob) (F.sec k).measurable_carrier
      rw [hcar, measure_univ] at hadd
      have h1 : (1 : ℝ≥0∞) + (F.sec k).prob (F.sec k).carrierᶜ = 1 + 0 := by rw [add_zero]; exact hadd
      simpa only [compl_def, mem_ofPred_eq] using (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1)
  let E : Set Torus := signedAxisCoord F k s ⁻¹' A ∩ F.goodCarrier k ∩ (F.sec k).carrier
  have hE_m : MeasurableSet E :=
    (((measurable_signedAxisCoord F k s) hA).inter (F.measurable_goodCarrier k)).inter (F.sec k).measurable_carrier
  have hE_sub : E ⊆ (F.sec k).carrier := fun _ h => h.2
  have hcongr : (F.sec k).prob (signedAxisCoord F k s ⁻¹' A ∩ { z | (F.sec k).sheet z = sh }) =
      (F.sec k).prob (E ∩ { z | (F.sec k).sheet z = sh }) :=
    measure_congr (hae.mono fun z ⟨h1, h2⟩ => ⟨fun ⟨hA', hsh'⟩ => ⟨⟨⟨hA', h1⟩, h2⟩, hsh'⟩,
      fun ⟨⟨⟨hA', _⟩, _⟩, hsh'⟩ => ⟨hA', hsh'⟩⟩)
  rw [hcongr]
  set R_w := C / h_mult k + M₀
  have hRw_lt : R_w < 2 * C / h_mult k := by
    have h1 : M₀ < C / h_mult k := by
      rw [lt_div_iff₀ SD.hh_pos]; linarith [SD.hh_small_chart, SD.hh_pos, SD.hC_pos]
    have h2 : 2 * C / h_mult k = C / h_mult k + C / h_mult k := by ring
    dsimp only [R_w]; linarith
  have hprob_E : (F.sec k).prob (E ∩ { z | (F.sec k).sheet z = sh }) =
      ENNReal.ofReal (sheetAreaCoeff SD) *
        volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < R_w ∧ SD.emb sh p ∈ E } := by
    dsimp only [ReturnSection.prob]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hE_m.inter hsh_m),
      show E ∩ { z | (F.sec k).sheet z = sh } ∩ (F.sec k).carrier = E ∩ { z | (F.sec k).sheet z = sh } by
        ext z; exact ⟨fun h => h.1, fun h => ⟨h, hE_sub h.1⟩⟩,
      SD.area_chart E hE_m hE_sub sh, ← mul_assoc]
    congr 1
    have hlt : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
    have hA_pos : 0 < (SmallParameterStandardMap.area (F.sec k).carrier).toReal :=
      ENNReal.toReal_pos (F.sec k).area_pos.ne' hlt.ne
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_inv_of_pos hA_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hA_pos.le), inv_mul_eq_div]
    rfl
  rw [hprob_E]
  unfold sheetRectMeas rectAreaMeas
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  set R_int : ℤ := sheetEnergyIntRad SD
  have hR_ge : R_w ≤ (R_int : ℝ) := Int.le_ceil _
  have hsub_p : { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < R_w ∧ SD.emb sh p ∈ E } ⊆
      { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-(R_int : ℝ)) (R_int : ℝ) ∧
        (unitSectorSign s * (if s = 0 ∨ s = 1 then p.2 else p.1),
          if s = 0 ∨ s = 1 then p.1 else p.2) ∈ A } := fun p ⟨hp1, hp2, hmem⟩ => by
    have hgood : SD.emb sh p ∈ F.goodCarrier k := hmem.1.2
    obtain ⟨hE_lt, hemb_eq⟩ := SD.emb_good (SD.emb sh p) hgood
    have hsh_eq : (sh, p) = ((F.sec k).sheet (SD.emb sh p),
        (F.phaseLift k (SD.emb sh p), (F.sec k).energy (SD.emb sh p))) :=
      SD.emb_inj ⟨hp1, hp2.trans hRw_lt⟩ ⟨F.phaseLift_mem k _, hE_lt.trans hRw_lt⟩ hemb_eq.symm
    have h1 : p.1 = F.phaseLift k (SD.emb sh p) := congrArg (Prod.fst ∘ Prod.snd) hsh_eq
    have h2 : p.2 = (F.sec k).energy (SD.emb sh p) := congrArg (Prod.snd ∘ Prod.snd) hsh_eq
    refine ⟨hp1, ⟨by linarith [(abs_lt.mp hp2).1], by linarith [(abs_lt.mp hp2).2]⟩, ?_⟩
    have hA_mem : signedAxisCoord F k s (SD.emb sh p) ∈ A := hmem.1.1
    dsimp only [signedAxisCoord, sheetActiveCoord, sheetTransCoord] at hA_mem
    rwa [h1, h2]
  refine (measure_mono hsub_p).trans ?_
  have hvol_eq : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  have hrect_eq : ((volume.restrict (Ico (sheetRectYLo SD s : ℝ) (sheetRectYHi SD s : ℝ))).prod
      (volume.restrict (Ico (sheetRectWLo SD s : ℝ) (sheetRectWHi SD s : ℝ)))) A =
      volume (A ∩ (Ico (sheetRectYLo SD s : ℝ) (sheetRectYHi SD s : ℝ) ×ˢ
        Ico (sheetRectWLo SD s : ℝ) (sheetRectWHi SD s : ℝ))) := by
    rw [Measure.prod_restrict, ← hvol_eq, Measure.restrict_apply hA]
  rw [hrect_eq]
  fin_cases s
  · -- `s = 0`: `(p.2, p.1)`
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := Measure.measurePreserving_swap
    rw [← hmp.measure_preimage (hA.inter (measurableSet_Ico.prod measurableSet_Ico)).nullMeasurableSet]
    refine measure_mono fun p ⟨hp1, hp2, hpA⟩ => ?_
    simp only [unitSectorSign, Fin.mk_zero, true_or, ↓reduceIte, one_mul,
      sheetRectYLo, sheetRectYHi, sheetRectWLo, sheetRectWHi, Int.cast_neg, Int.cast_zero, Int.cast_one] at hpA ⊢
    exact ⟨hpA, ⟨hp2.1.le, hp2.2⟩, hp1⟩
  · -- `s = 1`: `(-p.2, p.1)`
    let φ : ℝ × ℝ → ℝ × ℝ := fun p => (-p.2, p.1)
    have hmp : MeasurePreserving φ volume volume :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)).comp
        Measure.measurePreserving_swap
    rw [← hmp.measure_preimage (hA.inter (measurableSet_Ico.prod measurableSet_Ico)).nullMeasurableSet]
    refine measure_mono fun p ⟨hp1, hp2, hpA⟩ => ?_
    simp only [unitSectorSign, Fin.mk_one, or_true, ↓reduceIte, neg_one_mul,
      sheetRectYLo, sheetRectYHi, sheetRectWLo, sheetRectWHi, Int.cast_neg, Int.cast_zero, Int.cast_one,
      mem_preimage, mem_inter_iff, mem_prod, mem_Ico, φ] at hpA ⊢
    exact ⟨hpA, ⟨by linarith [hp2.2], by linarith [hp2.1]⟩, hp1⟩
  · -- `s = 2`: `(-p.1, p.2)` (`volume {0} = 0` bridges `Ioc (-1) 0` and `Ico (-1) 0`)
    let φ : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2)
    have hmp : MeasurePreserving φ volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
    have hIoc_eq : volume (A ∩ (Ioc (-1 : ℝ) 0 ×ˢ Ico (-(R_int : ℝ)) (R_int : ℝ))) =
        volume (A ∩ (Ico (-1 : ℝ) 0 ×ˢ Ico (-(R_int : ℝ)) (R_int : ℝ))) := by
      have hsym : (A ∩ (Ioc (-1 : ℝ) 0 ×ˢ Ico (-(R_int : ℝ)) (R_int : ℝ))) =ᵐ[volume]
          (A ∩ (Ico (-1 : ℝ) 0 ×ˢ Ico (-(R_int : ℝ)) (R_int : ℝ))) := by
        have hnull : volume (({(-1 : ℝ), 0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
          rw [hvol_eq, Measure.prod_prod]
          have h0 : volume ({(-1 : ℝ), 0} : Set ℝ) = 0 := by
            rw [show ({(-1 : ℝ), 0} : Set ℝ) = {-1} ∪ {0} by ext x; simp [Set.mem_insert_iff]; tauto,
              measure_union_null (by simp) (by simp)]
          rw [h0, zero_mul]
        have hae' : ∀ᵐ p : ℝ × ℝ ∂volume, p ∉ ({(-1 : ℝ), 0} : Set ℝ) ×ˢ (univ : Set ℝ) := by
          rw [ae_iff]; convert hnull using 2; ext p; simp; tauto
        filter_upwards [hae'] with p hp
        have hp1 : p.1 ≠ -1 ∧ p.1 ≠ 0 := by
          constructor <;> intro h <;> exact hp ⟨by simp [h], mem_univ _⟩
        exact ⟨fun ⟨h1, ⟨h2a, h2b⟩, h3⟩ => ⟨h1, ⟨h2a.le, lt_of_le_of_ne h2b hp1.2⟩, h3⟩,
          fun ⟨h1, ⟨h2a, h2b⟩, h3⟩ => ⟨h1, ⟨lt_of_le_of_ne h2a hp1.1.symm, h2b.le⟩, h3⟩⟩
      exact measure_congr hsym
    have hno : ¬((⟨2, by omega⟩ : Fin 4) = 0 ∨ (⟨2, by omega⟩ : Fin 4) = 1) := by decide
    have hne3 : ¬((⟨2, by omega⟩ : Fin 4) = 3) := by decide
    simp only [sheetRectYLo, sheetRectYHi, sheetRectWLo, sheetRectWHi, hno, hne3, ↓reduceIte,
      Int.cast_neg, Int.cast_zero, Int.cast_one]
    rw [← hIoc_eq, ← hmp.measure_preimage (hA.inter (measurableSet_Ioc.prod measurableSet_Ico)).nullMeasurableSet]
    refine measure_mono fun p ⟨hp1, hp2, hpA⟩ => ?_
    have hsign2 : unitSectorSign (⟨2, by omega⟩ : Fin 4) = -1 := rfl
    simp only [hsign2, neg_one_mul, mem_preimage, mem_inter_iff,
      mem_prod, mem_Ioc, mem_Ico, φ] at hpA ⊢
    exact ⟨hpA, ⟨by linarith [hp1.2], by linarith [hp1.1]⟩, ⟨hp2.1.le, hp2.2⟩⟩
  · -- `s = 3`: `(p.1, p.2)`
    have hno : ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
    have hsign3 : unitSectorSign (3 : Fin 4) = 1 := rfl
    refine measure_mono fun p ⟨hp1, hp2, hpA⟩ => ?_
    change (unitSectorSign (3 : Fin 4) * (if (3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1 then p.2 else p.1),
      if (3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1 then p.1 else p.2) ∈ A at hpA
    change p ∈ A ∩ (Ico (sheetRectYLo SD 3 : ℝ) (sheetRectYHi SD 3 : ℝ) ×ˢ
      Ico (sheetRectWLo SD 3 : ℝ) (sheetRectWHi SD 3 : ℝ))
    simp only [hsign3, hno, ↓reduceIte, one_mul,
      sheetRectYLo, sheetRectYHi, sheetRectWLo, sheetRectWHi, Int.cast_neg, Int.cast_zero, Int.cast_one,
      mem_inter_iff, mem_prod, mem_Ico] at hpA ⊢
    exact ⟨hpA, hp1, ⟨hp2.1.le, hp2.2⟩⟩

/-! ## 2. Pointwise `[0, 1]` Monotone Radon–Nikodym Densities -/

/-- Pointwise `[0, 1]` measurable Radon–Nikodym densities for a finite family of measures
summing to at most a finite reference measure `lam`. -/
lemma exists_dominated_densities {α : Type*} [DecidableEq α]
    {lam : Measure (ℝ × ℝ)} [IsFiniteMeasure lam] (Θ : Finset α)
    (ν : α → Measure (ℝ × ℝ)) (hsum_le : ∑ θ ∈ Θ, ν θ ≤ lam) :
    ∃ g : α → ℝ × ℝ → ℝ,
      (∀ θ ∈ Θ, Measurable (g θ)) ∧
      (∀ θ ∈ Θ, ∀ p, 0 ≤ g θ p) ∧
      (∀ p, ∑ θ ∈ Θ, g θ p ≤ 1) ∧
      (∀ θ ∈ Θ, lam.withDensity (fun p => ENNReal.ofReal (g θ p)) = ν θ) := by
  have hν_le : ∀ θ ∈ Θ, ν θ ≤ lam := fun θ hθ =>
    (Finset.single_le_sum (f := ν) (fun _ _ => Measure.zero_le _) hθ).trans hsum_le
  have hν_fin : ∀ θ ∈ Θ, IsFiniteMeasure (ν θ) := fun θ hθ =>
    ⟨lt_of_le_of_lt (hν_le θ hθ univ) (measure_lt_top lam univ)⟩
  have hν_ac : ∀ θ ∈ Θ, ν θ ≪ lam := fun θ hθ => Measure.absolutelyContinuous_of_le (hν_le θ hθ)
  have hlt_top : ∀ θ ∈ Θ, ∀ᵐ p ∂lam, (ν θ).rnDeriv lam p < ⊤ := fun θ hθ => by
    have := hν_fin θ hθ; exact Measure.rnDeriv_lt_top (ν θ) lam
  have hsum_ac : (∑ θ ∈ Θ, ν θ) ≪ lam := Measure.absolutelyContinuous_of_le hsum_le
  have hsum_fin : IsFiniteMeasure (∑ θ ∈ Θ, ν θ) :=
    ⟨lt_of_le_of_lt (hsum_le univ) (measure_lt_top lam univ)⟩
  have hsum_rn : (∑ θ ∈ Θ, ν θ).rnDeriv lam ≤ᵐ[lam] 1 :=
    Measure.rnDeriv_le_one_of_le hsum_le
  have hsum_add : (∑ θ ∈ Θ, ν θ).rnDeriv lam =ᵐ[lam] fun p => ∑ θ ∈ Θ, (ν θ).rnDeriv lam p := by
    have hwd : lam.withDensity (fun p => ∑ θ ∈ Θ, (ν θ).rnDeriv lam p) = ∑ θ ∈ Θ, ν θ := by
      ext s hs
      rw [withDensity_apply _ hs, lintegral_finsetSum _ fun θ _ => Measure.measurable_rnDeriv (ν θ) lam,
        FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have := hν_fin θ hθ
      rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq (ν θ) lam (hν_ac θ hθ)]
    have h1 := Measure.rnDeriv_withDensity lam
      (Finset.measurable_sum Θ fun θ _ => Measure.measurable_rnDeriv (ν θ) lam)
    rwa [hwd] at h1
  let g₀ : α → ℝ × ℝ → ℝ := fun θ p => ((ν θ).rnDeriv lam p).toReal
  have hg₀_m : ∀ θ, Measurable (g₀ θ) := fun θ =>
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv (ν θ) lam)
  let E : Set (ℝ × ℝ) := { p | ∑ θ ∈ Θ, g₀ θ p ≤ 1 }
  have hE_m : MeasurableSet E :=
    measurableSet_le (Finset.measurable_sum Θ fun θ _ => hg₀_m θ) measurable_const
  have hE_ae : ∀ᵐ p ∂lam, p ∈ E := by
    have hall_lt : ∀ᵐ p ∂lam, ∀ θ ∈ Θ, (ν θ).rnDeriv lam p < ⊤ :=
      (ae_ball_iff Θ.countable_toSet).mpr hlt_top
    filter_upwards [hsum_rn, hsum_add, hall_lt] with p hle hadd hlt
    have h1 : ∑ θ ∈ Θ, (ν θ).rnDeriv lam p ≤ 1 := hadd ▸ hle
    have htoR := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rw [ENNReal.toReal_sum (fun θ hθ => (hlt θ hθ).ne), ENNReal.toReal_one] at htoR
    exact htoR
  let g : α → ℝ × ℝ → ℝ := fun θ p => if p ∈ E then g₀ θ p else 0
  refine ⟨g, fun θ _ => Measurable.ite hE_m (hg₀_m θ) measurable_const,
    fun θ _ p => by dsimp only [g]; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl,
    fun p => by
      by_cases hp : p ∈ E
      · simp only [g, hp, ↓reduceIte]; exact hp
      · simp only [g, hp, ↓reduceIte, Finset.sum_const_zero]; exact zero_le_one,
    fun θ hθ => ?_⟩
  have := hν_fin θ hθ
  have hae_eq : (fun p => ENNReal.ofReal (g θ p)) =ᵐ[lam] (ν θ).rnDeriv lam := by
    filter_upwards [hE_ae, hlt_top θ hθ] with p hp hlt
    simp only [g, g₀, hp, ↓reduceIte, ENNReal.ofReal_toReal hlt.ne]
  rw [withDensity_congr_ae hae_eq, Measure.withDensity_rnDeriv_eq (ν θ) lam (hν_ac θ hθ)]

private lemma rnDeriv_mono_of_le {α : Type*} [MeasurableSpace α] {μ₁ μ₂ lam : Measure α}
    [IsFiniteMeasure lam] (h12 : μ₁ ≤ μ₂) (h2 : μ₂ ≤ lam) :
    μ₁.rnDeriv lam ≤ᵐ[lam] μ₂.rnDeriv lam := by
  have _h1 : IsFiniteMeasure μ₁ := ⟨lt_of_le_of_lt ((h12.trans h2) univ) (measure_lt_top lam univ)⟩
  have _h2 : IsFiniteMeasure μ₂ := ⟨lt_of_le_of_lt (h2 univ) (measure_lt_top lam univ)⟩
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ₁ lam) fun s _ _ => ?_
  rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (h12.trans h2)),
    Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h2)]
  exact h12 s

/-- Pointwise `[0, 1]` decreasing measurable densities `f j` and dominated tag densities `g j θ`
for a decreasing sequence `μ (j + 1) ≤ μ j ≤ lam` and `∑ θ ∈ Θ, ν j θ ≤ μ j`. -/
lemma exists_monotone_dominated_densities {α : Type*} [DecidableEq α]
    {lam : Measure (ℝ × ℝ)} [IsFiniteMeasure lam] (Θ : Finset α)
    (μ : ℕ → Measure (ℝ × ℝ)) (hμ_le : μ 0 ≤ lam) (hμ_anti : ∀ j, μ (j + 1) ≤ μ j)
    (ν : ℕ → α → Measure (ℝ × ℝ)) (hν_sum : ∀ j, ∑ θ ∈ Θ, ν j θ ≤ μ j) :
    ∃ (f : ℕ → ℝ × ℝ → ℝ) (g : ℕ → α → ℝ × ℝ → ℝ),
      (∀ j, Measurable (f j)) ∧
      (∀ j p, 0 ≤ f j p) ∧ (∀ j p, f j p ≤ 1) ∧ (∀ j p, f (j + 1) p ≤ f j p) ∧
      (∀ j, lam.withDensity (fun p => ENNReal.ofReal (f j p)) = μ j) ∧
      (∀ j, ∀ θ ∈ Θ, Measurable (g j θ)) ∧
      (∀ j, ∀ θ ∈ Θ, ∀ p, 0 ≤ g j θ p) ∧
      (∀ j p, ∑ θ ∈ Θ, g j θ p ≤ f j p) ∧
      (∀ j, ∀ θ ∈ Θ, lam.withDensity (fun p => ENNReal.ofReal (g j θ p)) = ν j θ) := by
  classical
  have hμ_le_lam : ∀ j, μ j ≤ lam := fun j => by
    induction j with
    | zero => exact hμ_le
    | succ j ih => exact (hμ_anti j).trans ih
  have hμ_fin : ∀ j, IsFiniteMeasure (μ j) := fun j =>
    ⟨lt_of_le_of_lt (hμ_le_lam j univ) (measure_lt_top lam univ)⟩
  have hμ_ac : ∀ j, μ j ≪ lam := fun j => Measure.absolutelyContinuous_of_le (hμ_le_lam j)
  have hν_le_lam : ∀ j, ∀ θ ∈ Θ, ν j θ ≤ lam := fun j θ hθ =>
    ((Finset.single_le_sum (f := ν j) (fun _ _ => Measure.zero_le _) hθ).trans (hν_sum j)).trans (hμ_le_lam j)
  have hν_fin : ∀ j, ∀ θ ∈ Θ, IsFiniteMeasure (ν j θ) := fun j θ hθ =>
    ⟨lt_of_le_of_lt (hν_le_lam j θ hθ univ) (measure_lt_top lam univ)⟩
  have hν_ac : ∀ j, ∀ θ ∈ Θ, ν j θ ≪ lam := fun j θ hθ => Measure.absolutelyContinuous_of_le (hν_le_lam j θ hθ)
  let f₀ : ℕ → ℝ × ℝ → ℝ := fun j p => ((μ j).rnDeriv lam p).toReal
  let g₀ : ℕ → α → ℝ × ℝ → ℝ := fun j θ p => ((ν j θ).rnDeriv lam p).toReal
  have hf₀_m : ∀ j, Measurable (f₀ j) := fun j =>
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv (μ j) lam)
  have hg₀_m : ∀ j θ, Measurable (g₀ j θ) := fun j θ =>
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv (ν j θ) lam)
  have hEj_ae : ∀ j : ℕ, ∀ᵐ p ∂lam, f₀ j p ≤ 1 ∧ f₀ (j + 1) p ≤ f₀ j p ∧ ∑ θ ∈ Θ, g₀ j θ p ≤ f₀ j p := fun j => by
    have := hμ_fin j; have := hμ_fin (j + 1)
    have hle1 : (μ j).rnDeriv lam ≤ᵐ[lam] 1 := Measure.rnDeriv_le_one_of_le (hμ_le_lam j)
    have hanti : (μ (j + 1)).rnDeriv lam ≤ᵐ[lam] (μ j).rnDeriv lam := rnDeriv_mono_of_le (hμ_anti j) (hμ_le_lam j)
    have hsum_fin : IsFiniteMeasure (∑ θ ∈ Θ, ν j θ) :=
      ⟨lt_of_le_of_lt ((hν_sum j).trans (hμ_le_lam j) univ) (measure_lt_top lam univ)⟩
    have hsum_le : (∑ θ ∈ Θ, ν j θ).rnDeriv lam ≤ᵐ[lam] (μ j).rnDeriv lam := rnDeriv_mono_of_le (hν_sum j) (hμ_le_lam j)
    have hsum_add : (∑ θ ∈ Θ, ν j θ).rnDeriv lam =ᵐ[lam] fun p => ∑ θ ∈ Θ, (ν j θ).rnDeriv lam p := by
      have hwd : lam.withDensity (fun p => ∑ θ ∈ Θ, (ν j θ).rnDeriv lam p) = ∑ θ ∈ Θ, ν j θ := by
        ext s hs
        rw [withDensity_apply _ hs, lintegral_finsetSum _ fun θ _ => Measure.measurable_rnDeriv (ν j θ) lam,
          FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        have := hν_fin j θ hθ
        rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq (ν j θ) lam (hν_ac j θ hθ)]
      have h1 := Measure.rnDeriv_withDensity lam
        (Finset.measurable_sum Θ fun θ _ => Measure.measurable_rnDeriv (ν j θ) lam)
      rwa [hwd] at h1
    have hlt_μ : ∀ᵐ p ∂lam, (μ j).rnDeriv lam p < ⊤ := Measure.rnDeriv_lt_top (μ j) lam
    have hlt_ν : ∀ᵐ p ∂lam, ∀ θ ∈ Θ, (ν j θ).rnDeriv lam p < ⊤ :=
      (ae_ball_iff Θ.countable_toSet).mpr fun θ hθ => by have := hν_fin j θ hθ; exact Measure.rnDeriv_lt_top (ν j θ) lam
    filter_upwards [hle1, hanti, hsum_le, hsum_add, hlt_μ, hlt_ν] with p h1 ha hs hadd hltμ hltν
    refine ⟨by simpa [f₀] using ENNReal.toReal_mono ENNReal.one_ne_top h1,
      ENNReal.toReal_mono hltμ.ne ha, ?_⟩
    have hsum_p : ∑ θ ∈ Θ, (ν j θ).rnDeriv lam p ≤ (μ j).rnDeriv lam p := hadd ▸ hs
    have htoR := ENNReal.toReal_mono hltμ.ne hsum_p
    rwa [ENNReal.toReal_sum (fun θ hθ => (hltν θ hθ).ne)] at htoR
  let E : Set (ℝ × ℝ) := ⋂ j : ℕ, { p | f₀ j p ≤ 1 ∧ f₀ (j + 1) p ≤ f₀ j p ∧ ∑ θ ∈ Θ, g₀ j θ p ≤ f₀ j p }
  have hE_m : MeasurableSet E := MeasurableSet.iInter fun j =>
    (measurableSet_le (hf₀_m j) measurable_const).inter
      ((measurableSet_le (hf₀_m (j + 1)) (hf₀_m j)).inter
        (measurableSet_le (Finset.measurable_sum Θ fun θ _ => hg₀_m j θ) (hf₀_m j)))
  have hE_ae : ∀ᵐ p ∂lam, p ∈ E := by
    have hall : ∀ᵐ p ∂lam, ∀ j : ℕ, f₀ j p ≤ 1 ∧ f₀ (j + 1) p ≤ f₀ j p ∧ ∑ θ ∈ Θ, g₀ j θ p ≤ f₀ j p :=
      ae_all_iff.mpr hEj_ae
    exact hall.mono fun p hp => mem_iInter.mpr hp
  let f : ℕ → ℝ × ℝ → ℝ := fun j p => if p ∈ E then f₀ j p else 0
  let g : ℕ → α → ℝ × ℝ → ℝ := fun j θ p => if p ∈ E then g₀ j θ p else 0
  refine ⟨f, g,
    fun j => Measurable.ite hE_m (hf₀_m j) measurable_const,
    fun j p => by dsimp only [f]; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl,
    fun j p => by
      by_cases hp : p ∈ E
      · simp only [f, hp, ↓reduceIte]; exact (mem_iInter.mp hp j).1
      · simp only [f, hp, ↓reduceIte]; exact zero_le_one,
    fun j p => by
      by_cases hp : p ∈ E
      · simp only [f, hp, ↓reduceIte]; exact (mem_iInter.mp hp j).2.1
      · simp only [f, hp, ↓reduceIte]; exact le_rfl,
    fun j => ?_,
    fun j θ _ => Measurable.ite hE_m (hg₀_m j θ) measurable_const,
    fun j θ _ p => by dsimp only [g]; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl,
    fun j p => by
      by_cases hp : p ∈ E
      · simp only [f, g, hp, ↓reduceIte]; exact (mem_iInter.mp hp j).2.2
      · simp only [f, g, hp, ↓reduceIte, Finset.sum_const_zero]; exact le_rfl,
    fun j θ hθ => ?_⟩
  · have := hμ_fin j
    have hae : (fun p => ENNReal.ofReal (f j p)) =ᵐ[lam] (μ j).rnDeriv lam := by
      filter_upwards [hE_ae, Measure.rnDeriv_lt_top (μ j) lam] with p hp hlt
      simp only [f, f₀, hp, ↓reduceIte, ENNReal.ofReal_toReal hlt.ne]
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq (μ j) lam (hμ_ac j)]
  · have := hν_fin j θ hθ
    have hae : (fun p => ENNReal.ofReal (g j θ p)) =ᵐ[lam] (ν j θ).rnDeriv lam := by
      filter_upwards [hE_ae, Measure.rnDeriv_lt_top (ν j θ) lam] with p hp hlt
      simp only [g, g₀, hp, ↓reduceIte, ENNReal.ofReal_toReal hlt.ne]
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq (ν j θ) lam (hν_ac j θ hθ)]

/-! ## 3. Normalized Fine-Axis Sub-Cell Law & `R14` Part 1 Master Bounds -/

/-- Normalized conditional sub-cell joint law `((dyadicFloor n y_J, w_J), dyadicFloorSub n d y_J)`
on `(ℤ × ℝ) × Fin (2 ^ d)` for a slice `S` shifted by `τ` along signed axis `s : Fin 4`. -/
def axisSubLaw {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    (τ : LiftState Torus → ℤ) (s : Fin 4) (n d : ℕ) (S : Set (LiftState Torus)) :
    Measure ((ℤ × ℝ) × Fin (2 ^ d)) :=
  let μ_norm := (SL.ν S)⁻¹ • (SL.ν.restrict S)
  Measure.map (fun x : LiftState Torus =>
    let p := signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0)
    ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1)) μ_norm

/-- Bridge lemma: when the shifted signed-axis pushforward of `SL.ν.restrict S` equals
`lam.withDensity (ofReal ∘ g)` with positive mass `M = (SL.ν S).toReal`, the weighted
sub-cell conditional entropy deficiency equals `axisEnt lam (n + d) g - axisEnt lam n g`. -/
lemma condFinEnt_axisSubLaw_eq_axisEnt_diff {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {Y_lo Y_hi W_lo W_hi : ℤ} {c_dens : ℝ} (hc : 0 < c_dens)
    {τ : LiftState Torus → ℤ} (hτ : Measurable τ) (s : Fin 4) (n d : ℕ)
    {S : Set (LiftState Torus)} (_hS : MeasurableSet S)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    (hwd : Measure.map (fun x : LiftState Torus => signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0))
      (SL.ν.restrict S) = (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens).withDensity (fun p => ENNReal.ofReal (g p)))
    (hpos : 0 < (SL.ν S).toReal) :
    (SL.ν S).toReal * ((d : ℝ) * Real.log 2 - condFinEnt (axisSubLaw SL τ s n d S)) =
      axisEnt (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) (n + d) g -
        axisEnt (rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens) n g := by
  have := SL.isProb
  set lam := rectAreaMeas Y_lo Y_hi W_lo W_hi c_dens
  have hm_sh : Measurable fun x : LiftState Torus => liftShiftZ (τ x) x := by
    intro A hA
    have heq : (fun x : LiftState Torus => liftShiftZ (τ x) x) ⁻¹' A =
        ⋃ m : ℤ, τ ⁻¹' {m} ∩ (liftShiftZ m) ⁻¹' A := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨τ x, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
    rw [heq]; exact MeasurableSet.iUnion fun m => (hτ (measurableSet_singleton m)).inter (hA.preimage (measurable_liftShiftZ m))
  have hm_coord : Measurable fun x : LiftState Torus => signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0) :=
    (measurable_signedAxisCoord F k s).comp (((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst).comp hm_sh)
  have hm_cell : Measurable fun p : ℝ × ℝ => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1) :=
    (((measurable_dyadicFloor n).comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_dyadicFloorSub n d).comp measurable_fst)
  have hint_g : Integrable g lam :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 p)]; exact hg1 p)
  have hM_eq : ∫ p, g p ∂lam = (SL.ν S).toReal := by
    have huniv := congrArg (fun μ => μ univ) hwd
    rw [Measure.map_apply hm_coord MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg0)] at huniv
    have hM_nn : 0 ≤ ∫ p, g p ∂lam := integral_nonneg hg0
    rw [← ENNReal.ofReal_toReal (measure_ne_top SL.ν S)] at huniv
    exact ((ENNReal.ofReal_eq_ofReal_iff (ENNReal.toReal_nonneg) hM_nn).mp huniv).symm
  have hM_pos : 0 < ∫ p, g p ∂lam := hM_eq ▸ hpos
  have hlaw_eq : axisSubLaw SL τ s n d S =
      Measure.map (fun p : ℝ × ℝ => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1))
        ((ENNReal.ofReal (∫ p, g p ∂lam))⁻¹ • lam.withDensity (fun p => ENNReal.ofReal (g p))) := by
    unfold axisSubLaw
    have hcomp : (fun x : LiftState Torus =>
        let p := signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0)
        ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1)) =
        (fun p : ℝ × ℝ => ((dyadicFloor n p.1, p.2), dyadicFloorSub n d p.1)) ∘
          (fun x => signedAxisCoord F k s ((liftShiftZ (τ x) x).1 0)) := rfl
    rw [Measure.map_smul, hcomp, ← Measure.map_map hm_cell hm_coord, hwd, Measure.map_smul, hM_eq,
      ENNReal.ofReal_toReal (measure_ne_top SL.ν S)]
    · exact hm_cell.aemeasurable
    · exact (hm_cell.comp hm_coord).aemeasurable
  rw [hlaw_eq, ← hM_eq]
  exact (axisEnt_diff_eq_condFinEnt hc n d hg hg0 hg1 hM_pos).symm

/-- **`R14` Part 1 Master Bound for the Lower Peak `Q` (`R14` L28–34, L66–71)**:
for any dyadic band `D_band ≥ 16`, finite tag set `Θ` (`|Θ| ≤ N_D`), measurable selection
`Sel ⊆ { 0 < b₀ < ⊤ }`, and tag map determining `(sh_Q, s_Q)` and depths `n₀ θ ≤ n₁ θ`,
the mass-weighted sub-cell conditional entropy deficiency at `Q` is bounded by
`SL.ν(Sel) * (log N_D + log D_band) + 16 / (e * D_band)`. -/
theorem r14_lowerPeak_entropy_bound {α : Type*} [DecidableEq α]
    {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D_band : ℝ} (hD : 16 ≤ D_band) (Θ : Finset α) {N_D : ℕ} (hcard : Θ.card ≤ N_D)
    {Sel : Set (LiftState Torus)} (hSel_m : MeasurableSet Sel)
    (hSel_sub : ∀ x ∈ Sel, 0 < valleySmallerRise (SL.H x) x.2.2 ∧ valleySmallerRise (SL.H x) x.2.2 < ⊤)
    (tag : LiftState Torus → α) (htag_m : ∀ θ ∈ Θ, MeasurableSet (tag ⁻¹' {θ}))
    (htag_mem : ∀ x ∈ Sel, tag x ∈ Θ)
    (sh_Q : α → Bool) (s_Q : α → Fin 4)
    (hsh_eq : ∀ θ ∈ Θ, ∀ x ∈ Sel ∩ tag ⁻¹' {θ},
      (F.sec k).sheet ((liftShiftZ (valleyQDate (SL.H x) x.2.2) x).1 0) = sh_Q θ)
    (n₀ n₁ : α → ℕ) (hn_le : ∀ θ ∈ Θ, n₀ θ ≤ n₁ θ) :
    ∑ θ ∈ Θ, (if 0 < (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal then
        (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal *
          (((n₁ θ - n₀ θ : ℕ) : ℝ) * Real.log 2 -
            condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) (s_Q θ) (n₀ θ) (n₁ θ - n₀ θ)
              (Sel ∩ tag ⁻¹' {θ})))
      else 0) ≤
      (SL.ν Sel).toReal * (Real.log (N_D : ℝ) + Real.log D_band) + 16 / (Real.exp 1 * D_band) := by
  have := SL.isProb
  let shiftQ : LiftState Torus → LiftState Torus := fun x => liftShiftZ (valleyQDate (SL.H x) x.2.2) x
  have hSel_θ_m : ∀ θ ∈ Θ, MeasurableSet (Sel ∩ tag ⁻¹' {θ}) := fun θ hθ => hSel_m.inter (htag_m θ hθ)
  -- Partition `Θ` by `(sh_Q θ, s_Q θ) ∈ Bool × Fin 4`
  let Θ_gp : Bool × Fin 4 → Finset α := fun gp => Θ.filter fun θ => sh_Q θ = gp.1 ∧ s_Q θ = gp.2
  have hgp_bound : ∀ gp : Bool × Fin 4,
      ∑ θ ∈ Θ_gp gp, (if 0 < (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal then
          (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal *
            (((n₁ θ - n₀ θ : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) (s_Q θ) (n₀ θ) (n₁ θ - n₀ θ)
                (Sel ∩ tag ⁻¹' {θ})))
        else 0) ≤
        (∑ θ ∈ Θ_gp gp, (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal) * (Real.log (N_D : ℝ) + Real.log D_band) +
          2 / (Real.exp 1 * D_band) := fun gp => by
    let lam := sheetRectMeas SD gp.2
    let ν_gp : α → Measure (ℝ × ℝ) := fun θ =>
      Measure.map (fun x : LiftState Torus => signedAxisCoord F k gp.2 ((shiftQ x).1 0))
        (SL.ν.restrict (Sel ∩ tag ⁻¹' {θ}))
    have hsum_le_lam : ∑ θ ∈ Θ_gp gp, ν_gp θ ≤ lam := by
      have hm_shQ : Measurable shiftQ := by
        intro A hA
        have heq : shiftQ ⁻¹' A = ⋃ m : ℤ, (fun x => valleyQDate (SL.H x) x.2.2) ⁻¹' {m} ∩ liftShiftZ m ⁻¹' A := by
          ext x; simp only [shiftQ, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
        rw [heq]; exact MeasurableSet.iUnion fun m =>
          (measurable_valleyQDate SL (measurableSet_singleton m)).inter (hA.preimage (measurable_liftShiftZ m))
      have hm_c0 : Measurable fun x : LiftState Torus => signedAxisCoord F k gp.2 (x.1 0) :=
        (measurable_signedAxisCoord F k gp.2).comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst)
      have hdisj : Set.PairwiseDisjoint (Θ_gp gp : Set α) (fun θ => Sel ∩ tag ⁻¹' {θ}) := by
        intro θ₁ _ θ₂ _ hne
        exact disjoint_left.mpr fun x h1 h2 => hne (h1.2.symm.trans h2.2)
      let S_gp : Set (LiftState Torus) := ⋃ θ ∈ Θ_gp gp, (Sel ∩ tag ⁻¹' {θ})
      have hS_gp_m : MeasurableSet S_gp := Finset.measurableSet_biUnion _ fun θ hθ =>
        hSel_θ_m θ (Finset.mem_filter.mp hθ).1
      have hsum_eq : ∑ θ ∈ Θ_gp gp, ν_gp θ =
          Measure.map (fun x : LiftState Torus => signedAxisCoord F k gp.2 (x.1 0))
            ((Measure.map shiftQ (SL.ν.restrict S_gp)).restrict { x | (F.sec k).sheet (x.1 0) = gp.1 }) := by
        ext A hA
        have hsh_m : MeasurableSet { x : LiftState Torus | (F.sec k).sheet (x.1 0) = gp.1 } :=
          ((F.sec k).measurable_sheet.comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst))
            (measurableSet_singleton gp.1)
        rw [FunLike.coe_sum, Finset.sum_apply,
          Measure.map_apply hm_c0 hA, Measure.restrict_apply (hm_c0 hA),
          Measure.map_apply hm_shQ ((hm_c0 hA).inter hsh_m),
          Measure.restrict_apply (hm_shQ ((hm_c0 hA).inter hsh_m))]
        have hinter_eq : shiftQ ⁻¹' ((fun x => signedAxisCoord F k gp.2 (x.1 0)) ⁻¹' A ∩
            { x | (F.sec k).sheet (x.1 0) = gp.1 }) ∩ S_gp =
            ⋃ θ ∈ Θ_gp gp, ((fun x => signedAxisCoord F k gp.2 ((shiftQ x).1 0)) ⁻¹' A ∩ (Sel ∩ tag ⁻¹' {θ})) := by
          ext x; simp only [S_gp, mem_inter_iff, mem_preimage, mem_iUnion, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hA', _⟩, θ, hθ, hxθ⟩; exact ⟨θ, hθ, hA', hxθ⟩
          · rintro ⟨θ, hθ, hA', hxθ⟩
            have hθ' := Finset.mem_filter.mp hθ
            exact ⟨⟨hA', (hsh_eq θ hθ'.1 x hxθ).trans hθ'.2.1⟩, θ, hθ, hxθ⟩
        have hm_cQ : Measurable fun x : LiftState Torus => signedAxisCoord F k gp.2 ((shiftQ x).1 0) :=
          hm_c0.comp hm_shQ
        rw [hinter_eq, measure_biUnion_finset (fun θ₁ hθ₁ θ₂ hθ₂ hne =>
            (hdisj hθ₁ hθ₂ hne).mono inter_subset_right inter_subset_right)
            (fun θ hθ => (hm_cQ hA).inter (hSel_θ_m θ (Finset.mem_filter.mp hθ).1))]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        rw [Measure.map_apply hm_cQ hA, Measure.restrict_apply (hm_cQ hA)]
      rw [hsum_eq]
      have hmapQ : Measure.map shiftQ (SL.ν.restrict S_gp) ≤ SL.ν :=
        map_shiftQ_le SL hS_gp_m fun x hx => by
          rcases mem_iUnion₂.mp hx with ⟨_, _, hxS, _⟩; exact hSel_sub x hxS
      exact map_signedAxisCoord_le_sheetRectMeas SD SL hmapQ gp.1 gp.2
    have _hlam_fin : IsFiniteMeasure lam := by dsimp only [lam, sheetRectMeas]; infer_instance
    obtain ⟨g, hg_m, hg0, hsum1, hwd⟩ := exists_dominated_densities (Θ_gp gp) ν_gp hsum_le_lam
    have hM_eq : ∀ θ ∈ Θ_gp gp, ∫ p, g θ p ∂lam = (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal := fun θ hθ => by
      have hg1 : ∀ p, g θ p ≤ 1 := fun p =>
        (Finset.single_le_sum (fun θ' hθ' => hg0 θ' hθ' p) hθ).trans (hsum1 p)
      have hint_g : Integrable (g θ) lam :=
        Integrable.of_bound (hg_m θ hθ).aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg0 θ hθ p)]; exact hg1 p)
      have huniv := congrArg (fun μ => μ univ) (hwd θ hθ)
      have hm_shQ : Measurable shiftQ := by
        intro A hA
        have heq : shiftQ ⁻¹' A = ⋃ m : ℤ, (fun x => valleyQDate (SL.H x) x.2.2) ⁻¹' {m} ∩ liftShiftZ m ⁻¹' A := by
          ext x; simp only [shiftQ, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
        rw [heq]; exact MeasurableSet.iUnion fun m =>
          (measurable_valleyQDate SL (measurableSet_singleton m)).inter (hA.preimage (measurable_liftShiftZ m))
      have hm_c : Measurable fun x : LiftState Torus => signedAxisCoord F k gp.2 ((shiftQ x).1 0) :=
        (measurable_signedAxisCoord F k gp.2).comp (((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst).comp hm_shQ)
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ (hg0 θ hθ)),
        Measure.map_apply hm_c MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
        ← ENNReal.ofReal_toReal (measure_ne_top SL.ν _)] at huniv
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hg0 θ hθ)) ENNReal.toReal_nonneg).mp huniv
    have hterm_eq : ∀ θ ∈ Θ_gp gp,
        (if 0 < (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal then
          (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal *
            (((n₁ θ - n₀ θ : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) (s_Q θ) (n₀ θ) (n₁ θ - n₀ θ)
                (Sel ∩ tag ⁻¹' {θ})))
        else 0) = axisEnt lam (n₁ θ) (g θ) - axisEnt lam (n₀ θ) (g θ) := fun θ hθ => by
      have hθ' := Finset.mem_filter.mp hθ
      have hg1 : ∀ p, g θ p ≤ 1 := fun p =>
        (Finset.single_le_sum (fun θ' hθ' => hg0 θ' hθ' p) hθ).trans (hsum1 p)
      by_cases hpos : 0 < (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal
      · simp only [hpos, ↓reduceIte, hθ'.2.2]
        have hbr := condFinEnt_axisSubLaw_eq_axisEnt_diff SL (sheetAreaCoeff_bounds SD).1
          (measurable_valleyQDate SL) gp.2 (n₀ θ) (n₁ θ - n₀ θ) (hSel_θ_m θ hθ'.1)
          (hg_m θ hθ) (hg0 θ hθ) hg1 (hwd θ hθ).symm hpos
        rwa [Nat.add_sub_of_le (hn_le θ hθ'.1)] at hbr
      · simp only [hpos, ↓reduceIte]
        have h0 : ∫ p, g θ p ∂lam = 0 := by rw [hM_eq θ hθ]; linarith [ENNReal.toReal_nonneg (a := SL.ν (Sel ∩ tag ⁻¹' {θ}))]
        have hbd1 := axisEnt_bounds (sheetAreaCoeff_bounds SD).1 two_pos (sheetRectMeas_total_le_two SD gp.2)
          (n₁ θ) (hg_m θ hθ) (hg0 θ hθ) hg1
        have hbd0 := axisEnt_bounds (sheetAreaCoeff_bounds SD).1 two_pos (sheetRectMeas_total_le_two SD gp.2)
          (n₀ θ) (hg_m θ hθ) (hg0 θ hθ) hg1
        change (∫ p, g θ p ∂lam) * Real.log ((∫ p, g θ p ∂lam) / 2) ≤ axisEnt lam (n₁ θ) (g θ) ∧
          axisEnt lam (n₁ θ) (g θ) ≤ 0 at hbd1
        change (∫ p, g θ p ∂lam) * Real.log ((∫ p, g θ p ∂lam) / 2) ≤ axisEnt lam (n₀ θ) (g θ) ∧
          axisEnt lam (n₀ θ) (g θ) ≤ 0 at hbd0
        rw [h0] at hbd1 hbd0; simp at hbd1 hbd0; linarith
    rw [Finset.sum_congr rfl hterm_eq]
    have hsumM : ∑ θ ∈ Θ_gp gp, ∫ p, g θ p ∂lam = ∑ θ ∈ Θ_gp gp, (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal :=
      Finset.sum_congr rfl hM_eq
    have hM_nn : 0 ≤ ∑ θ ∈ Θ_gp gp, (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have hzero : ∀ θ ∈ Θ_gp gp, ∫ p, g θ p ∂lam = 0 := fun θ hθ => by
        rw [hM_eq θ hθ]
        exact le_antisymm (by
          have := Finset.single_le_sum (f := fun θ' => (SL.ν (Sel ∩ tag ⁻¹' {θ'})).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) hθ
          linarith) ENNReal.toReal_nonneg
      have hterm0 : ∀ θ ∈ Θ_gp gp, axisEnt lam (n₁ θ) (g θ) - axisEnt lam (n₀ θ) (g θ) = 0 := fun θ hθ => by
        have hg1 : ∀ p, g θ p ≤ 1 := fun p =>
          (Finset.single_le_sum (fun θ' hθ' => hg0 θ' hθ' p) hθ).trans (hsum1 p)
        have hbd1 := axisEnt_bounds (sheetAreaCoeff_bounds SD).1 two_pos (sheetRectMeas_total_le_two SD gp.2)
          (n₁ θ) (hg_m θ hθ) (hg0 θ hθ) hg1
        have hbd0 := axisEnt_bounds (sheetAreaCoeff_bounds SD).1 two_pos (sheetRectMeas_total_le_two SD gp.2)
          (n₀ θ) (hg_m θ hθ) (hg0 θ hθ) hg1
        change (∫ p, g θ p ∂lam) * Real.log ((∫ p, g θ p ∂lam) / 2) ≤ axisEnt lam (n₁ θ) (g θ) ∧
          axisEnt lam (n₁ θ) (g θ) ≤ 0 at hbd1
        change (∫ p, g θ p ∂lam) * Real.log ((∫ p, g θ p ∂lam) / 2) ≤ axisEnt lam (n₀ θ) (g θ) ∧
          axisEnt lam (n₀ θ) (g θ) ≤ 0 at hbd0
        rw [hzero θ hθ] at hbd1 hbd0; simp at hbd1 hbd0; linarith
      rw [Finset.sum_eq_zero hterm0, ← hM0, zero_mul, zero_add]
      positivity
    · have hlow := axisEnt_lowerPeak_sum_le (sheetAreaCoeff_bounds SD).1 two_pos
        (by linarith : 0 < D_band) (sheetRectMeas_total_le_two SD gp.2) (Θ_gp gp)
        ((Finset.card_filter_le _ _).trans hcard) n₀ n₁
        hg_m hg0 (fun θ hθ p => (Finset.single_le_sum (fun θ' hθ' => hg0 θ' hθ' p) hθ).trans (hsum1 p))
        (by change 0 < ∑ θ ∈ Θ_gp gp, ∫ p, g θ p ∂lam; rw [hsumM]; exact hMpos)
      change ∑ θ ∈ Θ_gp gp, (axisEnt lam (n₁ θ) (g θ) - axisEnt lam (n₀ θ) (g θ)) ≤
        (∑ θ ∈ Θ_gp gp, ∫ p, g θ p ∂lam) * Real.log (N_D : ℝ) +
          (∑ θ ∈ Θ_gp gp, ∫ p, g θ p ∂lam) * Real.log D_band +
          2 / (Real.exp 1 * D_band) at hlow
      rw [hsumM] at hlow
      linarith
  -- Sum over the 8 groups `gp ∈ Bool × Fin 4`
  have hpart_Θ : ∑ gp : Bool × Fin 4, ∑ θ ∈ Θ_gp gp, (if 0 < (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal then
        (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal *
          (((n₁ θ - n₀ θ : ℕ) : ℝ) * Real.log 2 -
            condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) (s_Q θ) (n₀ θ) (n₁ θ - n₀ θ)
              (Sel ∩ tag ⁻¹' {θ})))
      else 0) =
      ∑ θ ∈ Θ, (if 0 < (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal then
        (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal *
          (((n₁ θ - n₀ θ : ℕ) : ℝ) * Real.log 2 -
            condFinEnt (axisSubLaw SL (fun x => valleyQDate (SL.H x) x.2.2) (s_Q θ) (n₀ θ) (n₁ θ - n₀ θ)
              (Sel ∩ tag ⁻¹' {θ})))
      else 0) := by
    rw [← Finset.sum_biUnion (fun g1 _ g2 _ hne => Finset.disjoint_left.mpr fun θ h1 h2 =>
      hne (Prod.ext ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)))]
    congr 1; ext θ; simp [Θ_gp]
  have hmass_sum : ∑ gp : Bool × Fin 4, ∑ θ ∈ Θ_gp gp, (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal = (SL.ν Sel).toReal := by
    rw [← Finset.sum_biUnion (fun g1 _ g2 _ hne => Finset.disjoint_left.mpr fun θ h1 h2 =>
      hne (Prod.ext ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)))]
    have hbiU : Finset.univ.biUnion Θ_gp = Θ := by ext θ; simp [Θ_gp]
    rw [hbiU, ← ENNReal.toReal_sum (fun θ _ => measure_ne_top SL.ν _),
      ← measure_biUnion_finset (f := fun θ => Sel ∩ tag ⁻¹' {θ})
        (fun θ₁ _ θ₂ _ hne => disjoint_left.mpr fun x h1 h2 => hne (h1.2.symm.trans h2.2))
        hSel_θ_m]
    congr 2; ext x; simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hx => ⟨tag x, htag_mem x hx, hx, rfl⟩⟩
  rw [← hpart_Θ]
  calc ∑ gp : Bool × Fin 4, _
      ≤ ∑ gp : Bool × Fin 4, ((∑ θ ∈ Θ_gp gp, (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal) *
          (Real.log (N_D : ℝ) + Real.log D_band) + 2 / (Real.exp 1 * D_band)) :=
        Finset.sum_le_sum fun gp _ => hgp_bound gp
    _ = (∑ gp : Bool × Fin 4, ∑ θ ∈ Θ_gp gp, (SL.ν (Sel ∩ tag ⁻¹' {θ})).toReal) *
          (Real.log (N_D : ℝ) + Real.log D_band) + 8 * (2 / (Real.exp 1 * D_band)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; norm_num
    _ = (SL.ν Sel).toReal * (Real.log (N_D : ℝ) + Real.log D_band) + 16 / (Real.exp 1 * D_band) := by
        rw [hmass_sum]; ring

/-- **`R14` Part 1 Master Bound for the Higher Peak `P` (`R14` L28–34, L73–103)**:
for any dyadic band `D_band ≥ 16`, finite tag set `Θ` (`|Θ| ≤ N_D`), finite `J`,
mod-2000 separated depth envelopes `a j ≤ n₀ j θ ≤ n₁ j θ ≤ c j`, and band-bin selections
`Sel j` (`j ∈ Ico 8 J`), the mass-weighted sub-cell conditional entropy deficiency at `P`
is bounded by `8 * (2000 * ((8 C_tot / D_band) (1 + log D_band) + C_tot / (e D_band)) + 8 C_tot / (e D_band)) + M_tot * (1 + log N_D)`. -/
theorem r14_higherPeak_entropy_bound {α : Type*} [DecidableEq α]
    {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {D_min D_band : ℝ} (hD_min : 0 ≤ D_min) (hD : 16 ≤ D_band)
    (Θ : Finset α) {N_D : ℕ} (hN_pos : 1 ≤ N_D) (hcard : Θ.card ≤ N_D)
    (J : ℕ) (a c : ℕ → ℕ) (hac : ∀ j, a j ≤ c j) (hsep : ∀ j, c j ≤ a (j + 2000))
    (n₀ n₁ : ℕ → α → ℕ) (hn_in : ∀ j θ, a j ≤ n₀ j θ ∧ n₀ j θ ≤ n₁ j θ ∧ n₁ j θ ≤ c j)
    (Sel : ℕ → Set (LiftState Torus)) (hSel : ∀ j ∈ Finset.Ico 8 J, IsR14BandSelection SL D_min D_band j (Sel j))
    (tag : LiftState Torus → α) (htag_m : ∀ θ ∈ Θ, MeasurableSet (tag ⁻¹' {θ}))
    (sh_P : α → Bool) (s_P : α → Fin 4)
    (hsh_eq : ∀ j ∈ Finset.Ico 8 J, ∀ θ ∈ Θ, ∀ x ∈ Sel j ∩ tag ⁻¹' {θ},
      (F.sec k).sheet ((liftShiftZ (valleyPDate (SL.H x) x.2.2) x).1 0) = sh_P θ) :
    let C_tot := max 2 (pairMeas SL univ).toReal
    let M_tot := ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ, (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal
    ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ, (if 0 < (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal then
        (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal *
          (((n₁ j θ - n₀ j θ : ℕ) : ℝ) * Real.log 2 -
            condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) (s_P θ) (n₀ j θ) (n₁ j θ - n₀ j θ)
              (Sel j ∩ tag ⁻¹' {θ})))
      else 0) ≤
      8 * (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
          8 * C_tot / (Real.exp 1 * D_band)) + M_tot * (1 + Real.log (N_D : ℝ)) := by
  intro C_tot M_tot
  have := SL.isProb
  have hD_pos : 0 < D_band := by linarith
  have hC_ge1 : 1 ≤ C_tot := le_trans (by norm_num) (le_max_left _ _)
  let shiftP : LiftState Torus → LiftState Torus := fun x => liftShiftZ (valleyPDate (SL.H x) x.2.2) x
  have hm_shP : Measurable shiftP := by
    intro A hA
    have heq : shiftP ⁻¹' A = ⋃ m : ℤ, (fun x => valleyPDate (SL.H x) x.2.2) ⁻¹' {m} ∩ liftShiftZ m ⁻¹' A := by
      ext x; simp only [shiftP, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
    rw [heq]; exact MeasurableSet.iUnion fun m =>
      (measurable_valleyPDate SL (measurableSet_singleton m)).inter (hA.preimage (measurable_liftShiftZ m))
  let Θ_gp : Bool × Fin 4 → Finset α := fun gp => Θ.filter fun θ => sh_P θ = gp.1 ∧ s_P θ = gp.2
  have hgp_bound : ∀ gp : Bool × Fin 4,
      ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, (if 0 < (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal then
          (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal *
            (((n₁ j θ - n₀ j θ : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) (s_P θ) (n₀ j θ) (n₁ j θ - n₀ j θ)
                (Sel j ∩ tag ⁻¹' {θ})))
        else 0) ≤
        2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
          (∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal) * (1 + Real.log (N_D : ℝ)) +
          8 * C_tot / (Real.exp 1 * D_band) := fun gp => by
    let lam := sheetRectMeas SD gp.2
    have hm_c0 : Measurable fun x : LiftState Torus => signedAxisCoord F k gp.2 (x.1 0) :=
      (measurable_signedAxisCoord F k gp.2).comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst)
    let T_env : ℕ → Set (LiftState Torus) := fun j =>
      { y | ENNReal.ofReal ((j : ℝ) * (D_band / 8)) ≤ peakPersist (SL.H y) y.2.2 }
    let μ_env : ℕ → Measure (ℝ × ℝ) := fun j =>
      Measure.map (fun x : LiftState Torus => signedAxisCoord F k gp.2 (x.1 0))
        ((SL.ν.restrict (T_env j)).restrict { x | (F.sec k).sheet (x.1 0) = gp.1 })
    let ν_gp : ℕ → α → Measure (ℝ × ℝ) := fun j θ =>
      if j ∈ Finset.Ico 8 J then
        Measure.map (fun x : LiftState Torus => signedAxisCoord F k gp.2 ((shiftP x).1 0))
          (SL.ν.restrict (Sel j ∩ tag ⁻¹' {θ}))
      else 0
    have hμ0_le : μ_env 0 ≤ lam :=
      map_signedAxisCoord_le_sheetRectMeas SD SL Measure.restrict_le_self gp.1 gp.2
    have hμ_anti : ∀ j, μ_env (j + 1) ≤ μ_env j := fun j =>
      Measure.map_mono (Measure.restrict_mono le_rfl (Measure.restrict_mono (fun y hy =>
        (ENNReal.ofReal_le_ofReal (by push_cast; nlinarith)).trans hy) le_rfl)) hm_c0
    have hν_sum_le : ∀ j, ∑ θ ∈ Θ_gp gp, ν_gp j θ ≤ μ_env j := fun j => by
      by_cases hj : j ∈ Finset.Ico 8 J
      · simp only [ν_gp, hj, ↓reduceIte]
        have hSel_θ_m : ∀ θ ∈ Θ_gp gp, MeasurableSet (Sel j ∩ tag ⁻¹' {θ}) := fun θ hθ =>
          (hSel j hj).1.inter (htag_m θ (Finset.mem_filter.mp hθ).1)
        let S_jgp : Set (LiftState Torus) := ⋃ θ ∈ Θ_gp gp, (Sel j ∩ tag ⁻¹' {θ})
        have hS_jgp_m : MeasurableSet S_jgp := Finset.measurableSet_biUnion _ hSel_θ_m
        have hS_jgp_sel : IsR14BandSelection SL D_min D_band j S_jgp :=
          ⟨hS_jgp_m, fun x hx => by rcases mem_iUnion₂.mp hx with ⟨_, _, hxS, _⟩; exact (hSel j hj).2 x hxS⟩
        have hsum_eq : ∑ θ ∈ Θ_gp gp,
            Measure.map (fun x : LiftState Torus => signedAxisCoord F k gp.2 ((shiftP x).1 0))
              (SL.ν.restrict (Sel j ∩ tag ⁻¹' {θ})) =
            Measure.map (fun x : LiftState Torus => signedAxisCoord F k gp.2 (x.1 0))
              ((Measure.map shiftP (SL.ν.restrict S_jgp)).restrict { x | (F.sec k).sheet (x.1 0) = gp.1 }) := by
          ext A hA
          have hsh_m : MeasurableSet { x : LiftState Torus | (F.sec k).sheet (x.1 0) = gp.1 } :=
            ((F.sec k).measurable_sheet.comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst))
              (measurableSet_singleton gp.1)
          rw [FunLike.coe_sum, Finset.sum_apply,
            Measure.map_apply hm_c0 hA, Measure.restrict_apply (hm_c0 hA),
            Measure.map_apply hm_shP ((hm_c0 hA).inter hsh_m),
            Measure.restrict_apply (hm_shP ((hm_c0 hA).inter hsh_m))]
          have hinter_eq : shiftP ⁻¹' ((fun x => signedAxisCoord F k gp.2 (x.1 0)) ⁻¹' A ∩
              { x | (F.sec k).sheet (x.1 0) = gp.1 }) ∩ S_jgp =
              ⋃ θ ∈ Θ_gp gp, ((fun x => signedAxisCoord F k gp.2 ((shiftP x).1 0)) ⁻¹' A ∩ (Sel j ∩ tag ⁻¹' {θ})) := by
            ext x; simp only [S_jgp, mem_inter_iff, mem_preimage, mem_iUnion, mem_ofPred_eq]
            constructor
            · rintro ⟨⟨hA', _⟩, θ, hθ, hxθ⟩; exact ⟨θ, hθ, hA', hxθ⟩
            · rintro ⟨θ, hθ, hA', hxθ⟩
              have hθ' := Finset.mem_filter.mp hθ
              exact ⟨⟨hA', (hsh_eq j hj θ hθ'.1 x hxθ).trans hθ'.2.1⟩, θ, hθ, hxθ⟩
          have hm_cP : Measurable fun x : LiftState Torus => signedAxisCoord F k gp.2 ((shiftP x).1 0) :=
            hm_c0.comp hm_shP
          rw [hinter_eq, measure_biUnion_finset
              (f := fun θ => (fun x => signedAxisCoord F k gp.2 ((shiftP x).1 0)) ⁻¹' A ∩ (Sel j ∩ tag ⁻¹' {θ}))
              (fun θ₁ _ θ₂ _ hne =>
              disjoint_left.mpr fun x h1 h2 => hne (h1.2.2.symm.trans h2.2.2))
              (fun θ hθ => (hm_cP hA).inter (hSel_θ_m θ hθ))]
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Measure.map_apply hm_cP hA, Measure.restrict_apply (hm_cP hA)]
        rw [hsum_eq]
        exact Measure.map_mono (Measure.restrict_mono le_rfl (map_shiftP_band_j_le SL hD_min hD_pos hS_jgp_sel)) hm_c0
      · simp only [ν_gp, hj, ↓reduceIte, Finset.sum_const_zero]; exact Measure.zero_le _
    have _hlam_fin : IsFiniteMeasure lam := by dsimp only [lam, sheetRectMeas]; infer_instance
    obtain ⟨f, g, hf_m, hf0, hf1, hf_anti, hf_wd, hg_m, hg0, hg_sum, hg_wd⟩ :=
      exists_monotone_dominated_densities (Θ_gp gp) μ_env hμ0_le hμ_anti ν_gp hν_sum_le
    have hF_sum : ∑ j ∈ Finset.Ico 8 J, ∫ p, f j p ∂lam ≤ 8 * C_tot / D_band := by
      have hterm_le : ∀ j ∈ Finset.Ico 8 J, ∫ p, f j p ∂lam ≤ (SL.ν (T_env j)).toReal := fun j _ => by
        have hint_f : Integrable (f j) lam :=
          Integrable.of_bound (hf_m j).aestronglyMeasurable 1 (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf0 j p)]; exact hf1 j p)
        have huniv := congrArg (fun μ => μ univ) (hf_wd j)
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ (hf0 j)),
          Measure.map_apply hm_c0 MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at huniv
        have hsh_m : MeasurableSet { x : LiftState Torus | (F.sec k).sheet (x.1 0) = gp.1 } :=
          ((F.sec k).measurable_sheet.comp ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst))
            (measurableSet_singleton gp.1)
        have hle : (SL.ν.restrict (T_env j)) { x | (F.sec k).sheet (x.1 0) = gp.1 } ≤ SL.ν (T_env j) := by
          rw [Measure.restrict_apply hsh_m]
          exact measure_mono inter_subset_right
        have htoR := ENNReal.toReal_mono (measure_ne_top SL.ν _) (huniv ▸ hle)
        rwa [ENNReal.toReal_ofReal (integral_nonneg (hf0 j))] at htoR
      calc ∑ j ∈ Finset.Ico 8 J, ∫ p, f j p ∂lam
          ≤ ∑ j ∈ Finset.Ico 8 J, (SL.ν (T_env j)).toReal := Finset.sum_le_sum hterm_le
        _ ≤ (pairMeas SL univ).toReal / (D_band / 8) := sum_peakPersist_tail_le SL (by linarith) J
        _ = 8 * (pairMeas SL univ).toReal / D_band := by ring
        _ ≤ 8 * C_tot / D_band := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hD_pos.le
    have hM_eq : ∀ j ∈ Finset.Ico 8 J, ∀ θ ∈ Θ_gp gp,
        ∫ p, g j θ p ∂lam = (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal := fun j hj θ hθ => by
      have hg1 : ∀ p, g j θ p ≤ 1 := fun p =>
        ((Finset.single_le_sum (fun θ' hθ' => hg0 j θ' hθ' p) hθ).trans (hg_sum j p)).trans (hf1 j p)
      have hint_g : Integrable (g j θ) lam :=
        Integrable.of_bound (hg_m j θ hθ).aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg0 j θ hθ p)]; exact hg1 p)
      have huniv := congrArg (fun μ => μ univ) (hg_wd j θ hθ)
      simp only [ν_gp, hj, ↓reduceIte] at huniv
      have hm_cP : Measurable fun x : LiftState Torus => signedAxisCoord F k gp.2 ((shiftP x).1 0) :=
        hm_c0.comp hm_shP
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ (hg0 j θ hθ)),
        Measure.map_apply hm_cP MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
        ← ENNReal.ofReal_toReal (measure_ne_top SL.ν _)] at huniv
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hg0 j θ hθ)) ENNReal.toReal_nonneg).mp huniv
    have hterm_eq : ∀ j ∈ Finset.Ico 8 J, ∀ θ ∈ Θ_gp gp,
        (if 0 < (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal then
          (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal *
            (((n₁ j θ - n₀ j θ : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) (s_P θ) (n₀ j θ) (n₁ j θ - n₀ j θ)
                (Sel j ∩ tag ⁻¹' {θ})))
        else 0) = axisEnt lam (n₁ j θ) (g j θ) - axisEnt lam (n₀ j θ) (g j θ) := fun j hj θ hθ => by
      have hθ' := Finset.mem_filter.mp hθ
      have hg1 : ∀ p, g j θ p ≤ 1 := fun p =>
        ((Finset.single_le_sum (fun θ' hθ' => hg0 j θ' hθ' p) hθ).trans (hg_sum j p)).trans (hf1 j p)
      by_cases hpos : 0 < (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal
      · simp only [hpos, ↓reduceIte, hθ'.2.2]
        have hwd_j := hg_wd j θ hθ; simp only [ν_gp, hj, ↓reduceIte] at hwd_j
        have hbr := condFinEnt_axisSubLaw_eq_axisEnt_diff SL (sheetAreaCoeff_bounds SD).1
          (measurable_valleyPDate SL) gp.2 (n₀ j θ) (n₁ j θ - n₀ j θ)
          ((hSel j hj).1.inter (htag_m θ hθ'.1)) (hg_m j θ hθ) (hg0 j θ hθ) hg1 hwd_j.symm hpos
        rwa [Nat.add_sub_of_le (hn_in j θ).2.1] at hbr
      · simp only [hpos, ↓reduceIte]
        have h0 : ∫ p, g j θ p ∂lam = 0 := by
          rw [hM_eq j hj θ hθ]; linarith [ENNReal.toReal_nonneg (a := SL.ν (Sel j ∩ tag ⁻¹' {θ}))]
        have hbd1 := axisEnt_bounds (sheetAreaCoeff_bounds SD).1 two_pos (sheetRectMeas_total_le_two SD gp.2)
          (n₁ j θ) (hg_m j θ hθ) (hg0 j θ hθ) hg1
        have hbd0 := axisEnt_bounds (sheetAreaCoeff_bounds SD).1 two_pos (sheetRectMeas_total_le_two SD gp.2)
          (n₀ j θ) (hg_m j θ hθ) (hg0 j θ hθ) hg1
        change (∫ p, g j θ p ∂lam) * Real.log ((∫ p, g j θ p ∂lam) / 2) ≤ axisEnt lam (n₁ j θ) (g j θ) ∧
          axisEnt lam (n₁ j θ) (g j θ) ≤ 0 at hbd1
        change (∫ p, g j θ p ∂lam) * Real.log ((∫ p, g j θ p ∂lam) / 2) ≤ axisEnt lam (n₀ j θ) (g j θ) ∧
          axisEnt lam (n₀ j θ) (g j θ) ≤ 0 at hbd0
        rw [h0] at hbd1 hbd0; simp at hbd1 hbd0; linarith
    have hsum_eq : ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, (if 0 < (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal then
          (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal *
            (((n₁ j θ - n₀ j θ : ℕ) : ℝ) * Real.log 2 -
              condFinEnt (axisSubLaw SL (fun x => valleyPDate (SL.H x) x.2.2) (s_P θ) (n₀ j θ) (n₁ j θ - n₀ j θ)
                (Sel j ∩ tag ⁻¹' {θ})))
        else 0) =
        ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, (axisEnt lam (n₁ j θ) (g j θ) - axisEnt lam (n₀ j θ) (g j θ)) :=
      Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun θ hθ => hterm_eq j hj θ hθ
    rw [hsum_eq]
    have hhi := axisEnt_higherPeak_sum_le (sheetAreaCoeff_bounds SD).1 hC_ge1 hD
      ((sheetRectMeas_total_le_two SD gp.2).trans (le_max_left _ _))
      (Θ_gp gp) hN_pos ((Finset.card_filter_le _ _).trans hcard) J a c hac hsep n₀ n₁ hn_in
      hf_m hf0 hf1 hf_anti hF_sum hg_m hg0 hg_sum
    change ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, (axisEnt lam (n₁ j θ) (g j θ) - axisEnt lam (n₀ j θ) (g j θ)) ≤
      2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
        (∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, ∫ p, g j θ p ∂lam) * (1 + Real.log (N_D : ℝ)) +
        8 * C_tot / (Real.exp 1 * D_band) at hhi
    have hsumM : ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, ∫ p, g j θ p ∂lam =
        ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal :=
      Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun θ hθ => hM_eq j hj θ hθ
    rwa [hsumM] at hhi
  -- Sum over the 8 groups `gp ∈ Bool × Fin 4`
  have hpart_gp : ∀ (F_term : ℕ → α → ℝ),
      ∑ gp : Bool × Fin 4, ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, F_term j θ =
        ∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ, F_term j θ := fun F_term => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_biUnion (fun g1 _ g2 _ hne => Finset.disjoint_left.mpr fun θ h1 h2 =>
      hne (Prod.ext ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)))]
    congr 1; ext θ; simp [Θ_gp]
  rw [← hpart_gp]
  calc ∑ gp : Bool × Fin 4, _
      ≤ ∑ gp : Bool × Fin 4, (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
          (∑ j ∈ Finset.Ico 8 J, ∑ θ ∈ Θ_gp gp, (SL.ν (Sel j ∩ tag ⁻¹' {θ})).toReal) * (1 + Real.log (N_D : ℝ)) +
          8 * C_tot / (Real.exp 1 * D_band)) := Finset.sum_le_sum fun gp _ => hgp_bound gp
    _ = 8 * (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
          8 * C_tot / (Real.exp 1 * D_band)) + M_tot * (1 + Real.log (N_D : ℝ)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, hpart_gp]
        dsimp only [M_tot]; ring

end

end SmallParameterStandardMap.TwoPeak.R18
