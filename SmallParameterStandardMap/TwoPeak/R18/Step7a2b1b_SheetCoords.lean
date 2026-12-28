module

public import SmallParameterStandardMap.TwoPeak.R18.Step7a2b1a_UnitTags
public import SmallParameterStandardMap.TwoPeak.R18.Step5f_SectionLift

@[expose] public section

/-!
# `R18` Step 7a2b1b: Sheet Coordinates & Uniform Rectangular Area Dominance (`R05` L65)

Defines the sector-adapted transverse and active sheet coordinates `(sheetTransCoord, sheetActiveCoord)`,
the normalized area coefficient `sheetAreaCoeff SD ≤ h_mult k / (2 * C)`, and the finite fiber
reference measure `sheetFibMeas SD s` (`V_tot ≤ 9`), proving:
- `sheetCoord_disp_eq`: exact 2D displacement reconstruction along `unitSectorAxis s` when
  transverse coordinates match,
- `prob_prod_Ico_map_sheetCoord_le`: pushforward of `(F.sec k).prob × Unif[0, 1)` under
  `(z, θ) ↦ ((sheet z, θ, trans z), active z)` is bounded above by `(sheetFibMeas SD s).prod volume`
  and supported on `|active| ≤ sheetActiveRad SD s`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-- Transverse coordinate of `z : Torus` adapted to sector `s : Fin 4`. -/
noncomputable def sheetTransCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (s : Fin 4) (z : Torus) : ℝ :=
  if s = 0 ∨ s = 1 then F.phaseLift k z else (F.sec k).energy z

/-- Active coordinate of `z : Torus` adapted to sector `s : Fin 4`. -/
noncomputable def sheetActiveCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (s : Fin 4) (z : Torus) : ℝ :=
  if s = 0 ∨ s = 1 then (F.sec k).energy z else F.phaseLift k z

lemma measurable_sheetTransCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (s : Fin 4) :
    Measurable (sheetTransCoord F k s) := by
  unfold sheetTransCoord; split_ifs
  · exact F.measurable_phaseLift k
  · exact (F.sec k).measurable_energy

lemma measurable_sheetActiveCoord {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (s : Fin 4) :
    Measurable (sheetActiveCoord F k s) := by
  unfold sheetActiveCoord; split_ifs
  · exact (F.sec k).measurable_energy
  · exact F.measurable_phaseLift k

/-- Exact 2D displacement reconstruction when transverse coordinates match in sector `s`. -/
lemma sheetCoord_disp_eq {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (s : Fin 4) {z z' : Torus}
    (htrans : sheetTransCoord F k s z' = sheetTransCoord F k s z) :
    (F.phaseLift k z' - F.phaseLift k z, (F.sec k).energy z' - (F.sec k).energy z) =
      (unitSectorSign s * (sheetActiveCoord F k s z' - sheetActiveCoord F k s z)) • unitSectorAxis s := by
  fin_cases s
  · dsimp only [sheetTransCoord, sheetActiveCoord, unitSectorSign, unitSectorAxis] at htrans ⊢
    simp only [Fin.mk_zero, true_or, ↓reduceIte, Prod.smul_mk, smul_eq_mul] at htrans ⊢
    exact Prod.ext (by linarith) (by ring)
  · dsimp only [sheetTransCoord, sheetActiveCoord, unitSectorSign, unitSectorAxis] at htrans ⊢
    simp only [Fin.mk_one, or_true, ↓reduceIte, Prod.smul_mk, smul_eq_mul] at htrans ⊢
    exact Prod.ext (by linarith) (by ring)
  · have hno : ¬((⟨2, by omega⟩ : Fin 4) = 0 ∨ (⟨2, by omega⟩ : Fin 4) = 1) := by decide
    dsimp only [sheetTransCoord, sheetActiveCoord, unitSectorSign, unitSectorAxis] at htrans ⊢
    simp only [hno, ↓reduceIte, Prod.smul_mk, smul_eq_mul] at htrans ⊢
    exact Prod.ext (by ring) (by linarith)
  · have hno : ¬((⟨3, by omega⟩ : Fin 4) = 0 ∨ (⟨3, by omega⟩ : Fin 4) = 1) := by decide
    dsimp only [sheetTransCoord, sheetActiveCoord, unitSectorSign, unitSectorAxis] at htrans ⊢
    simp only [hno, ↓reduceIte, Prod.smul_mk, smul_eq_mul] at htrans ⊢
    exact Prod.ext (by ring) (by linarith)

/-- Normalized chart-area coefficient `c_k = (aScale k * h_mult k * b k / (4π²)) / area(carrier)`. -/
noncomputable def sheetAreaCoeff {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (_SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) : ℝ :=
  (aScale k * h_mult k * b k / (4 * Real.pi ^ 2)) / (SmallParameterStandardMap.area (F.sec k).carrier).toReal

lemma sheetAreaCoeff_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) :
    0 < sheetAreaCoeff SD ∧ sheetAreaCoeff SD ≤ h_mult k / (2 * C) := by
  set c₀ := aScale k * h_mult k * b k / (4 * Real.pi ^ 2)
  have hc₀_pos : 0 < c₀ := by
    have := SD.ha_pos; have := SD.hh_pos; have := SD.hb_pos; positivity
  have hlt_top : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
  have hA_pos : 0 < (SmallParameterStandardMap.area (F.sec k).carrier).toReal :=
    ENNReal.toReal_pos (F.sec k).area_pos.ne' hlt_top.ne
  refine ⟨div_pos hc₀_pos hA_pos, ?_⟩
  have htot : -M_area ≤ (SmallParameterStandardMap.area (F.sec k).carrier).toReal / c₀ - 4 * C / h_mult k :=
    (abs_le.mp SD.area_total).1
  have hM_le : M_area ≤ 2 * C / h_mult k := (le_div_iff₀' SD.hh_pos).mpr SD.hh_small_area
  have h42 : 4 * C / h_mult k - 2 * C / h_mult k = 2 * C / h_mult k := by ring
  have hge : 2 * C / h_mult k ≤ (SmallParameterStandardMap.area (F.sec k).carrier).toReal / c₀ := by linarith
  have hC_pos := SD.hC_pos
  have hh_pos := SD.hh_pos
  have hmul : 2 * C / h_mult k * c₀ ≤ (SmallParameterStandardMap.area (F.sec k).carrier).toReal := by
    have := mul_le_mul_of_nonneg_right hge hc₀_pos.le
    rwa [div_mul_cancel₀ _ hc₀_pos.ne'] at this
  rw [sheetAreaCoeff, div_le_div_iff₀ hA_pos (by positivity)]
  have hmul' := mul_le_mul_of_nonneg_left hmul hh_pos.le
  have hsimp : h_mult k * (2 * C / h_mult k * c₀) = c₀ * (2 * C) := by field_simp [hh_pos.ne']
  linarith

/-- Active-coordinate support radius `R_s` in sector `s`. -/
noncomputable def sheetActiveRad {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (_SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) : ℝ :=
  if s = 0 ∨ s = 1 then C / h_mult k + M₀ else 1

/-- Finite fiber measure on `Bool × ℝ × ℝ` (`(sheet, θ, transCoord)`) adapted to sector `s`. -/
noncomputable def sheetFibMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) :
    Measure (Bool × ℝ × ℝ) :=
  let R_w := C / h_mult k + M₀
  let μ_tr : Measure ℝ := if s = 0 ∨ s = 1 then volume.restrict (Ico (0 : ℝ) 1) else volume.restrict (Ioo (-R_w) R_w)
  (ENNReal.ofReal (sheetAreaCoeff SD) • (Measure.count : Measure Bool)).prod
    ((volume.restrict (Ico (0 : ℝ) 1)).prod μ_tr)

lemma isFiniteMeasure_sheetFibMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) :
    IsFiniteMeasure (sheetFibMeas SD s) := by
  dsimp only [sheetFibMeas]
  have : IsFiniteMeasure (ENNReal.ofReal (sheetAreaCoeff SD) • (Measure.count : Measure Bool)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
          Fintype.card_bool]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)⟩
  have h2 : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (if s = 0 ∨ s = 1 then volume.restrict (Ico (0 : ℝ) 1)
      else volume.restrict (Ioo (-(C / h_mult k + M₀)) (C / h_mult k + M₀))) := by
    split_ifs
    · exact h2
    · exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact inferInstance

lemma sheetFibMeas_enlarged_vol_le {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) :
    0 ≤ sheetActiveRad SD s ∧
    (sheetFibMeas SD s univ).toReal * (2 * sheetActiveRad SD s + 2) ≤ 9 := by
  have hc := sheetAreaCoeff_bounds SD
  have hRw_nn : 0 ≤ C / h_mult k + M₀ := add_nonneg (div_nonneg SD.hC_pos.le SD.hh_pos.le) SD.hM₀_nn
  have hsmall : M₀ + 2 ≤ C / (12 * h_mult k) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) SD.hh_pos)]
    linarith [SD.hh_small_chart]
  have hprod_bound : sheetAreaCoeff SD * (C / h_mult k + M₀ + 1) ≤ 13 / 24 := by
    calc sheetAreaCoeff SD * (C / h_mult k + M₀ + 1)
        ≤ (h_mult k / (2 * C)) * (C / h_mult k + C / (12 * h_mult k)) :=
          mul_le_mul hc.2 (by linarith) (by linarith) (div_nonneg SD.hh_pos.le (by linarith [SD.hC_pos]))
      _ = 13 / 24 := by have := SD.hC_pos; have := SD.hh_pos; field_simp; ring
  have hcnt : (ENNReal.ofReal (sheetAreaCoeff SD) • (Measure.count : Measure Bool)) univ =
      ENNReal.ofReal (2 * sheetAreaCoeff SD) := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num), mul_comm]; norm_num
  have hI01 : (volume.restrict (Ico (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
  have hI01_fin : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [hI01]; exact ENNReal.one_lt_top⟩
  have hμtr_fin : IsFiniteMeasure (if s = 0 ∨ s = 1 then volume.restrict (Ico (0 : ℝ) 1)
      else volume.restrict (Ioo (-(C / h_mult k + M₀)) (C / h_mult k + M₀))) := by
    split_ifs
    · exact hI01_fin
    · exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  dsimp only [sheetFibMeas, sheetActiveRad]
  rw [show (univ : Set (Bool × ℝ × ℝ)) = univ ×ˢ (univ ×ˢ univ) by ext; simp,
    Measure.prod_prod, Measure.prod_prod, hcnt, hI01, one_mul]
  split_ifs
  · refine ⟨hRw_nn, ?_⟩
    rw [hI01, mul_one, ENNReal.toReal_ofReal (by linarith [hc.1])]
    nlinarith
  · refine ⟨zero_le_one, ?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioo,
      show (C / h_mult k + M₀) - -(C / h_mult k + M₀) = 2 * (C / h_mult k + M₀) by ring,
      ← ENNReal.ofReal_mul (by linarith [hc.1]), ENNReal.toReal_ofReal (by nlinarith [hc.1, hRw_nn])]
    nlinarith [hc.1]

/-- Pushforward of `(F.sec k).prob × Unif[0, 1)` under `(z, θ) ↦ ((sheet z, θ, trans z), active z)`
is bounded above by `(sheetFibMeas SD s).prod volume` and supported on `|active| ≤ R_s`. -/
lemma prob_prod_Ico_map_sheetCoord_le {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4) :
    let π_s : Torus × ℝ → (Bool × ℝ × ℝ) × ℝ := fun p =>
      (((F.sec k).sheet p.1, p.2, sheetTransCoord F k s p.1), sheetActiveCoord F k s p.1)
    let ν_s := (sheetFibMeas SD s).prod (volume : Measure ℝ)
    Measure.map π_s ((F.sec k).prob.prod (volume.restrict (Ico (0 : ℝ) 1))) ≤ ν_s ∧
    Measure.map π_s ((F.sec k).prob.prod (volume.restrict (Ico (0 : ℝ) 1)))
      { p | sheetActiveRad SD s < |p.2| } = 0 := by
  intro π_s ν_s
  have hprob : IsProbabilityMeasure (F.sec k).prob := isProbabilityMeasure_sec_prob (F.sec k)
  have hI01_fin : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hπ_m : Measurable π_s :=
    (((F.sec k).measurable_sheet.comp measurable_fst).prodMk
      (measurable_snd.prodMk ((measurable_sheetTransCoord F k s).comp measurable_fst))).prodMk
      ((measurable_sheetActiveCoord F k s).comp measurable_fst)
  set R_w := C / h_mult k + M₀
  have hRw_lt : R_w < 2 * C / h_mult k := by
    have h1 : M₀ < C / h_mult k := by
      rw [lt_div_iff₀ SD.hh_pos]; linarith [SD.hh_small_chart, SD.hh_pos, SD.hC_pos]
    have h2 : 2 * C / h_mult k = C / h_mult k + C / h_mult k := by ring
    dsimp only [R_w]; linarith
  let coord0 : Torus → Bool × ℝ × ℝ := fun z =>
    ((F.sec k).sheet z, sheetTransCoord F k s z, sheetActiveCoord F k s z)
  have hcoord0_m : Measurable coord0 :=
    (F.sec k).measurable_sheet.prodMk ((measurable_sheetTransCoord F k s).prodMk (measurable_sheetActiveCoord F k s))
  let μ_tr : Measure ℝ := if s = 0 ∨ s = 1 then volume.restrict (Ico (0 : ℝ) 1) else volume.restrict (Ioo (-R_w) R_w)
  have hμtr_fin : IsFiniteMeasure μ_tr := by
    dsimp only [μ_tr]; split_ifs
    · exact hI01_fin
    · exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let μ_base : Measure (Bool × ℝ × ℝ) :=
    (ENNReal.ofReal (sheetAreaCoeff SD) • (Measure.count : Measure Bool)).prod (μ_tr.prod (volume : Measure ℝ))
  have hbase_le : ∀ B : Set (Bool × ℝ × ℝ), MeasurableSet B →
      (F.sec k).prob (coord0 ⁻¹' B) ≤ μ_base B := fun B hB => by
    have hgc : (F.sec k).prob (F.goodCarrier k) = 1 := SD.prob_goodCarrier
    have hcar : (F.sec k).prob (F.sec k).carrier = 1 := by
      dsimp only [ReturnSection.prob]
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (F.sec k).measurable_carrier, inter_self]
      have hlt : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
      exact ENNReal.inv_mul_cancel (F.sec k).area_pos.ne' hlt.ne
    have hsplit : (F.sec k).prob (coord0 ⁻¹' B) =
        ∑ i : Bool, (F.sec k).prob (coord0 ⁻¹' B ∩ F.goodCarrier k ∩ (F.sec k).carrier ∩ { z | (F.sec k).sheet z = i }) := by
      have hae : ∀ᵐ z ∂(F.sec k).prob, z ∈ F.goodCarrier k ∧ z ∈ (F.sec k).carrier :=
        (ae_goodCarrier_of_prob_one F hgc).and (by
          rw [ae_iff]
          have hadd := measure_add_measure_compl (μ := (F.sec k).prob) (F.sec k).measurable_carrier
          rw [hcar, measure_univ] at hadd
          have h1 : (1 : ℝ≥0∞) + (F.sec k).prob (F.sec k).carrierᶜ = 1 + 0 := by rw [add_zero]; exact hadd
          simpa only [compl_def, mem_ofPred_eq] using (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1)
      have h1 : (F.sec k).prob (coord0 ⁻¹' B) =
          (F.sec k).prob (coord0 ⁻¹' B ∩ F.goodCarrier k ∩ (F.sec k).carrier) :=
        measure_congr (hae.mono fun z ⟨h1, h2⟩ => ⟨fun hz => ⟨⟨hz, h1⟩, h2⟩, fun hz => hz.1.1⟩)
      have hsh_m : ∀ i : Bool, MeasurableSet { z : Torus | (F.sec k).sheet z = i } :=
        fun i => (F.sec k).measurable_sheet (measurableSet_singleton i)
      rw [h1]
      conv_lhs => rw [show coord0 ⁻¹' B ∩ F.goodCarrier k ∩ (F.sec k).carrier =
          ⋃ i : Bool, (coord0 ⁻¹' B ∩ F.goodCarrier k ∩ (F.sec k).carrier ∩ { z | (F.sec k).sheet z = i }) by
        ext z; simp]
      rw [measure_iUnion (f := fun i : Bool => coord0 ⁻¹' B ∩ F.goodCarrier k ∩ (F.sec k).carrier ∩ { z | (F.sec k).sheet z = i })
        (fun _ _ hne => disjoint_left.mpr fun _ h1 h2 => hne (h1.2.symm.trans h2.2))
        (fun i => (((hcoord0_m hB).inter (F.measurable_goodCarrier k)).inter (F.sec k).measurable_carrier).inter (hsh_m i)),
        tsum_fintype]
    rw [hsplit]
    have hμB : μ_base B = ∑ i : Bool, ENNReal.ofReal (sheetAreaCoeff SD) *
        (μ_tr.prod (volume : Measure ℝ)) (Prod.mk i ⁻¹' B) := by
      dsimp only [μ_base]
      rw [Measure.prod_apply hB, lintegral_smul_measure, lintegral_count, tsum_fintype,
        smul_eq_mul, Finset.mul_sum]
    rw [hμB]
    refine Finset.sum_le_sum fun i _ => ?_
    let E_i : Set Torus := coord0 ⁻¹' B ∩ F.goodCarrier k ∩ (F.sec k).carrier
    have hE_m : MeasurableSet E_i := ((hcoord0_m hB).inter (F.measurable_goodCarrier k)).inter (F.sec k).measurable_carrier
    have hE_sub : E_i ⊆ (F.sec k).carrier := fun _ h => h.2
    have hsh_m : MeasurableSet { z : Torus | (F.sec k).sheet z = i } :=
      (F.sec k).measurable_sheet (measurableSet_singleton i)
    have hprob_E : (F.sec k).prob (E_i ∩ { z | (F.sec k).sheet z = i }) =
        ENNReal.ofReal (sheetAreaCoeff SD) *
          volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < R_w ∧ SD.emb i p ∈ E_i } := by
      dsimp only [ReturnSection.prob]
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hE_m.inter hsh_m),
        show E_i ∩ { z | (F.sec k).sheet z = i } ∩ (F.sec k).carrier = E_i ∩ { z | (F.sec k).sheet z = i } by
          ext z; exact ⟨fun h => h.1, fun h => ⟨h, hE_sub h.1⟩⟩,
        SD.area_chart E_i hE_m hE_sub i, ← mul_assoc]
      congr 1
      have hlt : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ := by unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
      have hA_pos : 0 < (SmallParameterStandardMap.area (F.sec k).carrier).toReal :=
        ENNReal.toReal_pos (F.sec k).area_pos.ne' hlt.ne
      rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_inv_of_pos hA_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hA_pos.le), inv_mul_eq_div]
      rfl
    rw [hprob_E]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hsub_p : { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < R_w ∧ SD.emb i p ∈ E_i } ⊆
        { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-R_w) R_w ∧
          (i, if s = 0 ∨ s = 1 then p.1 else p.2, if s = 0 ∨ s = 1 then p.2 else p.1) ∈ B } := fun p hp => by
      rcases hp with ⟨hp1, hp2, hmem⟩
      have hgood : SD.emb i p ∈ F.goodCarrier k := hmem.1.2
      obtain ⟨hE_lt, hemb_eq⟩ := SD.emb_good (SD.emb i p) hgood
      have hsh_eq : (i, p) = ((F.sec k).sheet (SD.emb i p), (F.phaseLift k (SD.emb i p), (F.sec k).energy (SD.emb i p))) := by
        refine SD.emb_inj ⟨hp1, hp2.trans hRw_lt⟩ ⟨F.phaseLift_mem k _, hE_lt.trans hRw_lt⟩ ?_
        exact hemb_eq.symm
      have hsh : (F.sec k).sheet (SD.emb i p) = i := (congrArg Prod.fst hsh_eq).symm
      have hp_eq : p = (F.phaseLift k (SD.emb i p), (F.sec k).energy (SD.emb i p)) := congrArg Prod.snd hsh_eq
      refine ⟨hp1, abs_lt.mp hp2, ?_⟩
      have hB_mem : coord0 (SD.emb i p) ∈ B := hmem.1.1
      dsimp only [coord0, sheetTransCoord, sheetActiveCoord] at hB_mem
      rw [hsh] at hB_mem
      have h1 : p.1 = F.phaseLift k (SD.emb i p) := congrArg Prod.fst hp_eq
      have h2 : p.2 = (F.sec k).energy (SD.emb i p) := congrArg Prod.snd hp_eq
      rwa [h1, h2]
    refine (measure_mono hsub_p).trans ?_
    have hvol_eq : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
    have hpr_left : ∀ S : Set ℝ, (volume.restrict S).prod (volume : Measure ℝ) =
        (volume : Measure (ℝ × ℝ)).restrict (S ×ˢ univ) := fun S => by
      have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) S univ
      simpa [Measure.restrict_univ, hvol_eq] using h
    dsimp only [μ_tr]
    split_ifs with hs
    · rw [hpr_left, Measure.restrict_apply (hB.preimage measurable_prodMk_left)]
      exact measure_mono fun p ⟨hp1, _, hpB⟩ => ⟨hpB, hp1, mem_univ _⟩
    · have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := Measure.measurePreserving_swap
      have hset_m : MeasurableSet { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-R_w) R_w ∧ (i, p.2, p.1) ∈ B } :=
        (measurableSet_Ico.preimage measurable_fst).inter
          ((measurableSet_Ioo.preimage measurable_snd).inter
            (hB.preimage (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))))
      rw [← hswap.measure_preimage hset_m.nullMeasurableSet,
        hpr_left, Measure.restrict_apply (hB.preimage measurable_prodMk_left)]
      exact measure_mono fun p ⟨_, hp2, hpB⟩ => ⟨hpB, hp2, mem_univ _⟩
  constructor
  · refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply hπ_m hA, Measure.prod_apply_symm (hπ_m hA)]
    have hν_eq : ν_s A = ∫⁻ θ, μ_base { q : Bool × ℝ × ℝ | ((q.1, θ, q.2.1), q.2.2) ∈ A } ∂(volume.restrict (Ico (0 : ℝ) 1)) := by
      have hcnt_fin : IsFiniteMeasure (ENNReal.ofReal (sheetAreaCoeff SD) • (Measure.count : Measure Bool)) :=
        ⟨by rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
              Fintype.card_bool]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)⟩
      have hfib_fin := isFiniteMeasure_sheetFibMeas SD s
      have hm_x : Measurable fun y : Bool × ℝ × ℝ => (volume : Measure ℝ) (Prod.mk y ⁻¹' A) := by
        have heq : (fun y : Bool × ℝ × ℝ => (volume : Measure ℝ) (Prod.mk y ⁻¹' A)) =
            fun y => ∫⁻ x, A.indicator 1 (y, x) ∂volume := funext fun y => by
          rw [show (fun x => A.indicator (1 : (Bool × ℝ × ℝ) × ℝ → ℝ≥0∞) (y, x)) = (Prod.mk y ⁻¹' A).indicator 1 from rfl,
            lintegral_indicator_one (hA.preimage measurable_prodMk_left)]
        rw [heq]; exact Measurable.lintegral_prod_right' (measurable_const.indicator hA)
      have hL : ν_s A = ∑ i : Bool, ENNReal.ofReal (sheetAreaCoeff SD) *
          ∫⁻ θ, (∫⁻ tr, (volume : Measure ℝ) (Prod.mk (i, θ, tr) ⁻¹' A) ∂μ_tr) ∂(volume.restrict (Ico (0 : ℝ) 1)) := by
        dsimp only [ν_s, sheetFibMeas]
        rw [Measure.prod_apply hA, lintegral_prod _ hm_x.aemeasurable, lintegral_smul_measure,
          lintegral_count, tsum_fintype, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => congrArg (ENNReal.ofReal (sheetAreaCoeff SD) * ·) ?_
        exact lintegral_prod (fun p : ℝ × ℝ => (volume : Measure ℝ) (Prod.mk (i, p) ⁻¹' A))
          (hm_x.comp measurable_prodMk_left).aemeasurable
      have hR : ∫⁻ θ, μ_base { q : Bool × ℝ × ℝ | ((q.1, θ, q.2.1), q.2.2) ∈ A } ∂(volume.restrict (Ico (0 : ℝ) 1)) =
          ∑ i : Bool, ENNReal.ofReal (sheetAreaCoeff SD) *
            ∫⁻ θ, (∫⁻ tr, (volume : Measure ℝ) (Prod.mk (i, θ, tr) ⁻¹' A) ∂μ_tr) ∂(volume.restrict (Ico (0 : ℝ) 1)) := by
        have hpt : ∀ θ : ℝ, μ_base { q : Bool × ℝ × ℝ | ((q.1, θ, q.2.1), q.2.2) ∈ A } =
            ∑ i : Bool, ENNReal.ofReal (sheetAreaCoeff SD) *
              ∫⁻ tr, (volume : Measure ℝ) (Prod.mk (i, θ, tr) ⁻¹' A) ∂μ_tr := fun θ => by
          have hsec_m : MeasurableSet { q : Bool × ℝ × ℝ | ((q.1, θ, q.2.1), q.2.2) ∈ A } :=
            hA.preimage ((measurable_fst.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_snd))).prodMk
              (measurable_snd.comp measurable_snd))
          dsimp only [μ_base]
          rw [Measure.prod_apply hsec_m, lintegral_smul_measure, lintegral_count, tsum_fintype,
            smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => congrArg (ENNReal.ofReal (sheetAreaCoeff SD) * ·) ?_
          rw [Measure.prod_apply (hsec_m.preimage measurable_prodMk_left)]
          rfl
        simp_rw [hpt]
        rw [lintegral_finsetSum _ fun i _ => (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
          (volume : Measure ℝ) (Prod.mk (i, p.1, p.2) ⁻¹' A)) (hm_x.comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).const_mul _]
        refine Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (Measurable.lintegral_prod_right'
          (f := fun p : ℝ × ℝ => (volume : Measure ℝ) (Prod.mk (i, p.1, p.2) ⁻¹' A)) (hm_x.comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))))
      exact hL.trans hR.symm
    rw [hν_eq]
    refine lintegral_mono fun θ => ?_
    have hsec_m : MeasurableSet { q : Bool × ℝ × ℝ | ((q.1, θ, q.2.1), q.2.2) ∈ A } :=
      hA.preimage ((measurable_fst.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))
    exact hbase_le _ hsec_m
  · have hrad_m : MeasurableSet { p : (Bool × ℝ × ℝ) × ℝ | sheetActiveRad SD s < |p.2| } :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd)
    rw [Measure.map_apply hπ_m hrad_m]
    have hsub : π_s ⁻¹' { p | sheetActiveRad SD s < |p.2| } ⊆ (F.goodCarrier k)ᶜ ×ˢ univ := by
      rintro ⟨z, θ⟩ hz
      refine ⟨fun hgc => ?_, mem_univ _⟩
      have hlt : sheetActiveRad SD s < |sheetActiveCoord F k s z| := hz
      dsimp only [sheetActiveRad, sheetActiveCoord] at hlt
      split_ifs at hlt
      · exact not_lt.mpr (SD.emb_good z hgc).1.le hlt
      · have hmem := F.phaseLift_mem k z
        rw [abs_of_nonneg hmem.1] at hlt; linarith [hmem.2]
    exact measure_mono_null hsub (by
      rw [Measure.prod_prod]
      have hc0 : (F.sec k).prob (F.goodCarrier k)ᶜ = 0 := by
        have hadd := measure_add_measure_compl (μ := (F.sec k).prob) (F.measurable_goodCarrier k)
        rw [SD.prob_goodCarrier, measure_univ] at hadd
        have h1 : (1 : ℝ≥0∞) + (F.sec k).prob (F.goodCarrier k)ᶜ = 1 + 0 := by rw [add_zero]; exact hadd
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1
      rw [hc0, zero_mul])

end SmallParameterStandardMap.TwoPeak.R18
