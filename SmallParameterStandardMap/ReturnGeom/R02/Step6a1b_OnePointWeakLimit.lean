module

public import SmallParameterStandardMap.ReturnGeom.R02.Step6a1a2_OscillatoryRect

@[expose] public section

/-!
# `R02` Stage 6a1b: One-Point Weak Convergence of Fast Coordinates (`onePoint_fastLift_tendsto_seq`)

Builds on `Step6a1a2_OscillatoryRect` to prove that for any `PreLimitReturnGeom` family and any
bounded continuous observable `ψ : LimitingState → ℝ`, the pushforward of `(sec k).prob` by the
fast-coordinate map `fastLift k` converges weakly to `limitingMeasure C` along any sequence
`ks n ↓ 0`:
1. `PreLimitReturnGeom.fastLift` and `measurable_fastLift`.
2. `limitingMeasure_univ`, `isFiniteMeasure_limitingMeasure`, `integral_limitingMeasure_eq`, and
   `limitingMeasure_strip_trim_le`.
3. `flat_chart_strip_integral`: exact pushforward of Lebesgue measure on `Ico 0 1 ×ˢ W_box` via
   `flat_chart` to `area.restrict (A_i i)`, rescaling `w = s / h` to `S_dom = Ioo (-C') (-δ) ∪ Ioo δ C'`.
4. `onePoint_fastLift_tendsto_seq`: combines `flat_chart_strip_integral`, `area_law`,
   `analytic_germs`, and `oscillatory_rectangle_tendsto`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. Fast-coordinate lift and `limitingMeasure` evaluation -/

/-- Fast-coordinate map `z ↦ (s, sheet, q, p)` on the return section (matching `Defs.lean`). -/
noncomputable def PreLimitReturnGeom.fastLift {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (k : ℝ) (z : SmallParameterStandardMap.Torus) : SmallParameterStandardMap.LimitingState :=
  let s : ℝ := (pre.sec k).action (h_mult k) z
  let i : Bool := (pre.sec k).sheet z
  let q_real : ℝ := 2 * Real.pi * (pre.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
  let p_real : ℝ := q_real - 2 * Real.pi * pre.delay k i ((pre.sec k).energy z)
  (s, i, (q_real : SmallParameterStandardMap.RadianCircle), (p_real : SmallParameterStandardMap.RadianCircle))

lemma PreLimitReturnGeom.measurable_fastLift {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C) (k : ℝ) :
    Measurable (pre.fastLift k) := by
  have hs : Measurable (fun z => (pre.sec k).action (h_mult k) z) :=
    measurable_const.mul (pre.sec k).measurable_energy
  have hsh : Measurable (fun z => if (pre.sec k).action (h_mult k) z < 0 then (1 / 2 : ℝ) else 0) :=
    Measurable.ite (hs (isOpen_lt continuous_id continuous_const).measurableSet) measurable_const measurable_const
  have hq_real : Measurable (fun z => 2 * Real.pi * (pre.phaseLift k z +
      if (pre.sec k).action (h_mult k) z < 0 then (1 / 2 : ℝ) else 0)) :=
    measurable_const.mul ((pre.measurable_phaseLift k).add hsh)
  have hdel : Measurable (fun z => pre.delay k ((pre.sec k).sheet z) ((pre.sec k).energy z)) := by
    have hsplit : (fun z => pre.delay k ((pre.sec k).sheet z) ((pre.sec k).energy z)) =
        fun z => if (pre.sec k).sheet z = true then pre.delay k true ((pre.sec k).energy z)
          else pre.delay k false ((pre.sec k).energy z) := by
      ext z; cases (pre.sec k).sheet z <;> simp
    rw [hsplit]
    exact Measurable.ite ((pre.sec k).measurable_sheet (MeasurableSet.singleton true))
      ((pre.measurable_delay k true).comp (pre.sec k).measurable_energy)
      ((pre.measurable_delay k false).comp (pre.sec k).measurable_energy)
  have hp_real : Measurable (fun z => 2 * Real.pi * (pre.phaseLift k z +
      if (pre.sec k).action (h_mult k) z < 0 then (1 / 2 : ℝ) else 0) -
      2 * Real.pi * pre.delay k ((pre.sec k).sheet z) ((pre.sec k).energy z)) :=
    hq_real.sub (measurable_const.mul hdel)
  exact hs.prodMk ((pre.sec k).measurable_sheet.prodMk
    ((QuotientAddGroup.continuous_mk.measurable.comp hq_real).prodMk
      (QuotientAddGroup.continuous_mk.measurable.comp hp_real)))

lemma limitingMeasure_univ {C : ℝ} (hC : 0 < C) : SmallParameterStandardMap.limitingMeasure C univ = 1 := by
  have hfin_area := isFiniteMeasure_radianArea
  have hcount_univ : (Measure.count : Measure Bool) univ = 2 := by
    rw [Measure.count_univ]; norm_num
  have hbool_univ : ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) univ = 1 := by
    rw [Measure.smul_apply, hcount_univ, smul_eq_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hfin_bool : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) :=
    ⟨by rw [hbool_univ]; exact ENNReal.one_lt_top⟩
  have hfin_prod2 : IsFiniteMeasure (((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod SmallParameterStandardMap.radianArea) := by
    constructor; rw [← univ_prod_univ, Measure.prod_prod, hbool_univ, radianArea_univ, mul_one]
    exact ENNReal.one_lt_top
  have hI_univ : ((ENNReal.ofReal (2 * C))⁻¹ • (volume.restrict (Ioo (-C) C))) univ = 1 := by
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
      show C - -C = 2 * C by ring, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
  unfold SmallParameterStandardMap.limitingMeasure
  rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod,
    hI_univ, hbool_univ, radianArea_univ, mul_one, mul_one]

lemma isFiniteMeasure_limitingMeasure {C : ℝ} (hC : 0 < C) :
    IsFiniteMeasure (SmallParameterStandardMap.limitingMeasure C) :=
  ⟨by rw [limitingMeasure_univ hC]; exact ENNReal.one_lt_top⟩

lemma integral_limitingMeasure_eq {C : ℝ} (hC : 0 < C)
    (ψ : SmallParameterStandardMap.LimitingState → ℝ) (hψ_cont : Continuous ψ)
    {B_ψ : ℝ} (hB_ψ : ∀ x, |ψ x| ≤ B_ψ) :
    (∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C) =
      (4 * C)⁻¹ * ∑ i : Bool, ∫ s in Ioo (-C) C, ∫ qp : SmallParameterStandardMap.RadianTorus,
        ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea := by
  have hfin_area := isFiniteMeasure_radianArea
  have hfin_lim := isFiniteMeasure_limitingMeasure hC
  have hcount_univ : (Measure.count : Measure Bool) univ = 2 := by rw [Measure.count_univ]; norm_num
  have hbool_univ : ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) univ = 1 := by
    rw [Measure.smul_apply, hcount_univ, smul_eq_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hfin_bool : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) :=
    ⟨by rw [hbool_univ]; exact ENNReal.one_lt_top⟩
  have hfin_prod2 : IsFiniteMeasure (((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod SmallParameterStandardMap.radianArea) :=
    ⟨by rw [← univ_prod_univ, Measure.prod_prod, hbool_univ, radianArea_univ, mul_one]; exact ENNReal.one_lt_top⟩
  have hbd : ∀ x, ‖ψ x‖ ≤ max 0 B_ψ := fun x => by
    rw [Real.norm_eq_abs]; exact (hB_ψ x).trans (le_max_right _ _)
  have hint_lim : Integrable ψ (SmallParameterStandardMap.limitingMeasure C) :=
    Integrable.of_bound hψ_cont.aestronglyMeasurable (max 0 B_ψ) (Eventually.of_forall hbd)
  have h1 : (∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C) =
      (2 * C)⁻¹ * ∫ s in Ioo (-C) C,
        ∫ p : Bool × SmallParameterStandardMap.RadianTorus, ψ (s, p)
          ∂(((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod SmallParameterStandardMap.radianArea) := by
    unfold SmallParameterStandardMap.limitingMeasure at hint_lim ⊢
    rw [integral_prod ψ hint_lim, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  have hinner : ∀ s : ℝ,
      (∫ p : Bool × SmallParameterStandardMap.RadianTorus, ψ (s, p)
        ∂(((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod SmallParameterStandardMap.radianArea)) =
      (2 : ℝ)⁻¹ * ∑ i : Bool, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea := fun s => by
    have hint2 : Integrable (fun p : Bool × SmallParameterStandardMap.RadianTorus => ψ (s, p))
        (((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod SmallParameterStandardMap.radianArea) :=
      Integrable.of_bound (hψ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (max 0 B_ψ) (Eventually.of_forall fun p => hbd (s, p))
    rw [integral_prod _ hint2, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    congr 1
    rw [integral_fintype]
    · simp [Measure.real_def]
    · exact Integrable.of_finite
  rw [h1]
  simp_rw [hinner, integral_const_mul]
  have hint_i : ∀ i : Bool, IntegrableOn (fun s => ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea)
      (Ioo (-C) C) volume := fun i => by
    have hm : Measurable (fun s => ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea) := by
      have hc : Continuous (fun p : ℝ × SmallParameterStandardMap.RadianTorus => ψ (p.1, i, p.2)) :=
        hψ_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      exact hc.measurable.stronglyMeasurable.integral_prod_right'.measurable
    refine IntegrableOn.of_bound measure_Ioo_lt_top hm.aestronglyMeasurable (max 0 B_ψ) (Eventually.of_forall fun s => ?_)
    have hle := norm_integral_le_of_norm_le_const (μ := SmallParameterStandardMap.radianArea)
      (f := fun qp => ψ (s, i, qp)) (C := max 0 B_ψ) (Eventually.of_forall fun qp => hbd (s, i, qp))
    simpa [Measure.real_def, radianArea_univ] using hle
  rw [integral_finsetSum Finset.univ (fun i _ => hint_i i), ← mul_assoc]
  congr 1; field_simp [hC.ne']; ring

private lemma limitingMeasure_strip_trim_le {C δ B0 : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (h2δC : 2 * δ < C)
    (_hB0_nn : 0 ≤ B0) (ψ : SmallParameterStandardMap.LimitingState → ℝ) (hψ_cont : Continuous ψ)
    (hB_le : ∀ x, |ψ x| ≤ B0) :
    let S_dom : Set ℝ := Ioo (-(C - δ)) (-δ) ∪ Ioo δ (C - δ)
    |(4 * C)⁻¹ * (∑ i : Bool, ∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea) -
        ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C| ≤ B0 * (2 * δ / C) := by
  intro S_dom
  have hfin_area := isFiniteMeasure_radianArea
  rw [integral_limitingMeasure_eq hC ψ hψ_cont hB_le, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr (by linarith : 0 < 4 * C)), ← Finset.sum_sub_distrib]
  have hS_sub : S_dom ⊆ Ioo (-C) C := fun s hs => by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hS_meas : MeasurableSet S_dom := measurableSet_Ioo.union measurableSet_Ioo
  have hdiff_vol : volume.real (Ioo (-C) C \ S_dom) = 4 * δ := by
    have hS_vol : volume S_dom = ENNReal.ofReal (2 * (C - 2 * δ)) := by
      have hdisj : Disjoint (Ioo (-(C - δ)) (-δ)) (Ioo δ (C - δ)) :=
        Set.disjoint_left.mpr fun s h1 h2 => by linarith [h1.2, h2.1]
      rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    rw [Measure.real_def, measure_sdiff hS_sub hS_meas.nullMeasurableSet
      (ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hS_sub)),
      ENNReal.toReal_sub_of_le (measure_mono hS_sub) measure_Ioo_lt_top.ne,
      Real.volume_Ioo, hS_vol, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hterm : ∀ i : Bool, |(∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea) -
      (∫ s in Ioo (-C) C, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea)| ≤
      4 * δ * B0 := fun i => by
    let H (s : ℝ) : ℝ := ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea
    have hH_int : IntegrableOn H (Ioo (-C) C) volume := by
      have hc : Continuous (fun p : ℝ × SmallParameterStandardMap.RadianTorus => ψ (p.1, i, p.2)) :=
        hψ_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        hc.measurable.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable B0
        (Eventually.of_forall fun s => by
          have hle := norm_integral_le_of_norm_le_const (μ := SmallParameterStandardMap.radianArea)
            (f := fun qp => ψ (s, i, qp)) (C := B0) (Eventually.of_forall fun qp => by rw [Real.norm_eq_abs]; exact hB_le _)
          simpa [H, Measure.real_def, radianArea_univ] using hle)
    have hunion : (∫ s in Ioo (-C) C, H s) = (∫ s in S_dom, H s) + ∫ s in Ioo (-C) C \ S_dom, H s := by
      rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioo.diff hS_meas)
        (hH_int.mono_set hS_sub) (hH_int.mono_set sdiff_subset), union_sdiff_cancel hS_sub]
    rw [show (∫ s in S_dom, H s) - (∫ s in Ioo (-C) C, H s) = -(∫ s in Ioo (-C) C \ S_dom, H s) by linarith, abs_neg]
    have hdiff_fin : volume (Ioo (-C) C \ S_dom) < ⊤ :=
      lt_of_le_of_lt (measure_mono sdiff_subset) measure_Ioo_lt_top
    have hle := norm_setIntegral_le_of_norm_le_const (hs := hdiff_fin) (f := H) (C := B0)
      (fun s _ => by
        have h2 := norm_integral_le_of_norm_le_const (μ := SmallParameterStandardMap.radianArea)
          (f := fun qp => ψ (s, i, qp)) (C := B0) (Eventually.of_forall fun qp => by rw [Real.norm_eq_abs]; exact hB_le _)
        simpa [H, Measure.real_def, radianArea_univ] using h2)
    rw [Real.norm_eq_abs, hdiff_vol] at hle; linarith
  have hsum_le : |∑ i : Bool, ((∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea) -
      (∫ s in Ioo (-C) C, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea))| ≤
      8 * δ * B0 := by
    calc |∑ i : Bool, _| ≤ ∑ i : Bool, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Bool, (4 * δ * B0) := Finset.sum_le_sum fun i _ => hterm i
      _ = 8 * δ * B0 := by simp; ring
  calc (4 * C)⁻¹ * |∑ i : Bool, _| ≤ (4 * C)⁻¹ * (8 * δ * B0) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = B0 * (2 * δ / C) := by field_simp [hC.ne']; ring

/-! ## 2. Exact `flat_chart` pushforward on a trimmed action strip -/

private lemma flat_chart_strip_integral {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    {k M₀ δ : ℝ} (hM₀_nn : 0 ≤ M₀) (hh : 0 < h_mult k) (hc_pos : 0 < SmallParameterStandardMap.aScale k * h_mult k * b k / (4 * Real.pi ^ 2))
    (hδ0 : 0 < δ) (h2δC : 2 * δ < C) (hM₀_lt : h_mult k * M₀ < δ)
    {emb : Bool → ℝ × ℝ → SmallParameterStandardMap.Torus}
    (hmeas_emb : ∀ i, Measurable (emb i))
    (hinj : Set.InjOn (fun p : Bool × ℝ × ℝ => emb p.1 p.2)
      { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2.2| < 2 * C / h_mult k })
    (hcarrier_ae : ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict (pre.sec k).carrier),
      |(pre.sec k).energy z| < C / h_mult k + M₀ ∧
      emb ((pre.sec k).sheet z) (pre.phaseLift k z, (pre.sec k).energy z) = z)
    (hinner : ∀ i : Bool,
      ∀ᵐ p ∂(volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h_mult k - M₀)) (C / h_mult k - M₀))),
        emb i p ∈ (pre.sec k).carrier ∧
        (pre.sec k).sheet (emb i p) = i ∧
        pre.phaseLift k (emb i p) = p.1 ∧
        (pre.sec k).energy (emb i p) = p.2)
    (hE_area : ∀ (E : Set SmallParameterStandardMap.Torus), MeasurableSet E → E ⊆ (pre.sec k).carrier → ∀ i : Bool,
      SmallParameterStandardMap.area (E ∩ { z | (pre.sec k).sheet z = i }) =
        ENNReal.ofReal (SmallParameterStandardMap.aScale k * h_mult k * b k / (4 * Real.pi ^ 2)) *
          volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h_mult k + M₀ ∧ emb i p ∈ E })
    (ψ : SmallParameterStandardMap.LimitingState → ℝ) (hψ_cont : Continuous ψ) {B_ψ : ℝ} (hB_ψ : ∀ x, |ψ x| ≤ B_ψ)
    (i : Bool) :
    let h := h_mult k
    let c_area := SmallParameterStandardMap.aScale k * h * b k / (4 * Real.pi ^ 2)
    let C' := C - δ
    let S_dom : Set ℝ := Ioo (-C') (-δ) ∪ Ioo δ C'
    let A_i : Set SmallParameterStandardMap.Torus :=
      { z ∈ (pre.sec k).carrier | (pre.sec k).sheet z = i ∧ δ < |h * (pre.sec k).energy z| ∧ |h * (pre.sec k).energy z| < C' }
    MeasurableSet A_i ∧ A_i ⊆ (pre.sec k).carrier ∧
    SmallParameterStandardMap.area A_i = ENNReal.ofReal (c_area * (2 * (C - 2 * δ) / h)) ∧
    (∫ z in A_i, ψ (pre.fastLift k z) ∂SmallParameterStandardMap.area) =
      (c_area / h) * ∫ s in S_dom, ∫ x in Ico (0 : ℝ) 1,
        ψ (s, i, shearedQP (fun s => pre.delay k i (s / h)) s x) := by
  intro h c_area C' S_dom A_i
  have hC'0 : 0 < C' := by dsimp [C']; linarith
  have hδC' : δ < C' := by dsimp [C']; linarith
  have hM₀_C : M₀ < C / h := (lt_div_iff₀ hh).mpr (by linarith)
  have hA_meas : MeasurableSet A_i := by
    have hs_m : Measurable (fun z => |h * (pre.sec k).energy z|) :=
      continuous_abs.measurable.comp (measurable_const.mul (pre.sec k).measurable_energy)
    exact (pre.sec k).measurable_carrier.inter
      (((pre.sec k).measurable_sheet (MeasurableSet.singleton i)).inter
        ((hs_m measurableSet_Ioi).inter (hs_m measurableSet_Iio)))
  have hA_sub : A_i ⊆ (pre.sec k).carrier := fun _ hz => hz.1
  let W_box : Set ℝ := Ioo (-C' / h) (-δ / h) ∪ Ioo (δ / h) (C' / h)
  have hW_meas : MeasurableSet W_box := measurableSet_Ioo.union measurableSet_Ioo
  have hW_sub_in : W_box ⊆ Ioo (-(C / h - M₀)) (C / h - M₀) := fun w hw => by
    have hC'_lt : C' / h < C / h - M₀ := by
      have : M₀ < δ / h := (lt_div_iff₀ hh).mpr (by linarith)
      dsimp [C']; rw [sub_div]; linarith
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [neg_div] at h1 h2; exact ⟨by linarith, by linarith [div_pos hδ0 hh]⟩
    · exact ⟨by linarith [div_pos hδ0 hh], by linarith⟩
  have hW_abs : ∀ w : ℝ, w ∈ W_box ↔ δ < |h * w| ∧ |h * w| < C' := fun w => by
    rw [abs_mul, abs_of_pos hh]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hw_neg : w < 0 := lt_trans h2 (div_neg_of_neg_of_pos (neg_lt_zero.mpr hδ0) hh)
        rw [abs_of_neg hw_neg]
        have h1' : -C' < w * h := (div_lt_iff₀ hh).mp h1
        have h2' : w * h < -δ := (lt_div_iff₀ hh).mp h2
        exact ⟨by linarith, by linarith⟩
      · have hw_pos : 0 < w := lt_trans (div_pos hδ0 hh) h1
        rw [abs_of_pos hw_pos]
        have h1' : δ < w * h := (div_lt_iff₀ hh).mp h1
        have h2' : w * h < C' := (lt_div_iff₀ hh).mp h2
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne (show w ≠ 0 by intro h0; simp [h0] at h1; linarith) with hw | hw
      · left; rw [abs_of_neg hw] at h1 h2
        exact ⟨(div_lt_iff₀ hh).mpr (by linarith), (lt_div_iff₀ hh).mpr (by linarith)⟩
      · right; rw [abs_of_pos hw] at h1 h2
        exact ⟨(div_lt_iff₀ hh).mpr (by linarith), (lt_div_iff₀ hh).mpr (by linarith)⟩
  let goodInv : Set SmallParameterStandardMap.Torus :=
    { z | |(pre.sec k).energy z| < C / h + M₀ ∧ emb ((pre.sec k).sheet z) (pre.phaseLift k z, (pre.sec k).energy z) = z }
  have hgoodInv_meas : MeasurableSet goodInv := by
    have hemb_sh : Measurable (fun z => emb ((pre.sec k).sheet z) (pre.phaseLift k z, (pre.sec k).energy z)) := by
      have hsp : (fun z => emb ((pre.sec k).sheet z) (pre.phaseLift k z, (pre.sec k).energy z)) =
          fun z => if (pre.sec k).sheet z = true then emb true (pre.phaseLift k z, (pre.sec k).energy z)
            else emb false (pre.phaseLift k z, (pre.sec k).energy z) := by
        funext z; cases (pre.sec k).sheet z <;> simp
      rw [hsp]
      exact Measurable.ite ((pre.sec k).measurable_sheet (MeasurableSet.singleton true))
        ((hmeas_emb true).comp ((pre.measurable_phaseLift k).prodMk (pre.sec k).measurable_energy))
        ((hmeas_emb false).comp ((pre.measurable_phaseLift k).prodMk (pre.sec k).measurable_energy))
    exact ((continuous_abs.measurable.comp (pre.sec k).measurable_energy) measurableSet_Iio).inter
      (measurableSet_eq_fun hemb_sh measurable_id)
  let N_bad : Set SmallParameterStandardMap.Torus := (pre.sec k).carrier \ goodInv
  have hN_bad_meas : MeasurableSet N_bad := (pre.sec k).measurable_carrier.diff hgoodInv_meas
  have hN_bad_zero : SmallParameterStandardMap.area N_bad = 0 := by
    have h1 := ae_iff.mp hcarrier_ae
    rw [Measure.restrict_apply' (pre.sec k).measurable_carrier] at h1
    have heq : { a | ¬(|(pre.sec k).energy a| < C / h + M₀ ∧
        emb ((pre.sec k).sheet a) (pre.phaseLift k a, (pre.sec k).energy a) = a) } ∩ (pre.sec k).carrier = N_bad := by
      ext z; simp [N_bad, goodInv, and_comm]
    rwa [heq] at h1
  have hP_bad_zero : volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h + M₀ ∧ emb i p ∈ N_bad } = 0 := by
    have harea := hE_area N_bad hN_bad_meas sdiff_subset i
    have h0 : SmallParameterStandardMap.area (N_bad ∩ { z | (pre.sec k).sheet z = i }) = 0 :=
      measure_mono_null inter_subset_left hN_bad_zero
    rw [h0] at harea
    exact (mul_eq_zero.mp harea.symm).resolve_left (ENNReal.ofReal_pos.mpr hc_pos).ne'
  let ν_i : Measure (ℝ × ℝ) := ENNReal.ofReal c_area • volume.restrict (Ico (0 : ℝ) 1 ×ˢ W_box)
  have hmap_eq : Measure.map (emb i) ν_i = SmallParameterStandardMap.area.restrict A_i := by
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply (hmeas_emb i) hE, Measure.restrict_apply hE]
    dsimp [ν_i]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply ((hmeas_emb i) hE)]
    have hEA_eq : (E ∩ A_i) ∩ { z | (pre.sec k).sheet z = i } = E ∩ A_i :=
      inter_eq_left.mpr fun z hz => hz.2.2.1
    have harea_EA := hE_area (E ∩ A_i) (hE.inter hA_meas) (inter_subset_right.trans hA_sub) i
    rw [hEA_eq] at harea_EA
    rw [harea_EA]
    congr 1
    let S₁ : Set (ℝ × ℝ) := (emb i)⁻¹' E ∩ (Ico (0 : ℝ) 1 ×ˢ W_box)
    let S₂ : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h + M₀ ∧ emb i p ∈ E ∩ A_i }
    have h12 : volume (S₁ \ S₂) = 0 := by
      have hsub_in : Ico (0 : ℝ) 1 ×ˢ W_box ⊆ Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h - M₀)) (C / h - M₀) :=
        prod_mono Subset.rfl hW_sub_in
      have hnull := ae_iff.mp (ae_restrict_of_ae_restrict_of_subset hsub_in (hinner i))
      rw [Measure.restrict_apply' (measurableSet_Ico.prod hW_meas)] at hnull
      refine measure_mono_null (fun p hp => ?_) hnull
      rcases hp with ⟨⟨hpE, hp1, hpW⟩, hpnot⟩
      refine ⟨?_, hp1, hpW⟩
      intro hok
      apply hpnot
      have hbw : |p.2| < C / h + M₀ := by
        have hp_in := hW_sub_in hpW
        rw [abs_lt]; exact ⟨by linarith [hp_in.1], by linarith [hp_in.2]⟩
      refine ⟨hp1, hbw, hpE, hok.1, hok.2.1, ?_⟩
      rw [hok.2.2.2]; exact (hW_abs p.2).mp hpW
    have h21 : volume (S₂ \ S₁) = 0 := by
      refine measure_mono_null (fun p hp => ?_) hP_bad_zero
      rcases hp with ⟨⟨hp1, hp2, hpE, hpA⟩, hpnot⟩
      refine ⟨hp1, hp2, hpA.1, fun hgood => hpnot ⟨hpE, hp1, ?_⟩⟩
      have heq_emb : emb i p = emb i (pre.phaseLift k (emb i p), (pre.sec k).energy (emb i p)) := by
        have hsh : (pre.sec k).sheet (emb i p) = i := hpA.2.1
        have hgood2 := hgood.2; rw [hsh] at hgood2; exact hgood2.symm
      have hp_in_dom : (i, p) ∈ { q : Bool × ℝ × ℝ | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |q.2.2| < 2 * C / h } := by
        refine ⟨hp1, lt_of_lt_of_le hp2 ?_⟩
        rw [show 2 * C / h = C / h + C / h by ring]; linarith
      have hz_in_dom : (i, (pre.phaseLift k (emb i p), (pre.sec k).energy (emb i p))) ∈
          { q : Bool × ℝ × ℝ | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |q.2.2| < 2 * C / h } := by
        refine ⟨pre.phaseLift_mem k _, lt_of_lt_of_le hgood.1 ?_⟩
        rw [show 2 * C / h = C / h + C / h by ring]; linarith
      have hp2_eq : p.2 = (pre.sec k).energy (emb i p) :=
        congrArg (fun q : Bool × ℝ × ℝ => q.2.2) (hinj hp_in_dom hz_in_dom heq_emb)
      rw [hp2_eq]; exact (hW_abs _).mpr hpA.2.2
    exact measure_congr (ae_eq_set.mpr ⟨h12, h21⟩)
  have hvol_W : volume W_box = ENNReal.ofReal (2 * (C - 2 * δ) / h) := by
    have hdisj : Disjoint (Ioo (-C' / h) (-δ / h)) (Ioo (δ / h) (C' / h)) :=
      Set.disjoint_left.mpr fun w h1 h2 => by
        have : -δ / h < δ / h := by rw [neg_div]; linarith [div_pos hδ0 hh]
        linarith [h1.2, h2.1]
    rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by rw [neg_div, neg_div]; linarith [div_lt_div_of_pos_right hδC' hh])
        (by linarith [div_lt_div_of_pos_right hδC' hh])]
    congr 1; dsimp [C']; ring
  have harea_Ai : SmallParameterStandardMap.area A_i = ENNReal.ofReal (c_area * (2 * (C - 2 * δ) / h)) := by
    have h1 := congrArg (fun μ : Measure SmallParameterStandardMap.Torus => μ univ) hmap_eq
    rw [Measure.map_apply (hmeas_emb i) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] at h1
    rw [← h1]
    dsimp [ν_i]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, hvol_W,
      show (1 : ℝ) - 0 = 1 by norm_num, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul hc_pos.le]
  refine ⟨hA_meas, hA_sub, harea_Ai, ?_⟩
  have hmeas_f : AEStronglyMeasurable (fun z => ψ (pre.fastLift k z)) (Measure.map (emb i) ν_i) :=
    (hψ_cont.measurable.comp (pre.measurable_fastLift k)).aestronglyMeasurable
  rw [← hmap_eq, integral_map (hmeas_emb i).aemeasurable hmeas_f]
  dsimp [ν_i]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
  have hsub_in : Ico (0 : ℝ) 1 ×ˢ W_box ⊆ Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h - M₀)) (C / h - M₀) :=
    prod_mono Subset.rfl hW_sub_in
  have hinner_W := ae_restrict_of_ae_restrict_of_subset hsub_in (hinner i)
  have hcongr_int : (∫ p in Ico (0 : ℝ) 1 ×ˢ W_box, ψ (pre.fastLift k (emb i p))) =
      ∫ p in Ico (0 : ℝ) 1 ×ˢ W_box,
        ψ (h * p.2, i, shearedQP (fun s => pre.delay k i (s / h)) (h * p.2) p.1) := by
    refine setIntegral_congr_ae (measurableSet_Ico.prod hW_meas) ?_
    rw [ae_restrict_iff' (measurableSet_Ico.prod hW_meas)] at hinner_W
    filter_upwards [hinner_W] with p hp hp_in
    obtain ⟨_, hsh, hph, hen⟩ := hp hp_in
    simp only [PreLimitReturnGeom.fastLift, SmallParameterStandardMap.ReturnSection.action, shearedQP,
      hsh, hph, hen, mul_div_cancel_left₀ _ hh.ne', h]
  rw [hcongr_int]
  have hprod_fin : volume (Ico (0 : ℝ) 1 ×ˢ W_box) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, hvol_W]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hP_m : Measurable (fun s : ℝ => pre.delay k i (s / h)) :=
    (pre.measurable_delay k i).comp (measurable_id.div_const h)
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ =>
      ψ (h * p.2, i, shearedQP (fun s => pre.delay k i (s / h)) (h * p.2) p.1))
      (Ico (0 : ℝ) 1 ×ˢ W_box) volume := by
    have hm : Measurable (fun p : ℝ × ℝ =>
        ψ (h * p.2, i, shearedQP (fun s => pre.delay k i (s / h)) (h * p.2) p.1)) := by
      have hm_sh : Measurable (fun p : ℝ × ℝ => shearedQP (fun s => pre.delay k i (s / h)) (h * p.2) p.1) :=
        (measurable_shearedQP hP_m).comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)
      exact hψ_cont.measurable.comp ((measurable_const.mul measurable_snd).prodMk (measurable_const.prodMk hm_sh))
    refine IntegrableOn.of_bound hprod_fin hm.aestronglyMeasurable (max 0 B_ψ) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact (hB_ψ _).trans (le_max_right _ _)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
  let G (s : ℝ) : ℝ := ∫ x in Ico (0 : ℝ) 1, ψ (s, i, shearedQP (fun s => pre.delay k i (s / h)) s x)
  change c_area * (∫ w in W_box, G (h * w)) = (c_area / h) * ∫ s in S_dom, G s
  have hmG : Measurable G :=
    (hψ_cont.measurable.comp (measurable_fst.prodMk (measurable_const.prodMk (measurable_shearedQP hP_m)))).stronglyMeasurable.integral_prod_right'.measurable
  have hG_bd : ∀ s : ℝ, ‖G s‖ ≤ max 0 B_ψ := fun s => by
    have hIco_fin : volume (Ico (0 : ℝ) 1) < ⊤ := measure_Ico_lt_top
    have hle := norm_setIntegral_le_of_norm_le_const (hs := hIco_fin)
      (f := fun x => ψ (s, i, shearedQP (fun s => pre.delay k i (s / h)) s x)) (C := max 0 B_ψ)
      (fun x _ => by rw [Real.norm_eq_abs]; exact (hB_ψ _).trans (le_max_right _ _))
    have hvol01 : volume.real (Ico (0 : ℝ) 1) = 1 := by rw [Measure.real_def, Real.volume_Ico]; norm_num
    simpa [G, hvol01] using hle
  have hG_int_Ioo : ∀ a b : ℝ, IntegrableOn G (Ioo a b) volume := fun a b =>
    IntegrableOn.of_bound measure_Ioo_lt_top hmG.aestronglyMeasurable (max 0 B_ψ) (Eventually.of_forall hG_bd)
  have hGh_int_Ioo : ∀ a b : ℝ, IntegrableOn (fun w => G (h * w)) (Ioo a b) volume := fun a b =>
    IntegrableOn.of_bound measure_Ioo_lt_top (hmG.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      (max 0 B_ψ) (Eventually.of_forall fun w => hG_bd (h * w))
  have hscale : ∀ a b : ℝ, a < b → (∫ w in Ioo (a / h) (b / h), G (h * w)) = h⁻¹ * ∫ s in Ioo a b, G s := fun a b hab => by
    have hab_h : a / h ≤ b / h := div_le_div_of_nonneg_right hab.le hh.le
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab_h,
      intervalIntegral.integral_comp_mul_left G hh.ne',
      mul_div_cancel₀ _ hh.ne', mul_div_cancel₀ _ hh.ne',
      intervalIntegral.integral_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, smul_eq_mul]
  have hdisj_W : Disjoint (Ioo (-C' / h) (-δ / h)) (Ioo (δ / h) (C' / h)) :=
    Set.disjoint_left.mpr fun w h1 h2 => by
      have : -δ / h < δ / h := by rw [neg_div]; linarith [div_pos hδ0 hh]
      linarith [h1.2, h2.1]
  have hdisj_S : Disjoint (Ioo (-C') (-δ)) (Ioo δ C') :=
    Set.disjoint_left.mpr fun s h1 h2 => by linarith [h1.2, h2.1]
  rw [setIntegral_union hdisj_W measurableSet_Ioo (hGh_int_Ioo _ _) (hGh_int_Ioo _ _),
    setIntegral_union hdisj_S measurableSet_Ioo (hG_int_Ioo _ _) (hG_int_Ioo _ _),
    hscale (-C') (-δ) (by linarith), hscale δ C' hδC', ← mul_add]
  ring

/-! ## 3. Carrier-strip algebra helper and main one-point weak convergence theorem -/

private lemma carrier_strip_error_bound {C δ h c_area M_a B0 ε areaCar I_osc : ℝ}
    (hC : 0 < C) (hδ0 : 0 < δ) (h2δC : 2 * δ < C) (hh : 0 < h) (hc_pos : 0 < c_area)
    (hMa_nn : 0 ≤ M_a) (hB0_pos : 0 < B0) (hMa_lt : h * M_a < C)
    (harea_n : |areaCar / c_area - 4 * C / h| ≤ M_a)
    (hδ_err : 2 * B0 * (2 * δ / C) ≤ ε / 6)
    (hMa_tail : h * M_a / (4 * C - h * M_a) < ε / (12 * B0))
    (hrat_hi : |(4 * C)⁻¹ - (4 * C + h * M_a)⁻¹| * (4 * C * B0) < ε / 6)
    (hrat_lo : |(4 * C)⁻¹ - (4 * C - h * M_a)⁻¹| * (4 * C * B0) < ε / 6)
    (hIosc_bd : |I_osc| ≤ 4 * C * B0) :
    0 < areaCar ∧
    B0 * ((areaCar - c_area * (4 * (C - 2 * δ) / h)) / areaCar) ≤ ε / 6 + ε / 12 ∧
    |(areaCar⁻¹ * (c_area / h) - (4 * C)⁻¹) * I_osc| ≤ ε / 6 := by
  have hcar_lo : c_area * (4 * C - h * M_a) / h ≤ areaCar := by
    have h1 := (abs_le.mp harea_n).1
    have h2 := mul_le_mul_of_nonneg_left (show 4 * C / h - M_a ≤ areaCar / c_area by linarith) hc_pos.le
    rw [mul_div_cancel₀ _ hc_pos.ne'] at h2
    calc c_area * (4 * C - h * M_a) / h = c_area * (4 * C / h - M_a) := by field_simp [hh.ne']
      _ ≤ areaCar := h2
  have hcar_hi : areaCar ≤ c_area * (4 * C + h * M_a) / h := by
    have h1 := (abs_le.mp harea_n).2
    have h2 := mul_le_mul_of_nonneg_left (show areaCar / c_area ≤ 4 * C / h + M_a by linarith) hc_pos.le
    rw [mul_div_cancel₀ _ hc_pos.ne'] at h2
    calc areaCar ≤ c_area * (4 * C / h + M_a) := h2
      _ = c_area * (4 * C + h * M_a) / h := by field_simp [hh.ne']
  have hden_pos : 0 < 4 * C - h * M_a := by linarith
  have hcar_pos : 0 < areaCar := lt_of_lt_of_le (by positivity) hcar_lo
  have hhm_nn : 0 ≤ h * M_a := mul_nonneg hh.le hMa_nn
  refine ⟨hcar_pos, ?_, ?_⟩
  · have hratio : (areaCar - c_area * (4 * (C - 2 * δ) / h)) / areaCar ≤
        3 * δ / C + h * M_a / (4 * C - h * M_a) := by
      rw [div_le_iff₀ hcar_pos]
      have hnum : areaCar - c_area * (4 * (C - 2 * δ) / h) ≤ c_area * (8 * δ + h * M_a) / h := by
        have : c_area * (4 * C + h * M_a) / h - c_area * (4 * (C - 2 * δ) / h) =
            c_area * (8 * δ + h * M_a) / h := by ring
        linarith
      have h2 : 8 * δ + h * M_a ≤ (3 * δ / C + h * M_a / (4 * C - h * M_a)) * (4 * C - h * M_a) := by
        have h1a : (3 * δ / C) * (4 * C - h * M_a) = 12 * δ - 3 * δ * (h * M_a) / C := by field_simp [hC.ne']; ring
        have h1b : (h * M_a / (4 * C - h * M_a)) * (4 * C - h * M_a) = h * M_a := div_mul_cancel₀ _ hden_pos.ne'
        have h1c : 3 * δ * (h * M_a) / C < 3 * δ := by rw [div_lt_iff₀ hC]; nlinarith
        rw [add_mul, h1a, h1b]; linarith
      have hstep1 : c_area * (8 * δ + h * M_a) / h ≤
          (3 * δ / C + h * M_a / (4 * C - h * M_a)) * (c_area * (4 * C - h * M_a) / h) := by
        calc c_area * (8 * δ + h * M_a) / h = (c_area / h) * (8 * δ + h * M_a) := by ring
          _ ≤ (c_area / h) * ((3 * δ / C + h * M_a / (4 * C - h * M_a)) * (4 * C - h * M_a)) :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg hc_pos.le hh.le)
          _ = (3 * δ / C + h * M_a / (4 * C - h * M_a)) * (c_area * (4 * C - h * M_a) / h) := by ring
      exact hnum.trans (hstep1.trans (mul_le_mul_of_nonneg_left hcar_lo (by positivity)))
    have h1 : B0 * (3 * δ / C) ≤ ε / 6 := by
      have hpos : 0 ≤ B0 * δ / C := by positivity
      have heq1 : B0 * (3 * δ / C) = 3 * (B0 * δ / C) := by ring
      have heq2 : 2 * B0 * (2 * δ / C) = 4 * (B0 * δ / C) := by ring
      linarith
    have h2 : B0 * (h * M_a / (4 * C - h * M_a)) < ε / 12 := by
      have := mul_lt_mul_of_pos_left hMa_tail hB0_pos
      have hsimp : B0 * (ε / (12 * B0)) = ε / 12 := by field_simp [hB0_pos.ne']
      linarith
    calc B0 * ((areaCar - c_area * (4 * (C - 2 * δ) / h)) / areaCar)
        ≤ B0 * (3 * δ / C + h * M_a / (4 * C - h * M_a)) := mul_le_mul_of_nonneg_left hratio hB0_pos.le
      _ ≤ ε / 6 + ε / 12 := by linarith
  · rw [abs_mul]
    set r : ℝ := areaCar⁻¹ * (c_area / h)
    have hr_lo : (4 * C + h * M_a)⁻¹ ≤ r := by
      dsimp [r]; rw [show areaCar⁻¹ * (c_area / h) = (c_area / h) / areaCar by ring]
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hcar_pos, one_mul]
      calc areaCar ≤ c_area * (4 * C + h * M_a) / h := hcar_hi
        _ = (c_area / h) * (4 * C + h * M_a) := by ring
    have hr_hi : r ≤ (4 * C - h * M_a)⁻¹ := by
      dsimp [r]; rw [show areaCar⁻¹ * (c_area / h) = (c_area / h) / areaCar by ring]
      rw [inv_eq_one_div, div_le_div_iff₀ hcar_pos hden_pos, one_mul]
      calc (c_area / h) * (4 * C - h * M_a) = c_area * (4 * C - h * M_a) / h := by ring
        _ ≤ areaCar := hcar_lo
    have hr_diff : |r - (4 * C)⁻¹| * (4 * C * B0) < ε / 6 := by
      rcases le_or_gt r (4 * C)⁻¹ with hle | hgt
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have h2 : |(4 * C)⁻¹ - (4 * C + h * M_a)⁻¹| = (4 * C)⁻¹ - (4 * C + h * M_a)⁻¹ :=
          abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith)))
        nlinarith [hrat_hi, h2, show 0 < 4 * C * B0 by positivity]
      · rw [abs_of_pos (sub_pos.mpr hgt)]
        have h2 : |(4 * C)⁻¹ - (4 * C - h * M_a)⁻¹| = (4 * C - h * M_a)⁻¹ - (4 * C)⁻¹ := by
          rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hden_pos (by linarith)))
        nlinarith [hrat_lo, h2, show 0 < 4 * C * B0 by positivity]
    exact (mul_le_mul_of_nonneg_left hIosc_bd (abs_nonneg _)).trans hr_diff.le

/-- One-point weak convergence of fast coordinates `(s, sheet, q, p)` to `limitingMeasure C`
along any sequence `ks n ↓ 0` for any bounded continuous observable `ψ : LimitingState → ℝ`. -/
theorem onePoint_fastLift_tendsto_seq {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (pre : PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    (ψ : SmallParameterStandardMap.LimitingState → ℝ) (hψ_cont : Continuous ψ)
    (hψ_bd : ∃ B_ψ : ℝ, ∀ x, |ψ x| ≤ B_ψ) :
    Tendsto (fun n => ∫ z, ψ (pre.fastLift (ks n) z) ∂(pre.sec (ks n)).prob) atTop
      (𝓝 (∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C)) := by
  obtain ⟨B_ψ, hB_ψ⟩ := hψ_bd
  set B0 : ℝ := max 1 B_ψ
  have hB0_pos : 0 < B0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_le : ∀ x, |ψ x| ≤ B0 := fun x => (hB_ψ x).trans (le_max_right _ _)
  have hks_gt : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero (Eventually.of_forall hks_pos)
  have haScale_pos : ∀ k : ℝ, 0 < k → 0 < SmallParameterStandardMap.aScale k := fun k hk => by
    unfold SmallParameterStandardMap.aScale
    exact Real.rpow_pos_of_pos (div_pos (pow_pos (mul_pos Real.two_pi_pos hk) 3) (by norm_num)) _
  have hh_zero : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0) := by
    have ha_zero : Tendsto (fun k : ℝ => 3 * SmallParameterStandardMap.aScale k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun k : ℝ => 3 * SmallParameterStandardMap.aScale k) := by
        unfold SmallParameterStandardMap.aScale
        exact continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp (by fun_prop))
      have h0 : 3 * SmallParameterStandardMap.aScale 0 = 0 := by unfold SmallParameterStandardMap.aScale; norm_num
      simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul := (hsplit.h_asymp.mul ha_zero).comp hks_gt
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hks_gt.eventually self_mem_nhdsWithin] with n (hkn : 0 < ks n)
    simp only [Function.comp_apply,
      div_mul_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 3) (haScale_pos _ hkn)).ne']
  obtain ⟨M₀, hM₀_nn, hflat_ev⟩ := pre.flat_chart
  obtain ⟨M_a, hMa_nn, harea_ev⟩ := pre.area_law
  obtain ⟨c_delay, c_exp, M_del, hc_exp, hMdel, hgerms_ev⟩ := pre.analytic_germs
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (C / 4) (ε * C / (24 * B0))
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have h2δC : 2 * δ < C := by have : δ ≤ C / 4 := min_le_left _ _; linarith
  have hδ_err : 2 * B0 * (2 * δ / C) ≤ ε / 6 := by
    have hle : δ ≤ ε * C / (24 * B0) := min_le_right _ _
    have h1 : 2 * B0 * (2 * δ / C) = (4 * B0 / C) * δ := by ring
    rw [h1]
    calc (4 * B0 / C) * δ ≤ (4 * B0 / C) * (ε * C / (24 * B0)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 6 := by field_simp [hC.ne', hB0_pos.ne']; ring
  set C' : ℝ := C - δ
  set S_dom : Set ℝ := Ioo (-C') (-δ) ∪ Ioo δ C'
  have hδC' : δ < C' := by dsimp [C']; linarith
  have hosc_i : ∀ i : Bool,
      Tendsto
        (fun n => ∫ s in S_dom, ∫ x in Ico (0 : ℝ) 1,
          ψ (s, i, shearedQP (fun s => pre.delay (ks n) i (s / h_mult (ks n))) s x))
        atTop
        (𝓝 (∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea)) := fun i => by
    let hs_pos_fn : ℕ → ℝ := fun n => if 0 < h_mult (ks n) then h_mult (ks n) else 1 / ((n : ℝ) + 1)
    have hhs_pos : ∀ n, 0 < hs_pos_fn n := fun n => by dsimp [hs_pos_fn]; split_ifs with h; exact h; positivity
    have hhs_ev_eq : ∀ᶠ n in atTop, hs_pos_fn n = h_mult (ks n) := by
      filter_upwards [hks_gt.eventually hsplit.pos_h] with n hn
      dsimp [hs_pos_fn]; simp only [hn, ↓reduceIte]
    have hhs_zero : Tendsto hs_pos_fn atTop (𝓝 0) := hh_zero.congr' (hhs_ev_eq.mono fun _ h => h.symm)
    let P_fn (n : ℕ) (s : ℝ) : ℝ := pre.delay (ks n) i (s / hs_pos_fn n)
    have hP_meas : ∀ n, Measurable (P_fn n) := fun n =>
      (pre.measurable_delay (ks n) i).comp (measurable_id.div_const _)
    have hP_asymp : ∀ᶠ n in atTop, ∀ s : ℝ, s ≠ 0 → |s| < C' →
        |P_fn n s - ((if 0 < s then c_delay (ks n) i i else c_delay (ks n) i (!i)) +
          (hs_pos_fn n)⁻¹ * Real.log |s / hs_pos_fn n|)| ≤ M_del * Real.exp (-c_exp / hs_pos_fn n) := by
      filter_upwards [hhs_ev_eq, hks_gt.eventually hsplit.pos_h, hks_gt.eventually hgerms_ev] with n heq _ hg
      intro s hs_ne hs_lt
      have hw_ne : s / hs_pos_fn n ≠ 0 := div_ne_zero hs_ne (hhs_pos n).ne'
      have hw_lt : |h_mult (ks n) * (s / hs_pos_fn n)| < 2 * C := by
        rw [← heq, mul_div_cancel₀ _ (hhs_pos n).ne']; dsimp [C'] at hs_lt; linarith
      have hdel := hg.2.1 i (s / hs_pos_fn n) hw_ne hw_lt
      have hsgn_eq : (0 < s / hs_pos_fn n) ↔ (0 < s) := div_pos_iff_of_pos_right (hhs_pos n)
      simp only [hsgn_eq, ← heq] at hdel
      split_ifs with hs_pos
      · simpa only [hs_pos, ↓reduceIte] using hdel
      · simpa only [hs_pos, ↓reduceIte] using hdel
    have hrect := oscillatory_rectangle_tendsto (C := C') (δ := δ) hδ0 hδC' hMdel hc_exp
      hhs_pos hhs_zero hP_meas hP_asymp (fun p => ψ (p.1, i, p.2))
      (hψ_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    refine hrect.congr' ?_
    filter_upwards [hhs_ev_eq] with n heq
    dsimp only [P_fn, S_dom]; simp only [heq]
  have hmain_ev : ∀ᶠ n in atTop,
      0 < h_mult (ks n) ∧ 0 < b (ks n) ∧
      h_mult (ks n) * M₀ < δ ∧
      h_mult (ks n) * M_a < C ∧
      h_mult (ks n) * M_a / (4 * C - h_mult (ks n) * M_a) < ε / (12 * B0) ∧
      |((4 * C)⁻¹ - (4 * C + h_mult (ks n) * M_a)⁻¹)| * (4 * C * B0) < ε / 6 ∧
      |((4 * C)⁻¹ - (4 * C - h_mult (ks n) * M_a)⁻¹)| * (4 * C * B0) < ε / 6 := by
    have h1 := (hh_zero.mul_const M₀).eventually (Iio_mem_nhds (show (0 : ℝ) * M₀ < δ by rw [zero_mul]; exact hδ0))
    have h2 := (hh_zero.mul_const M_a).eventually (Iio_mem_nhds (show (0 : ℝ) * M_a < C by rw [zero_mul]; exact hC))
    have h3 : Tendsto (fun n => h_mult (ks n) * M_a / (4 * C - h_mult (ks n) * M_a)) atTop (𝓝 0) := by
      have ht := (hh_zero.mul_const M_a).div ((tendsto_const_nhds (x := 4 * C)).sub (hh_zero.mul_const M_a))
        (by rw [zero_mul, sub_zero]; linarith)
      rw [zero_mul, sub_zero, zero_div] at ht
      exact ht
    have h4 : Tendsto (fun n => |((4 * C)⁻¹ - (4 * C + h_mult (ks n) * M_a)⁻¹)| * (4 * C * B0)) atTop (𝓝 0) := by
      have ht := ((tendsto_const_nhds (x := (4 * C)⁻¹)).sub (((tendsto_const_nhds (x := 4 * C)).add (hh_zero.mul_const M_a)).inv₀
        (by rw [zero_mul, add_zero]; linarith))).abs.mul_const (4 * C * B0)
      simpa using ht
    have h5 : Tendsto (fun n => |((4 * C)⁻¹ - (4 * C - h_mult (ks n) * M_a)⁻¹)| * (4 * C * B0)) atTop (𝓝 0) := by
      have ht := ((tendsto_const_nhds (x := (4 * C)⁻¹)).sub (((tendsto_const_nhds (x := 4 * C)).sub (hh_zero.mul_const M_a)).inv₀
        (by rw [zero_mul, sub_zero]; linarith))).abs.mul_const (4 * C * B0)
      simpa using ht
    filter_upwards [hks_gt.eventually hsplit.pos_h, hks_gt.eventually hsplit.pos_b,
      h1, h2, h3.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (12 * B0) by positivity)),
      h4.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 6 by positivity)),
      h5.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 6 by positivity))] with
      n hh hb h1n h2n h3n h4n h5n
    exact ⟨hh, hb, h1n, h2n, h3n, h4n, h5n⟩
  have hsum_osc : Tendsto
      (fun n => (4 * C)⁻¹ * ∑ i : Bool, ∫ s in S_dom, ∫ x in Ico (0 : ℝ) 1,
        ψ (s, i, shearedQP (fun s => pre.delay (ks n) i (s / h_mult (ks n))) s x))
      atTop
      (𝓝 ((4 * C)⁻¹ * ∑ i : Bool, ∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea)) :=
    (tendsto_finsetSum Finset.univ fun i _ => hosc_i i).const_mul (4 * C)⁻¹
  have hosc_close := hsum_osc.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 6 by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hmain_ev.and ((hks_gt.eventually hflat_ev).and
    ((hks_gt.eventually harea_ev).and hosc_close)))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨⟨hh, hb, hM₀_lt, hMa_lt, hMa_tail, hrat_hi, hrat_lo⟩,
    ⟨_, emb, hmeas_emb, _, hinj, _, hcarrier_ae, hinner, hE_area⟩, harea_n, hosc_n⟩ := hN₀ n hn
  set k : ℝ := ks n
  set h : ℝ := h_mult k
  set c_area : ℝ := SmallParameterStandardMap.aScale k * h * b k / (4 * Real.pi ^ 2)
  have hc_pos : 0 < c_area := by
    have ha := haScale_pos k (hks_pos n)
    dsimp [c_area]; positivity
  have hstrip := fun i : Bool =>
    flat_chart_strip_integral pre hM₀_nn hh hc_pos hδ0 h2δC hM₀_lt hmeas_emb hinj hcarrier_ae hinner hE_area ψ hψ_cont hB_ψ i
  let A_i (i : Bool) : Set SmallParameterStandardMap.Torus :=
    { z ∈ (pre.sec k).carrier | (pre.sec k).sheet z = i ∧ δ < |h * (pre.sec k).energy z| ∧ |h * (pre.sec k).energy z| < C' }
  let A_strip : Set SmallParameterStandardMap.Torus := A_i true ∪ A_i false
  have hA_disj : Disjoint (A_i true) (A_i false) :=
    Set.disjoint_left.mpr fun z h1 h2 => by
      have : true = false := h1.2.1.symm.trans h2.2.1; cases this
  have hA_strip_meas : MeasurableSet A_strip := (hstrip true).1.union (hstrip false).1
  have hA_strip_sub : A_strip ⊆ (pre.sec k).carrier := union_subset (hstrip true).2.1 (hstrip false).2.1
  have harea_strip : SmallParameterStandardMap.area A_strip = ENNReal.ofReal (c_area * (4 * (C - 2 * δ) / h)) := by
    rw [measure_union hA_disj (hstrip false).1, (hstrip true).2.2.1, (hstrip false).2.2.1,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  set I_osc : ℝ := ∑ i : Bool, ∫ s in S_dom, ∫ x in Ico (0 : ℝ) 1,
    ψ (s, i, shearedQP (fun s => pre.delay k i (s / h)) s x)
  have hIosc_bd : |I_osc| ≤ 4 * C * B0 := by
    have hvol_S : volume.real S_dom = 2 * (C' - δ) := by
      have hdisj : Disjoint (Ioo (-C') (-δ)) (Ioo δ C') :=
        Set.disjoint_left.mpr fun s h1 h2 => by linarith [h1.2, h2.1]
      rw [Measure.real_def, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]; ring
    have hS_fin : volume S_dom < ⊤ :=
      lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨measure_Ioo_lt_top, measure_Ioo_lt_top⟩)
    have hIco_fin : volume (Ico (0 : ℝ) 1) < ⊤ := measure_Ico_lt_top
    have hvol01 : volume.real (Ico (0 : ℝ) 1) = 1 := by rw [Measure.real_def, Real.volume_Ico]; norm_num
    have hterm : ∀ i : Bool, |∫ s in S_dom, ∫ x in Ico (0 : ℝ) 1,
        ψ (s, i, shearedQP (fun s => pre.delay k i (s / h)) s x)| ≤ 2 * C * B0 := fun i => by
      have h1 := norm_setIntegral_le_of_norm_le_const (hs := hS_fin)
        (f := fun s => ∫ x in Ico (0 : ℝ) 1, ψ (s, i, shearedQP (fun s => pre.delay k i (s / h)) s x)) (C := B0)
        (fun s _ => by
          have h2 := norm_setIntegral_le_of_norm_le_const (hs := hIco_fin)
            (f := fun x => ψ (s, i, shearedQP (fun s => pre.delay k i (s / h)) s x)) (C := B0)
            (fun x _ => by rw [Real.norm_eq_abs]; exact hB_le _)
          simpa [hvol01] using h2)
      rw [Real.norm_eq_abs, hvol_S] at h1
      have : 2 * (C' - δ) ≤ 2 * C := by dsimp [C']; linarith
      nlinarith
    calc |I_osc| ≤ ∑ i : Bool, |∫ s in S_dom, ∫ x in Ico (0 : ℝ) 1,
            ψ (s, i, shearedQP (fun s => pre.delay k i (s / h)) s x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Bool, (2 * C * B0) := Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * C * B0 := by simp; ring
  obtain ⟨hcar_pos, hcomp_ratio_bd, hpref_err⟩ :=
    carrier_strip_error_bound hC hδ0 h2δC hh hc_pos hMa_nn hB0_pos hMa_lt
      harea_n hδ_err hMa_tail hrat_hi hrat_lo hIosc_bd
  have hcar_ne_top : SmallParameterStandardMap.area (pre.sec k).carrier ≠ ⊤ := fun htop => by
    rw [htop] at hcar_pos; simp at hcar_pos
  let f_k (z : SmallParameterStandardMap.Torus) : ℝ := ψ (pre.fastLift k z)
  have hf_int : IntegrableOn f_k (pre.sec k).carrier SmallParameterStandardMap.area :=
    IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hcar_ne_top)
      (hψ_cont.measurable.comp (pre.measurable_fastLift k)).aestronglyMeasurable B0
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB_le _)
  have hprob_split : (∫ z, f_k z ∂(pre.sec k).prob) =
      (SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (∫ z in A_strip, f_k z ∂SmallParameterStandardMap.area) +
      (SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (∫ z in (pre.sec k).carrier \ A_strip, f_k z ∂SmallParameterStandardMap.area) := by
    dsimp [SmallParameterStandardMap.ReturnSection.prob]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_add]
    congr 1
    rw [← setIntegral_union disjoint_sdiff_self_right ((pre.sec k).measurable_carrier.diff hA_strip_meas)
      (hf_int.mono_set hA_strip_sub) (hf_int.mono_set sdiff_subset), union_sdiff_cancel hA_strip_sub]
  have hstrip_val : (∫ z in A_strip, f_k z ∂SmallParameterStandardMap.area) = (c_area / h) * I_osc := by
    rw [setIntegral_union hA_disj (hstrip false).1 (hf_int.mono_set (hstrip true).2.1) (hf_int.mono_set (hstrip false).2.1),
      (hstrip true).2.2.2, (hstrip false).2.2.2, ← mul_add]
    dsimp only [I_osc, c_area, h, S_dom, C']
    rw [Fintype.sum_bool]
  have hcomp_err : |(SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ *
      (∫ z in (pre.sec k).carrier \ A_strip, f_k z ∂SmallParameterStandardMap.area)| ≤ ε / 6 + ε / 12 := by
    have hcomp_area : (SmallParameterStandardMap.area ((pre.sec k).carrier \ A_strip)).toReal =
        (SmallParameterStandardMap.area (pre.sec k).carrier).toReal - c_area * (4 * (C - 2 * δ) / h) := by
      have hsub_m := measure_sdiff hA_strip_sub hA_strip_meas.nullMeasurableSet
        (ne_top_of_le_ne_top hcar_ne_top (measure_mono hA_strip_sub))
      rw [hsub_m, ENNReal.toReal_sub_of_le (measure_mono hA_strip_sub) hcar_ne_top,
        harea_strip, ENNReal.toReal_ofReal (by positivity)]
    have hcomp_fin : SmallParameterStandardMap.area ((pre.sec k).carrier \ A_strip) < ⊤ :=
      lt_of_le_of_lt (measure_mono sdiff_subset) (lt_top_iff_ne_top.mpr hcar_ne_top)
    have hle := norm_setIntegral_le_of_norm_le_const (hs := hcomp_fin) (f := f_k) (C := B0)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hB_le _)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcar_pos)]
    have hle' : |(∫ z in (pre.sec k).carrier \ A_strip, f_k z ∂SmallParameterStandardMap.area)| ≤
        B0 * (SmallParameterStandardMap.area ((pre.sec k).carrier \ A_strip)).toReal := by
      simpa [Real.norm_eq_abs, Measure.real_def] using hle
    calc (SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * |(∫ z in (pre.sec k).carrier \ A_strip, f_k z ∂SmallParameterStandardMap.area)|
        ≤ (SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (B0 * (SmallParameterStandardMap.area ((pre.sec k).carrier \ A_strip)).toReal) :=
          mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hcar_pos.le)
      _ = B0 * (((SmallParameterStandardMap.area (pre.sec k).carrier).toReal - c_area * (4 * (C - 2 * δ) / h)) /
            (SmallParameterStandardMap.area (pre.sec k).carrier).toReal) := by rw [hcomp_area]; ring
      _ ≤ ε / 6 + ε / 12 := hcomp_ratio_bd
  have hlim_trim : |(4 * C)⁻¹ * (∑ i : Bool, ∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea) -
      ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C| ≤ ε / 6 :=
    (limitingMeasure_strip_trim_le hC hδ0 h2δC hB0_pos.le ψ hψ_cont hB_le).trans
      (by linarith [hδ_err, show 0 ≤ B0 * (2 * δ / C) by positivity])
  have hosc_lt : |(4 * C)⁻¹ * I_osc - (4 * C)⁻¹ *
      ∑ i : Bool, ∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea| < ε / 6 := by
    simpa [Metric.mem_ball, Real.dist_eq, I_osc, k, h] using hosc_n
  rw [Real.dist_eq]
  change |(∫ z, f_k z ∂(pre.sec k).prob) - ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C| < ε
  rw [hprob_split, hstrip_val, ← mul_assoc]
  have hdecomp :
      ((SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (c_area / h) * I_osc +
        (SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * ∫ z in (pre.sec k).carrier \ A_strip, f_k z ∂SmallParameterStandardMap.area) -
      ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C =
      ((SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (c_area / h) - (4 * C)⁻¹) * I_osc +
      (SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (∫ z in (pre.sec k).carrier \ A_strip, f_k z ∂SmallParameterStandardMap.area) +
      ((4 * C)⁻¹ * I_osc - (4 * C)⁻¹ * ∑ i : Bool, ∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea) +
      ((4 * C)⁻¹ * (∑ i : Bool, ∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea) -
        ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C) := by ring
  rw [hdecomp]
  have ht1 := abs_add_le
    (((SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (c_area / h) - (4 * C)⁻¹) * I_osc +
      (SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (∫ z in (pre.sec k).carrier \ A_strip, f_k z ∂SmallParameterStandardMap.area) +
      ((4 * C)⁻¹ * I_osc - (4 * C)⁻¹ * ∑ i : Bool, ∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea))
    ((4 * C)⁻¹ * (∑ i : Bool, ∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea) -
      ∫ x, ψ x ∂SmallParameterStandardMap.limitingMeasure C)
  have ht2 := abs_add_le
    (((SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (c_area / h) - (4 * C)⁻¹) * I_osc +
      (SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (∫ z in (pre.sec k).carrier \ A_strip, f_k z ∂SmallParameterStandardMap.area))
    ((4 * C)⁻¹ * I_osc - (4 * C)⁻¹ * ∑ i : Bool, ∫ s in S_dom, ∫ qp : SmallParameterStandardMap.RadianTorus, ψ (s, i, qp) ∂SmallParameterStandardMap.radianArea)
  have ht3 := abs_add_le
    (((SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (c_area / h) - (4 * C)⁻¹) * I_osc)
    ((SmallParameterStandardMap.area (pre.sec k).carrier).toReal⁻¹ * (∫ z in (pre.sec k).carrier \ A_strip, f_k z ∂SmallParameterStandardMap.area))
  linarith

end SmallParameterStandardMap.ReturnGeom.R02
