module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c1b_EndpointDomination
public import SmallParameterStandardMap.TwoPeak.R18.Step7a2b1c_PeakDensities
public import SmallParameterStandardMap.TwoPeak.R18.Step7a2b2a_SmoothedLaw

@[expose] public section

/-!
# `R18` Step 7a2b2b1: Smoothed Peak-Coordinate Space & Pushforward Law (`R05` L92–95)

Defines `normSelMeas`, `PeakDispMatch`, `PeakSmoothSpace K`, `peakSmoothRefMeas SD K`,
`peakSmoothProj SL K b_nat r_nat`, and `peakSmoothShiftEquiv K τ`, and proves:
- `dyadicScale_exp_bounds`: two-sided exponential comparison of `2^{⌈l / log 2⌉ - b}` with `e^l 2^{-b}`,
- `exists_peakSmooth_density`: exact pushforward identity
  `Measure.map (peakSmoothProj ...) (normSelMeas × Unif[0, 1)) = (peakSmoothRefMeas SD K).withDensity (ofReal ∘ f_sm)`
  together with the monotone densities `(f_d, g_d)` on every sector `s : Fin 4`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

lemma isProbabilityMeasure_normSelMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J : ℝ} {Sel : Set (LiftState Torus × ℝ)}
    (hpos : 0 < (highPairMeas SL J Sel).toReal) :
    IsProbabilityMeasure (normSelMeas SL J Sel) := by
  have hlt : highPairMeas SL J Sel < ⊤ :=
    lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (by
      rw [highPairMeas, pairMeas, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact measure_mono fun _ h => h.1)) (pairMeas_univ_lt_top SL)
  have hne0 : highPairMeas SL J Sel ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨?_⟩
  dsimp only [normSelMeas]
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne0 hlt.ne

/-- Exact displacement match predicate between two peak-rooted pairs `(p, p')` at shift `τ` with
angle tolerance `δ_e` and relative position tolerance `δ_x`. -/
def PeakDispMatch {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (τ δ_e δ_x : ℝ)
    (p p' : LiftState Torus × ℝ) : Prop :=
  let q := toPeakEnd SL p
  let q' := toPeakEnd SL p'
  let z := q.1.1 0
  let z' := q'.1.1 0
  let e := q.1.2.1 0
  let e' := q'.1.2.1 0
  let v := peakCoordAxis e
  q'.2 = q.2 ∧
  (F.sec k).sheet z' = (F.sec k).sheet z ∧
  peakCoordAxis e' = v ∧
  sheetTransCoord F k (unitSector e) z' = sheetTransCoord F k (unitSector e) z ∧
  norm2 (e' - e) ≤ δ_e ∧
  norm2 ((F.phaseLift k z' - F.phaseLift k z, (F.sec k).energy z' - (F.sec k).energy z) -
    (Real.exp (-q.2) * (τ / det2 e v)) • v) ≤ δ_x * Real.exp (-q.2)

lemma dyadicScale_exp_bounds {b l : ℕ} (hb : b ≤ l) :
    let m := Nat.ceil ((l : ℝ) / Real.log 2) - b
    (2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ (-(b : ℤ)) * Real.exp (l : ℝ) ∧
    (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ) ^ (b : ℤ) * Real.exp (-(l : ℝ)) := by
  intro m
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hceil_ge : (l : ℝ) / Real.log 2 ≤ (Nat.ceil ((l : ℝ) / Real.log 2) : ℝ) := Nat.le_ceil _
  have hceil_lt : (Nat.ceil ((l : ℝ) / Real.log 2) : ℝ) < (l : ℝ) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg l) hlog2.le)
  have hbl : b ≤ Nat.ceil ((l : ℝ) / Real.log 2) := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp two_pos]; linarith [Real.add_one_le_exp 1]
    have h1 : (b : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hb
    have h2 : (l : ℝ) ≤ (l : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr (mul_le_of_le_one_right (Nat.cast_nonneg l) hlog2_le)
    exact_mod_cast (h1.trans (h2.trans hceil_ge))
  have hm_cast : (m : ℝ) = (Nat.ceil ((l : ℝ) / Real.log 2) : ℝ) - (b : ℝ) := Nat.cast_sub hbl
  have h2rpow : ∀ t : ℝ, (2 : ℝ) ^ t = Real.exp (t * Real.log 2) := fun t => by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
  constructor
  · have hle : (m : ℝ) ≤ (l : ℝ) / Real.log 2 + 1 - (b : ℝ) := by linarith
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
      _ ≤ (2 : ℝ) ^ ((l : ℝ) / Real.log 2 + 1 - (b : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hle
      _ = Real.exp (((l : ℝ) / Real.log 2 + 1 - (b : ℝ)) * Real.log 2) := h2rpow _
      _ = Real.exp ((l : ℝ) + Real.log 2 + -(b : ℝ) * Real.log 2) := by congr 1; field_simp [hlog2.ne']; ring
      _ = Real.exp (l : ℝ) * Real.exp (Real.log 2) * Real.exp (-(b : ℝ) * Real.log 2) := by
          rw [Real.exp_add, Real.exp_add]
      _ = 2 * (2 : ℝ) ^ (-(b : ℤ)) * Real.exp (l : ℝ) := by
          rw [Real.exp_log two_pos, ← h2rpow (-(b : ℝ)), show (-(b : ℝ)) = ((-(b : ℤ) : ℤ) : ℝ) by push_cast; ring,
            Real.rpow_intCast]
          ring
  · have hge : (l : ℝ) / Real.log 2 - (b : ℝ) ≤ (m : ℝ) := by linarith
    calc (2 : ℝ)⁻¹ ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
      _ ≤ (2 : ℝ) ^ ((b : ℝ) - (l : ℝ) / Real.log 2) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = Real.exp (((b : ℝ) - (l : ℝ) / Real.log 2) * Real.log 2) := h2rpow _
      _ = Real.exp ((b : ℝ) * Real.log 2 + -(l : ℝ)) := by congr 1; field_simp [hlog2.ne']; ring
      _ = Real.exp ((b : ℝ) * Real.log 2) * Real.exp (-(l : ℝ)) := Real.exp_add _ _
      _ = (2 : ℝ) ^ (b : ℤ) * Real.exp (-(l : ℝ)) := by
          rw [← h2rpow (b : ℝ), show (b : ℝ) = ((b : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]

/-- Discrete index `(sector, fine direction bin, integer height)` for smoothed peak coordinates. -/
abbrev PeakSmoothIdx (K : ℕ) := Fin 4 × Fin (K + 1) × ℕ

/-- Smoothed peak-coordinate space `((s, j, l), ((sheet, θ, trans), active_sm))`. -/
abbrev PeakSmoothSpace (K : ℕ) := PeakSmoothIdx K × ((Bool × ℝ × ℝ) × ℝ)

/-- Reference `σ`-finite measure on `PeakSmoothSpace K`. -/
noncomputable def peakSmoothRefMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (K : ℕ) :
    Measure (PeakSmoothSpace K) :=
  Measure.sum fun idx : PeakSmoothIdx K =>
    Measure.map (Prod.mk idx) ((sheetFibMeas SD idx.1).prod (volume : Measure ℝ))

lemma sFinite_peakSmoothRefMeas {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (K : ℕ) :
    SFinite (peakSmoothRefMeas SD K) := by
  classical
  obtain ⟨g, hg⟩ := exists_injective_nat (PeakSmoothIdx K × ℤ)
  let piece (p : PeakSmoothIdx K × ℤ) : Measure (PeakSmoothSpace K) :=
    Measure.map (Prod.mk p.1)
      ((sheetFibMeas SD p.1.1).prod (volume.restrict (Ico (p.2 : ℝ) ((p.2 : ℝ) + 1))))
  let m (n : ℕ) : Measure (PeakSmoothSpace K) :=
    if h : ∃ p, g p = n then piece (Classical.choose h) else 0
  have hm_eq : ∀ p, m (g p) = piece p := fun p => by
    dsimp only [m]; split_ifs with h
    · congr 1; exact hg (Classical.choose_spec h)
    · exact absurd ⟨p, rfl⟩ h
  have hm_fin : ∀ n, IsFiniteMeasure (m n) := fun n => by
    dsimp only [m]; split_ifs with h
    · have := isFiniteMeasure_sheetFibMeas SD (Classical.choose h).1.1
      refine ⟨?_⟩
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ,
        ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
    · infer_instance
  have hvol_sum : (volume : Measure ℝ) = Measure.sum fun z : ℤ => volume.restrict (Ico (z : ℝ) ((z : ℝ) + 1)) := by
    have hunion : (⋃ z : ℤ, Ico (z : ℝ) ((z : ℝ) + 1)) = univ := by
      ext x; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
      exact ⟨Int.floor x, Int.floor_le x, Int.lt_floor_add_one x⟩
    have hdisj : Pairwise fun z₁ z₂ : ℤ => Disjoint (Ico (z₁ : ℝ) ((z₁ : ℝ) + 1)) (Ico (z₂ : ℝ) ((z₂ : ℝ) + 1)) :=
      fun z₁ z₂ hne => disjoint_left.mpr fun x h1 h2 => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (z₁ : ℝ) + 1 ≤ (z₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          linarith [h1.2, h2.1]
        · have : (z₂ : ℝ) + 1 ≤ (z₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          linarith [h2.2, h1.1]
    conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hunion,
      Measure.restrict_iUnion hdisj fun _ => measurableSet_Ico]
  refine ⟨⟨m, hm_fin, Measure.ext fun A hA => ?_⟩⟩
  rw [Measure.sum_apply _ hA, peakSmoothRefMeas, Measure.sum_apply _ hA]
  have htsum_g : ∑' n : ℕ, m n A = ∑' p : PeakSmoothIdx K × ℤ, piece p A := by
    rw [← hg.tsum_eq (f := fun n => m n A) (fun n hn => by
      by_contra hnot
      exact hn (by
        change (if h : ∃ p, g p = n then piece (Classical.choose h) else 0) A = 0
        split_ifs with h
        · exact absurd h hnot
        · rfl))]
    exact tsum_congr fun p => by rw [hm_eq p]
  rw [htsum_g, ENNReal.tsum_prod' (f := fun p : PeakSmoothIdx K × ℤ => piece p A)]
  refine tsum_congr fun idx => ?_
  have := isFiniteMeasure_sheetFibMeas SD idx.1
  have hAi : MeasurableSet (Prod.mk idx ⁻¹' A) := hA.preimage measurable_prodMk_left
  rw [Measure.map_apply measurable_prodMk_left hA, Measure.prod_apply hAi]
  simp_rw [piece, Measure.map_apply measurable_prodMk_left hA, Measure.prod_apply hAi]
  have hm_sl : ∀ z : ℤ, Measurable fun y : Bool × ℝ × ℝ =>
      (volume.restrict (Ico (z : ℝ) ((z : ℝ) + 1))) (Prod.mk y ⁻¹' (Prod.mk idx ⁻¹' A)) := fun z => by
    have heq : (fun y : Bool × ℝ × ℝ => (volume.restrict (Ico (z : ℝ) ((z : ℝ) + 1))) (Prod.mk y ⁻¹' (Prod.mk idx ⁻¹' A))) =
        fun y => ∫⁻ x, (Prod.mk idx ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) (y, x) ∂(volume.restrict (Ico (z : ℝ) ((z : ℝ) + 1))) := by
      funext y
      rw [← lintegral_indicator_one (hAi.preimage measurable_prodMk_left)]
      exact lintegral_congr fun x => by
        by_cases hx : (y, x) ∈ Prod.mk idx ⁻¹' A
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Prod.mk y ⁻¹' (Prod.mk idx ⁻¹' A) from hx)]; rfl
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ Prod.mk y ⁻¹' (Prod.mk idx ⁻¹' A) from hx)]
    rw [heq]; exact (measurable_const.indicator hAi).lintegral_prod_right'
  rw [← lintegral_tsum fun z => (hm_sl z).aemeasurable]
  refine lintegral_congr fun y => ?_
  conv_lhs => rw [hvol_sum]
  rw [Measure.sum_apply _ (hAi.preimage measurable_prodMk_left)]

/-- Dyadic scale `m_sc(l) + r_nat` used in the smoothed peak projection. -/
noncomputable def peakDyadicScale (b_nat r_nat l : ℕ) : ℕ :=
  (Nat.ceil ((l : ℝ) / Real.log 2) - b_nat) + r_nat

lemma measurable_dyadicSmooth_indexed (k : ℕ → ℕ) :
    Measurable fun p : ℕ × (ℝ × ℝ) => dyadicSmooth (k p.1) p.2.1 p.2.2 :=
  measurable_from_prod_countable_right fun l => measurable_dyadicSmooth (k l)

/-- Peak-end dyadic-cell smoothed projection `(q, u) ↦ ((s, j, l), ((sheet, θ, trans), dyadicSmooth ...))`. -/
noncomputable def peakSmoothProjQ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (_SL : SectionStationaryLift h_mult b C F C₂ k) (K b_nat r_nat : ℕ)
    (qu : (LiftState Torus × ℝ) × ℝ) : PeakSmoothSpace K :=
  let tag := unitTag K (qu.1.1.2.1 0)
  let l := Nat.floor qu.1.2
  let z₀ := qu.1.1.1 0
  ((tag.1, tag.2, l), (((F.sec k).sheet z₀, qu.1.2 - (l : ℝ), sheetTransCoord F k tag.1 z₀),
    dyadicSmooth (peakDyadicScale b_nat r_nat l) (sheetActiveCoord F k tag.1 z₀) qu.2))

lemma measurable_peakSmoothProjQ {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (K b_nat r_nat : ℕ) :
    Measurable (peakSmoothProjQ SL K b_nat r_nat) := by
  have htag_m : Measurable fun qu : (LiftState Torus × ℝ) × ℝ => unitTag K (qu.1.1.2.1 0) :=
    (measurable_unitTag K).comp ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))))
  have hl_m : Measurable fun qu : (LiftState Torus × ℝ) × ℝ => Nat.floor qu.1.2 :=
    Nat.measurable_floor.comp (measurable_snd.comp measurable_fst)
  have hidx_m : Measurable fun qu : (LiftState Torus × ℝ) × ℝ =>
      ((unitTag K (qu.1.1.2.1 0)).1, (unitTag K (qu.1.1.2.1 0)).2, Nat.floor qu.1.2) :=
    (measurable_fst.comp htag_m).prodMk ((measurable_snd.comp htag_m).prodMk hl_m)
  have hz₀_m : Measurable fun qu : (LiftState Torus × ℝ) × ℝ => qu.1.1.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have hθ_m : Measurable fun qu : (LiftState Torus × ℝ) × ℝ => qu.1.2 - (Nat.floor qu.1.2 : ℝ) :=
    (measurable_snd.comp measurable_fst).sub ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp hl_m)
  have htr_m : Measurable fun qu : (LiftState Torus × ℝ) × ℝ =>
      sheetTransCoord F k (unitTag K (qu.1.1.2.1 0)).1 (qu.1.1.1 0) :=
    (measurable_from_prod_countable_right (f := fun p : Fin 4 × Torus => sheetTransCoord F k p.1 p.2)
      fun s => measurable_sheetTransCoord F k s).comp ((measurable_fst.comp htag_m).prodMk hz₀_m)
  have hact_m : Measurable fun qu : (LiftState Torus × ℝ) × ℝ =>
      sheetActiveCoord F k (unitTag K (qu.1.1.2.1 0)).1 (qu.1.1.1 0) :=
    (measurable_from_prod_countable_right (f := fun p : Fin 4 × Torus => sheetActiveCoord F k p.1 p.2)
      fun s => measurable_sheetActiveCoord F k s).comp ((measurable_fst.comp htag_m).prodMk hz₀_m)
  have hsm_m : Measurable ((fun p : ℕ × (ℝ × ℝ) => dyadicSmooth (peakDyadicScale b_nat r_nat p.1) p.2.1 p.2.2) ∘
      fun qu : (LiftState Torus × ℝ) × ℝ => (Nat.floor qu.1.2,
        (sheetActiveCoord F k (unitTag K (qu.1.1.2.1 0)).1 (qu.1.1.1 0), qu.2))) :=
    (measurable_dyadicSmooth_indexed (peakDyadicScale b_nat r_nat)).comp (hl_m.prodMk (hact_m.prodMk measurable_snd))
  exact hidx_m.prodMk ((((F.sec k).measurable_sheet.comp hz₀_m).prodMk (hθ_m.prodMk htr_m)).prodMk hsm_m)

/-- Dyadic-cell smoothed projection `(p, u) ↦ ((s, j, l), ((sheet, θ, trans), dyadicSmooth ...))`. -/
noncomputable def peakSmoothProj {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (K b_nat r_nat : ℕ)
    (pu : (LiftState Torus × ℝ) × ℝ) : PeakSmoothSpace K :=
  peakSmoothProjQ SL K b_nat r_nat (toPeakEnd SL pu.1, pu.2)

lemma measurable_peakSmoothProj {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (K b_nat r_nat : ℕ) :
    Measurable (peakSmoothProj SL K b_nat r_nat) :=
  (measurable_peakSmoothProjQ SL K b_nat r_nat).comp ((measurable_toPeakEnd SL).prodMap measurable_id)

/-- Fiberwise shift amount `unitSectorSign s * (τ / d₀) * exp(-(l + θ))` on `PeakSmoothSpace K`. -/
noncomputable def peakSmoothShiftAmt (K : ℕ) (τ : ℝ) (p : PeakSmoothIdx K × (Bool × ℝ × ℝ)) : ℝ :=
  unitSectorSign p.1.1 * (τ / unitTagDet K (p.1.1, p.1.2.1)) * Real.exp (-((p.1.2.2 : ℝ) + p.2.2.1))

lemma measurable_peakSmoothShiftAmt (K : ℕ) (τ : ℝ) : Measurable (peakSmoothShiftAmt K τ) :=
  measurable_from_prod_countable_right fun _ => by
    dsimp only [peakSmoothShiftAmt]
    exact measurable_const.mul (Real.measurable_exp.comp ((measurable_const.add (measurable_fst.comp measurable_snd)).neg))

/-- Reference-measure-preserving fiberwise translation equivalence on `PeakSmoothSpace K`. -/
noncomputable def peakSmoothShiftEquiv (K : ℕ) (τ : ℝ) :
    PeakSmoothSpace K ≃ᵐ PeakSmoothSpace K :=
  sumFiberTranslateEquiv (peakSmoothShiftAmt K τ) (measurable_peakSmoothShiftAmt K τ)

lemma measurePreserving_peakSmoothShiftEquiv {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (K : ℕ) (τ : ℝ) :
    MeasurePreserving (peakSmoothShiftEquiv K τ) (peakSmoothRefMeas SD K) (peakSmoothRefMeas SD K) := by
  have : ∀ idx : PeakSmoothIdx K, IsFiniteMeasure (sheetFibMeas SD idx.1) := fun idx =>
    isFiniteMeasure_sheetFibMeas SD idx.1
  exact measurePreserving_sumFiberTranslate (fun idx : PeakSmoothIdx K => sheetFibMeas SD idx.1)
    (peakSmoothShiftAmt K τ) (measurable_peakSmoothShiftAmt K τ)

/-- Bundled monotone densities `(f_d, g_d)` and exact smoothed density `f_sm` for
`peakSmoothProj SL K b_nat r_nat` on `normSelMeas SL J Sel × Unif[0, 1)`. -/
theorem exists_peakSmooth_density {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {J : ℝ} {Sel : Set (LiftState Torus × ℝ)} (hSel : MeasurableSet Sel)
    (hSel_pos : 0 < (highPairMeas SL J Sel).toReal)
    {K b_nat r_nat : ℕ} (hJ1 : 1 ≤ J) :
    let l₀ : ℕ := Nat.floor J
    let M : ℝ := 5 + 24 * C₂
    let m_sc (l : ℕ) : ℕ := Nat.ceil ((l : ℝ) / Real.log 2) - b_nat
    let P_ext : Measure ((LiftState Torus × ℝ) × ℝ) :=
      (normSelMeas SL J Sel).prod (volume.restrict (Ico (0 : ℝ) 1))
    ∃ (f_d : Fin 4 → ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ)
      (g_d : Fin 4 → Fin (K + 1) → ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ),
      let f_sm (z : PeakSmoothSpace K) : ℝ :=
        if l₀ ≤ z.1.2.2 then
          (highPairMeas SL J Sel).toReal⁻¹ *
            dyadicAvg (m_sc z.1.2.2 + r_nat) (fun x => g_d z.1.1 z.1.2.1 z.1.2.2 (z.2.1, x)) z.2.2
        else 0
      (∀ s l, Measurable (f_d s l)) ∧ (∀ s j l, Measurable (g_d s j l)) ∧
      (∀ s j l p, 0 ≤ g_d s j l p) ∧ (∀ s j l p, g_d s j l p ≤ f_d s l p) ∧ (∀ s l p, f_d s l p ≤ 1) ∧
      (∀ s l y x, sheetActiveRad SD s < |x| → f_d s l (y, x) = 0) ∧
      (∀ s l p, f_d s (l + 1) p ≤ f_d s l p) ∧
      (∀ (s : Fin 4) (l₀' N' : ℕ), ∑ m ∈ Finset.range N', ∫ p, f_d s (l₀' + m) p ∂((sheetFibMeas SD s).prod volume) ≤ M) ∧
      (∀ (s : Fin 4) (l : ℕ), 1 ≤ l → ∫ p, f_d s l p ∂((sheetFibMeas SD s).prod volume) ≤ M / (l : ℝ)) ∧
      (∀ (s : Fin 4) (l₀' r' N' : ℕ), ∑ j : Fin (K + 1), ∑ m ∈ Finset.range N',
        ∫ p, |g_d s j (l₀' + m + r') p - g_d s j (l₀' + m) p| ∂((sheetFibMeas SD s).prod volume) ≤
          peakShiftVar SL J Sel r') ∧
      Measurable f_sm ∧ (∀ z, 0 ≤ f_sm z) ∧
      Integrable f_sm (peakSmoothRefMeas SD K) ∧
      ∫ z, f_sm z ∂(peakSmoothRefMeas SD K) = 1 ∧
      Measure.map (peakSmoothProj SL K b_nat r_nat) P_ext =
        (peakSmoothRefMeas SD K).withDensity (fun z => ENNReal.ofReal (f_sm z)) := by
  intro l₀ M m_sc P_ext
  have hP_prob : IsProbabilityMeasure (normSelMeas SL J Sel) := isProbabilityMeasure_normSelMeas SL hSel_pos
  have hI01_prob : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
  have hPext_prob : IsProbabilityMeasure P_ext := inferInstance
  have hprob_SL := SL.isProb
  have hJ0 : 0 < J := by linarith
  have hdens_all : ∀ s : Fin 4, ∃ (f_d : ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ)
      (g_d : Fin (K + 1) → ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ),
      (∀ l, Measurable (f_d l)) ∧ (∀ j l, Measurable (g_d j l)) ∧
      (∀ j l p, 0 ≤ g_d j l p) ∧ (∀ j l p, g_d j l p ≤ f_d l p) ∧ (∀ l p, f_d l p ≤ 1) ∧
      (∀ l y x, sheetActiveRad SD s < |x| → f_d l (y, x) = 0) ∧
      (∀ l p, f_d (l + 1) p ≤ f_d l p) ∧
      (∀ l₀' N' : ℕ, ∑ m ∈ Finset.range N', ∫ p, f_d (l₀' + m) p ∂((sheetFibMeas SD s).prod volume) ≤ M) ∧
      (∀ l : ℕ, 1 ≤ l → ∫ p, f_d l p ∂((sheetFibMeas SD s).prod volume) ≤ M / (l : ℝ)) ∧
      (∀ j l, ((sheetFibMeas SD s).prod volume).withDensity (fun p => ENNReal.ofReal (g_d j l p)) =
        Measure.map (fun q : LiftState Torus × ℝ => (((F.sec k).sheet (q.1.1 0), q.2 - (l : ℝ),
            sheetTransCoord F k s (q.1.1 0)), sheetActiveCoord F k s (q.1.1 0)))
          ((SL.ν.prod volume).restrict
            (selPeakSet SL J Sel ∩ { q | (l : ℝ) ≤ q.2 ∧ q.2 < (l : ℝ) + 1 ∧ unitTag K (q.1.2.1 0) = (s, j) }))) ∧
      (∀ l₀' r' N' : ℕ, ∑ j : Fin (K + 1), ∑ m ∈ Finset.range N',
        ∫ p, |g_d j (l₀' + m + r') p - g_d j (l₀' + m) p| ∂((sheetFibMeas SD s).prod volume) ≤
          peakShiftVar SL J Sel r') := fun s => by
    obtain ⟨fd, gd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := exists_monotone_peak_densities SD SL hJ1 hSel K s
    refine ⟨fd, gd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun l₀' r' N' => (h11 l₀' r' N').trans ?_⟩
    let μP := SL.ν.prod (volume : Measure ℝ)
    let sh_r : LiftState Torus × ℝ → LiftState Torus × ℝ := fun q => (q.1, q.2 + (r' : ℝ))
    have hsh_mp : MeasurePreserving sh_r μP μP :=
      (MeasurePreserving.id SL.ν).prod ⟨measurable_add_const _, map_add_right_eq_self volume _⟩
    have hE₂_fin : μP (selPeakSet SL J Sel) < ⊤ := by
      obtain ⟨_, hmap_high, _⟩ := map_toPeakEnd_pairMeas_and_highPairMeas SL
      have h1' : highPairMeas SL J univ = μP { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } := by
        have h := congrArg (fun ν : Measure _ => ν univ) (hmap_high J hJ0)
        rwa [Measure.map_apply (measurable_toPeakEnd SL) MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ] at h
      refine lt_of_le_of_lt (measure_mono (show selPeakSet SL J Sel ⊆
          { q | J ≤ q.2 ∧ ENNReal.ofReal q.2 < peakPersist (SL.H q.1) q.1.2.2 } from
          fun _ h => ⟨h.1, h.2.1⟩)) ?_
      rw [← h1']; refine lt_of_le_of_lt ?_ (pairMeas_univ_lt_top SL)
      rw [highPairMeas, pairMeas, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact measure_mono fun _ h => h.1
    have hsym_fin : μP (symmDiff (sh_r ⁻¹' selPeakSet SL J Sel) (selPeakSet SL J Sel)) ≠ ⊤ := by
      have h1' : μP (sh_r ⁻¹' selPeakSet SL J Sel) < ⊤ := by
        rwa [hsh_mp.measure_preimage (measurableSet_selPeakSet SL J hSel).nullMeasurableSet]
      have hsub : symmDiff (sh_r ⁻¹' selPeakSet SL J Sel) (selPeakSet SL J Sel) ⊆
          (sh_r ⁻¹' selPeakSet SL J Sel) ∪ selPeakSet SL J Sel :=
        fun _ h => by rcases h with h1 | h2; exact Or.inl h1.1; exact Or.inr h2.1
      exact (lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨h1', hE₂_fin⟩))).ne
    exact ENNReal.toReal_mono hsym_fin (measure_mono inter_subset_right)
  choose f_d g_d hf_m hg_m hg0 hgf hf1 hf_supp hf_mono hsum_f htail_f hwd_g hvar_g using hdens_all
  let c_sel : ℝ := (highPairMeas SL J Sel).toReal⁻¹
  have hc_pos : 0 < c_sel := inv_pos.mpr hSel_pos
  let f_sm (z : PeakSmoothSpace K) : ℝ :=
    if l₀ ≤ z.1.2.2 then c_sel * dyadicAvg (m_sc z.1.2.2 + r_nat) (fun x => g_d z.1.1 z.1.2.1 z.1.2.2 (z.2.1, x)) z.2.2 else 0
  have hf_sm_m : Measurable f_sm := by
    refine measurable_from_prod_countable_right fun idx => ?_
    dsimp only [f_sm]; split_ifs
    · exact (measurable_dyadicAvg_prod (m_sc idx.2.2 + r_nat) (hg_m idx.1 idx.2.1 idx.2.2)).const_mul c_sel
    · exact measurable_const
  have hf_sm_nn : ∀ z, 0 ≤ f_sm z := fun z => by
    dsimp only [f_sm]; split_ifs
    · exact mul_nonneg hc_pos.le (dyadicAvg_nonneg (fun x => hg0 z.1.1 z.1.2.1 z.1.2.2 (z.2.1, x)) z.2.2)
    · exact le_rfl
  have hg_supp : ∀ s j l y x, sheetActiveRad SD s < |x| → g_d s j l (y, x) = 0 := fun s j l y x hx =>
    le_antisymm ((hgf s j l (y, x)).trans_eq (hf_supp s l y x hx)) (hg0 s j l (y, x))
  have hg_slice : ∀ s j l y, Integrable (fun x => g_d s j l (y, x)) volume := fun s j l y => by
    have hrad_nn : 0 ≤ sheetActiveRad SD s := (sheetFibMeas_enlarged_vol_le SD s).1
    have hfinI : (volume : Measure ℝ) (Icc (-(sheetActiveRad SD s)) (sheetActiveRad SD s)) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    refine ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C := (1 : ℝ)) hfinI.ne)).mono'
      ((hg_m s j l).comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s j l (y, x))]
    by_cases hx : x ∈ Icc (-(sheetActiveRad SD s)) (sheetActiveRad SD s)
    · rw [Set.indicator_of_mem hx]; exact (hgf s j l (y, x)).trans (hf1 s l (y, x))
    · rw [Set.indicator_of_notMem hx]
      have hgt : sheetActiveRad SD s < |x| := by
        rw [mem_Icc] at hx; rcases not_and_or.mp hx with h | h <;> push Not at h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      rw [hg_supp s j l y x hgt]
  have hlaw_sm : Measure.map (peakSmoothProj SL K b_nat r_nat) P_ext =
      (peakSmoothRefMeas SD K).withDensity (fun z => ENNReal.ofReal (f_sm z)) := by
    have hsel_ne_top : highPairMeas SL J Sel ≠ ⊤ :=
      (lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (by
        rw [highPairMeas, pairMeas, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
        exact measure_mono fun _ h => h.1)) (pairMeas_univ_lt_top SL)).ne
    have hc_ofReal : ENNReal.ofReal c_sel = (highPairMeas SL J Sel)⁻¹ := by
      dsimp only [c_sel]; rw [ENNReal.ofReal_inv_of_pos hSel_pos, ENNReal.ofReal_toReal hsel_ne_top]
    let π_q := peakSmoothProjQ SL K b_nat r_nat
    have hπ_q_m : Measurable π_q := measurable_peakSmoothProjQ SL K b_nat r_nat
    have hfac : Measure.map (peakSmoothProj SL K b_nat r_nat) P_ext =
        (highPairMeas SL J Sel)⁻¹ • Measure.map π_q
          (((SL.ν.prod volume).restrict (selPeakSet SL J Sel)).prod (volume.restrict (Ico (0 : ℝ) 1))) := by
      have hcomp : peakSmoothProj SL K b_nat r_nat = π_q ∘ Prod.map (toPeakEnd SL) id := rfl
      rw [hcomp, ← Measure.map_map hπ_q_m ((measurable_toPeakEnd SL).prodMap measurable_id)]
      dsimp only [P_ext, normSelMeas]
      have hres_fin : IsFiniteMeasure ((highPairMeas SL J).restrict Sel) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hsel_ne_top.lt_top⟩
      have hsmul_prod : (((highPairMeas SL J Sel)⁻¹ • (highPairMeas SL J).restrict Sel).prod
          (volume.restrict (Ico (0 : ℝ) 1))) = (highPairMeas SL J Sel)⁻¹ •
          (((highPairMeas SL J).restrict Sel).prod (volume.restrict (Ico (0 : ℝ) 1))) :=
        Measure.ext fun S hS => by
          rw [Measure.prod_apply hS, Measure.smul_apply, smul_eq_mul, Measure.prod_apply hS,
            lintegral_smul_measure, smul_eq_mul]
      rw [hsmul_prod]
      have hms1 : Measure.map (Prod.map (toPeakEnd SL) id)
          ((highPairMeas SL J Sel)⁻¹ • (((highPairMeas SL J).restrict Sel).prod (volume.restrict (Ico (0 : ℝ) 1)))) =
          (highPairMeas SL J Sel)⁻¹ • Measure.map (Prod.map (toPeakEnd SL) id)
            (((highPairMeas SL J).restrict Sel).prod (volume.restrict (Ico (0 : ℝ) 1))) :=
        Measure.ext fun S hS => by
          rw [Measure.map_apply ((measurable_toPeakEnd SL).prodMap measurable_id) hS, Measure.smul_apply,
            Measure.smul_apply, Measure.map_apply ((measurable_toPeakEnd SL).prodMap measurable_id) hS]
      have hms2 : Measure.map π_q ((highPairMeas SL J Sel)⁻¹ • Measure.map (Prod.map (toPeakEnd SL) id)
          (((highPairMeas SL J).restrict Sel).prod (volume.restrict (Ico (0 : ℝ) 1)))) =
          (highPairMeas SL J Sel)⁻¹ • Measure.map π_q (Measure.map (Prod.map (toPeakEnd SL) id)
            (((highPairMeas SL J).restrict Sel).prod (volume.restrict (Ico (0 : ℝ) 1)))) :=
        Measure.ext fun S hS => by
          rw [Measure.map_apply hπ_q_m hS, Measure.smul_apply, Measure.smul_apply, Measure.map_apply hπ_q_m hS]
      rw [hms1, hms2, ← Measure.map_prod_map _ _ (measurable_toPeakEnd SL) measurable_id,
        map_toPeakEnd_highPairMeas_restrict SL hJ0 hSel, Measure.map_id]
    rw [hfac]
    refine Measure.ext fun A hA => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hπ_q_m hA, withDensity_apply _ hA]
    dsimp only [peakSmoothRefMeas]
    rw [Measure.restrict_sum_of_countable, lintegral_sum_measure]
    let Piece (idx : PeakSmoothIdx K) : Set (LiftState Torus × ℝ) :=
      selPeakSet SL J Sel ∩ { q | (idx.2.2 : ℝ) ≤ q.2 ∧ q.2 < (idx.2.2 : ℝ) + 1 ∧
        unitTag K (q.1.2.1 0) = (idx.1, idx.2.1) }
    have hP_m : ∀ idx : PeakSmoothIdx K, MeasurableSet (Piece idx) := fun idx =>
      (measurableSet_selPeakSet SL J hSel).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          ((measurableSet_lt measurable_snd measurable_const).inter
            (((measurable_unitTag K).comp ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp
              (measurable_fst.comp (measurable_snd.comp measurable_fst)))) (measurableSet_singleton (idx.1, idx.2.1)))))
    have hP_disj : Pairwise fun idx₁ idx₂ : PeakSmoothIdx K => Disjoint (Piece idx₁) (Piece idx₂) := fun i₁ i₂ hne =>
      disjoint_left.mpr fun q h1 h2 => by
        have ht : (i₁.1, i₁.2.1) = (i₂.1, i₂.2.1) := h1.2.2.2.symm.trans h2.2.2.2
        have hl : i₁.2.2 = i₂.2.2 := by
          by_contra hnl; rcases lt_or_gt_of_ne hnl with hlt | hgt
          · have : (i₁.2.2 : ℝ) + 1 ≤ (i₂.2.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith [h1.2.2.1, h2.2.1]
          · have : (i₂.2.2 : ℝ) + 1 ≤ (i₁.2.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith [h2.2.2.1, h1.2.1]
        have ⟨hs, hj⟩ := Prod.mk.inj ht
        exact hne (Prod.ext hs (Prod.ext hj hl))
    have hP_union : (⋃ idx : PeakSmoothIdx K, Piece idx) = selPeakSet SL J Sel := by
      ext q; simp only [mem_iUnion, Piece, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro hq
        have hq0 : 0 ≤ q.2 := hJ0.le.trans hq.1
        exact ⟨((unitTag K (q.1.2.1 0)).1, (unitTag K (q.1.2.1 0)).2, Nat.floor q.2),
          hq, Nat.floor_le hq0, Nat.lt_floor_add_one q.2, rfl⟩
    have hL_sum : (((SL.ν.prod volume).restrict (selPeakSet SL J Sel)).prod (volume.restrict (Ico (0 : ℝ) 1))) (π_q ⁻¹' A) =
        ∑' idx : PeakSmoothIdx K, (((SL.ν.prod volume).restrict (Piece idx)).prod (volume.restrict (Ico (0 : ℝ) 1))) (π_q ⁻¹' A) := by
      have hres_eq : ((SL.ν.prod volume).restrict (selPeakSet SL J Sel)) =
          Measure.sum fun idx : PeakSmoothIdx K => (SL.ν.prod volume).restrict (Piece idx) := by
        rw [← hP_union, Measure.restrict_iUnion hP_disj hP_m]
      rw [Measure.prod_apply (hπ_q_m hA), hres_eq, lintegral_sum_measure]
      exact tsum_congr fun idx => (Measure.prod_apply (hπ_q_m hA)).symm
    rw [hL_sum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun idx => ?_
    rw [Measure.restrict_map measurable_prodMk_left hA,
      lintegral_map (f := fun z => ENNReal.ofReal (f_sm z)) (ENNReal.measurable_ofReal.comp hf_sm_m) measurable_prodMk_left]
    by_cases hl : l₀ ≤ idx.2.2
    · have := isFiniteMeasure_sheetFibMeas SD idx.1
      have hsm_idx : ∀ p : (Bool × ℝ × ℝ) × ℝ, ENNReal.ofReal (f_sm (idx, p)) =
          (highPairMeas SL J Sel)⁻¹ *
            ENNReal.ofReal (dyadicAvg (m_sc idx.2.2 + r_nat) (fun x => g_d idx.1 idx.2.1 idx.2.2 (p.1, x)) p.2) := fun p => by
        dsimp only [f_sm]; rw [ite_eq_left_iff.mpr fun h => absurd hl h,
          ENNReal.ofReal_mul hc_pos.le, hc_ofReal]
      simp_rw [hsm_idx]
      rw [lintegral_const_mul (f := fun a : (Bool × ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (dyadicAvg (m_sc idx.2.2 + r_nat) (fun x => g_d idx.1 idx.2.1 idx.2.2 (a.1, x)) a.2)) _
        (ENNReal.measurable_ofReal.comp
          (measurable_dyadicAvg_prod (m_sc idx.2.2 + r_nat) (hg_m idx.1 idx.2.1 idx.2.2)))]
      congr 1
      let A_idx : Set ((Bool × ℝ × ℝ) × ℝ) := Prod.mk idx ⁻¹' A
      have hA_idx_m : MeasurableSet A_idx := hA.preimage measurable_prodMk_left
      let π_idx (q : LiftState Torus × ℝ) : (Bool × ℝ × ℝ) × ℝ :=
        (((F.sec k).sheet (q.1.1 0), q.2 - (idx.2.2 : ℝ), sheetTransCoord F k idx.1 (q.1.1 0)),
          sheetActiveCoord F k idx.1 (q.1.1 0))
      have hq0_m : Measurable fun q : LiftState Torus × ℝ => q.1.1 0 :=
        (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp (measurable_fst.comp measurable_fst)
      have hπ_idx_m : Measurable π_idx :=
        ((((F.sec k).measurable_sheet.comp hq0_m).prodMk
          ((measurable_snd.sub measurable_const).prodMk ((measurable_sheetTransCoord F k idx.1).comp hq0_m))).prodMk
          ((measurable_sheetActiveCoord F k idx.1).comp hq0_m))
      have hsm_step := congrArg (fun ν : Measure _ => ν A_idx)
        (map_dyadicSmooth_withDensity_prod (sheetFibMeas SD idx.1) (m_sc idx.2.2 + r_nat)
          (hg_m idx.1 idx.2.1 idx.2.2) (hg0 idx.1 idx.2.1 idx.2.2) (hg_slice idx.1 idx.2.1 idx.2.2))
      rw [withDensity_apply _ hA_idx_m] at hsm_step
      rw [← hsm_step, hwd_g idx.1 idx.2.1 idx.2.2]
      have h1 : Measurable fun p : ((Bool × ℝ × ℝ) × ℝ) × ℝ => p.1.1 := measurable_fst.fst
      have h23 : Measurable fun p : ((Bool × ℝ × ℝ) × ℝ) × ℝ => (p.1.2, p.2) := measurable_fst.snd.prodMk measurable_snd
      have hsm_c : Measurable ((fun q : ℝ × ℝ => dyadicSmooth (m_sc idx.2.2 + r_nat) q.1 q.2) ∘
          fun p : ((Bool × ℝ × ℝ) × ℝ) × ℝ => (p.1.2, p.2)) :=
        (measurable_dyadicSmooth (m_sc idx.2.2 + r_nat)).comp h23
      have hcomp_m : Measurable fun p : ((Bool × ℝ × ℝ) × ℝ) × ℝ =>
          (p.1.1, dyadicSmooth (m_sc idx.2.2 + r_nat) p.1.2 p.2) := h1.prodMk hsm_c
      conv_rhs =>
        rw [← Measure.map_id (μ := volume.restrict (Ico (0 : ℝ) 1)),
          Measure.map_prod_map _ _ hπ_idx_m measurable_id,
          Measure.map_map hcomp_m (hπ_idx_m.prodMap measurable_id),
          Measure.map_apply (hcomp_m.comp (hπ_idx_m.prodMap measurable_id)) hA_idx_m]
      rw [Measure.prod_apply (hπ_q_m hA), Measure.prod_apply ((hcomp_m.comp (hπ_idx_m.prodMap measurable_id)) hA_idx_m)]
      refine setLIntegral_congr_fun (hP_m idx) fun q hq => ?_
      have hfl : Nat.floor q.2 = idx.2.2 := (Nat.floor_eq_iff (hJ0.le.trans hq.1.1)).mpr ⟨hq.2.1, hq.2.2.1⟩
      congr 1; ext u
      change π_q (q, u) ∈ A ↔ (idx, (π_idx q).1, dyadicSmooth (m_sc idx.2.2 + r_nat) (π_idx q).2 u) ∈ A
      dsimp only [π_q, peakSmoothProjQ, peakDyadicScale, m_sc, π_idx]; rw [hq.2.2.2, hfl]
    · have hemp : Piece idx = ∅ := by
        ext q; simp only [Piece, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hq h1 h2 _
        have hfl_ge : l₀ ≤ Nat.floor q.2 := Nat.floor_mono hq.1
        have hfl_eq : Nat.floor q.2 = idx.2.2 := (Nat.floor_eq_iff (hJ0.le.trans hq.1)).mpr ⟨h1, h2⟩
        exact hl (hfl_eq ▸ hfl_ge)
      have h0 : ∀ p, ENNReal.ofReal (f_sm (idx, p)) = 0 := fun p => by
        dsimp only [f_sm]; rw [ite_eq_right_iff.mpr fun h => absurd h hl, ENNReal.ofReal_zero]
      simp_rw [h0]; rw [hemp, Measure.restrict_empty, Measure.zero_prod]; simp
  have hf_sm_one : Integrable f_sm (peakSmoothRefMeas SD K) ∧ ∫ z, f_sm z ∂(peakSmoothRefMeas SD K) = 1 := by
    have huniv := congrArg (fun m : Measure (PeakSmoothSpace K) => m univ) hlaw_sm
    rw [Measure.map_apply (measurable_peakSmoothProj SL K b_nat r_nat) MeasurableSet.univ, preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    have hint : Integrable f_sm (peakSmoothRefMeas SD K) := by
      refine ⟨hf_sm_m.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
      simp_rw [fun z => Real.enorm_eq_ofReal (hf_sm_nn z)]
      rw [← huniv]; exact ENNReal.one_lt_top
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_sm_nn) hf_sm_m.aestronglyMeasurable,
      ← huniv, ENNReal.toReal_one]
  exact ⟨f_d, g_d, hf_m, hg_m, hg0, hgf, hf1, hf_supp, hf_mono, hsum_f, htail_f, hvar_g,
    hf_sm_m, hf_sm_nn, hf_sm_one.1, hf_sm_one.2, hlaw_sm⟩

end SmallParameterStandardMap.TwoPeak.R18
