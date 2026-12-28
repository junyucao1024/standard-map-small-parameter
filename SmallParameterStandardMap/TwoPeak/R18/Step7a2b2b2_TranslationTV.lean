module

public import SmallParameterStandardMap.TwoPeak.R18.Step7a2b2b1_SmoothedProjection

@[expose] public section

/-!
# `R18` Step 7a2b2b2: Total-Variation Bound for Smoothed Peak Translation (`R05` L92–95)

Proves `peakSmooth_translation_tv_le`: given the monotone densities `(f_d, g_d)` and smoothed
density `f_sm` from `Step7a2b2b1.exists_peakSmooth_density`, for any shift `τ : ℝ` the half-`L¹`
translation cost `(1/2) * ∫ |f_sm (peakSmoothShiftEquiv K τ z) - f_sm z| d(peakSmoothRefMeas SD K)`
is bounded by `Sel_mass⁻¹ * ref_err + 3 * |τ| * 2^(-b_nat)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

/-- Helper: integrability of a `[0, 1]`-valued function supported on `|x| ≤ R'` under `sheetFibMeas × volume`. -/
private lemma integrable_of_bounded_supp {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (s : Fin 4)
    {h : (Bool × ℝ × ℝ) × ℝ → ℝ} (R' : ℝ)
    (hm : Measurable h) (h01 : ∀ p, 0 ≤ h p ∧ h p ≤ 1) (hsp : ∀ y x, R' < |x| → h (y, x) = 0) :
    Integrable h ((sheetFibMeas SD s).prod (volume : Measure ℝ)) := by
  have := isFiniteMeasure_sheetFibMeas SD s
  have hfinA : ((sheetFibMeas SD s).prod (volume : Measure ℝ)) (univ ×ˢ Icc (-R') R') < ⊤ := by
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
  refine ((integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).mpr
    (integrableOn_const (C := (1 : ℝ)) hfinA.ne)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h01 p).1]
  by_cases hp : p ∈ (univ : Set (Bool × ℝ × ℝ)) ×ˢ Icc (-R') R'
  · rw [Set.indicator_of_mem hp]; exact (h01 p).2
  · rw [Set.indicator_of_notMem hp]
    have hnot : p.2 ∉ Icc (-R') R' := fun h => hp ⟨mem_univ _, h⟩
    have hgt : R' < |p.2| := by
      rw [mem_Icc] at hnot; rcases not_and_or.mp hnot with h | h <;> linarith [le_abs_self p.2, neg_le_abs p.2]
    rw [hsp p.1 p.2 hgt]

/-- Helper: coarse-grid translation bound `∫ |P_coarse ∘ tr - P_coarse| ≤ 6 |τ| 2^{-b} ∫ g`. -/
private lemma peakSmooth_coarse_tv_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {K b_nat l m_sc : ℕ}
    (hm_sc : (2 : ℝ) ^ m_sc ≤ 2 * (2 : ℝ) ^ (-(b_nat : ℤ)) * Real.exp (l : ℝ))
    (τ : ℝ) (s : Fin 4) (j : Fin (K + 1))
    {g : (Bool × ℝ × ℝ) × ℝ → ℝ}
    (hg_m : Measurable g) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    (hg_supp : ∀ y x, sheetActiveRad SD s < |x| → g (y, x) = 0)
    (hg_slice : ∀ y, Integrable (fun x => g (y, x)) volume) :
    let ν_s : Measure ((Bool × ℝ × ℝ) × ℝ) := (sheetFibMeas SD s).prod (volume : Measure ℝ)
    ∫ p, |dyadicAvg m_sc (fun x => g (p.1, x)) (p.2 + peakSmoothShiftAmt K τ ((s, j, l), p.1)) -
      dyadicAvg m_sc (fun x => g (p.1, x)) p.2| ∂ν_s ≤
    6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) * ∫ p, g p ∂ν_s := by
  intro ν_s
  have hfib_fin : IsFiniteMeasure (sheetFibMeas SD s) := isFiniteMeasure_sheetFibMeas SD s
  have hvol := sheetFibMeas_enlarged_vol_le SD s
  have hg_int_ν : Integrable g ν_s :=
    integrable_of_bounded_supp SD s (sheetActiveRad SD s) hg_m (fun p => ⟨hg0 p, hg1 p⟩) hg_supp
  let P_coarse (p : (Bool × ℝ × ℝ) × ℝ) : ℝ := dyadicAvg m_sc (fun x => g (p.1, x)) p.2
  have hPc_int : Integrable P_coarse ν_s :=
    integrable_of_bounded_supp SD s (sheetActiveRad SD s + 1) (measurable_dyadicAvg_prod m_sc hg_m)
      (fun p => ⟨dyadicAvg_nonneg (fun x => hg0 (p.1, x)) p.2,
        dyadicAvg_le_const (fun x => hg1 (p.1, x)) (hg_slice p.1) p.2⟩)
      (fun y x hx => dyadicAvg_zero_outside (hg_supp y) hx)
  let tr : ((Bool × ℝ × ℝ) × ℝ) → ((Bool × ℝ × ℝ) × ℝ) := fun p => (p.1, p.2 + peakSmoothShiftAmt K τ ((s, j, l), p.1))
  have htr_mp : MeasurePreserving tr ν_s ν_s := by
    have hδl : Measurable fun y : Bool × ℝ × ℝ => peakSmoothShiftAmt K τ ((s, j, l), y) :=
      (measurable_peakSmoothShiftAmt K τ).comp measurable_prodMk_left
    have hm : Measurable tr := measurable_fst.prodMk (measurable_snd.add (hδl.comp measurable_fst))
    refine ⟨hm, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.prod_apply hA]
    refine lintegral_congr fun y => ?_
    have hsm : MeasurableSet (Prod.mk y ⁻¹' A) := hA.preimage measurable_prodMk_left
    rw [show Prod.mk y ⁻¹' (tr ⁻¹' A) = (fun x => x + peakSmoothShiftAmt K τ ((s, j, l), y)) ⁻¹' (Prod.mk y ⁻¹' A) from rfl,
      ← Measure.map_apply (measurable_add_const _) hsm, map_add_right_eq_self]
  have hi2 : Integrable (fun p => |P_coarse (tr p) - P_coarse p|) ν_s :=
    ((htr_mp.integrable_comp_of_integrable hPc_int).sub hPc_int).abs
  rw [MeasureTheory.integral_prod _ hi2, MeasureTheory.integral_prod _ hg_int_ν, ← integral_const_mul]
  have hθ_ae : ∀ᵐ y ∂sheetFibMeas SD s, 0 ≤ y.2.1 := by
    have h0 : (sheetFibMeas SD s) { y : Bool × ℝ × ℝ | ¬ (0 ≤ y.2.1) } = 0 := by
      have hsub : { y : Bool × ℝ × ℝ | ¬ (0 ≤ y.2.1) } ⊆ univ ×ˢ ((Ico (0 : ℝ) 1)ᶜ ×ˢ univ) :=
        fun y hy => ⟨mem_univ _, fun h => hy h.1, mem_univ _⟩
      refine measure_mono_null hsub ?_
      dsimp only [sheetFibMeas]
      have hI01_fin : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
      have hμtr_fin : IsFiniteMeasure (if s = 0 ∨ s = 1 then volume.restrict (Ico (0 : ℝ) 1)
          else volume.restrict (Ioo (-(C / h_mult k + M₀)) (C / h_mult k + M₀))) := by
        split_ifs
        · exact hI01_fin
        · exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      rw [Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
        compl_inter_self, measure_empty, zero_mul, mul_zero]
    exact ae_iff.mpr h0
  refine integral_mono_ae hi2.integral_prod_left (hg_int_ν.integral_prod_left.const_mul _)
    (hθ_ae.mono fun y hy0 => ?_)
  set h_sh : ℝ := peakSmoothShiftAmt K τ ((s, j, l), y)
  have htr1 := integral_abs_dyadicAvg_translate_le (m := m_sc) (h := -h_sh) hvol.1
    (fun x => hg0 (y, x)) (hg_slice y) (hg_supp y)
  have htr_eq : ∫ x, |P_coarse (tr (y, x)) - P_coarse (y, x)| =
      ∫ x, |dyadicAvg m_sc (fun t => g (y, t)) (x - (-h_sh)) - dyadicAvg m_sc (fun t => g (y, t)) x| :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only [P_coarse, tr, h_sh]; rw [sub_neg_eq_add])
  dsimp only
  rw [htr_eq]
  rw [abs_neg] at htr1
  refine htr1.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => hg0 (y, x)))
  have hsign1 : |unitSectorSign s| = 1 := by fin_cases s <;> simp [unitSectorSign]
  have hd_ge : (Real.sqrt 2)⁻¹ ≤ unitTagDet K (s, j) := (unitTagDet_bounds K (s, j)).1
  have hd_pos : 0 < unitTagDet K (s, j) := lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hd_ge
  have hdiv_le : |τ / unitTagDet K (s, j)| ≤ Real.sqrt 2 * |τ| := by
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have hmul := mul_le_mul_of_nonneg_left hd_ge (mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg τ))
    have hcancel : Real.sqrt 2 * |τ| * (Real.sqrt 2)⁻¹ = |τ| := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
    linarith
  have hexp_le : Real.exp (-((l : ℝ) + y.2.1)) ≤ Real.exp (-(l : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hh_le : |h_sh| ≤ Real.sqrt 2 * |τ| * Real.exp (-(l : ℝ)) := by
    dsimp only [h_sh, peakSmoothShiftAmt]
    rw [abs_mul, abs_mul, hsign1, one_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hdiv_le hexp_le (Real.exp_pos _).le (by positivity)
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc 2 * |h_sh| * (2 : ℝ) ^ m_sc
      ≤ 2 * (Real.sqrt 2 * |τ| * Real.exp (-(l : ℝ))) * (2 * (2 : ℝ) ^ (-(b_nat : ℤ)) * Real.exp (l : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh_le zero_le_two) hm_sc (by positivity) (by positivity)
    _ = 4 * Real.sqrt 2 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) := by
        have hcan : Real.exp (-(l : ℝ)) * Real.exp (l : ℝ) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc 2 * (Real.sqrt 2 * |τ| * Real.exp (-(l : ℝ))) * (2 * (2 : ℝ) ^ (-(b_nat : ℤ)) * Real.exp (l : ℝ))
            = 4 * Real.sqrt 2 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) * (Real.exp (-(l : ℝ)) * Real.exp (l : ℝ)) := by ring
          _ = 4 * Real.sqrt 2 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) := by rw [hcan, mul_one]
    _ ≤ 6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) := by
        have h46 : 4 * Real.sqrt 2 ≤ 6 := by linarith
        have hnn : 0 ≤ |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) := by positivity
        nlinarith

/-- Abstract `L¹` triangle inequality for a measure-preserving map `tr`:
`∫ |f ∘ tr - f| ≤ 2 ∫ |f - g| + ∫ |g ∘ tr - g|`. -/
private lemma integral_abs_comp_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {tr : α → α} (htr : MeasurePreserving tr μ μ)
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, |f (tr x) - f x| ∂μ ≤ 2 * ∫ x, |f x - g x| ∂μ + ∫ x, |g (tr x) - g x| ∂μ := by
  have hi1 : Integrable (fun x => |f (tr x) - g (tr x)|) μ :=
    htr.integrable_comp_of_integrable (hf.sub hg).abs
  have hi2 : Integrable (fun x => |g (tr x) - g x|) μ :=
    ((htr.integrable_comp_of_integrable hg).sub hg).abs
  have hi3 : Integrable (fun x => |g x - f x|) μ := (hg.sub hf).abs
  have htri : ∀ x, |f (tr x) - f x| ≤ |f (tr x) - g (tr x)| + |g (tr x) - g x| + |g x - f x| := fun x => by
    have h1 := abs_sub_le (f (tr x)) (g (tr x)) (f x)
    have h2 := abs_sub_le (g (tr x)) (g x) (f x)
    linarith
  have hi12 : Integrable (fun x => |f (tr x) - g (tr x)| + |g (tr x) - g x|) μ := hi1.add hi2
  have hmono : ∫ x, |f (tr x) - f x| ∂μ ≤
      ∫ x, (|f (tr x) - g (tr x)| + |g (tr x) - g x| + |g x - f x|) ∂μ :=
    integral_mono ((htr.integrable_comp_of_integrable hf).sub hf).abs (hi12.add hi3) htri
  rw [integral_add hi12 hi3, integral_add hi1 hi2] at hmono
  have heq1 : ∫ x, |f (tr x) - g (tr x)| ∂μ = ∫ x, |f x - g x| ∂μ := by
    rw [← integral_map (f := fun y => |f y - g y|) htr.measurable.aemeasurable
        (by rw [htr.map_eq]; exact (hf.sub hg).abs.aestronglyMeasurable),
      htr.map_eq]
  have heq3 : ∫ x, |g x - f x| ∂μ = ∫ x, |f x - g x| ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm _ _)
  linarith

/-- Helper: single-level `m` translation bound for `dyadicAvg (m_sc + r_nat)` via coarse grid `m_sc`. -/
private lemma peakSmooth_step_tv_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {K b_nat r_nat l m_sc : ℕ}
    (hm_sc : (2 : ℝ) ^ m_sc ≤ 2 * (2 : ℝ) ^ (-(b_nat : ℤ)) * Real.exp (l : ℝ))
    (τ : ℝ) (s : Fin 4) (j : Fin (K + 1))
    {g : (Bool × ℝ × ℝ) × ℝ → ℝ}
    (hg_m : Measurable g) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    (hg_supp : ∀ y x, sheetActiveRad SD s < |x| → g (y, x) = 0)
    (hg_slice : ∀ y, Integrable (fun x => g (y, x)) volume) :
    let ν_s : Measure ((Bool × ℝ × ℝ) × ℝ) := (sheetFibMeas SD s).prod (volume : Measure ℝ)
    ∫ p, |dyadicAvg (m_sc + r_nat) (fun x => g (p.1, x)) (p.2 + peakSmoothShiftAmt K τ ((s, j, l), p.1)) -
      dyadicAvg (m_sc + r_nat) (fun x => g (p.1, x)) p.2| ∂ν_s ≤
    2 * ∫ p, |dyadicAvg (m_sc + r_nat) (fun x => g (p.1, x)) p.2 -
      dyadicAvg m_sc (fun x => g (p.1, x)) p.2| ∂ν_s +
    6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) * ∫ p, g p ∂ν_s := by
  intro ν_s
  have hfib_fin : IsFiniteMeasure (sheetFibMeas SD s) := isFiniteMeasure_sheetFibMeas SD s
  let P_fine (p : (Bool × ℝ × ℝ) × ℝ) : ℝ := dyadicAvg (m_sc + r_nat) (fun x => g (p.1, x)) p.2
  let P_coarse (p : (Bool × ℝ × ℝ) × ℝ) : ℝ := dyadicAvg m_sc (fun x => g (p.1, x)) p.2
  have hPf_int : Integrable P_fine ν_s :=
    integrable_of_bounded_supp SD s (sheetActiveRad SD s + 1) (measurable_dyadicAvg_prod (m_sc + r_nat) hg_m)
      (fun p => ⟨dyadicAvg_nonneg (fun x => hg0 (p.1, x)) p.2,
        dyadicAvg_le_const (fun x => hg1 (p.1, x)) (hg_slice p.1) p.2⟩)
      (fun y x hx => dyadicAvg_zero_outside (hg_supp y) hx)
  have hPc_int : Integrable P_coarse ν_s :=
    integrable_of_bounded_supp SD s (sheetActiveRad SD s + 1) (measurable_dyadicAvg_prod m_sc hg_m)
      (fun p => ⟨dyadicAvg_nonneg (fun x => hg0 (p.1, x)) p.2,
        dyadicAvg_le_const (fun x => hg1 (p.1, x)) (hg_slice p.1) p.2⟩)
      (fun y x hx => dyadicAvg_zero_outside (hg_supp y) hx)
  let tr : ((Bool × ℝ × ℝ) × ℝ) → ((Bool × ℝ × ℝ) × ℝ) := fun p => (p.1, p.2 + peakSmoothShiftAmt K τ ((s, j, l), p.1))
  have htr_mp : MeasurePreserving tr ν_s ν_s := by
    have hδl : Measurable fun y : Bool × ℝ × ℝ => peakSmoothShiftAmt K τ ((s, j, l), y) :=
      (measurable_peakSmoothShiftAmt K τ).comp measurable_prodMk_left
    have hm : Measurable tr := measurable_fst.prodMk (measurable_snd.add (hδl.comp measurable_fst))
    refine ⟨hm, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.prod_apply hA]
    refine lintegral_congr fun y => ?_
    have hsm : MeasurableSet (Prod.mk y ⁻¹' A) := hA.preimage measurable_prodMk_left
    rw [show Prod.mk y ⁻¹' (tr ⁻¹' A) = (fun x => x + peakSmoothShiftAmt K τ ((s, j, l), y)) ⁻¹' (Prod.mk y ⁻¹' A) from rfl,
      ← Measure.map_apply (measurable_add_const _) hsm, map_add_right_eq_self]
  exact (integral_abs_comp_sub_le htr_mp hPf_int hPc_int).trans
    (add_le_add le_rfl (peakSmooth_coarse_tv_le SD hm_sc τ s j hg_m hg0 hg1 hg_supp hg_slice))

/-- Helper: fiberwise slice translation bound for a single `(s, j)` over `Finset.range N_lim`. -/
private lemma peakSmooth_slice_tv_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {J : ℝ} {Sel : Set (LiftState Torus × ℝ)}
    {K b_nat r_nat : ℕ} (hl₀_ge2 : 2 ≤ Nat.floor J) (hb_le_l₀ : b_nat ≤ Nat.floor J)
    {f_d : Fin 4 → ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ}
    {g_d : Fin 4 → Fin (K + 1) → ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ}
    (hf_m : ∀ s l, Measurable (f_d s l)) (hg_m : ∀ s j l, Measurable (g_d s j l))
    (hg0 : ∀ s j l p, 0 ≤ g_d s j l p) (hgf : ∀ s j l p, g_d s j l p ≤ f_d s l p)
    (hf1 : ∀ s l p, f_d s l p ≤ 1)
    (hf_supp : ∀ s l y x, sheetActiveRad SD s < |x| → f_d s l (y, x) = 0)
    (hf_mono : ∀ s l p, f_d s (l + 1) p ≤ f_d s l p)
    (hsum_f : ∀ (s : Fin 4) (l₀' N' : ℕ), ∑ m ∈ Finset.range N', ∫ p, f_d s (l₀' + m) p ∂((sheetFibMeas SD s).prod volume) ≤ 5 + 24 * C₂)
    (htail_f : ∀ (s : Fin 4) (l : ℕ), 1 ≤ l → ∫ p, f_d s l p ∂((sheetFibMeas SD s).prod volume) ≤ (5 + 24 * C₂) / (l : ℝ))
    (hvar_g : ∀ (s : Fin 4) (l₀' r' N' : ℕ), ∑ j : Fin (K + 1), ∑ m ∈ Finset.range N',
      ∫ p, |g_d s j (l₀' + m + r') p - g_d s j (l₀' + m) p| ∂((sheetFibMeas SD s).prod volume) ≤
        peakShiftVar SL J Sel r')
    (τ : ℝ) (s : Fin 4) (j : Fin (K + 1)) (N_lim : ℕ) :
    let l₀ : ℕ := Nat.floor J
    let M : ℝ := 5 + 24 * C₂
    let m_sc (l : ℕ) : ℕ := Nat.ceil ((l : ℝ) / Real.log 2) - b_nat
    let f_err : ℝ := Real.sqrt (4 * M * ((r_nat : ℝ) * (M / (l₀ : ℝ)) * (Real.log (l₀ : ℝ) + 1) +
      (r_nat : ℝ) * 9 / (Real.exp 1 * (l₀ : ℝ))))
    ∑ m ∈ Finset.range N_lim,
      ∫ p, |dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x))
          (p.2 + peakSmoothShiftAmt K τ ((s, j, l₀ + m), p.1)) -
        dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2| ∂((sheetFibMeas SD s).prod volume) ≤
    2 * (f_err + Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (l₀ : ℝ)) + 2 * peakShiftVar SL J Sel r_nat))) +
    6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) * ∑ m ∈ Finset.range N_lim, ∫ p, g_d s j (l₀ + m) p ∂((sheetFibMeas SD s).prod volume) := by
  intro l₀ M m_sc f_err
  have hM_pos : 0 < M := by linarith [SD.hC₂_pos]
  let ν_s : Measure ((Bool × ℝ × ℝ) × ℝ) := (sheetFibMeas SD s).prod (volume : Measure ℝ)
  have hfib_fin : IsFiniteMeasure (sheetFibMeas SD s) := isFiniteMeasure_sheetFibMeas SD s
  have hg_supp : ∀ l y x, sheetActiveRad SD s < |x| → g_d s j l (y, x) = 0 := fun l y x hx =>
    le_antisymm ((hgf s j l (y, x)).trans_eq (hf_supp s l y x hx)) (hg0 s j l (y, x))
  have hg_slice : ∀ l y, Integrable (fun x => g_d s j l (y, x)) volume := fun l y => by
    have hfinI : (volume : Measure ℝ) (Icc (-(sheetActiveRad SD s)) (sheetActiveRad SD s)) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    refine ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C := (1 : ℝ)) hfinI.ne)).mono'
      ((hg_m s j l).comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s j l (y, x))]
    by_cases hx : x ∈ Icc (-(sheetActiveRad SD s)) (sheetActiveRad SD s)
    · rw [Set.indicator_of_mem hx]; exact (hgf s j l (y, x)).trans (hf1 s l (y, x))
    · rw [Set.indicator_of_notMem hx]
      have hgt : sheetActiveRad SD s < |x| := by
        rw [mem_Icc] at hx; rcases not_and_or.mp hx with h | h <;> linarith [le_abs_self x, neg_le_abs x]
      rw [hg_supp l y x hgt]
  have hf_int_ν : ∀ l, Integrable (f_d s l) ν_s := fun l =>
    integrable_of_bounded_supp SD s (sheetActiveRad SD s) (hf_m s l)
      (fun p => ⟨(hg0 s j l p).trans (hgf s j l p), hf1 s l p⟩) (hf_supp s l)
  have hg_int_ν : ∀ l, Integrable (g_d s j l) ν_s := fun l =>
    integrable_of_bounded_supp SD s (sheetActiveRad SD s) (hg_m s j l)
      (fun p => ⟨hg0 s j l p, (hgf s j l p).trans (hf1 s l p)⟩) (hg_supp l)
  have hvol := sheetFibMeas_enlarged_vol_le SD s
  have href := dyadic_refinement_finset_bounds (r := r_nat) hvol.1 (by norm_num : (0 : ℝ) < 9) hvol.2 hM_pos
    hb_le_l₀ hl₀_ge2 (hf_m s) (hg_m s j) (hg0 s j) (hgf s j) (hf1 s) (hf_supp s) (hf_mono s)
    (fun N' => hsum_f s l₀ N') (fun l hl => htail_f s l (by omega)) N_lim
  have hvar_f : ∑ m ∈ Finset.range N_lim, ∫ p, |f_d s (l₀ + m + r_nat) p - f_d s (l₀ + m) p| ∂ν_s ≤
      (r_nat : ℝ) * (M / (l₀ : ℝ)) := by
    have hmono_iter : ∀ l d p, f_d s (l + d) p ≤ f_d s l p := fun l d p => by
      induction d with | zero => exact le_rfl | succ k ih => exact (hf_mono s (l + k) p).trans ih
    have hstep_eq : ∀ m, ∫ p, |f_d s (l₀ + m + r_nat) p - f_d s (l₀ + m) p| ∂ν_s =
        (∫ p, f_d s (l₀ + m) p ∂ν_s) - ∫ p, f_d s (l₀ + m + r_nat) p ∂ν_s := fun m => by
      have hpt : ∀ p, |f_d s (l₀ + m + r_nat) p - f_d s (l₀ + m) p| = f_d s (l₀ + m) p - f_d s (l₀ + m + r_nat) p :=
        fun p => by rw [abs_of_nonpos (sub_nonpos.mpr (hmono_iter (l₀ + m) r_nat p))]; ring
      simp_rw [hpt]; exact integral_sub (hf_int_ν _) (hf_int_ν _)
    simp_rw [hstep_eq]
    have htele : ∀ N' : ℕ, ∑ m ∈ Finset.range N', ((∫ p, f_d s (l₀ + m) p ∂ν_s) - ∫ p, f_d s (l₀ + m + r_nat) p ∂ν_s) =
        (∑ k ∈ Finset.range r_nat, ∫ p, f_d s (l₀ + k) p ∂ν_s) -
        ∑ k ∈ Finset.range r_nat, ∫ p, f_d s (l₀ + N' + k) p ∂ν_s := fun N' => by
      induction N' with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hsh : (∑ k ∈ Finset.range r_nat, ∫ p, f_d s (l₀ + (n + 1) + k) p ∂ν_s) -
            ∑ k ∈ Finset.range r_nat, ∫ p, f_d s (l₀ + n + k) p ∂ν_s =
            (∫ p, f_d s (l₀ + n + r_nat) p ∂ν_s) - ∫ p, f_d s (l₀ + n) p ∂ν_s := by
          have h1 : ∑ k ∈ Finset.range r_nat, ∫ p, f_d s (l₀ + (n + 1) + k) p ∂ν_s =
              ∑ k ∈ Finset.range r_nat, ∫ p, f_d s (l₀ + n + (k + 1)) p ∂ν_s :=
            Finset.sum_congr rfl fun k _ => by congr 2; ext p; congr 1; omega
          rw [h1, ← Finset.sum_sub_distrib,
            Finset.sum_range_sub (fun k => ∫ p, f_d s (l₀ + n + k) p ∂ν_s) r_nat, add_zero]
        linarith
    rw [htele N_lim]
    have htop_nn : 0 ≤ ∑ k ∈ Finset.range r_nat, ∫ p, f_d s (l₀ + N_lim + k) p ∂ν_s :=
      Finset.sum_nonneg fun k _ => integral_nonneg fun p => (hg0 s j _ p).trans (hgf s j _ p)
    have hbot_le : ∑ k ∈ Finset.range r_nat, ∫ p, f_d s (l₀ + k) p ∂ν_s ≤ (r_nat : ℝ) * (M / (l₀ : ℝ)) :=
      (Finset.sum_le_sum fun k _ => (htail_f s (l₀ + k) (by omega)).trans
        (div_le_div_of_nonneg_left hM_pos.le (by positivity) (Nat.cast_le.mpr (by omega)))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    linarith
  have hvar_g_j : ∑ m ∈ Finset.range N_lim, ∫ p, |g_d s j (l₀ + m + r_nat) p - g_d s j (l₀ + m) p| ∂ν_s ≤
      peakShiftVar SL J Sel r_nat :=
    (Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun m _ => integral_nonneg fun _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (hvar_g s l₀ r_nat N_lim)
  have href_bound : ∑ m ∈ Finset.range N_lim,
      ∫ p, |dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2 -
        dyadicAvg (m_sc (l₀ + m)) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2| ∂ν_s ≤
      f_err + Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (l₀ : ℝ)) + 2 * peakShiftVar SL J Sel r_nat)) := by
    refine href.2.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hM_pos.le)))
    have hterm : ∀ m, ∫ p, (|f_d s (l₀ + m + r_nat) p - f_d s (l₀ + m) p| +
        2 * |g_d s j (l₀ + m + r_nat) p - g_d s j (l₀ + m) p|) ∂ν_s =
        (∫ p, |f_d s (l₀ + m + r_nat) p - f_d s (l₀ + m) p| ∂ν_s) +
        2 * ∫ p, |g_d s j (l₀ + m + r_nat) p - g_d s j (l₀ + m) p| ∂ν_s := fun m => by
      have h1 : Integrable (fun p => |f_d s (l₀ + m + r_nat) p - f_d s (l₀ + m) p|) ν_s :=
        ((hf_int_ν (l₀ + m + r_nat)).sub (hf_int_ν (l₀ + m))).abs
      have h2 : Integrable (fun p => |g_d s j (l₀ + m + r_nat) p - g_d s j (l₀ + m) p|) ν_s :=
        ((hg_int_ν (l₀ + m + r_nat)).sub (hg_int_ν (l₀ + m))).abs
      rw [integral_add h1 (h2.const_mul 2), integral_const_mul]
    rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  have hstep : ∀ m : ℕ,
      ∫ p, |dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x))
          (p.2 + peakSmoothShiftAmt K τ ((s, j, l₀ + m), p.1)) -
        dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2| ∂ν_s ≤
      2 * ∫ p, |dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2 -
        dyadicAvg (m_sc (l₀ + m)) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2| ∂ν_s +
      6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) * ∫ p, g_d s j (l₀ + m) p ∂ν_s := fun m =>
    peakSmooth_step_tv_le (r_nat := r_nat) SD
      (dyadicScale_exp_bounds (b := b_nat) (l := l₀ + m) (by omega)).1 τ s j
      (hg_m s j (l₀ + m)) (hg0 s j (l₀ + m))
      (fun p => (hgf s j (l₀ + m) p).trans (hf1 s (l₀ + m) p)) (hg_supp (l₀ + m)) (hg_slice (l₀ + m))
  calc ∑ m ∈ Finset.range N_lim,
        ∫ p, |dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x))
            (p.2 + peakSmoothShiftAmt K τ ((s, j, l₀ + m), p.1)) -
          dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2| ∂ν_s
      ≤ ∑ m ∈ Finset.range N_lim,
          (2 * ∫ p, |dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2 -
              dyadicAvg (m_sc (l₀ + m)) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2| ∂ν_s +
           6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) * ∫ p, g_d s j (l₀ + m) p ∂ν_s) :=
        Finset.sum_le_sum fun m _ => hstep m
    _ = 2 * (∑ m ∈ Finset.range N_lim, ∫ p, |dyadicAvg (m_sc (l₀ + m) + r_nat) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2 -
          dyadicAvg (m_sc (l₀ + m)) (fun x => g_d s j (l₀ + m) (p.1, x)) p.2| ∂ν_s) +
        6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) * ∑ m ∈ Finset.range N_lim, ∫ p, g_d s j (l₀ + m) p ∂ν_s := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left href_bound zero_le_two) le_rfl

/-- Half-`L¹` translation bound for the dyadic-cell smoothed peak density `f_sm` (`R05` L92–95). -/
theorem peakSmooth_translation_tv_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {J : ℝ} {Sel : Set (LiftState Torus × ℝ)}
    (hSel_pos : 0 < (highPairMeas SL J Sel).toReal)
    {K b_nat r_nat : ℕ} (hJ_ge : (max 2 b_nat : ℝ) ≤ J)
    {f_d : Fin 4 → ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ}
    {g_d : Fin 4 → Fin (K + 1) → ℕ → (Bool × ℝ × ℝ) × ℝ → ℝ}
    (hf_m : ∀ s l, Measurable (f_d s l)) (hg_m : ∀ s j l, Measurable (g_d s j l))
    (hg0 : ∀ s j l p, 0 ≤ g_d s j l p) (hgf : ∀ s j l p, g_d s j l p ≤ f_d s l p)
    (hf1 : ∀ s l p, f_d s l p ≤ 1)
    (hf_supp : ∀ s l y x, sheetActiveRad SD s < |x| → f_d s l (y, x) = 0)
    (hf_mono : ∀ s l p, f_d s (l + 1) p ≤ f_d s l p)
    (hsum_f : ∀ (s : Fin 4) (l₀' N' : ℕ), ∑ m ∈ Finset.range N', ∫ p, f_d s (l₀' + m) p ∂((sheetFibMeas SD s).prod volume) ≤ 5 + 24 * C₂)
    (htail_f : ∀ (s : Fin 4) (l : ℕ), 1 ≤ l → ∫ p, f_d s l p ∂((sheetFibMeas SD s).prod volume) ≤ (5 + 24 * C₂) / (l : ℝ))
    (hvar_g : ∀ (s : Fin 4) (l₀' r' N' : ℕ), ∑ j : Fin (K + 1), ∑ m ∈ Finset.range N',
      ∫ p, |g_d s j (l₀' + m + r') p - g_d s j (l₀' + m) p| ∂((sheetFibMeas SD s).prod volume) ≤
        peakShiftVar SL J Sel r')
    (hf_sm_m : Measurable (fun z : PeakSmoothSpace K =>
      if Nat.floor J ≤ z.1.2.2 then
        (highPairMeas SL J Sel).toReal⁻¹ *
          dyadicAvg ((Nat.ceil ((z.1.2.2 : ℝ) / Real.log 2) - b_nat) + r_nat)
            (fun x => g_d z.1.1 z.1.2.1 z.1.2.2 (z.2.1, x)) z.2.2
      else 0))
    (hf_sm_int : Integrable (fun z : PeakSmoothSpace K =>
      if Nat.floor J ≤ z.1.2.2 then
        (highPairMeas SL J Sel).toReal⁻¹ *
          dyadicAvg ((Nat.ceil ((z.1.2.2 : ℝ) / Real.log 2) - b_nat) + r_nat)
            (fun x => g_d z.1.1 z.1.2.1 z.1.2.2 (z.2.1, x)) z.2.2
      else 0) (peakSmoothRefMeas SD K))
    (hf_sm_one : ∫ z, (if Nat.floor J ≤ z.1.2.2 then
        (highPairMeas SL J Sel).toReal⁻¹ *
          dyadicAvg ((Nat.ceil ((z.1.2.2 : ℝ) / Real.log 2) - b_nat) + r_nat)
            (fun x => g_d z.1.1 z.1.2.1 z.1.2.2 (z.2.1, x)) z.2.2
      else 0) ∂(peakSmoothRefMeas SD K) = 1)
    (τ : ℝ) :
    let l₀ : ℕ := Nat.floor J
    let M : ℝ := 5 + 24 * C₂
    let f_err : ℝ := Real.sqrt (4 * M * ((r_nat : ℝ) * (M / (l₀ : ℝ)) * (Real.log (l₀ : ℝ) + 1) +
      (r_nat : ℝ) * 9 / (Real.exp 1 * (l₀ : ℝ))))
    let ref_err : ℝ := 4 * ((K + 1 : ℕ) : ℝ) *
      (f_err + Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (l₀ : ℝ)) + 2 * peakShiftVar SL J Sel r_nat)))
    let f_sm (z : PeakSmoothSpace K) : ℝ :=
      if l₀ ≤ z.1.2.2 then
        (highPairMeas SL J Sel).toReal⁻¹ *
          dyadicAvg ((Nat.ceil ((z.1.2.2 : ℝ) / Real.log 2) - b_nat) + r_nat)
            (fun x => g_d z.1.1 z.1.2.1 z.1.2.2 (z.2.1, x)) z.2.2
      else 0
    (1 / 2 : ℝ) * ∫ z, |f_sm (peakSmoothShiftEquiv K τ z) - f_sm z| ∂(peakSmoothRefMeas SD K) ≤
      (highPairMeas SL J Sel).toReal⁻¹ * ref_err + 3 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) := by
  intro l₀ M f_err ref_err f_sm
  have hl₀_ge2 : 2 ≤ l₀ := Nat.le_floor ((by exact_mod_cast le_max_left 2 b_nat : (2 : ℝ) ≤ (max 2 b_nat : ℝ)).trans hJ_ge)
  have hb_le_l₀ : b_nat ≤ l₀ := Nat.le_floor ((by exact_mod_cast le_max_right 2 b_nat : (b_nat : ℝ) ≤ (max 2 b_nat : ℝ)).trans hJ_ge)
  have hM_pos : 0 < M := by linarith [SD.hC₂_pos]
  let c_sel : ℝ := (highPairMeas SL J Sel).toReal⁻¹
  have hc_pos : 0 < c_sel := inv_pos.mpr hSel_pos
  let m_sc (l : ℕ) : ℕ := Nat.ceil ((l : ℝ) / Real.log 2) - b_nat
  let ν_s (s : Fin 4) : Measure ((Bool × ℝ × ℝ) × ℝ) := (sheetFibMeas SD s).prod (volume : Measure ℝ)
  have hfib_fin : ∀ s : Fin 4, IsFiniteMeasure (sheetFibMeas SD s) := fun s => isFiniteMeasure_sheetFibMeas SD s
  let Pg_idx (idx : PeakSmoothIdx K) (p : (Bool × ℝ × ℝ) × ℝ) : ℝ :=
    dyadicAvg (m_sc idx.2.2 + r_nat) (fun x => g_d idx.1 idx.2.1 idx.2.2 (p.1, x)) p.2
  have hT_mp := measurePreserving_peakSmoothShiftEquiv SD K τ
  have hdiff_int : Integrable (fun z => |f_sm (peakSmoothShiftEquiv K τ z) - f_sm z|) (peakSmoothRefMeas SD K) :=
    ((hT_mp.integrable_comp_of_integrable hf_sm_int).sub hf_sm_int).abs
  have hg_supp : ∀ s j l y x, sheetActiveRad SD s < |x| → g_d s j l (y, x) = 0 := fun s j l y x hx =>
    le_antisymm ((hgf s j l (y, x)).trans_eq (hf_supp s l y x hx)) (hg0 s j l (y, x))
  have hg_slice : ∀ s j l y, Integrable (fun x => g_d s j l (y, x)) volume := fun s j l y => by
    have hfinI : (volume : Measure ℝ) (Icc (-(sheetActiveRad SD s)) (sheetActiveRad SD s)) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    refine ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C := (1 : ℝ)) hfinI.ne)).mono'
      ((hg_m s j l).comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s j l (y, x))]
    by_cases hx : x ∈ Icc (-(sheetActiveRad SD s)) (sheetActiveRad SD s)
    · rw [Set.indicator_of_mem hx]; exact (hgf s j l (y, x)).trans (hf1 s l (y, x))
    · rw [Set.indicator_of_notMem hx]
      have hgt : sheetActiveRad SD s < |x| := by
        rw [mem_Icc] at hx; rcases not_and_or.mp hx with h | h <;> linarith [le_abs_self x, neg_le_abs x]
      rw [hg_supp s j l y x hgt]
  have hg_int_ν : ∀ idx : PeakSmoothIdx K, Integrable (g_d idx.1 idx.2.1 idx.2.2) (ν_s idx.1) := fun idx =>
    integrable_of_bounded_supp SD idx.1 (sheetActiveRad SD idx.1) (hg_m idx.1 idx.2.1 idx.2.2)
      (fun p => ⟨hg0 idx.1 idx.2.1 idx.2.2 p, (hgf idx.1 idx.2.1 idx.2.2 p).trans (hf1 idx.1 idx.2.2 p)⟩)
      (hg_supp idx.1 idx.2.1 idx.2.2)
  have hPg_int_ν : ∀ idx : PeakSmoothIdx K, Integrable (Pg_idx idx) (ν_s idx.1) ∧
      ∫ p, Pg_idx idx p ∂(ν_s idx.1) = ∫ p, g_d idx.1 idx.2.1 idx.2.2 p ∂(ν_s idx.1) := fun idx => by
    have hint : Integrable (Pg_idx idx) (ν_s idx.1) :=
      integrable_of_bounded_supp SD idx.1 (sheetActiveRad SD idx.1 + 1)
        (measurable_dyadicAvg_prod (m_sc idx.2.2 + r_nat) (hg_m idx.1 idx.2.1 idx.2.2))
        (fun p => ⟨dyadicAvg_nonneg (fun x => hg0 idx.1 idx.2.1 idx.2.2 (p.1, x)) p.2,
          dyadicAvg_le_const (fun x => (hgf idx.1 idx.2.1 idx.2.2 (p.1, x)).trans (hf1 idx.1 idx.2.2 (p.1, x)))
            (hg_slice idx.1 idx.2.1 idx.2.2 p.1) p.2⟩)
        (fun y x hx => dyadicAvg_zero_outside (hg_supp idx.1 idx.2.1 idx.2.2 y) hx)
    refine ⟨hint, ?_⟩
    rw [MeasureTheory.integral_prod _ hint, MeasureTheory.integral_prod _ (hg_int_ν idx)]
    exact integral_congr_ae (Eventually.of_forall fun y =>
      (integral_dyadicAvg_of_supp (m := m_sc idx.2.2 + r_nat) (sheetFibMeas_enlarged_vol_le SD idx.1).1
        (hg_slice idx.1 idx.2.1 idx.2.2 y) (hg_supp idx.1 idx.2.1 idx.2.2 y)).2)
  have htr_mp_idx : ∀ idx : PeakSmoothIdx K,
      MeasurePreserving (fun p : (Bool × ℝ × ℝ) × ℝ => (p.1, p.2 + peakSmoothShiftAmt K τ (idx, p.1)))
        (ν_s idx.1) (ν_s idx.1) := fun idx => by
    have hδl : Measurable fun y : Bool × ℝ × ℝ => peakSmoothShiftAmt K τ (idx, y) :=
      (measurable_peakSmoothShiftAmt K τ).comp measurable_prodMk_left
    have hm : Measurable fun p : (Bool × ℝ × ℝ) × ℝ => (p.1, p.2 + peakSmoothShiftAmt K τ (idx, p.1)) :=
      measurable_fst.prodMk (measurable_snd.add (hδl.comp measurable_fst))
    refine ⟨hm, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.prod_apply hA]
    refine lintegral_congr fun y => ?_
    have hsm : MeasurableSet (Prod.mk y ⁻¹' A) := hA.preimage measurable_prodMk_left
    rw [show Prod.mk y ⁻¹' ((fun p : (Bool × ℝ × ℝ) × ℝ => (p.1, p.2 + peakSmoothShiftAmt K τ (idx, p.1))) ⁻¹' A) =
      (fun x => x + peakSmoothShiftAmt K τ (idx, y)) ⁻¹' (Prod.mk y ⁻¹' A) from rfl,
      ← Measure.map_apply (measurable_add_const _) hsm, map_add_right_eq_self]
  have hslice_bound := fun s j N_lim =>
    peakSmooth_slice_tv_le (r_nat := r_nat) SD SL hl₀_ge2 hb_le_l₀ hf_m hg_m hg0 hgf hf1 hf_supp hf_mono
      hsum_f htail_f hvar_g τ s j N_lim
  -- 2. Sum over `idx = (s, j, l)` via `lintegral_sum_measure`:
  have hlint_diff : ∫⁻ z, ENNReal.ofReal |f_sm (peakSmoothShiftEquiv K τ z) - f_sm z| ∂(peakSmoothRefMeas SD K) ≤
      ENNReal.ofReal (2 * (c_sel * ref_err + 3 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)))) := by
    dsimp only [peakSmoothRefMeas]
    rw [lintegral_sum_measure]
    have hterm_eq : ∀ idx : PeakSmoothIdx K,
        ∫⁻ z, ENNReal.ofReal |f_sm (peakSmoothShiftEquiv K τ z) - f_sm z| ∂(Measure.map (Prod.mk idx) (ν_s idx.1)) =
        if l₀ ≤ idx.2.2 then ENNReal.ofReal (c_sel *
          ∫ p, |Pg_idx idx (p.1, p.2 + peakSmoothShiftAmt K τ (idx, p.1)) - Pg_idx idx p| ∂(ν_s idx.1)) else 0 := fun idx => by
      rw [lintegral_map (f := fun z => ENNReal.ofReal |f_sm (peakSmoothShiftEquiv K τ z) - f_sm z|)
        (ENNReal.measurable_ofReal.comp ((hf_sm_m.comp (peakSmoothShiftEquiv K τ).measurable).sub hf_sm_m).abs)
        measurable_prodMk_left]
      by_cases hl : l₀ ≤ idx.2.2
      · rw [ite_eq_left_iff.mpr fun h => absurd hl h]
        have hpt : ∀ p : (Bool × ℝ × ℝ) × ℝ,
            |f_sm (peakSmoothShiftEquiv K τ (idx, p)) - f_sm (idx, p)| =
            c_sel * |Pg_idx idx (p.1, p.2 + peakSmoothShiftAmt K τ (idx, p.1)) - Pg_idx idx p| := fun p => by
          dsimp only [f_sm, peakSmoothShiftEquiv, sumFiberTranslateEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          simp only [hl, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos hc_pos, c_sel, Pg_idx, m_sc]
        simp_rw [hpt]
        have hint_p : Integrable (fun p => |Pg_idx idx (p.1, p.2 + peakSmoothShiftAmt K τ (idx, p.1)) - Pg_idx idx p|) (ν_s idx.1) :=
          (((htr_mp_idx idx).integrable_comp_of_integrable (hPg_int_ν idx).1).sub (hPg_int_ν idx).1).abs
        rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal (hint_p.const_mul c_sel)
          (Eventually.of_forall fun p => mul_nonneg hc_pos.le (abs_nonneg _))]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hl]
        have hpt : ∀ p, ENNReal.ofReal |f_sm (peakSmoothShiftEquiv K τ (idx, p)) - f_sm (idx, p)| = 0 := fun p => by
          dsimp only [f_sm, peakSmoothShiftEquiv, sumFiberTranslateEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          simp only [hl, ↓reduceIte, sub_self, abs_zero, ENNReal.ofReal_zero]
        simp_rw [hpt]; simp
    dsimp only [ν_s] at hterm_eq
    simp_rw [hterm_eq]
    rw [ENNReal.tsum_prod', tsum_fintype]
    have htot_g : ∑ s : Fin 4, ∑ j : Fin (K + 1), ∑' m : ℕ, ENNReal.ofReal (c_sel * ∫ p, g_d s j (l₀ + m) p ∂(ν_s s)) ≤ 1 := by
      have hf_sm_nn : ∀ z, 0 ≤ f_sm z := fun z => by
        dsimp only [f_sm]; split_ifs
        · exact mul_nonneg hc_pos.le (dyadicAvg_nonneg (fun x => hg0 z.1.1 z.1.2.1 z.1.2.2 (z.2.1, x)) z.2.2)
        · exact le_rfl
      have h1 : (∫⁻ z, ENNReal.ofReal (f_sm z) ∂(peakSmoothRefMeas SD K)) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf_sm_int (Eventually.of_forall hf_sm_nn), hf_sm_one, ENNReal.ofReal_one]
      rw [← h1]; dsimp only [peakSmoothRefMeas]; rw [lintegral_sum_measure, ENNReal.tsum_prod', tsum_fintype]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [ENNReal.tsum_prod', tsum_fintype]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N' => ?_
      have hterm_f : ∀ m : ℕ, ENNReal.ofReal (c_sel * ∫ p, g_d s j (l₀ + m) p ∂(ν_s s)) =
          ∫⁻ z, ENNReal.ofReal (f_sm z) ∂(Measure.map (Prod.mk (s, j, l₀ + m)) (ν_s s)) := fun m => by
        rw [lintegral_map (f := fun z => ENNReal.ofReal (f_sm z)) (ENNReal.measurable_ofReal.comp hf_sm_m)
          measurable_prodMk_left]
        have hpt : ∀ p, f_sm ((s, j, l₀ + m), p) = c_sel * Pg_idx (s, j, l₀ + m) p := fun p => by
          dsimp only [f_sm]; exact ite_eq_left_iff.mpr fun h => absurd (Nat.le_add_right l₀ m) h
        simp_rw [hpt]
        rw [← (hPg_int_ν (s, j, l₀ + m)).2, ← integral_const_mul,
          ← ofReal_integral_eq_lintegral_ofReal ((hPg_int_ν (s, j, l₀ + m)).1.const_mul c_sel)
            (Eventually.of_forall fun p => mul_nonneg hc_pos.le (dyadicAvg_nonneg (fun x => hg0 s j (l₀ + m) (p.1, x)) p.2))]
      simp_rw [hterm_f]
      rw [← Finset.sum_image (f := fun l : ℕ => ∫⁻ z, ENNReal.ofReal (f_sm z) ∂(Measure.map (Prod.mk (s, j, l)) (ν_s s)))
        (fun _ _ _ _ h => Nat.add_left_cancel h)]
      exact ENNReal.sum_le_tsum _
    have hterm_sj : ∀ (s : Fin 4) (j : Fin (K + 1)),
        ∑' l : ℕ, (if l₀ ≤ l then ENNReal.ofReal (c_sel *
            ∫ p, |Pg_idx (s, j, l) (p.1, p.2 + peakSmoothShiftAmt K τ ((s, j, l), p.1)) - Pg_idx (s, j, l) p| ∂(ν_s s)) else 0) ≤
        ENNReal.ofReal (2 * c_sel * (f_err + Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (l₀ : ℝ)) + 2 * peakShiftVar SL J Sel r_nat)))) +
        ENNReal.ofReal (6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ))) *
          ∑' m : ℕ, ENNReal.ofReal (c_sel * ∫ p, g_d s j (l₀ + m) p ∂(ν_s s)) := fun s j => by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N_all => ?_
      have hle_shift : ∑ l ∈ Finset.range N_all, (if l₀ ≤ l then ENNReal.ofReal (c_sel *
            ∫ p, |Pg_idx (s, j, l) (p.1, p.2 + peakSmoothShiftAmt K τ ((s, j, l), p.1)) - Pg_idx (s, j, l) p| ∂(ν_s s)) else 0) ≤
          ∑ m ∈ Finset.range N_all, ENNReal.ofReal (c_sel *
            ∫ p, |Pg_idx (s, j, l₀ + m) (p.1, p.2 + peakSmoothShiftAmt K τ ((s, j, l₀ + m), p.1)) - Pg_idx (s, j, l₀ + m) p| ∂(ν_s s)) := by
        have hsub_fin : (Finset.range N_all).filter (fun l => l₀ ≤ l) ⊆ (Finset.range N_all).image (fun m => l₀ + m) := by
          intro l hl; rw [Finset.mem_filter, Finset.mem_range] at hl
          rw [Finset.mem_image]; exact ⟨l - l₀, Finset.mem_range.mpr (by omega), Nat.add_sub_of_le hl.2⟩
        rw [← Finset.sum_filter]
        refine (Finset.sum_le_sum_of_subset hsub_fin).trans_eq ?_
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
      refine hle_shift.trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg hc_pos.le (integral_nonneg fun _ => abs_nonneg _)),
        ← Finset.mul_sum]
      have hsb : c_sel * ∑ m ∈ Finset.range N_all,
          ∫ p, |Pg_idx (s, j, l₀ + m) (p.1, p.2 + peakSmoothShiftAmt K τ ((s, j, l₀ + m), p.1)) -
            Pg_idx (s, j, l₀ + m) p| ∂(ν_s s) ≤
          c_sel * (2 * (f_err + Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (l₀ : ℝ)) + 2 * peakShiftVar SL J Sel r_nat))) +
            6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) * ∑ m ∈ Finset.range N_all, ∫ p, g_d s j (l₀ + m) p ∂(ν_s s)) :=
        mul_le_mul_of_nonneg_left (hslice_bound s j N_all) hc_pos.le
      refine (ENNReal.ofReal_le_ofReal hsb).trans ?_
      have hsum_g_nn : 0 ≤ ∑ m ∈ Finset.range N_all, ∫ p, g_d s j (l₀ + m) p ∂(ν_s s) :=
        Finset.sum_nonneg fun m _ => integral_nonneg fun p => hg0 s j (l₀ + m) p
      rw [mul_add, ENNReal.ofReal_add (by positivity) (mul_nonneg hc_pos.le (mul_nonneg (by positivity) hsum_g_nn))]
      refine add_le_add (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)) ?_
      rw [show c_sel * (6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)) * ∑ m ∈ Finset.range N_all, ∫ p, g_d s j (l₀ + m) p ∂(ν_s s)) =
          (6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ))) * ∑ m ∈ Finset.range N_all, (c_sel * ∫ p, g_d s j (l₀ + m) p ∂(ν_s s)) by
        rw [← Finset.mul_sum]; ring,
        ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg hc_pos.le (integral_nonneg fun p => hg0 s j (l₀ + m) p))]
      exact mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum _) zero_le
    calc ∑ s : Fin 4, ∑' jp : Fin (K + 1) × ℕ,
          (if l₀ ≤ jp.2 then ENNReal.ofReal (c_sel *
            ∫ p, |Pg_idx (s, jp.1, jp.2) (p.1, p.2 + peakSmoothShiftAmt K τ ((s, jp.1, jp.2), p.1)) - Pg_idx (s, jp.1, jp.2) p| ∂(ν_s s)) else 0)
        = ∑ s : Fin 4, ∑ j : Fin (K + 1), ∑' l : ℕ,
          (if l₀ ≤ l then ENNReal.ofReal (c_sel *
            ∫ p, |Pg_idx (s, j, l) (p.1, p.2 + peakSmoothShiftAmt K τ ((s, j, l), p.1)) - Pg_idx (s, j, l) p| ∂(ν_s s)) else 0) :=
          Finset.sum_congr rfl fun s _ => by rw [ENNReal.tsum_prod', tsum_fintype]
      _ ≤ ∑ s : Fin 4, ∑ j : Fin (K + 1),
          (ENNReal.ofReal (2 * c_sel * (f_err + Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (l₀ : ℝ)) + 2 * peakShiftVar SL J Sel r_nat)))) +
           ENNReal.ofReal (6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ))) *
             ∑' m : ℕ, ENNReal.ofReal (c_sel * ∫ p, g_d s j (l₀ + m) p ∂(ν_s s))) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j _ => hterm_sj s j
      _ = (∑ _ : Fin 4, ∑ _ : Fin (K + 1),
            ENNReal.ofReal (2 * c_sel * (f_err + Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (l₀ : ℝ)) + 2 * peakShiftVar SL J Sel r_nat))))) +
          ENNReal.ofReal (6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ))) *
            ∑ s : Fin 4, ∑ j : Fin (K + 1), ∑' m : ℕ, ENNReal.ofReal (c_sel * ∫ p, g_d s j (l₀ + m) p ∂(ν_s s)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (2 * c_sel * ref_err) + ENNReal.ofReal (6 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ))) * 1 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left htot_g zero_le)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [ref_err]; push_cast; ring_nf; exact le_rfl
      _ = ENNReal.ofReal (2 * (c_sel * ref_err + 3 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ)))) := by
          rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hint_le : ∫ z, |f_sm (peakSmoothShiftEquiv K τ z) - f_sm z| ∂(peakSmoothRefMeas SD K) ≤
      2 * (c_sel * ref_err + 3 * |τ| * (2 : ℝ) ^ (-(b_nat : ℤ))) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _) hdiff_int.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_diff
  linarith

end SmallParameterStandardMap.TwoPeak.R18
