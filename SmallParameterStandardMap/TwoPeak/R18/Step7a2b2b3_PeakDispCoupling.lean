module

public import SmallParameterStandardMap.TwoPeak.R18.Step7a2b2b2_TranslationTV

@[expose] public section

/-!
# `R18` Step 7a2b2b3: Peak-Displacement Multi-Copy Coupling (`R05` L37–42, L95–96)

Combines `Step7a2a.{exists_equiv_density_coupling, exists_restored_multi_coupling}`,
`Step7a2b2b1.exists_peakSmooth_density`, and `Step7a2b2b2.peakSmooth_translation_tv_le` to prove:
1. `exists_stage_peak_displacement_coupling`: finite-stage `N`-copy coupling of `normSelMeas SL J Sel`
   with exact marginals and explicit failure bound.
2. `exists_asymp_peak_displacement_coupling`: asymptotic `R05` multi-copy peak-displacement coupling
   for any sequence of stages with `J_n → ∞`, selected mass `≥ δ₀ > 0`, and vanishing `peakShiftVar`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

private lemma peakDispMatch_of_smooth_eq {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {J τ : ℝ} {K b_nat r_nat : ℕ}
    (hb_le_l₀ : b_nat ≤ Nat.floor J)
    {pu₁ pu₂ : (LiftState Torus × ℝ) × ℝ}
    (hu₁ : pu₁.2 ∈ Ico (0 : ℝ) 1) (hJ₁ : J ≤ (toPeakEnd SL pu₁.1).2) (he₁ : normSq2 ((toPeakEnd SL pu₁.1).1.2.1 0) = 1)
    (hu₂ : pu₂.2 ∈ Ico (0 : ℝ) 1) (he₂ : normSq2 ((toPeakEnd SL pu₂.1).1.2.1 0) = 1)
    (hTeq : peakSmoothProj SL K b_nat r_nat pu₂ = peakSmoothShiftEquiv K τ (peakSmoothProj SL K b_nat r_nat pu₁)) :
    PeakDispMatch SL τ (4 / ((K + 1 : ℕ) : ℝ))
      (2 * Real.exp 1 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) + 8 * |τ| / ((K + 1 : ℕ) : ℝ))
      pu₁.1 pu₂.1 := by
  let m_sc (l : ℕ) : ℕ := Nat.ceil ((l : ℝ) / Real.log 2) - b_nat
  set q := toPeakEnd SL pu₁.1
  set q' := toPeakEnd SL pu₂.1
  set z := q.1.1 0
  set z' := q'.1.1 0
  set e := q.1.2.1 0
  set e' := q'.1.2.1 0
  set s := (unitTag K e).1
  set j := (unitTag K e).2
  set l := Nat.floor q.2
  have hidx_eq : ((unitTag K e').1, (unitTag K e').2, Nat.floor q'.2) = (s, j, l) := congrArg Prod.fst hTeq
  have hs_eq : (unitTag K e').1 = s := (Prod.mk.inj hidx_eq).1
  have hj_eq : (unitTag K e').2 = j := (Prod.mk.inj (Prod.mk.inj hidx_eq).2).1
  have hl_eq : Nat.floor q'.2 = l := (Prod.mk.inj (Prod.mk.inj hidx_eq).2).2
  have htag_eq : unitTag K e = unitTag K e' := Prod.ext hs_eq.symm hj_eq.symm
  have hy_eq := congrArg (Prod.fst ∘ Prod.snd) hTeq
  have hsh_eq : (F.sec k).sheet z' = (F.sec k).sheet z := congrArg Prod.fst hy_eq
  have hθ_eq : q'.2 - (Nat.floor q'.2 : ℝ) = q.2 - (l : ℝ) := congrArg (Prod.fst ∘ Prod.snd) hy_eq
  have hH_eq : q'.2 = q.2 := by rw [hl_eq] at hθ_eq; linarith
  have htr_eq : sheetTransCoord F k (unitTag K e').1 z' = sheetTransCoord F k s z :=
    congrArg (Prod.snd ∘ Prod.snd) hy_eq
  rw [hs_eq] at htr_eq
  have hax_eq : peakCoordAxis e' = peakCoordAxis e := by
    rw [← unitSectorAxis_eq_peakCoordAxis, ← unitSectorAxis_eq_peakCoordAxis]
    exact congrArg unitSectorAxis hs_eq
  obtain ⟨hnorm_e, hdet_e⟩ := unitTag_norm2_and_det_bounds he₁ he₂ htag_eq
  have hxsm_eq : dyadicSmooth (m_sc (Nat.floor q'.2) + r_nat) (sheetActiveCoord F k (unitTag K e').1 z') pu₂.2 =
      dyadicSmooth (m_sc l + r_nat) (sheetActiveCoord F k s z) pu₁.2 +
        unitSectorSign s * (τ / unitTagDet K (s, j)) * Real.exp (-((l : ℝ) + (q.2 - (l : ℝ)))) :=
    congrArg (Prod.snd ∘ Prod.snd) hTeq
  rw [hl_eq, hs_eq, add_sub_cancel] at hxsm_eq
  have hsm1 := abs_dyadicSmooth_sub_le (m_sc l + r_nat) (sheetActiveCoord F k s z) hu₁
  have hsm2 := abs_dyadicSmooth_sub_le (m_sc l + r_nat) (sheetActiveCoord F k s z') hu₂
  have hact_diff : |sheetActiveCoord F k s z' - sheetActiveCoord F k s z -
      unitSectorSign s * (τ / unitTagDet K (s, j)) * Real.exp (-q.2)| ≤ 2 * (2 : ℝ)⁻¹ ^ (m_sc l + r_nat) := by
    have hid : sheetActiveCoord F k s z' - sheetActiveCoord F k s z -
        unitSectorSign s * (τ / unitTagDet K (s, j)) * Real.exp (-q.2) =
        (dyadicSmooth (m_sc l + r_nat) (sheetActiveCoord F k s z) pu₁.2 - sheetActiveCoord F k s z) -
        (dyadicSmooth (m_sc l + r_nat) (sheetActiveCoord F k s z') pu₂.2 - sheetActiveCoord F k s z') := by linarith
    rw [hid]; exact (abs_sub _ _).trans (by linarith)
  have hb_le_l : b_nat ≤ l := hb_le_l₀.trans (Nat.floor_mono hJ₁)
  have hpow_le : 2 * (2 : ℝ)⁻¹ ^ (m_sc l + r_nat) ≤
      2 * Real.exp 1 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) * Real.exp (-q.2) := by
    have h2m := (dyadicScale_exp_bounds hb_le_l).2
    have hθ_le : q.2 - (l : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one q.2]
    have hexp_l : Real.exp (-(l : ℝ)) ≤ Real.exp 1 * Real.exp (-q.2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hpow_split : (2 : ℝ)⁻¹ ^ (m_sc l + r_nat) = (2 : ℝ)⁻¹ ^ m_sc l * (2 : ℝ) ^ (-(r_nat : ℤ)) := by
      rw [pow_add, zpow_neg, zpow_natCast, ← inv_pow]
    have hsub_zpow : (2 : ℝ) ^ (b_nat : ℤ) * (2 : ℝ) ^ (-(r_nat : ℤ)) = (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) := by
      rw [← zpow_add₀ two_ne_zero, sub_eq_add_neg]
    calc 2 * (2 : ℝ)⁻¹ ^ (m_sc l + r_nat)
        = 2 * ((2 : ℝ)⁻¹ ^ m_sc l * (2 : ℝ) ^ (-(r_nat : ℤ))) := by rw [hpow_split]
      _ ≤ 2 * (((2 : ℝ) ^ (b_nat : ℤ) * Real.exp (-(l : ℝ))) * (2 : ℝ) ^ (-(r_nat : ℤ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2m (by positivity)) zero_le_two
      _ = 2 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) * Real.exp (-(l : ℝ)) := by rw [← hsub_zpow]; ring
      _ ≤ 2 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) * (Real.exp 1 * Real.exp (-q.2)) :=
          mul_le_mul_of_nonneg_left hexp_l (by positivity)
      _ = 2 * Real.exp 1 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) * Real.exp (-q.2) := by ring
  have hdet_swap : |τ / unitTagDet K (s, j) - τ / det2 e (peakCoordAxis e)| ≤
      8 * |τ| / ((K + 1 : ℕ) : ℝ) := by
    set d := det2 e (peakCoordAxis e)
    set d₀ := unitTagDet K (s, j)
    have hd_ge : (Real.sqrt 2)⁻¹ ≤ d := (det2_peakCoordAxis_bounds he₁).1
    have hd₀_ge : (Real.sqrt 2)⁻¹ ≤ d₀ := (unitTagDet_bounds K (s, j)).1
    have hd_pos : 0 < d := lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hd_ge
    have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hd₀_ge
    have hdd_ge : (1 / 2 : ℝ) ≤ d₀ * d := by
      calc (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ := by
            rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
        _ ≤ d₀ * d := mul_le_mul hd₀_ge hd_ge (by positivity) hd₀_pos.le
    have hdiff_eq : τ / d₀ - τ / d = τ * (d - d₀) / (d₀ * d) := by field_simp [hd₀_pos.ne', hd_pos.ne']
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos (mul_pos hd₀_pos hd_pos)]
    calc |τ| * |d - d₀| / (d₀ * d)
        ≤ |τ| * (4 / ((K + 1 : ℕ) : ℝ)) / (1 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdet_e (abs_nonneg _)) (by norm_num) hdd_ge
      _ = 8 * |τ| / ((K + 1 : ℕ) : ℝ) := by ring
  have hnorm_e' : norm2 (e' - e) ≤ 4 / ((K + 1 : ℕ) : ℝ) := by
    rwa [show norm2 (e' - e) = norm2 (e - e') by unfold norm2 normSq2; congr 1; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring]
  refine ⟨hH_eq, hsh_eq, hax_eq, htr_eq, hnorm_e', ?_⟩
  have hdisp := sheetCoord_disp_eq F k s htr_eq
  have hs_ax : unitSectorAxis s = peakCoordAxis e := unitSectorAxis_eq_peakCoordAxis e
  rw [hs_ax] at hdisp
  rw [hdisp, ← sub_smul]
  have hnorm_smul : ∀ c : ℝ, norm2 (c • peakCoordAxis e) = |c| := fun c => by
    rw [norm2, show normSq2 (c • peakCoordAxis e) = c ^ 2 * normSq2 (peakCoordAxis e) by dsimp [normSq2]; ring,
      normSq2_peakCoordAxis, mul_one, Real.sqrt_sq_eq_abs]
  rw [hnorm_smul]
  have hsign_sq : unitSectorSign s * unitSectorSign s = 1 := by
    generalize s = s₀; fin_cases s₀ <;> simp [unitSectorSign]
  have hsign_abs : |unitSectorSign s| = 1 := by
    generalize s = s₀; fin_cases s₀ <;> simp [unitSectorSign]
  have hsplit : unitSectorSign s * (sheetActiveCoord F k s z' - sheetActiveCoord F k s z) -
      Real.exp (-q.2) * (τ / det2 e (peakCoordAxis e)) =
      unitSectorSign s * (sheetActiveCoord F k s z' - sheetActiveCoord F k s z -
        unitSectorSign s * (τ / unitTagDet K (s, j)) * Real.exp (-q.2)) +
      (τ / unitTagDet K (s, j) - τ / det2 e (peakCoordAxis e)) * Real.exp (-q.2) := by
    have : unitSectorSign s * (unitSectorSign s * (τ / unitTagDet K (s, j)) * Real.exp (-q.2)) =
        (τ / unitTagDet K (s, j)) * Real.exp (-q.2) := by
      calc _ = (unitSectorSign s * unitSectorSign s) * (τ / unitTagDet K (s, j)) * Real.exp (-q.2) := by ring
        _ = _ := by rw [hsign_sq, one_mul]
    linarith
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, hsign_abs, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := hact_diff.trans hpow_le
  have h2 := mul_le_mul_of_nonneg_right hdet_swap (Real.exp_pos (-q.2)).le
  linarith

private lemma measurableSet_peakDispMatch {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) (τ ε₁ ε₂ : ℝ) :
    MeasurableSet { p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) | PeakDispMatch SL τ ε₁ ε₂ p.1 p.2 } := by
  have hq1 : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) => toPeakEnd SL p.1 :=
    (measurable_toPeakEnd SL).comp measurable_fst
  have hq2 : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) => toPeakEnd SL p.2 :=
    (measurable_toPeakEnd SL).comp measurable_snd
  have hz1 : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) => (toPeakEnd SL p.1).1.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp (measurable_fst.comp (measurable_fst.comp hq1))
  have hz2 : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) => (toPeakEnd SL p.2).1.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp (measurable_fst.comp (measurable_fst.comp hq2))
  have he1 : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) => (toPeakEnd SL p.1).1.2.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp hq1)))
  have he2 : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) => (toPeakEnd SL p.2).1.2.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) 0).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp hq2)))
  have hs1 : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) => unitSector ((toPeakEnd SL p.1).1.2.1 0) :=
    (measurable_fst.comp (measurable_unitTag 0)).comp he1
  have hax_m : Measurable (peakCoordAxis : ℝ × ℝ → ℝ × ℝ) := by
    have heq : (peakCoordAxis : ℝ × ℝ → ℝ × ℝ) = fun e => unitSectorAxis (unitSector e) :=
      funext fun e => (unitSectorAxis_eq_peakCoordAxis e).symm
    rw [heq]; exact (measurable_from_top (f := unitSectorAxis)).comp (measurable_fst.comp (measurable_unitTag 0))
  have htr1 : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) =>
      sheetTransCoord F k (unitSector ((toPeakEnd SL p.1).1.2.1 0)) ((toPeakEnd SL p.1).1.1 0) :=
    (measurable_from_prod_countable_right (f := fun q : Fin 4 × Torus => sheetTransCoord F k q.1 q.2)
      fun s => measurable_sheetTransCoord F k s).comp (hs1.prodMk hz1)
  have htr2 : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) =>
      sheetTransCoord F k (unitSector ((toPeakEnd SL p.1).1.2.1 0)) ((toPeakEnd SL p.2).1.1 0) :=
    (measurable_from_prod_countable_right (f := fun q : Fin 4 × Torus => sheetTransCoord F k q.1 q.2)
      fun s => measurable_sheetTransCoord F k s).comp (hs1.prodMk hz2)
  have hnorm2_m : Measurable (norm2 : ℝ × ℝ → ℝ) :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hdet2_m : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => det2 p.1 p.2 :=
    ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_snd)).sub
      ((measurable_snd.comp measurable_fst).mul (measurable_fst.comp measurable_snd))
  have hm1 : MeasurableSet { p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) | (toPeakEnd SL p.2).2 = (toPeakEnd SL p.1).2 } :=
    measurableSet_eq_fun (measurable_snd.comp hq2) (measurable_snd.comp hq1)
  have hm2 : MeasurableSet { p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
      (F.sec k).sheet ((toPeakEnd SL p.2).1.1 0) = (F.sec k).sheet ((toPeakEnd SL p.1).1.1 0) } :=
    measurableSet_eq_fun ((F.sec k).measurable_sheet.comp hz2) ((F.sec k).measurable_sheet.comp hz1)
  have hm3 : MeasurableSet { p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
      peakCoordAxis ((toPeakEnd SL p.2).1.2.1 0) = peakCoordAxis ((toPeakEnd SL p.1).1.2.1 0) } :=
    measurableSet_eq_fun (hax_m.comp he2) (hax_m.comp he1)
  have hm4 : MeasurableSet { p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
      sheetTransCoord F k (unitSector ((toPeakEnd SL p.1).1.2.1 0)) ((toPeakEnd SL p.2).1.1 0) =
      sheetTransCoord F k (unitSector ((toPeakEnd SL p.1).1.2.1 0)) ((toPeakEnd SL p.1).1.1 0) } :=
    measurableSet_eq_fun htr2 htr1
  have hm5 : MeasurableSet { p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
      norm2 ((toPeakEnd SL p.2).1.2.1 0 - (toPeakEnd SL p.1).1.2.1 0) ≤ ε₁ } :=
    measurableSet_le (hnorm2_m.comp (he2.sub he1)) measurable_const
  have hdisp_m : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) =>
      norm2 ((F.phaseLift k ((toPeakEnd SL p.2).1.1 0) - F.phaseLift k ((toPeakEnd SL p.1).1.1 0),
          (F.sec k).energy ((toPeakEnd SL p.2).1.1 0) - (F.sec k).energy ((toPeakEnd SL p.1).1.1 0)) -
        (Real.exp (-(toPeakEnd SL p.1).2) * (τ / det2 ((toPeakEnd SL p.1).1.2.1 0) (peakCoordAxis ((toPeakEnd SL p.1).1.2.1 0)))) •
          peakCoordAxis ((toPeakEnd SL p.1).1.2.1 0)) := by
    have hph : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) =>
        (F.phaseLift k ((toPeakEnd SL p.2).1.1 0) - F.phaseLift k ((toPeakEnd SL p.1).1.1 0),
          (F.sec k).energy ((toPeakEnd SL p.2).1.1 0) - (F.sec k).energy ((toPeakEnd SL p.1).1.1 0)) :=
      (((F.measurable_phaseLift k).comp hz2).sub ((F.measurable_phaseLift k).comp hz1)).prodMk
        (((F.sec k).measurable_energy.comp hz2).sub ((F.sec k).measurable_energy.comp hz1))
    have hc : Measurable fun p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) =>
        Real.exp (-(toPeakEnd SL p.1).2) * (τ / det2 ((toPeakEnd SL p.1).1.2.1 0) (peakCoordAxis ((toPeakEnd SL p.1).1.2.1 0))) :=
      (Real.measurable_exp.comp (measurable_snd.comp hq1).neg).mul
        (measurable_const.div (hdet2_m.comp (he1.prodMk (hax_m.comp he1))))
    exact hnorm2_m.comp (hph.sub (hc.smul (hax_m.comp he1)))
  have hm6 : MeasurableSet { p : (LiftState Torus × ℝ) × (LiftState Torus × ℝ) |
      norm2 ((F.phaseLift k ((toPeakEnd SL p.2).1.1 0) - F.phaseLift k ((toPeakEnd SL p.1).1.1 0),
          (F.sec k).energy ((toPeakEnd SL p.2).1.1 0) - (F.sec k).energy ((toPeakEnd SL p.1).1.1 0)) -
        (Real.exp (-(toPeakEnd SL p.1).2) * (τ / det2 ((toPeakEnd SL p.1).1.2.1 0) (peakCoordAxis ((toPeakEnd SL p.1).1.2.1 0)))) •
          peakCoordAxis ((toPeakEnd SL p.1).1.2.1 0)) ≤ ε₂ * Real.exp (-(toPeakEnd SL p.1).2) } :=
    measurableSet_le hdisp_m (measurable_const.mul (Real.measurable_exp.comp (measurable_snd.comp hq1).neg))
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter (hm5.inter hm6))))

/-- Explicit non-asymptotic finite-stage `R05` multi-copy peak-displacement coupling. -/
theorem exists_stage_peak_displacement_coupling {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    (SL : SectionStationaryLift h_mult b C F C₂ k)
    {J : ℝ} {Sel : Set (LiftState Torus × ℝ)} (hSel : MeasurableSet Sel)
    (hSel_pos : 0 < (highPairMeas SL J Sel).toReal)
    {K b_nat r_nat : ℕ} (hJ_ge : (max 2 b_nat : ℝ) ≤ J)
    {N : ℕ} (τ : Fin N → ℝ) :
    let l₀ : ℕ := Nat.floor J
    let M : ℝ := 5 + 24 * C₂
    let f_err : ℝ := Real.sqrt (4 * M * ((r_nat : ℝ) * (M / (l₀ : ℝ)) * (Real.log (l₀ : ℝ) + 1) +
      (r_nat : ℝ) * 9 / (Real.exp 1 * (l₀ : ℝ))))
    let ref_err : ℝ := 4 * ((K + 1 : ℕ) : ℝ) *
      (f_err + Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (l₀ : ℝ)) + 2 * peakShiftVar SL J Sel r_nat)))
    let P_sel := normSelMeas SL J Sel
    ∃ μ_coup : Measure ((LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ)),
      IsProbabilityMeasure μ_coup ∧
      Measure.map Prod.fst μ_coup = P_sel ∧
      (∀ a : Fin N, Measure.map (fun p => p.2 a) μ_coup = P_sel) ∧
      (∀ a : Fin N, μ_coup { p | ¬ PeakDispMatch SL (τ a) (4 / ((K + 1 : ℕ) : ℝ))
          (2 * Real.exp 1 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) + 8 * |τ a| / ((K + 1 : ℕ) : ℝ))
          p.1 (p.2 a) } ≤
        ENNReal.ofReal ((highPairMeas SL J Sel).toReal⁻¹ * ref_err +
          3 * |τ a| * (2 : ℝ) ^ (-(b_nat : ℤ)))) := by
  intro l₀ M f_err ref_err P_sel
  have hP_prob : IsProbabilityMeasure P_sel := isProbabilityMeasure_normSelMeas SL hSel_pos
  have hI01_prob : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
  have hprob_SL := SL.isProb
  have hb_le_l₀ : b_nat ≤ l₀ := Nat.le_floor ((by exact_mod_cast le_max_right 2 b_nat : (b_nat : ℝ) ≤ (max 2 b_nat : ℝ)).trans hJ_ge)
  have hJ1 : 1 ≤ J := (by norm_num : (1 : ℝ) ≤ 2).trans ((by exact_mod_cast le_max_left 2 b_nat : (2 : ℝ) ≤ (max 2 b_nat : ℝ)).trans hJ_ge)
  have hJ0 : 0 < J := by linarith
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hBorel1 : BorelSpace (ℤ → Torus) := Pi.borelSpace
  have hBorel2 : BorelSpace (ℤ → ℝ × ℝ) := Pi.borelSpace
  have hBorel3 : BorelSpace (ℤ → ℝ) := Pi.borelSpace
  have hSB_T : StandardBorelSpace Torus := inferInstance
  have hSB_X : StandardBorelSpace ((LiftState Torus × ℝ) × ℝ) := inferInstance
  have hSB_Z : StandardBorelSpace (PeakSmoothSpace K) := inferInstance
  have hρ_sf : SFinite (peakSmoothRefMeas SD K) := sFinite_peakSmoothRefMeas SD K
  let P_ext : Measure ((LiftState Torus × ℝ) × ℝ) := P_sel.prod (volume.restrict (Ico (0 : ℝ) 1))
  have hPext_prob : IsProbabilityMeasure P_ext := inferInstance
  obtain ⟨f_d, g_d, hf_m, hg_m, hg0, hgf, hf1, hf_supp, hf_mono, hsum_f, htail_f, hvar_g,
      hf_sm_m, hf_sm_nn, hf_sm_int, hf_sm_one, hlaw_sm⟩ :=
    exists_peakSmooth_density SD SL hSel hSel_pos (K := K) (b_nat := b_nat) (r_nat := r_nat) hJ1
  have hγ_all : ∀ a : Fin N, ∃ γ : Measure (PeakSmoothSpace K × PeakSmoothSpace K),
      IsProbabilityMeasure γ ∧
      Measure.map Prod.fst γ = Measure.map (peakSmoothProj SL K b_nat r_nat) P_ext ∧
      Measure.map Prod.snd γ = Measure.map (peakSmoothProj SL K b_nat r_nat) P_ext ∧
      γ { p | p.2 ≠ peakSmoothShiftEquiv K (τ a) p.1 } ≤
        ENNReal.ofReal ((highPairMeas SL J Sel).toReal⁻¹ * ref_err + 3 * |τ a| * (2 : ℝ) ^ (-(b_nat : ℤ))) := fun a => by
    obtain ⟨γ, hprob_γ, hfst_γ, hsnd_γ, hmis_γ⟩ :=
      exists_equiv_density_coupling (peakSmoothRefMeas SD K) hf_sm_m hf_sm_nn hf_sm_int hf_sm_one
        (peakSmoothShiftEquiv K (τ a)) (measurePreserving_peakSmoothShiftEquiv SD K (τ a))
    have htv := peakSmooth_translation_tv_le SD SL hSel_pos hJ_ge hf_m hg_m hg0 hgf hf1 hf_supp
      hf_mono hsum_f htail_f hvar_g hf_sm_m hf_sm_int hf_sm_one (τ a)
    exact ⟨γ, hprob_γ, hfst_γ.trans hlaw_sm.symm, hsnd_γ.trans hlaw_sm.symm,
      hmis_γ.trans (ENNReal.ofReal_le_ofReal htv)⟩
  choose γ hγ_prob hγ_fst hγ_snd hγ_mis using hγ_all
  obtain ⟨μ_ext, hμ_ext_prob, hμ_fst, hμ_snd, hμ_joint⟩ :=
    exists_restored_multi_coupling P_ext (peakSmoothProj SL K b_nat r_nat)
      (measurable_peakSmoothProj SL K b_nat r_nat) γ hγ_fst hγ_snd
  let proj : ((LiftState Torus × ℝ) × ℝ) × (Fin N → (LiftState Torus × ℝ) × ℝ) →
      (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) :=
    fun w => (w.1.1, fun a => (w.2 a).1)
  have hproj_m : Measurable proj :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun a => measurable_fst.comp ((measurable_pi_apply a).comp measurable_snd))
  let μ_coup := Measure.map proj μ_ext
  have hPext_fst : Measure.map Prod.fst P_ext = P_sel := by
    ext A hA; rw [Measure.map_apply measurable_fst hA]
    dsimp only [P_ext]; rw [show Prod.fst ⁻¹' A = A ×ˢ (univ : Set ℝ) by ext ⟨_, _⟩; simp,
      Measure.prod_prod, measure_univ, mul_one]
  refine ⟨μ_coup, ⟨by rw [Measure.map_apply hproj_m MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_, fun a => ?_, fun a => ?_⟩
  · rw [Measure.map_map measurable_fst hproj_m, show Prod.fst ∘ proj = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, hμ_fst, hPext_fst]
  · rw [Measure.map_map (g := fun p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) => p.2 a)
        ((measurable_pi_apply a).comp measurable_snd) hproj_m,
      show (fun p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) => p.2 a) ∘ proj =
        Prod.fst ∘ (fun w : ((LiftState Torus × ℝ) × ℝ) × (Fin N → (LiftState Torus × ℝ) × ℝ) => w.2 a) from rfl,
      ← Measure.map_map measurable_fst ((measurable_pi_apply a).comp measurable_snd), hμ_snd a, hPext_fst]
  · have hae_P_ext : ∀ᵐ pu ∂P_ext,
        pu.2 ∈ Ico (0 : ℝ) 1 ∧ J ≤ (toPeakEnd SL pu.1).2 ∧ normSq2 ((toPeakEnd SL pu.1).1.2.1 0) = 1 := by
      have hu_ae : ∀ᵐ pu ∂P_ext, pu.2 ∈ Ico (0 : ℝ) 1 := by
        dsimp only [P_ext]; rw [ae_iff]
        have hsub : { pu : (LiftState Torus × ℝ) × ℝ | pu.2 ∉ Ico (0 : ℝ) 1 } = univ ×ˢ (Ico (0 : ℝ) 1)ᶜ := by
          ext ⟨_, _⟩; simp
        rw [hsub, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self,
          measure_empty, mul_zero]
      have hp_ae : ∀ᵐ p ∂P_sel, J ≤ (toPeakEnd SL p).2 ∧ normSq2 ((toPeakEnd SL p).1.2.1 0) = 1 := by
        have hmap_sel : Measure.map (toPeakEnd SL) P_sel =
            (highPairMeas SL J Sel)⁻¹ • (SL.ν.prod volume).restrict (selPeakSet SL J Sel) := by
          dsimp only [P_sel, normSelMeas]
          rw [← map_toPeakEnd_highPairMeas_restrict SL hJ0 hSel]
          exact Measure.ext fun S hS => by
            rw [Measure.map_apply (measurable_toPeakEnd SL) hS, Measure.smul_apply,
              Measure.smul_apply, Measure.map_apply (measurable_toPeakEnd SL) hS]
        have hq_ae : ∀ᵐ q ∂Measure.map (toPeakEnd SL) P_sel, J ≤ q.2 ∧ normSq2 (q.1.2.1 0) = 1 := by
          rw [hmap_sel]
          have h1 : ∀ᵐ q ∂(SL.ν.prod volume).restrict (selPeakSet SL J Sel), J ≤ q.2 := by
            rw [ae_restrict_iff' (measurableSet_selPeakSet SL J hSel)]
            exact Eventually.of_forall fun q hq => hq.1
          have h2 : ∀ᵐ q ∂(SL.ν.prod volume).restrict (selPeakSet SL J Sel), normSq2 (q.1.2.1 0) = 1 := by
            refine ae_restrict_of_ae ?_
            have hν_e : ∀ᵐ ω ∂SL.ν, normSq2 (ω.2.1 0) = 1 :=
              SL.ae_consistent.mono fun ω hω => by
                have h1 : norm2 (ω.2.1 0) = 1 := (hω.2.1.2 0).2.2.2.2.1
                unfold norm2 at h1
                have hsq := congrArg (· ^ 2) h1
                have hnn : 0 ≤ normSq2 (ω.2.1 0) := add_nonneg (sq_nonneg _) (sq_nonneg _)
                rwa [Real.sq_sqrt hnn, one_pow] at hsq
            rw [ae_iff] at hν_e ⊢
            have hsub : { q : LiftState Torus × ℝ | ¬ normSq2 (q.1.2.1 0) = 1 } =
                { ω : LiftState Torus | ¬ normSq2 (ω.2.1 0) = 1 } ×ˢ univ := by ext ⟨_, _⟩; simp
            rw [hsub, Measure.prod_prod, hν_e, zero_mul]
          have h12 := h1.and h2
          rw [ae_iff] at h12 ⊢
          rw [Measure.smul_apply, smul_eq_mul, h12, mul_zero]
        exact ae_of_ae_map (measurable_toPeakEnd SL).aemeasurable hq_ae
      exact hu_ae.and (ae_of_ae_map measurable_fst.aemeasurable (hPext_fst.symm ▸ hp_ae))
    have hgood_w : ∀ᵐ w ∂μ_ext,
        (w.1.2 ∈ Ico (0 : ℝ) 1 ∧ J ≤ (toPeakEnd SL w.1.1).2 ∧ normSq2 ((toPeakEnd SL w.1.1).1.2.1 0) = 1) ∧
        ((w.2 a).2 ∈ Ico (0 : ℝ) 1 ∧ J ≤ (toPeakEnd SL (w.2 a).1).2 ∧ normSq2 ((toPeakEnd SL (w.2 a).1).1.2.1 0) = 1) :=
      (ae_of_ae_map measurable_fst.aemeasurable (hμ_fst.symm ▸ hae_P_ext)).and
        (ae_of_ae_map ((measurable_pi_apply a).comp measurable_snd).aemeasurable ((hμ_snd a).symm ▸ hae_P_ext))
    have hbad_m : MeasurableSet { p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) |
        ¬ PeakDispMatch SL (τ a) (4 / ((K + 1 : ℕ) : ℝ))
          (2 * Real.exp 1 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) + 8 * |τ a| / ((K + 1 : ℕ) : ℝ)) p.1 (p.2 a) } :=
      (measurableSet_peakDispMatch SL (τ a) _ _).preimage
        (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)) |>.compl
    have hbad_le : μ_coup { p | ¬ PeakDispMatch SL (τ a) (4 / ((K + 1 : ℕ) : ℝ))
        (2 * Real.exp 1 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) + 8 * |τ a| / ((K + 1 : ℕ) : ℝ)) p.1 (p.2 a) } ≤
        μ_ext { w | peakSmoothProj SL K b_nat r_nat (w.2 a) ≠
          peakSmoothShiftEquiv K (τ a) (peakSmoothProj SL K b_nat r_nat w.1) } := by
      rw [Measure.map_apply hproj_m hbad_m]
      exact measure_mono_ae (hgood_w.mono fun w ⟨⟨hu1, hJ1', he1⟩, ⟨hu2, _, he2⟩⟩ hnot hEq =>
        hnot (peakDispMatch_of_smooth_eq SL hb_le_l₀ hu1 hJ1' he1 hu2 he2 hEq))
    have hmis_eq : μ_ext { w | peakSmoothProj SL K b_nat r_nat (w.2 a) ≠
          peakSmoothShiftEquiv K (τ a) (peakSmoothProj SL K b_nat r_nat w.1) } =
        γ a { p : PeakSmoothSpace K × PeakSmoothSpace K | p.2 ≠ peakSmoothShiftEquiv K (τ a) p.1 } := by
      have hm_ne : MeasurableSet { p : PeakSmoothSpace K × PeakSmoothSpace K | p.2 ≠ peakSmoothShiftEquiv K (τ a) p.1 } :=
        (measurableSet_eq_fun measurable_snd ((peakSmoothShiftEquiv K (τ a)).measurable.comp measurable_fst)).compl
      have hpair_m : Measurable (fun p : ((LiftState Torus × ℝ) × ℝ) × (Fin N → (LiftState Torus × ℝ) × ℝ) =>
          (peakSmoothProj SL K b_nat r_nat p.1, peakSmoothProj SL K b_nat r_nat (p.2 a))) :=
        ((measurable_peakSmoothProj SL K b_nat r_nat).comp measurable_fst).prodMk
          ((measurable_peakSmoothProj SL K b_nat r_nat).comp ((measurable_pi_apply a).comp measurable_snd))
      rw [← hμ_joint a, Measure.map_apply hpair_m hm_ne]
      rfl
    exact (hbad_le.trans_eq hmis_eq).trans (hγ_mis a)

/-- Asymptotic `R05` multi-copy peak-displacement coupling (`R05` L37–42):
given stages `(SD n, SL n, J n, Sel n)` with `J n → ∞`, selected mass bounded below by `δ₀ > 0`,
and `∀ r, peakShiftVar (SL n) (J n) (Sel n) r → 0`, for any `N : ℕ`, `τ : Fin N → ℝ`, and `ε > 0`,
eventually there exists a coupling with exact marginals `normSelMeas` and simultaneous failure
probability `≤ ε`. -/
theorem exists_asymp_peak_displacement_coupling {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ}
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    (SL : ∀ n, SectionStationaryLift h_mult b C F C₂ (ks n))
    {J : ℕ → ℝ} (hJ_top : Tendsto J atTop atTop)
    {Sel : ℕ → Set (LiftState Torus × ℝ)} (hSel_m : ∀ n, MeasurableSet (Sel n))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hSel_mass : ∀ᶠ n in atTop, δ₀ ≤ (highPairMeas (SL n) (J n) (Sel n)).toReal)
    (hSel_var : ∀ r : ℕ, Tendsto (fun n => peakShiftVar (SL n) (J n) (Sel n) r) atTop (𝓝 0))
    {N : ℕ} (τ : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ μ_coup : Measure ((LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ)),
      IsProbabilityMeasure μ_coup ∧
      Measure.map Prod.fst μ_coup = normSelMeas (SL n) (J n) (Sel n) ∧
      (∀ a : Fin N, Measure.map (fun p => p.2 a) μ_coup = normSelMeas (SL n) (J n) (Sel n)) ∧
      μ_coup { p | ¬ ∀ a : Fin N, PeakDispMatch (SL n) (τ a) ε ε p.1 (p.2 a) } ≤ ENNReal.ofReal ε := by
  let i0 : Fin (max 1 N) := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N)⟩
  set T_max : ℝ := 1 + Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ (fun a : Fin (max 1 N) => if h : a.1 < N then |τ ⟨a.1, h⟩| else 0)
  have hT_ge1 : 1 ≤ T_max := by
    have h0 : 0 ≤ Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ (fun a : Fin (max 1 N) => if h : a.1 < N then |τ ⟨a.1, h⟩| else 0) :=
      le_trans (by split_ifs <;> positivity) (Finset.le_sup' _ (Finset.mem_univ i0))
    linarith
  have hτ_le : ∀ a : Fin N, |τ a| ≤ T_max := fun a => by
    have hlt : a.1 < max 1 N := lt_of_lt_of_le a.isLt (le_max_right 1 N)
    have h1 := Finset.le_sup' (f := fun b : Fin (max 1 N) => if h : b.1 < N then |τ ⟨b.1, h⟩| else 0)
      (Finset.mem_univ (⟨a.1, hlt⟩ : Fin (max 1 N)))
    simp only [a.isLt, ↓reduceDIte, Fin.eta] at h1
    linarith
  set N1 : ℝ := ((max 1 N : ℕ) : ℝ)
  have hN1_pos : 0 < N1 := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (16 * T_max / ε)
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hK_e : 4 / ((K + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hK1_pos]
    have h1 : 16 * T_max < ε * (K : ℝ) := by rw [div_lt_iff₀ hε] at hK; linarith
    have h2 : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self K
    nlinarith [hT_ge1, hε]
  have hK_x : 8 * T_max / ((K + 1 : ℕ) : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hK1_pos]
    have h1 : 16 * T_max < ε * (K : ℝ) := by rw [div_lt_iff₀ hε] at hK; linarith
    have h2 : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self K
    nlinarith [hT_ge1, hε]
  have h2inv_lim : Tendsto (fun m : ℕ => 3 * T_max * ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (3 * T_max)
  obtain ⟨b_nat, hb_nat⟩ := (tendsto_order.mp h2inv_lim).2 (ε / (2 * N1)) (by positivity) |>.exists
  have hb_bound : 3 * T_max * (2 : ℝ) ^ (-(b_nat : ℤ)) ≤ ε / (2 * N1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hb_nat.le
  have hr_lim : Tendsto (fun d : ℕ => 2 * Real.exp 1 * ((2 : ℝ)⁻¹) ^ d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (2 * Real.exp 1)
  obtain ⟨d_nat, hd_nat⟩ := (tendsto_order.mp hr_lim).2 (ε / 2) (by positivity) |>.exists
  let r_nat : ℕ := b_nat + d_nat
  have hr_bound : 2 * Real.exp 1 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) ≤ ε / 2 := by
    have heq : (b_nat : ℤ) - (r_nat : ℤ) = -(d_nat : ℤ) := by dsimp [r_nat]; omega
    rw [heq, zpow_neg, zpow_natCast, ← inv_pow]; exact hd_nat.le
  set M : ℝ := 5 + 24 * C₂
  have hM_pos : 0 < M := by linarith [(SD 0).hC₂_pos]
  have hl₀_top : Tendsto (fun n => (Nat.floor (J n) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => show J n + (-1 : ℝ) ≤ (Nat.floor (J n) : ℝ) by linarith [Nat.lt_floor_add_one (J n)])
      (hJ_top.atTop_add tendsto_const_nhds)
  have hlog_div : Tendsto (fun n => (Real.log (Nat.floor (J n) : ℝ) + 1) / (Nat.floor (J n) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun x : ℝ => (Real.log x + 1) / x) atTop (𝓝 0) := by
      have := h1.add h2; rw [add_zero] at this; exact this.congr fun x => by ring
    exact h3.comp hl₀_top
  have hinv_l₀ : Tendsto (fun n => (1 : ℝ) / (Nat.floor (J n) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).comp hl₀_top
  have hf_err_lim : Tendsto (fun n => Real.sqrt (4 * M * ((r_nat : ℝ) * (M / (Nat.floor (J n) : ℝ)) *
      (Real.log (Nat.floor (J n) : ℝ) + 1) + (r_nat : ℝ) * 9 / (Real.exp 1 * (Nat.floor (J n) : ℝ))))) atTop (𝓝 0) := by
    have hin : Tendsto (fun n => 4 * M * ((r_nat : ℝ) * (M / (Nat.floor (J n) : ℝ)) *
        (Real.log (Nat.floor (J n) : ℝ) + 1) + (r_nat : ℝ) * 9 / (Real.exp 1 * (Nat.floor (J n) : ℝ)))) atTop (𝓝 0) := by
      have h1 := ((hlog_div.const_mul ((r_nat : ℝ) * M)).add (hinv_l₀.const_mul ((r_nat : ℝ) * 9 / Real.exp 1))).const_mul (4 * M)
      simp only [mul_zero, add_zero] at h1
      exact h1.congr fun n => by ring
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hin
    rw [Real.sqrt_zero] at h
    exact h
  have href_lim : Tendsto (fun n => 4 * ((K + 1 : ℕ) : ℝ) *
      (Real.sqrt (4 * M * ((r_nat : ℝ) * (M / (Nat.floor (J n) : ℝ)) * (Real.log (Nat.floor (J n) : ℝ) + 1) +
        (r_nat : ℝ) * 9 / (Real.exp 1 * (Nat.floor (J n) : ℝ)))) +
       Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (Nat.floor (J n) : ℝ)) +
        2 * peakShiftVar (SL n) (J n) (Sel n) r_nat)))) atTop (𝓝 0) := by
    have hin2 : Tendsto (fun n => M * (2 * (r_nat : ℝ) * (M / (Nat.floor (J n) : ℝ)) +
        2 * peakShiftVar (SL n) (J n) (Sel n) r_nat)) atTop (𝓝 0) := by
      have h1 := ((hinv_l₀.const_mul (2 * (r_nat : ℝ) * M)).add ((hSel_var r_nat).const_mul 2)).const_mul M
      simp only [mul_zero, add_zero] at h1
      exact h1.congr fun n => by ring
    have hsq2 : Tendsto (fun n => Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (Nat.floor (J n) : ℝ)) +
        2 * peakShiftVar (SL n) (J n) (Sel n) r_nat))) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hin2
      rw [Real.sqrt_zero] at h
      exact h
    simpa [add_zero, mul_zero] using (hf_err_lim.add hsq2).const_mul (4 * ((K + 1 : ℕ) : ℝ))
  have href_ev := (tendsto_order.mp href_lim).2 (δ₀ * (ε / (2 * N1))) (by positivity)
  have hJ_ev := (tendsto_atTop.mp hJ_top) (max 2 b_nat : ℝ)
  filter_upwards [hSel_mass, href_ev, hJ_ev] with n hmass href_lt hJ_le
  have hpos_n : 0 < (highPairMeas (SL n) (J n) (Sel n)).toReal := lt_of_lt_of_le hδ₀ hmass
  obtain ⟨μ_coup, hprob_c, hfst_c, hsnd_c, hmis_c⟩ :=
    exists_stage_peak_displacement_coupling (SD n) (SL n) (hSel_m n) hpos_n hJ_le (K := K) (b_nat := b_nat) (r_nat := r_nat) τ
  refine ⟨μ_coup, hprob_c, hfst_c, hsnd_c, ?_⟩
  have hsub_u : { p : (LiftState Torus × ℝ) × (Fin N → LiftState Torus × ℝ) |
      ¬ ∀ a : Fin N, PeakDispMatch (SL n) (τ a) ε ε p.1 (p.2 a) } ⊆
      ⋃ a : Fin N, { p | ¬ PeakDispMatch (SL n) (τ a) (4 / ((K + 1 : ℕ) : ℝ))
        (2 * Real.exp 1 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) + 8 * |τ a| / ((K + 1 : ℕ) : ℝ)) p.1 (p.2 a) } := by
    intro p hp; push Not at hp; rcases hp with ⟨a, ha⟩
    refine mem_iUnion.mpr ⟨a, fun h => ha ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans hK_e, ?_⟩⟩
    refine h.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hτa : 8 * |τ a| / ((K + 1 : ℕ) : ℝ) ≤ ε / 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hτ_le a) (by norm_num)) hK1_pos.le).trans hK_x
    linarith [hr_bound]
  refine (measure_mono hsub_u).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ a : Fin N, μ_coup { p | ¬ PeakDispMatch (SL n) (τ a) (4 / ((K + 1 : ℕ) : ℝ))
        (2 * Real.exp 1 * (2 : ℝ) ^ ((b_nat : ℤ) - (r_nat : ℤ)) + 8 * |τ a| / ((K + 1 : ℕ) : ℝ)) p.1 (p.2 a) }
      ≤ ∑ _ : Fin N, ENNReal.ofReal (ε / N1) := Finset.sum_le_sum fun a _ => (hmis_c a).trans (ENNReal.ofReal_le_ofReal (by
        have h1 : (highPairMeas (SL n) (J n) (Sel n)).toReal⁻¹ * (4 * ((K + 1 : ℕ) : ℝ) *
            (Real.sqrt (4 * M * ((r_nat : ℝ) * (M / (Nat.floor (J n) : ℝ)) * (Real.log (Nat.floor (J n) : ℝ) + 1) +
              (r_nat : ℝ) * 9 / (Real.exp 1 * (Nat.floor (J n) : ℝ)))) +
             Real.sqrt (M * (2 * (r_nat : ℝ) * (M / (Nat.floor (J n) : ℝ)) +
              2 * peakShiftVar (SL n) (J n) (Sel n) r_nat)))) ≤ ε / (2 * N1) := by
          rw [inv_mul_le_iff₀ hpos_n]
          exact href_lt.le.trans (mul_le_mul_of_nonneg_right hmass (by positivity))
        have h2 : 3 * |τ a| * (2 : ℝ) ^ (-(b_nat : ℤ)) ≤ ε / (2 * N1) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hτ_le a) (by norm_num)) (by positivity)).trans hb_bound
        dsimp only [M] at h1
        calc _ ≤ ε / (2 * N1) + ε / (2 * N1) := add_le_add h1 h2
          _ = ε / N1 := by field_simp [hN1_pos.ne']; ring))
    _ = ENNReal.ofReal ((N : ℝ) * (ε / N1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
        have hNle : (N : ℝ) ≤ N1 := Nat.cast_le.mpr (le_max_right 1 N)
        have : (N : ℝ) * (ε / N1) ≤ N1 * (ε / N1) := mul_le_mul_of_nonneg_right hNle (by positivity)
        rwa [mul_div_cancel₀ _ hN1_pos.ne'] at this)

end SmallParameterStandardMap.TwoPeak.R18
