module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b2b1b_SectionPushforward
public import SmallParameterStandardMap.ReturnGeom.R02.Step5b1b2b_CollarGraphsMain

@[expose] public section

/-!
# `R02` Stage 5b2b2a: `PreLimitReturnGeom` Interface, Step-Bound Tail, and `PointwiseSectionData`

Builds on `Step5b2b1b_SectionPushforward` and `Step5b1b2b_CollarGraphsMain` to provide:
1. `PreLimitReturnGeom`: structure carrying all Stage 5 fields of `ReturnGeomFamily` together
   with concrete links to `delayReal`, `sectionLiftStep`, and `kickMap` for Stage 6.
2. `stepBound_tail_of_bundle`: uniform exponential log-tail `μ(log B > t) ≤ C₂ e^{-t}`.
3. `kickMap_rev_on_strip` and `eventually_pointwiseSectionData`: combines collar KAM graphs,
   global kick inverse, delay asymptotics, section embedding localization/injectivity,
   first-return minimality, and return-time asymptotics into `∀ᶠ k in 𝓝[>] 0, PointwiseSectionData ...`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-! ## 1. `PreLimitReturnGeom` interface (all Stage 5 fields of `ReturnGeomFamily`) -/

/-- Complete Stage 5 return-section family (all `ReturnGeomFamily` fields except the Stage 6
`k ↓ 0` limit fields), plus concrete hooks into `delayReal`, `sectionLiftStep`, and `kickMap`. -/
structure PreLimitReturnGeom (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (d_plus d_minus h_mult b : ℝ → ℝ) (C : ℝ) where
  sec : (k : ℝ) → SmallParameterStandardMap.ReturnSection k
  phaseLift : ℝ → SmallParameterStandardMap.Torus → ℝ
  measurable_phaseLift : ∀ k, Measurable (phaseLift k)
  phaseLift_coe : ∀ k z, ((phaseLift k z : ℝ) : SmallParameterStandardMap.Circle) = (sec k).phase z
  phaseLift_mem : ∀ k z, phaseLift k z ∈ Ico (0 : ℝ) 1
  delay : ℝ → Bool → ℝ → ℝ
  measurable_delay : ∀ k i, Measurable (delay k i)
  sectionLiftStep_fn : ℝ → Bool → ℂ × ℂ → ℂ × ℂ
  goodCarrier : ℝ → Set SmallParameterStandardMap.Torus
  measurable_goodCarrier : ∀ k, MeasurableSet (goodCarrier k)
  goodCarrier_subset : ∀ k, goodCarrier k ⊆ (sec k).carrier
  returnInv : ℝ → SmallParameterStandardMap.Torus → SmallParameterStandardMap.Torus
  measurable_returnInv : ∀ k, Measurable (returnInv k)
  delay_eq_delayReal : ∀ᶠ k in 𝓝[>] (0 : ℝ),
    ∀ (i : Bool) (w : ℝ), w ≠ 0 → |h_mult k * w| < 2 * C →
      delay k i w = delayReal pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) i w
  sectionLiftStep_eq : ∀ k i p,
    sectionLiftStep_fn k i p = sectionLiftStep pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) i p
  good_return_step : ∀ᶠ k in 𝓝[>] (0 : ℝ),
    ∀ z ∈ goodCarrier k,
      let K := SmallParameterStandardMap.K k
      let x₀ := phaseLift k z
      let w₀ := (sec k).energy z
      let sh₀ := (sec k).sheet z
      let w_out := kickMap pack ρ₂_s loc K (sheetSign sh₀) (b k) ((x₀ : ℂ), (w₀ : ℂ))
      w_out.2.re = (sec k).energy ((sec k).returnMap z) ∧
      (sec k).sheet ((sec k).returnMap z) = (if 0 < w_out.2.re then sh₀ else !sh₀) ∧
      (sec k).returnDeriv z = Matrix.of (fun row col =>
        (jacMat (sectionLiftStep pack ρ₂_s loc K (b k) sh₀) ((x₀ : ℂ), (w₀ : ℂ)) row col).re)
  flat_chart :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      MeasurePreserving (sec k).returnMap (sec k).prob (sec k).prob ∧
      ∃ emb : Bool → ℝ × ℝ → SmallParameterStandardMap.Torus,
        (∀ i, Measurable (emb i)) ∧
        (∀ i x w, emb i (x + 1, w) = emb i (x, w)) ∧
        Set.InjOn (fun p : Bool × ℝ × ℝ => emb p.1 p.2)
          { p | p.2.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2.2| < 2 * C / h_mult k } ∧
        (∀ z ∈ goodCarrier k,
          |(sec k).energy z| < C / h_mult k + M₀ ∧
          emb ((sec k).sheet z) (phaseLift k z, (sec k).energy z) = z) ∧
        (∀ᵐ z ∂(SmallParameterStandardMap.area.restrict (sec k).carrier),
          |(sec k).energy z| < C / h_mult k + M₀ ∧
          emb ((sec k).sheet z) (phaseLift k z, (sec k).energy z) = z) ∧
        (∀ i : Bool,
          ∀ᵐ p ∂(volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h_mult k - M₀)) (C / h_mult k - M₀))),
            emb i p ∈ (sec k).carrier ∧
            (sec k).sheet (emb i p) = i ∧
            phaseLift k (emb i p) = p.1 ∧
            (sec k).energy (emb i p) = p.2) ∧
        (∀ (E : Set SmallParameterStandardMap.Torus), MeasurableSet E → E ⊆ (sec k).carrier → ∀ i : Bool,
          SmallParameterStandardMap.area (E ∩ { z | (sec k).sheet z = i }) =
            ENNReal.ofReal (SmallParameterStandardMap.aScale k * h_mult k * b k / (4 * Real.pi ^ 2)) *
              volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧
                |p.2| < C / h_mult k + M₀ ∧ emb i p ∈ E })
  area_law :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      |((SmallParameterStandardMap.area (sec k).carrier).toReal /
          (SmallParameterStandardMap.aScale k * h_mult k * b k / (4 * Real.pi ^ 2))) - 4 * C / h_mult k| ≤ M
  energy_trap :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ᵐ z ∂((sec k).prob), |(sec k).energy z| < C / h_mult k + M
  stepBound_tail :
    ∃ C₁ C₂ : ℝ, 2 ≤ C₁ ∧ 0 < C₂ ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (∀ z ∈ goodCarrier k,
        let s := (sec k).action (h_mult k) z
        let s' := (sec k).action (h_mult k) ((sec k).returnMap z)
        s ≠ 0 ∧ s' ≠ 0 ∧
        (sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹)) ∧
      (∀ᵐ z ∂((sec k).prob),
        let s := (sec k).action (h_mult k) z
        let s' := (sec k).action (h_mult k) ((sec k).returnMap z)
        s ≠ 0 ∧ s' ≠ 0 ∧
        (sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹)) ∧
      ∀ t : ℝ, 0 ≤ t →
        ((sec k).prob { z | t < Real.log ((sec k).stepBound z) }).toReal ≤ C₂ * Real.exp (-t)
  analytic_germs :
    ∃ (c_delay : ℝ → Bool → Bool → ℝ) (c_exp M_del : ℝ),
      0 < c_exp ∧ 0 ≤ M_del ∧
      (∀ᶠ k in 𝓝[>] (0 : ℝ),
        (∀ i j : Bool, c_delay k i j = c_delay k j i) ∧
        (∀ i : Bool, ∀ w : ℝ, w ≠ 0 → |h_mult k * w| < 2 * C →
          let j : Bool := if 0 < w then i else !i
          |delay k i w - (c_delay k i j + (h_mult k)⁻¹ * Real.log |w|)| ≤
            M_del * Real.exp (-c_exp / h_mult k)) ∧
        (∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
          (sectionLiftStep_fn k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
          ((sectionLiftStep_fn k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
            (sectionLiftStep_fn k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
            sectionLiftStep_fn k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
              ((sectionLiftStep_fn k i ((x : ℂ), (w : ℂ))).1 + 1,
               (sectionLiftStep_fn k i ((x : ℂ), (w : ℂ))).2))) ∧
        (∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
          |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
          let out₁ := sectionLiftStep_fn k i₁ ((x₁ : ℂ), (w₁ : ℂ))
          let out₂ := sectionLiftStep_fn k i₂ ((x₂ : ℂ), (w₂ : ℂ))
          out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
          let sh₁ : Bool := if 0 < out₁.2.re then i₁ else !i₁
          let sh₂ : Bool := if 0 < out₂.2.re then i₂ else !i₂
          sh₁ = sh₂ → out₁.2.re = out₂.2.re →
          (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
          i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂) ∧
        (sec k).prob (goodCarrier k) = 1 ∧
        ∀ z ∈ goodCarrier k,
          (sec k).returnMap z ∈ goodCarrier k ∧
          returnInv k z ∈ goodCarrier k ∧
          returnInv k ((sec k).returnMap z) = z ∧
          (sec k).returnMap (returnInv k z) = z ∧
          ((sec k).returnDeriv z).det = 1 ∧
          (sec k).action (h_mult k) z ≠ 0 ∧
          let Bz := (sec k).stepBound z
          let r := Bz⁻¹
          let r2 := (2 * Bz ^ 2)⁻¹
          let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
          let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 }
          let x₀ : ℝ := phaseLift k z
          let w₀ : ℝ := (sec k).energy z
          let sh₀ : Bool := (sec k).sheet z
          2 ≤ Bz ∧
          0 < ((sec k).energy ((sec k).returnMap z)) ^ 2 ∧
          (∃ m_step : ℤ,
            sectionLiftStep_fn k sh₀ ((x₀ : ℂ), (w₀ : ℂ)) =
              (((phaseLift k ((sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ),
               (((sec k).energy ((sec k).returnMap z) : ℝ) : ℂ))) ∧
          (∀ z' ∈ goodCarrier k,
            (sec k).sheet z' = sh₀ →
            0 < (sec k).energy ((sec k).returnMap z') * (sec k).energy ((sec k).returnMap z) →
            ∀ m₀ : ℤ,
              let du : ℝ := phaseLift k z' + (m₀ : ℝ) - x₀
              let dv : ℝ := (sec k).energy z' - w₀
              du ^ 2 + dv ^ 2 < r ^ 2 →
              (sec k).sheet ((sec k).returnMap z') = (sec k).sheet ((sec k).returnMap z) ∧
              ∃ m₁ : ℤ,
                sectionLiftStep_fn k sh₀ (((x₀ + du : ℝ) : ℂ), ((w₀ + dv : ℝ) : ℂ)) =
                  (((phaseLift k ((sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
                   (((sec k).energy ((sec k).returnMap z') : ℝ) : ℂ))) ∧
          ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
            DifferentiableOn ℂ germFwd U_r ∧
            DifferentiableOn ℂ germInv U_r ∧
            (∀ ζ ∈ U_r,
              let base := sectionLiftStep_fn k sh₀ ((x₀ : ℂ), (w₀ : ℂ))
              let shifted := sectionLiftStep_fn k sh₀ ((x₀ : ℂ) + ζ.1, (w₀ : ℂ) + ζ.2)
              germFwd ζ = (shifted.1 - base.1, shifted.2 - base.2)) ∧
            germFwd (0, 0) = (0, 0) ∧
            germInv (0, 0) = (0, 0) ∧
            (∀ ζ ∈ U_r2,
              germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧
              germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ) ∧
            (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
              (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
              (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0) ∧
            (∀ ζ ∈ U_r, ‖fderiv ℂ germFwd ζ‖ ≤ Bz ∧ ‖fderiv ℂ germInv ζ‖ ≤ Bz) ∧
            (∀ u v : ℝ,
              let w := matApp ((sec k).returnDeriv z) (u, v)
              fderiv ℂ germFwd (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) ∧
            (∀ u v : ℝ,
              let w := matApp ((sec k).returnDeriv z)⁻¹ (u, v)
              fderiv ℂ germInv (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))))
  returnTime_asymp :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ᵐ z ∂((sec k).prob),
        let s' := (sec k).action (h_mult k) ((sec k).returnMap z)
        |((sec k).returnTime z : ℝ) -
          (3 / h_mult k) * (Real.log (h_mult k / b k) - Real.log |s'|)| ≤ M / h_mult k ∧
        1 + Real.log (eucOpNorm ((sec k).returnDeriv z)) ≤ M * (1 + max 0 (Real.log |s'|⁻¹))
  hasReversingInvolution :
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∃ J : SmallParameterStandardMap.Torus → SmallParameterStandardMap.Torus, Measurable J ∧
        MeasurePreserving J (sec k).prob (sec k).prob ∧
        (∀ᵐ z ∂((sec k).prob),
          J (J z) = z ∧ (sec k).returnMap (J ((sec k).returnMap z)) = J z)
  sectionLiftStep_holo_det_one_part1 :
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ z ∈ goodCarrier k,
        let Bz := (sec k).stepBound z
        let r := Bz⁻¹
        let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
        let x₀ : ℂ := (phaseLift k z : ℂ)
        let w₀ : ℂ := ((sec k).energy z : ℂ)
        let sh₀ : Bool := (sec k).sheet z
        let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
          let base := sectionLiftStep_fn k sh₀ (x₀, w₀)
          let shifted := sectionLiftStep_fn k sh₀ (x₀ + ζ.1, w₀ + ζ.2)
          (shifted.1 - base.1, shifted.2 - base.2)
        ∀ ζ ∈ U_r,
          let d1 := fderiv ℂ g ζ (1, 0)
          let d2 := fderiv ℂ g ζ (0, 1)
          d1.1 * d2.2 - d2.1 * d1.2 = 1

/-! ## 2. Exponential tail bound for `stepBound` -/

lemma stepBound_tail_of_bundle {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {k b_k C C₁ M_log M_ret : ℝ}
    (hk0 : 0 < k) (hKK' : SmallParameterStandardMap.K k ≤ loc.K₀') (hb0 : 0 < b_k)
    (hh64 : Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 64)
    (hC : 0 < C) (hC1 : 4 ≤ C₁)
    (bd : PointwiseReturnBundle pack ρ₂_s loc k b_k C C₁ M_log M_ret) :
    ∀ t : ℝ, 0 ≤ t →
      (bd.sec.prob { z | t < Real.log (bd.sec.stepBound z) }).toReal ≤
        max (3 * C₁) (12 * C₁ / C) * Real.exp (-t) := by
  set K := SmallParameterStandardMap.K k
  have hK0 : 0 < K := by unfold K SmallParameterStandardMap.K; positivity
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  have ha0 : 0 < SmallParameterStandardMap.aScale k := by
    have : SmallParameterStandardMap.aScale k = aOfK K := rfl
    rw [this]; exact aOfK_pos hK0
  set c_area_r : ℝ := SmallParameterStandardMap.aScale k * h * b_k / (4 * Real.pi ^ 2)
  have hc_pos : 0 < c_area_r := by positivity
  set C₂ : ℝ := max (3 * C₁) (12 * C₁ / C)
  have hprob_univ : bd.sec.prob univ = 1 := by
    have h1 : bd.sec.prob bd.goodCarrier ≤ bd.sec.prob univ := measure_mono (subset_univ _)
    have h2 : bd.sec.prob univ ≤ 1 := by
      dsimp only [SmallParameterStandardMap.ReturnSection.prob]
      rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _
    exact le_antisymm h2 (bd.goodCarrier_prob ▸ h1)
  have harea_fin : SmallParameterStandardMap.area bd.sec.carrier ≠ ⊤ := by
    intro htop
    have h1 := bd.goodCarrier_prob
    dsimp only [SmallParameterStandardMap.ReturnSection.prob] at h1
    rw [htop, ENNReal.inv_top, zero_smul, Measure.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  have harea_lb : (2 * C / h) * c_area_r ≤ (SmallParameterStandardMap.area bd.sec.carrier).toReal := by
    have h1 : -(12 * C) ≤ (SmallParameterStandardMap.area bd.sec.carrier).toReal / c_area_r - 4 * C / h :=
      (abs_le.mp bd.area_law).1
    have h2 : 12 * C ≤ 2 * C / h := by rw [le_div_iff₀ hh0]; nlinarith [hh64, hC]
    have h4 : 4 * C / h = 2 * C / h + 2 * C / h := by ring
    exact (le_div_iff₀ hc_pos).mp (by linarith)
  intro t _
  by_cases hexp : Real.exp t < 3 * C₁
  · have hprob_le1 : (bd.sec.prob { z | t < Real.log (bd.sec.stepBound z) }).toReal ≤ 1 := by
      have hm : bd.sec.prob { z | t < Real.log (bd.sec.stepBound z) } ≤ 1 := by
        rw [← hprob_univ]; exact measure_mono (subset_univ _)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)
    have h1 : 1 ≤ 3 * C₁ * Real.exp (-t) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos t)]; exact hexp.le
    calc (bd.sec.prob { z | t < Real.log (bd.sec.stepBound z) }).toReal
        ≤ 1 := hprob_le1
      _ ≤ 3 * C₁ * Real.exp (-t) := h1
      _ ≤ C₂ * Real.exp (-t) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hexp
    set δ : ℝ := 3 * C₁ * Real.exp (-t)
    have hδ0 : 0 < δ := by dsimp [δ]; positivity
    let E_sm : Set SmallParameterStandardMap.Torus := { z ∈ bd.goodCarrier | |bd.sec.action h z| < δ }
    have hEsm_meas : MeasurableSet E_sm :=
      bd.measurable_goodCarrier.inter
        ((isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const).measurableSet.preimage
          bd.sec.measurable_energy)
    have hEsm_sub_car : E_sm ⊆ bd.sec.carrier := fun z hz => bd.goodCarrier_subset hz.1
    have hsub : { z | t < Real.log (bd.sec.stepBound z) } ∩ bd.goodCarrier ⊆
        E_sm ∪ (bd.sec.returnMap ⁻¹' E_sm) := by
      intro z ⟨ht_lt, hzG⟩
      have hdyn := bd.good_dyn z hzG
      set s := bd.sec.action h z
      set s' := bd.sec.action h (bd.sec.returnMap z)
      have hB_pos : 0 < bd.sec.stepBound z := by
        rw [hdyn.2.2.2.2.2.2.2.2.2.2.2.2.1]; positivity
      have hexp_lt : Real.exp t < C₁ * (1 + |s|⁻¹ + |s'|⁻¹) := by
        rw [← hdyn.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (Real.lt_log_iff_exp_lt hB_pos).mp ht_lt
      have hsum_gt : (2 / 3 : ℝ) * Real.exp t < C₁ * |s|⁻¹ + C₁ * |s'|⁻¹ := by linarith
      by_cases hs1 : (1 / 3 : ℝ) * Real.exp t < C₁ * |s|⁻¹
      · left; refine ⟨hzG, ?_⟩
        have hs_pos : 0 < |s| := abs_pos.mpr hdyn.2.2.2.2.2.2.1
        have h1 : (1 / 3 : ℝ) * Real.exp t * |s| < C₁ := by
          have := mul_lt_mul_of_pos_right hs1 hs_pos
          rwa [mul_assoc C₁, inv_mul_cancel₀ hs_pos.ne', mul_one] at this
        have h2 : |s| < 3 * C₁ / Real.exp t := by rw [lt_div_iff₀ (Real.exp_pos t)]; linarith
        rwa [div_eq_mul_inv, ← Real.exp_neg] at h2
      · right; refine ⟨hdyn.1, ?_⟩
        have hs2 : (1 / 3 : ℝ) * Real.exp t < C₁ * |s'|⁻¹ := by linarith
        have hs'_pos : 0 < |s'| := abs_pos.mpr hdyn.2.2.2.2.2.2.2.1
        have h1 : (1 / 3 : ℝ) * Real.exp t * |s'| < C₁ := by
          have := mul_lt_mul_of_pos_right hs2 hs'_pos
          rwa [mul_assoc C₁, inv_mul_cancel₀ hs'_pos.ne', mul_one] at this
        have h2 : |s'| < 3 * C₁ / Real.exp t := by rw [lt_div_iff₀ (Real.exp_pos t)]; linarith
        rwa [div_eq_mul_inv, ← Real.exp_neg] at h2
    have hprob_good_compl : bd.sec.prob bd.goodCarrierᶜ = 0 := by
      have h1 : bd.sec.prob bd.goodCarrier + bd.sec.prob bd.goodCarrierᶜ = 1 := by
        rw [← measure_union disjoint_compl_right bd.measurable_goodCarrier.compl, union_compl_self, hprob_univ]
      rw [bd.goodCarrier_prob] at h1
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using h1)
    have hprob_le_2E : bd.sec.prob { z | t < Real.log (bd.sec.stepBound z) } ≤ 2 * bd.sec.prob E_sm := by
      have h1 : { z | t < Real.log (bd.sec.stepBound z) } ⊆
          ({ z | t < Real.log (bd.sec.stepBound z) } ∩ bd.goodCarrier) ∪ bd.goodCarrierᶜ := fun z hz => by
        by_cases hg : z ∈ bd.goodCarrier; exact Or.inl ⟨hz, hg⟩; exact Or.inr hg
      calc bd.sec.prob { z | t < Real.log (bd.sec.stepBound z) }
          ≤ bd.sec.prob (({ z | t < Real.log (bd.sec.stepBound z) } ∩ bd.goodCarrier) ∪ bd.goodCarrierᶜ) :=
            measure_mono h1
        _ ≤ bd.sec.prob ({ z | t < Real.log (bd.sec.stepBound z) } ∩ bd.goodCarrier) + bd.sec.prob bd.goodCarrierᶜ :=
            measure_union_le _ _
        _ = bd.sec.prob ({ z | t < Real.log (bd.sec.stepBound z) } ∩ bd.goodCarrier) := by
            rw [hprob_good_compl, add_zero]
        _ ≤ bd.sec.prob (E_sm ∪ (bd.sec.returnMap ⁻¹' E_sm)) := measure_mono hsub
        _ ≤ bd.sec.prob E_sm + bd.sec.prob (bd.sec.returnMap ⁻¹' E_sm) := measure_union_le _ _
        _ = bd.sec.prob E_sm + bd.sec.prob E_sm := by
            rw [bd.returnMap_mp.measure_preimage hEsm_meas.nullMeasurableSet]
        _ = 2 * bd.sec.prob E_sm := (two_mul _).symm
    have hsheet_ub : ∀ i : Bool, SmallParameterStandardMap.area (E_sm ∩ { z | bd.sec.sheet z = i }) ≤
        ENNReal.ofReal c_area_r * ENNReal.ofReal (2 * δ / h) := fun i => by
      rw [bd.sheet_area E_sm hEsm_meas hEsm_sub_car i]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hvol_rect : volume (Ico (0 : ℝ) 1 ×ˢ Ioo (-(δ / h)) (δ / h)) = ENNReal.ofReal (2 * δ / h) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
          one_mul, Real.volume_Ioo]
        congr 1; ring
      rw [← hvol_rect]
      refine measure_mono fun p ⟨hp1, hp2, hpE⟩ => ⟨hp1, abs_lt.mp ?_⟩
      set z := sectionEmb pack ρ₂_s loc K b_k i p
      have hchart := bd.goodCarrier_chart z hpE.1
      have hlt2C : ∀ w : ℝ, |w| < C / h + 3 * C → |w| < 2 * C / h := fun w hw => by
        have h3C : 3 * C < C / h := by rw [lt_div_iff₀ hh0]; nlinarith [hh64, hC]
        linarith [show 2 * C / h = C / h + C / h by ring]
      have hpt_eq := bd.emb_injOn
        (x₁ := (i, p)) (x₂ := (bd.sec.sheet z, bd.phaseLift z, bd.sec.energy z))
        ⟨hp1, hlt2C p.2 hp2⟩ ⟨bd.phaseLift_mem z, hlt2C _ hchart.1⟩ hchart.2.symm
      have hw_eq : bd.sec.energy z = p.2 := (congrArg (fun q : Bool × ℝ × ℝ => q.2.2) hpt_eq).symm
      have hact : |h * p.2| < δ := by simpa [SmallParameterStandardMap.ReturnSection.action, hw_eq] using hpE.2
      rw [abs_mul, abs_of_pos hh0] at hact
      exact (lt_div_iff₀' hh0).mpr hact
    have hEsm_area : SmallParameterStandardMap.area E_sm ≤ ENNReal.ofReal (c_area_r * (4 * δ / h)) := by
      have hunion : E_sm ⊆ (E_sm ∩ { z | bd.sec.sheet z = true }) ∪ (E_sm ∩ { z | bd.sec.sheet z = false }) := by
        intro z hz; cases hsh : bd.sec.sheet z
        · exact Or.inr ⟨hz, hsh⟩
        · exact Or.inl ⟨hz, hsh⟩
      calc SmallParameterStandardMap.area E_sm
          ≤ SmallParameterStandardMap.area ((E_sm ∩ { z | bd.sec.sheet z = true }) ∪ (E_sm ∩ { z | bd.sec.sheet z = false })) :=
            measure_mono hunion
        _ ≤ SmallParameterStandardMap.area (E_sm ∩ { z | bd.sec.sheet z = true }) +
              SmallParameterStandardMap.area (E_sm ∩ { z | bd.sec.sheet z = false }) := measure_union_le _ _
        _ ≤ ENNReal.ofReal c_area_r * ENNReal.ofReal (2 * δ / h) +
              ENNReal.ofReal c_area_r * ENNReal.ofReal (2 * δ / h) := add_le_add (hsheet_ub true) (hsheet_ub false)
        _ = ENNReal.ofReal (c_area_r * (4 * δ / h)) := by
            rw [← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hprob_Esm : (bd.sec.prob E_sm).toReal ≤ 2 * δ / C := by
      dsimp only [SmallParameterStandardMap.ReturnSection.prob]
      rw [Measure.smul_apply, Measure.restrict_apply hEsm_meas, inter_eq_left.mpr hEsm_sub_car, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
      have hnum : (SmallParameterStandardMap.area E_sm).toReal ≤ c_area_r * (4 * δ / h) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hEsm_area
      calc (SmallParameterStandardMap.area E_sm).toReal / (SmallParameterStandardMap.area bd.sec.carrier).toReal
          ≤ (c_area_r * (4 * δ / h)) / ((2 * C / h) * c_area_r) :=
            div_le_div₀ (by positivity) hnum (by positivity) harea_lb
        _ = 2 * δ / C := by field_simp [hc_pos.ne', hh0.ne', hC.ne']; ring
    have hprob_toReal : (bd.sec.prob { z | t < Real.log (bd.sec.stepBound z) }).toReal ≤
        2 * (bd.sec.prob E_sm).toReal := by
      have hfin : 2 * bd.sec.prob E_sm ≠ ⊤ := by
        have hle1 : bd.sec.prob E_sm ≤ 1 := by rw [← hprob_univ]; exact measure_mono (subset_univ _)
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
      simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hprob_le_2E
    calc (bd.sec.prob { z | t < Real.log (bd.sec.stepBound z) }).toReal
        ≤ 2 * (bd.sec.prob E_sm).toReal := hprob_toReal
      _ ≤ 2 * (2 * δ / C) := by linarith
      _ = (12 * C₁ / C) * Real.exp (-t) := by dsimp [δ]; ring
      _ ≤ C₂ * Real.exp (-t) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ## 3. Reversibility helper and eventually-small `PointwiseSectionData` -/

private lemma kickMap_rev_on_strip {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) {K b_k C α : ℝ} (i : Bool)
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hh64 : Splitting.R01.hSaddle K ≤ 1 / 64)
    (hb0 : 0 < b_k) (hC0 : 0 < C) (hα : |α| + 2 ≤ C / 2)
    (ht₀ : |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4)
    (hbw_lt_rE : ∀ w : ℝ, |Splitting.R01.hSaddle K * w| < 2 * C → |b_k * w| < loc.r_E)
    {x w : ℝ} (hhw : |Splitting.R01.hSaddle K * w| ≤ (3 / 2 : ℝ) * C)
    (hka1 : ‖(kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1 - (x : ℂ)‖ < 1 / 32)
    (hka2 : ‖(kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2 -
      ((w : ℂ) + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x : ℂ)))‖ < 1 / 32) :
    revDiag (kickMap pack ρ₂_s loc K (sheetSign i) b_k
      (revDiag (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))))) = ((x : ℂ), (w : ℂ)) := by
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  have hh14 : h ≤ 1 / 4 := by linarith
  have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
  have hhw_lt : |h * w| < 2 * C := by linarith
  have hbw_c : ‖(b_k : ℂ) * (w : ℂ)‖ < loc.r_E := by
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hbw_lt_rE w hhw_lt
  have hddr := kickMap_diff_det_real loc hK0 hKK' hh14 hsgn (by linarith) hb0.ne'
    (p := ((x : ℂ), (w : ℂ))) (by simp; positivity) hbw_c
  have hre_im := hddr.2.2 rfl rfl
  set out := flightMapRaw pack K (sheetSign i) loc.d (flightSteps loc.H K)
    ((symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ) + (h : ℂ) * ((x : ℂ) - (⌊x⌋ : ℂ) - 1 / 2),
     (b_k : ℂ) * (w : ℂ))
  have hout1_eq : (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1 =
      (out.1 + (symCrossingTime pack ρ₂_s loc K (sheetSign i) : ℂ)) / (h : ℂ) + (⌊x⌋ : ℂ) + 1 / 2 := by
    unfold kickMap; dsimp only [out]; rw [Complex.ofReal_re, show Splitting.R01.hSaddle K = h from rfl]; ring
  have hout2_eq : (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2 = out.2 / (b_k : ℂ) := by
    unfold kickMap; dsimp only [out]; rw [Complex.ofReal_re, show Splitting.R01.hSaddle K = h from rfl]
  have hout1_im : out.1.im = 0 := by
    have h1 := congrArg Complex.im hout1_eq; rw [hre_im.1] at h1
    simp only [Complex.add_im, Complex.div_ofReal_im, Complex.ofReal_im, Complex.intCast_im,
      Complex.div_ofNat_im, Complex.one_im, zero_div, add_zero] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right hh0.ne'
  have hout2_im : out.2.im = 0 := by
    have h1 := congrArg Complex.im hout2_eq; rw [hre_im.2, Complex.div_ofReal_im] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right hb0.ne'
  have hout1_re : |out.1.re| < 5 / 4 := by
    have h1 := congrArg Complex.re hout1_eq
    have hhalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    simp only [Complex.add_re, Complex.div_ofReal_re, Complex.ofReal_re, Complex.intCast_re, hhalf] at h1
    have h2 : out.1.re = h * ((kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.re -
        (⌊x⌋ : ℝ) - 1 / 2) - symCrossingTime pack ρ₂_s loc K (sheetSign i) := by
      have hmul := congrArg (fun u => h * u) h1; field_simp [hh0.ne'] at hmul; linarith
    have hdx : |(kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.re - x| < 1 / 32 := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm _).trans_lt hka1
    have hfr : |x - (⌊x⌋ : ℝ) - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
    have hbr : |(kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.re - (⌊x⌋ : ℝ) - 1 / 2| ≤ 1 := by
      have ht := abs_add_le ((kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.re - x)
        (x - (⌊x⌋ : ℝ) - 1 / 2)
      rw [show (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.re - x +
          (x - (⌊x⌋ : ℝ) - 1 / 2) =
          (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.re - (⌊x⌋ : ℝ) - 1 / 2 by ring] at ht
      linarith
    rw [h2]
    have ht := abs_sub (h * ((kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).1.re - (⌊x⌋ : ℝ) - 1 / 2))
      (symCrossingTime pack ρ₂_s loc K (sheetSign i))
    rw [abs_mul, abs_of_pos hh0] at ht
    nlinarith [ht, hbr, hh64, ht₀]
  have hout2_bd : ‖out.2‖ < loc.r_E := by
    have hsin_re : ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x : ℂ))).re = α * Real.sin (2 * Real.pi * x) := by
      rw [show 2 * (Real.pi : ℂ) * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h1 : |(kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re -
        (w + α * Real.sin (2 * Real.pi * x))| ≤ 1 / 32 := by
      simpa [Complex.sub_re, Complex.add_re, hsin_re] using (Complex.abs_re_le_norm _).trans hka2.le
    have hsin_le : |α * Real.sin (2 * Real.pi * x)| ≤ |α| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hw'_diff : |(kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re - w| ≤ C / 2 := by
      have htri := abs_add_le ((kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re -
          (w + α * Real.sin (2 * Real.pi * x))) (α * Real.sin (2 * Real.pi * x))
      rw [show (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re -
          (w + α * Real.sin (2 * Real.pi * x)) + α * Real.sin (2 * Real.pi * x) =
          (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re - w by ring] at htri
      linarith
    have hhw'_lt : |h * (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re| < 2 * C := by
      have ht := abs_add_le (h * ((kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re - w)) (h * w)
      rw [← mul_add, sub_add_cancel] at ht
      have hmul_eq : |h * ((kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re - w)| =
          h * |(kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re - w| := by
        rw [abs_mul, abs_of_pos hh0]
      rw [hmul_eq] at ht
      have hm : h * |(kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re - w| ≤ h * (C / 2) :=
        mul_le_mul_of_nonneg_left hw'_diff hh0.le
      nlinarith [ht, hm, hhw, hh64, hC0]
    have h2 : out.2 = ((b_k * (kickMap pack ρ₂_s loc K (sheetSign i) b_k ((x : ℂ), (w : ℂ))).2.re : ℝ) : ℂ) := by
      have hr := congrArg Complex.re hout2_eq; rw [Complex.div_ofReal_re] at hr
      exact Complex.ext (by simp [hr, mul_div_cancel₀ _ hb0.ne']) hout2_im
    rw [h2, Complex.norm_real, Real.norm_eq_abs]; exact hbw_lt_rE _ hhw'_lt
  have hout1_im_lt : |out.1.im| < ρ₂_s := by rw [hout1_im, abs_zero]; exact hρ_pos
  exact kickMap_rev hρ_lt loc hK0 hKK' hh14 hsgn (by linarith) hb0.ne'
    (by simp; positivity) hbw_c (by simpa [out, h] using hout1_re)
    (by simpa [out, h] using hout1_im_lt) (by simpa [out, h] using hout2_bd)

lemma eventually_pointwiseSectionData {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {C C₁ M_log M_ret r_emb r_min : ℝ}
    (hC4 : 4 ≤ C) (hC1 : 4 ≤ C₁) (hMlog : 1 ≤ M_log) (hMret : 0 ≤ M_ret)
    (hr_emb_pos : 0 < r_emb) (hr_emb_le : r_emb ≤ loc.r_E)
    (hr_min_pos : 0 < r_min) (hr_min_le : r_min ≤ r_emb)
    (hC_D : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      max |normSlope d_plus b k| |normSlope d_minus b k| + 2 ≤ C / 2)
    (hgraphs : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let K := SmallParameterStandardMap.K k
      let h := h_mult k
      ∃ γ_pos γ_neg : Bool → ℝ → ℝ, ∀ i : Bool,
        let W := kickMap pack ρ₂_s loc K (sheetSign i) (b k)
        let R := sectionLiftStep pack ρ₂_s loc K (b k) i
        Differentiable ℝ (γ_pos i) ∧ Continuous (deriv (γ_pos i)) ∧ (∀ x : ℝ, γ_pos i (x + 1) = γ_pos i x) ∧
        (∀ x : ℝ, |γ_pos i x - C / h| ≤ 3 * C ∧ |deriv (γ_pos i) x| ≤ C / 8) ∧
        (∀ x : ℝ, 0 < (W ((x : ℂ), (γ_pos i x : ℂ))).2.re) ∧
        (∀ x : ℝ, (R ((x : ℂ), (γ_pos i x : ℂ))).2.re = γ_pos i ((R ((x : ℂ), (γ_pos i x : ℂ))).1.re)) ∧
        (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (W ((t : ℂ), (γ_pos i t : ℂ))).1.re) x) ∧
        (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (R ((t : ℂ), (γ_pos i t : ℂ))).1.re) x) ∧
        Differentiable ℝ (γ_neg i) ∧ Continuous (deriv (γ_neg i)) ∧ (∀ x : ℝ, γ_neg i (x + 1) = γ_neg i x) ∧
        (∀ x : ℝ, |γ_neg i x - (-(C / h))| ≤ 3 * C ∧ |deriv (γ_neg i) x| ≤ C / 8) ∧
        (∀ x : ℝ, (W ((x : ℂ), (γ_neg i x : ℂ))).2.re < 0) ∧
        (∀ x : ℝ, (R ((x : ℂ), (γ_neg i x : ℂ))).2.re = γ_neg (!i) ((R ((x : ℂ), (γ_neg i x : ℂ))).1.re)) ∧
        (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (W ((t : ℂ), (γ_neg i t : ℂ))).1.re) x) ∧
        (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (R ((t : ℂ), (γ_neg i t : ℂ))).1.re) x))
    (hemb_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (∀ (i : Bool) (p : ℝ × ℝ), p.1 ∈ Ico (0 : ℝ) 1 → |b k * p.2| < r_emb →
        sectionEmbTurn pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) i p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) ∧
      InjOn (fun q : Bool × ℝ × ℝ => sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) q.1 q.2)
        { q | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |b k * q.2.2| < r_emb })
    (hmin_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ (i : Bool) (x w : ℝ), x ∈ Ico (0 : ℝ) 1 → |b k * w| < r_min →
        let K := SmallParameterStandardMap.K k
        let w' := (kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).2.re
        w' ≠ 0 → |b k * w'| < r_min →
        0 < physWaitSteps pack ρ₂_s loc K (b k) i (x, w) →
        ∀ m : ℕ, 1 ≤ m → m < physReturnTime pack ρ₂_s loc K (b k) i (x, w) →
        ∀ (i' : Bool) (x' w'' : ℝ), x' ∈ Ico (0 : ℝ) 1 → |b k * w''| < r_min →
          (SmallParameterStandardMap.standardMap k)^[m] (sectionEmb pack ρ₂_s loc K (b k) i (x, w)) ≠
            sectionEmb pack ρ₂_s loc K (b k) i' (x', w''))
    (hret_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ (i : Bool) (x w : ℝ), x ∈ Ico (0 : ℝ) 1 →
        |Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * w| ≤ 2 * C →
        let K := SmallParameterStandardMap.K k
        let h := Splitting.R01.hSaddle K
        let w' := (kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).2.re
        w' ≠ 0 → |h * w'| ≤ 2 * C →
        0 < physWaitSteps pack ρ₂_s loc K (b k) i (x, w) ∧
        |(physReturnTime pack ρ₂_s loc K (b k) i (x, w) : ℝ) -
          (3 / h) * (Real.log (h / b k) - Real.log |h * w'|)| ≤ M_ret / h) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      h_mult k = Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ∧
      Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 64 ∧
      PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min := by
  have hC0 : 0 < C := by linarith
  obtain ⟨M_W, hMW_pos, hinv_ev⟩ := kickMap_global_inv_and_derivs hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
    (L := 1) (by norm_num) (B_s := 2 * C) (by positivity)
  set δ_inv : ℝ := min (1 / 32) (1 / (M_W + 1))
  have hδ_pos : 0 < δ_inv := lt_min (by norm_num) (by positivity)
  have hkick := kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
    (L := 1) (by norm_num) (B_s := 2 * C) (by positivity) (1 / 32) (by norm_num)
  obtain ⟨_, _, hdel⟩ := delayHolo_exp_asymp_and_deriv hρ_pos hρ_lt loc hsplit (B_s := 4 * C) (by positivity)
  obtain ⟨_, C_b, hCb, hb_upper⟩ := splitting_slope_asymp_and_b_bound hρ_pos hρ_lt loc hsplit
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k); change 0 < 2 * Real.pi * k; positivity
  have hh_lim : Tendsto (fun k => Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (Splitting.R01.tendsto_hSaddle_zero.comp hKt) ?_
    filter_upwards [self_mem_nhdsWithin, hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds pack.hK₀))] with k (hk : 0 < k) hKle
    exact (pack.hSaddle_bds (by unfold SmallParameterStandardMap.K; positivity) hKle).1
  have hbr_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      b k * (2 * C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) < min r_min (pack.RA / 32) := by
    have hinv_t : Tendsto (fun h : ℝ => (2 * Real.pi * ρ₂_s) / h) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    have he1 : Tendsto (fun k => C_b * (2 * C) * (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) /
        Splitting.R01.hSaddle (SmallParameterStandardMap.K k))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 := ((((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hinv_t).const_mul
        ((2 * Real.pi * ρ₂_s)⁻¹)).comp hh_lim).const_mul (C_b * (2 * C))
      rw [mul_zero, mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hh_lim.eventually self_mem_nhdsWithin] with k (hh0 : 0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K k))
      simp only [Function.comp_apply, pow_one]
      rw [show -(2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) =
        -2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k) by ring]
      field_simp [Real.pi_pos.ne', hρ_pos.ne', hh0.ne']
    have hmin_pos : 0 < min r_min (pack.RA / 32) := lt_min hr_min_pos (by have := pack.hRA; positivity)
    filter_upwards [he1.eventually (Iio_mem_nhds hmin_pos),
      hb_upper, hinv_ev δ_inv hδ_pos (min_le_left _ _), hh_lim.eventually self_mem_nhdsWithin] with
      k hlt hbu hinv_k (hh0 : 0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K k))
    have hhm := hinv_k.2.2.1; rw [hhm] at hbu
    calc b k * (2 * C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k))
        ≤ (C_b * Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k))) *
            (2 * C / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) := mul_le_mul_of_nonneg_right hbu (by positivity)
      _ = C_b * (2 * C) * (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) /
            Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) := by ring
      _ < min r_min (pack.RA / 32) := hlt
  have hsmall_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      0 < k ∧ |SmallParameterStandardMap.K k| ≤ kMaxInv 1 ∧ Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 64 := by
    filter_upwards [self_mem_nhdsWithin,
      hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (kMaxInv_pos 1))),
      hh_lim.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)))] with k (hk0 : 0 < k) hK1 hh64
    exact ⟨hk0, by rw [abs_of_pos (by unfold SmallParameterStandardMap.K; positivity)]; exact hK1, hh64⟩
  filter_upwards [hsmall_ev, hinv_ev δ_inv hδ_pos (min_le_left _ _), hkick, hdel, hC_D, hgraphs,
    hemb_ev, hmin_ev, hret_ev, hbr_ev] with
    k ⟨hk0, hKinv1, hh64⟩ hinv_k hkick_k hdel_k hCD hgr_k ⟨hsq_k, hinj_k⟩ hmin_k hret_k hbr_k
  obtain ⟨hK0, hKK', hhm, hh14, hb0, hinv_i⟩ := hinv_k
  obtain ⟨_, _, _, _, _, _, hkick_i⟩ := hkick_k
  obtain ⟨_, _, _, _, hdel_sec, _, _⟩ := hdel_k
  set K := SmallParameterStandardMap.K k
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  have hM_δ : M_W * δ_inv ≤ 1 := by
    have h1 : δ_inv ≤ 1 / (M_W + 1) := min_le_right _ _
    have h2 : M_W * δ_inv ≤ M_W / (M_W + 1) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left h1 hMW_pos.le
    exact h2.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hα_le : ∀ i : Bool, |normSlope (if i then d_plus else d_minus) b k| + 2 ≤ C / 2 := fun i => by
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [le_max_right |normSlope d_plus b k| |normSlope d_minus b k|]
    · simp only [↓reduceIte]
      linarith [le_max_left |normSlope d_plus b k| |normSlope d_minus b k|]
  have hbw_lt_rE : ∀ w : ℝ, |h * w| < 2 * C → |b k * w| < loc.r_E := fun w hw => by
    rw [abs_mul, abs_of_pos hh0] at hw; rw [abs_mul, abs_of_pos hb0]
    exact ((mul_lt_mul_of_pos_left ((lt_div_iff₀' hh0).mpr hw) hb0).trans hbr_k).trans_le
      ((min_le_left _ _).trans (hr_min_le.trans hr_emb_le))
  have hconf_ex : ∃ γ_pos γ_neg W_inv, CollarConfData pack ρ₂_s loc K (b k) C γ_pos γ_neg W_inv := by
    obtain ⟨γ_pos, γ_neg, hγ_k⟩ := hgr_k
    let W_inv : Bool → ℂ × ℂ → ℂ × ℂ := fun i => Classical.choose (hinv_i i).2.2
    refine ⟨γ_pos, γ_neg, W_inv, hK0, hKK', hh64, hC4, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have hg := hγ_k i; rw [hhm] at hg
      exact ⟨hg.1.continuous, hg.2.2.1, fun x => (hg.2.2.2.1 x).1, hg.2.2.2.2.1, hg.2.2.2.2.2.1,
        hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1,
        hg.2.2.2.2.2.2.2.2.1.continuous, hg.2.2.2.2.2.2.2.2.2.2.1, fun x => (hg.2.2.2.2.2.2.2.2.2.2.2.1 x).1,
        hg.2.2.2.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · have hspec := Classical.choose_spec (hinv_i i).2.2
      have hka := hkick_i i
      have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
      refine ⟨fun p h1 h2 => let hs := hspec.1 p h1 h2; ⟨hs.1, hs.2.2.2⟩,
        fun x w hhw => ?_,
        fun q h1 h2 => let hs := hspec.2.1 q h1 h2; ⟨hs.1, hs.2.2.2.1, hspec.2.2.2 q h1 h2⟩,
        fun x w hhw => ?_,
        fun x w hhw => ?_⟩
      · have hw_c : ‖(h : ℂ) * (w : ℂ)‖ ≤ 2 * C := by
          rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hhw
        have hka_pt := hka.2 ((x : ℂ), (w : ℂ)) (by simp) hw_c
        have hddr := kickMap_diff_det_real loc hK0 hKK' hh14 hsgn (by linarith [hka.1]) hb0.ne'
          (p := ((x : ℂ), (w : ℂ))) (by simp; positivity) (hka_pt.1.trans_lt (by linarith [loc.hrE_pos]))
        have hre_im := hddr.2.2 rfl rfl
        have hdiff : |(kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).2.re - w| ≤ C / 2 := by
          set α := normSlope (if i then d_plus else d_minus) b k
          have hsin_re : ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x : ℂ))).re = α * Real.sin (2 * Real.pi * x) := by
            rw [show 2 * (Real.pi : ℂ) * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]
          have h1 : |(kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).2.re -
              (w + α * Real.sin (2 * Real.pi * x))| ≤ 1 / 32 := by
            simpa [Complex.sub_re, Complex.add_re, hsin_re] using
              (Complex.abs_re_le_norm _).trans hka_pt.2.2.2.2.le
          have hsin_le : |α * Real.sin (2 * Real.pi * x)| ≤ |α| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          have htri := abs_add_le ((kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).2.re -
              (w + α * Real.sin (2 * Real.pi * x))) (α * Real.sin (2 * Real.pi * x))
          rw [show (kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).2.re -
              (w + α * Real.sin (2 * Real.pi * x)) + α * Real.sin (2 * Real.pi * x) =
              (kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).2.re - w by ring] at htri
          linarith [hα_le i]
        exact ⟨hre_im.1, hre_im.2, hdiff⟩
      · have hw_c : ‖(h : ℂ) * (w : ℂ)‖ ≤ 2 * C := by
          rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hhw
        have hrim := hspec.2.2.1 ((x : ℂ), (w : ℂ)) (by simp) hw_c rfl rfl
        have hbd := (hspec.2.1 ((x : ℂ), (w : ℂ)) (by simp) hw_c).2.2.2.2.2.2
        have hdiff : |(W_inv i ((x : ℂ), (w : ℂ))).2.re - w| ≤ C / 2 := by
          set α := normSlope (if i then d_plus else d_minus) b k
          have hsin_re : ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x : ℂ))).re = α * Real.sin (2 * Real.pi * x) := by
            rw [show 2 * (Real.pi : ℂ) * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]
          have h1 : |(W_inv i ((x : ℂ), (w : ℂ))).2.re - (w - α * Real.sin (2 * Real.pi * x))| ≤ M_W * δ_inv := by
            have hre := (Complex.abs_re_le_norm _).trans hbd
            rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, hsin_re] at hre
            exact hre
          have hsin_le : |-(α * Real.sin (2 * Real.pi * x))| ≤ |α| := by
            rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          have htri := abs_add_le ((W_inv i ((x : ℂ), (w : ℂ))).2.re - (w - α * Real.sin (2 * Real.pi * x)))
            (-(α * Real.sin (2 * Real.pi * x)))
          rw [show (W_inv i ((x : ℂ), (w : ℂ))).2.re - (w - α * Real.sin (2 * Real.pi * x)) +
              -(α * Real.sin (2 * Real.pi * x)) = (W_inv i ((x : ℂ), (w : ℂ))).2.re - w by ring] at htri
          linarith [hα_le i, hM_δ]
        exact ⟨hrim.1, hrim.2, hdiff⟩
      · have hka_pt := hka.2 ((x : ℂ), (w : ℂ)) (by simp)
          (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; linarith)
        exact kickMap_rev_on_strip hρ_pos hρ_lt loc i hK0 hKK' hh64 hb0 hC0 (hα_le i) hka.1
          hbw_lt_rE hhw hka_pt.2.2.2.1 hka_pt.2.2.2.2
    · intro w hw
      set σ : ℝ := if 0 < w then 1 else -1
      have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
      have hσw : 0 < σ * w := by
        dsimp [σ]; split_ifs with hp
        · linarith
        · linarith [lt_of_le_of_ne (not_lt.mp hp) hw.1]
      have hd := (hdel_sec i σ hσ (w : ℂ) (by simpa using hσw) (by simpa using hσw)
        (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; linarith [hw.2, hC0])).2.1
      exact (Complex.continuous_re.continuousAt.comp
        (hd.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  refine ⟨hhm, hh64,
    { hk0 := hk0, hKK' := hKK', hh14 := hh14, hb0 := hb0, hKinv1 := hKinv1, hC := hC0,
      hC1 := hC1, hMlog := hMlog, hMret := hMret, ht₀ := fun s => (hinv_i s).1,
      hr_emb_pos := hr_emb_pos, hr_emb_le := hr_emb_le, hr_min_pos := hr_min_pos, hr_min_le := hr_min_le,
      hbr_lt := hbr_k, conf := hconf_ex,
      hW_det := fun i p h1 h2 => ((Classical.choose_spec (hinv_i i).2.2).1 p h1 h2).2.1,
      hdel_diff := fun i σ hσ w h1 h2 h3 => (hdel_sec i σ hσ w h1 h2 (by linarith [hC0])).2.1,
      hsq := hsq_k, hinj := hinj_k, hfirst_min := hmin_k, hret_asymp := hret_k }⟩

end SmallParameterStandardMap.ReturnGeom.R02
