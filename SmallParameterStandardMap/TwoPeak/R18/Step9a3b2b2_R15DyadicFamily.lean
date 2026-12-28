module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a3b2b1_R15MutInfoBound

@[expose] public section

/-!
# `R18` Step 9a3b2b2: Per-Tile `DyadicLawData` Packaging & Master Finite-Stage `R15` Bound (`R15` L194–196)

1. `r15TileDyadicLawData`: packages every active `(θ, T)` tile slice `S_{θ,T}` (`0 < SL.ν S_{θ,T}`)
   into `DyadicLawData (LiftState Torus) R15RowLabel ℤ` with uniform depth `K = r15TileDepth D_band`
   and uniform slope `ζ = 2 * r15SlopeBound β a_ref D_band`, verifying `[0, 1]` coordinates,
   exact row Lipschitz (`r15_row_fiber_tile_count_and_slope`), and rounded column Lipschitz
   (`r15_col_fiber_slope_and_Q_lift` with `2 * exp (-200 D_band) / d_tile ≤ ζ * 2^{-K}`).
2. `r15_band_dyadicLaw_family_bound`: combines `r15_weighted_mutInfo_sum_le`,
   `r15_weighted_AK_deficiency_sum_le`, and `r15Tag_finset_cover_and_card` to produce the
   complete finite-stage `DyadicLawData` family with exact total weight `m_D`, finite mutual
   information on every active tile, and `W_def / (m_D * D_band) → 0` ready for
   `finset_weighted_digitTV_and_BL_le`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Package an active `(θ, T)` tile slice `S_{θ,T}` (`0 < SL.ν S_{θ,T}`) into `DyadicLawData`
with `K = r15TileDepth D_band` and `ζ = 2 * r15SlopeBound β a_ref D_band`. -/
def r15TileDyadicLawData {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hBm : MeasurableSet B_torus) (hGDm : MeasurableSet GoodDisk)
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    (ha₀_lo : 1 / 128 ≤ a₀) (ha₀_hi : a₀ ≤ 1 / 16)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hDb_big : r15ColDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    (J : ℕ) (θ : R15Tag) (T : ℤ × ℤ)
    (hpos : 0 < SL.ν (r15TagSlice SL β
      (R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) D_band J θ ∩
      r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T})) :
    DyadicLawData (LiftState Torus) R15RowLabel ℤ :=
  let Sel := R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β
  let S_θT := r15TagSlice SL β Sel D_band J θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
  have hSel_m : MeasurableSet Sel := measurableSet_r15ValleySelection SD SL hBm hGDm C_B C₃ C₄ m₀ a_ref d_shape ρ β
  have hSθT_m : MeasurableSet S_θT :=
    (measurableSet_r15TagSlice SL β hSel_m D_band J θ).inter
      ((measurable_r15TileIdx F k_s β a₀ D_band θ) (measurableSet_singleton T))
  have hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band := (le_max_left _ _).trans hDb_big
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hd_pos : 0 < r15TileScale a₀ D_band := r15TileScale_pos a₀ D_band
  { μE := (SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT
    hProb := ⟨by
      have := SL.isProb
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)⟩
    R_of := r15RowLabelOf SL a₀ D_band θ
    C_of := r15ColLabelOf SD SL β a₀ D_band θ
    u := fun x => (r15TileUnitCoord F k_s β a₀ D_band θ x).1
    v := fun x => (r15TileUnitCoord F k_s β a₀ D_band θ x).2
    hR := measurable_r15RowLabelOf SL a₀ D_band θ
    hC := measurable_r15ColLabelOf SD SL β a₀ D_band θ
    hu := (measurable_r15TileUnitCoord F k_s β a₀ D_band θ).fst
    hv := (measurable_r15TileUnitCoord F k_s β a₀ D_band θ).snd
    K := r15TileDepth D_band
    hK := (r15TileDepth_spec (by linarith only [hDb12])).1
    ζ := 2 * r15SlopeBound β a_ref D_band
    hζ := by linarith only [r15SlopeBound_pos β a_ref D_band]
    Sfull := S_θT
    hSfull_meas := hSθT_m
    hSfull_ae := by
      rw [ae_iff]
      change ((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT) S_θTᶜ = 0
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSθT_m.compl,
        compl_inter_self, measure_empty, mul_zero]
    huv_mem := fun x _ => by
      have hm := r15TileUnitCoord_mem F k_s β a₀ D_band θ x
      rw [mem_prod, mem_Ico, mem_Ico] at hm
      exact ⟨⟨hm.1.1, hm.1.2.le⟩, ⟨hm.2.1, hm.2.2.le⟩⟩
    hrow_lip := fun x hx x' hx' hR_eq => by
      have hrow := r15_row_fiber_tile_count_and_slope hD hB0 hB_step hB_avoid hCB6 hCT2 hL2 ha hd_nn hd_le hρ
        hβ_pos hβ_small hβ_arm ha₀_lo hW1 hGD htri_all hDb_row hx.1.1.1 hx'.1.1.1 hx.1.1.2.1 hx'.1.1.2.1
        hx.1.2 hx'.1.2 hR_eq
      dsimp only at hrow
      have hT_eq : r15TileIdx F k_s β a₀ D_band θ x' = r15TileIdx F k_s β a₀ D_band θ x :=
        hx'.2.trans hx.2.symm
      have hsl := (hrow.2.2.2.2 hT_eq).2.2
      have hdu : |(r15TileUnitCoord F k_s β a₀ D_band θ x).1 - (r15TileUnitCoord F k_s β a₀ D_band θ x').1| =
          |(r15ValleyUCoord F k_s β D_band θ x').1 - (r15ValleyUCoord F k_s β D_band θ x).1| / r15TileScale a₀ D_band := by
        dsimp only [r15TileUnitCoord]; rw [hx.2, hx'.2, sub_sub_sub_cancel_right, ← sub_div, abs_div,
          abs_of_pos hd_pos, abs_sub_comm]
      have hdv : |(r15TileUnitCoord F k_s β a₀ D_band θ x).2 - (r15TileUnitCoord F k_s β a₀ D_band θ x').2| =
          |(r15ValleyUCoord F k_s β D_band θ x').2 - (r15ValleyUCoord F k_s β D_band θ x).2| / r15TileScale a₀ D_band := by
        dsimp only [r15TileUnitCoord]; rw [hx.2, hx'.2, sub_sub_sub_cancel_right, ← sub_div, abs_div,
          abs_of_pos hd_pos, abs_sub_comm]
      rw [hdu, hdv]
      have h1 := div_le_div_of_nonneg_right hsl hd_pos.le
      rw [mul_div_assoc] at h1
      have h2K : 0 ≤ (2 : ℝ) ^ (-(r15TileDepth D_band : ℤ)) := by positivity
      have hζ0 : 0 ≤ 2 * r15SlopeBound β a_ref D_band := by linarith only [r15SlopeBound_pos β a_ref D_band]
      nlinarith only [h1, h2K, hζ0]
    hcol_lip := fun x hx x' hx' hC_eq => by
      have hT_eq : r15TileIdx F k_s β a₀ D_band θ x' = r15TileIdx F k_s β a₀ D_band θ x :=
        hx'.2.trans hx.2.symm
      have hcol := r15_col_fiber_slope_and_Q_lift hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ
        hβ_pos hβ_small ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big hx.1.1.1 hx'.1.1.1 hx.1.1.2.1 hx'.1.1.2.1
        hx.1.2 hx'.1.2 hT_eq hC_eq.symm
      dsimp only at hcol
      have hdu : |(r15TileUnitCoord F k_s β a₀ D_band θ x).1 - (r15TileUnitCoord F k_s β a₀ D_band θ x').1| =
          |(r15ValleyUCoord F k_s β D_band θ x').1 - (r15ValleyUCoord F k_s β D_band θ x).1| / r15TileScale a₀ D_band := by
        dsimp only [r15TileUnitCoord]; rw [hx.2, hx'.2, sub_sub_sub_cancel_right, ← sub_div, abs_div,
          abs_of_pos hd_pos, abs_sub_comm]
      have hdv : |(r15TileUnitCoord F k_s β a₀ D_band θ x).2 - (r15TileUnitCoord F k_s β a₀ D_band θ x').2| =
          |(r15ValleyUCoord F k_s β D_band θ x').2 - (r15ValleyUCoord F k_s β D_band θ x).2| / r15TileScale a₀ D_band := by
        dsimp only [r15TileUnitCoord]; rw [hx.2, hx'.2, sub_sub_sub_cancel_right, ← sub_div, abs_div,
          abs_of_pos hd_pos, abs_sub_comm]
      rw [hdu, hdv]
      have h1 := div_le_div_of_nonneg_right hcol.2.1 hd_pos.le
      rw [add_div, mul_div_assoc] at h1
      have hdt_lo := (r15TileScale_bounds (by linarith only [ha₀_lo]) hDb_pos.le).1
      have h2K_lo := (r15TileDepth_spec (by linarith only [hDb12])).2.2.2
      have hζ_lo : Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ r15SlopeBound β a_ref D_band := by
        unfold r15SlopeBound; linarith only [Real.exp_pos (-(1 / 2 : ℝ) * r15LD β D_band),
          Real.exp_pos (-armPropEps ((2 - (1 + 1 / a_ref)) / 4) * (D_band / 512))]
      have herr_le : 2 * Real.exp (-200 * D_band) / r15TileScale a₀ D_band ≤
          (2 * r15SlopeBound β a_ref D_band) * (2 : ℝ) ^ (-(r15TileDepth D_band : ℤ)) := by
        have hlhs : 2 * Real.exp (-200 * D_band) / r15TileScale a₀ D_band ≤
            4 * Real.exp (-(200 - a₀) * D_band) := by
          rw [div_le_iff₀ hd_pos]
          calc 2 * Real.exp (-200 * D_band)
              = 4 * Real.exp (-(200 - a₀) * D_band) * (Real.exp (-a₀ * D_band) / 2) := by
                rw [mul_div_assoc', mul_assoc, ← Real.exp_add]
                have : -(200 - a₀) * D_band + -a₀ * D_band = -200 * D_band := by ring
                rw [this]; ring
            _ ≤ 4 * Real.exp (-(200 - a₀) * D_band) * r15TileScale a₀ D_band :=
                mul_le_mul_of_nonneg_left hdt_lo.le (by positivity)
        have hrhs : Real.exp (-4 * D_band) ≤
            (2 * r15SlopeBound β a_ref D_band) * (2 : ℝ) ^ (-(r15TileDepth D_band : ℤ)) := by
          calc Real.exp (-4 * D_band)
              ≤ Real.exp (-(1 / 2000 : ℝ) * D_band + -3 * D_band) :=
                Real.exp_le_exp.mpr (by linarith only [hDb12])
            _ = (2 * Real.exp (-(1 / 2000 : ℝ) * D_band)) * (Real.exp (-3 * D_band) / 2) := by
                rw [Real.exp_add]; ring
            _ ≤ (2 * r15SlopeBound β a_ref D_band) * (2 : ℝ) ^ (-(r15TileDepth D_band : ℤ)) :=
                mul_le_mul (by linarith only [hζ_lo]) h2K_lo.le (by positivity)
                  (by linarith only [r15SlopeBound_pos β a_ref D_band])
        have h4 : 4 * Real.exp (-(200 - a₀) * D_band) ≤ Real.exp (-4 * D_band) := by
          have h4e : (4 : ℝ) ≤ Real.exp 10 := by have := Real.add_one_le_exp (10 : ℝ); linarith
          calc 4 * Real.exp (-(200 - a₀) * D_band)
              ≤ Real.exp 10 * Real.exp (-(200 - a₀) * D_band) := mul_le_mul_of_nonneg_right h4e (Real.exp_pos _).le
            _ = Real.exp (10 - (200 - a₀) * D_band) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-4 * D_band) := Real.exp_le_exp.mpr (by nlinarith only [ha₀_hi, hDb12])
        exact hlhs.trans (h4.trans hrhs)
      linarith only [h1, herr_le] }

/-- **Master Finite-Stage `R15` Weighted `DyadicLawData` Family Bound (`R15` L169–196)**:
packages all active `(θ, T)` tiles at dyadic band `D_band` and height cutoff `J` into a finite
family `F_act` of `DyadicLawData` laws with exact total weight `m_D`, uniform depth
`K = r15TileDepth D_band`, slope `ζ = 2 * r15SlopeBound β a_ref D_band`, finite mutual information
on every tile, and explicit `W_def` bound satisfying `W_def / (m_D * D_band) → 0`. -/
theorem r15_band_dyadicLaw_family_bound {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hBm : MeasurableSet B_torus) (hGDm : MeasurableSet GoodDisk)
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    (hdet_step : ∀ z ∈ F.goodCarrier k_s, z ∉ B_torus →
      let r := ((F.sec k_s).stepBound z)⁻¹
      let x₀c : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀c : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let g : ℂ × ℂ → ℂ × ℂ := fun ζ =>
        let base := F.sectionLiftStep k_s sh₀ (x₀c, w₀c)
        let shifted := F.sectionLiftStep k_s sh₀ (x₀c + ζ.1, w₀c + ζ.2)
        (shifted.1 - base.1, shifted.2 - base.2)
      ∀ ζ ∈ cBall r, let d1 := fderiv ℂ g ζ (1, 0); let d2 := fderiv ℂ g ζ (0, 1);
        d1.1 * d2.2 - d2.1 * d1.2 = 1)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000)
    (hβ_arm : β ≤ armPropEps ((2 - (1 + 1 / a_ref)) / 4) / 2048)
    (ha₀_lo : 1 / 128 ≤ a₀) (ha₀_hi : a₀ ≤ 1 / 16)
    {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    (hDb_big : r15ColDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band)
    (J : ℕ) :
    let Sel := R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β
    let Θ := r15TagFinset C_T D_band β
    let S_pair : (Σ _θ : R15Tag, ℤ × ℤ) → Set (LiftState Torus) := fun p =>
      r15TagSlice SL β Sel D_band J p.1 ∩ r15TileIdx F k_s β a₀ D_band p.1 ⁻¹' {p.2}
    let F_act : Finset (Σ _θ : R15Tag, ℤ × ℤ) :=
      (Θ.sigma fun θ => r15ActiveTileFinset SD β a₀ D_band θ).filter fun p => 0 < SL.ν (S_pair p)
    let C_tot := max 2 (pairMeas SL univ).toReal
    let m_D := (SL.ν (r15BandSlice SL Sel D_band J)).toReal
    ∃ L_fam : (Σ _θ : R15Tag, ℤ × ℤ) → DyadicLawData (LiftState Torus) R15RowLabel ℤ,
      (∀ p ∈ F_act,
        (L_fam p).μE = (SL.ν (S_pair p))⁻¹ • SL.ν.restrict (S_pair p) ∧
        (L_fam p).K = r15TileDepth D_band ∧
        (L_fam p).ζ = 2 * r15SlopeBound β a_ref D_band ∧
        (L_fam p).R_of = r15RowLabelOf SL a₀ D_band p.1 ∧
        (L_fam p).C_of = r15ColLabelOf SD SL β a₀ D_band p.1 ∧
        (L_fam p).u = (fun x => (r15TileUnitCoord F k_s β a₀ D_band p.1 x).1) ∧
        (L_fam p).v = (fun x => (r15TileUnitCoord F k_s β a₀ D_band p.1 x).2) ∧
        (L_fam p).Sfull = S_pair p ∧
        mutInfo ((L_fam p).μE.map (fun e => ((L_fam p).R_of e, (L_fam p).C_of e))) ≠ ⊤) ∧
      (∑ p ∈ F_act, (SL.ν (S_pair p)).toReal = m_D) ∧
      (∑ p ∈ F_act, (SL.ν (S_pair p)).toReal *
        ((mutInfo ((L_fam p).μE.map (fun e => ((L_fam p).R_of e, (L_fam p).C_of e)))).toReal +
          (2 * ((L_fam p).K : ℝ) * Real.log 2 - finEnt ((L_fam p).μE.map ((L_fam p).sqMap (L_fam p).K)))) ≤
        8 * (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
          8 * C_tot / (Real.exp 1 * D_band)) + 4 / (Real.exp 1 * D_band) +
        m_D * (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + D_band)) + 6 * r15LD β D_band) +
          Real.log D_band + 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43)) := by
  classical
  intro Sel Θ S_pair F_act C_tot m_D
  have := SL.isProb
  have hSel_m : MeasurableSet Sel := measurableSet_r15ValleySelection SD SL hBm hGDm C_B C₃ C₄ m₀ a_ref d_shape ρ β
  have hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band := (le_max_left _ _).trans hDb_big
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hDb_win : max (max (blockWinThreshold C_B) (d_shape + 10)) 100 ≤ D_band :=
    max_le (((le_max_left _ _).trans (le_max_left _ _)).trans hDb_frame) (by linarith only [hDb12])
  have hΘ_spec := r15Tag_finset_cover_and_card (SD := SD) (SL := SL) (B_torus := B_torus)
    (C₃ := C₃) (C₄ := C₄) (m₀ := m₀) hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos
    (by linarith only [hβ_small]) hW1 hGD htri_all hDb_win
  let L_dummy : DyadicLawData (LiftState Torus) R15RowLabel ℤ :=
    { μE := SL.ν
      hProb := SL.isProb
      R_of := fun _ => (0, (0, 0))
      C_of := fun _ => 0
      u := fun _ => 0
      v := fun _ => 0
      hR := measurable_const
      hC := measurable_const
      hu := measurable_const
      hv := measurable_const
      K := 1
      hK := Nat.zero_lt_one
      ζ := 0
      hζ := le_rfl
      Sfull := univ
      hSfull_meas := MeasurableSet.univ
      hSfull_ae := ae_of_all _ fun _ => mem_univ _
      huv_mem := fun _ _ => ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
      hrow_lip := fun _ _ _ _ _ => by simp
      hcol_lip := fun _ _ _ _ _ => by simp }
  let L_fam : (Σ _θ : R15Tag, ℤ × ℤ) → DyadicLawData (LiftState Torus) R15RowLabel ℤ := fun p =>
    if h : 0 < SL.ν (S_pair p) then
      r15TileDyadicLawData SD SL hD hBm hGDm hB0 hB_step hB_avoid hdet_step
        hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hβ_arm ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big J p.1 p.2 h
    else L_dummy
  refine ⟨L_fam, ?_, ?_, ?_⟩
  · intro p hp
    have hpos : 0 < SL.ν (S_pair p) := (Finset.mem_filter.mp hp).2
    have hLp : L_fam p = r15TileDyadicLawData SD SL hD hBm hGDm hB0 hB_step hB_avoid hdet_step
        hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hβ_arm ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big J p.1 p.2 hpos := by
      dsimp only [L_fam]; simp only [hpos, ↓reduceDIte]
    rw [hLp]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    set 𝒞p := r15ColTileCover a₀ D_band p.2
    have hne : (S_pair p).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; rw [hem, measure_empty] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨x₀, hx₀⟩ := hne
    have ha₀_2ρ : 2 * ρ + 1 / 512 ≤ a₀ := by linarith only [hρ.2, ha₀_lo]
    have hC_in : ∀ x ∈ S_pair p, r15ColLabelOf SD SL β a₀ D_band p.1 x ∈ 𝒞p := fun x hx => by
      have hmid := r15_midline_spec_and_range hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ
        hβ_pos hβ_small ha₀_2ρ ha₀_hi hW1 hGD htri_all hDb_big hx.1.1.1 hx.1.1.2.1 hx.1.2
      have hT : r15TileIdx F k_s β a₀ D_band p.1 x = p.2 := hx.2
      dsimp only [𝒞p]; rw [← hT]; exact hmid.2.2.2
    let c₀ : { c : ℤ // c ∈ 𝒞p } := ⟨r15ColLabelOf SD SL β a₀ D_band p.1 x₀, hC_in x₀ hx₀⟩
    let νp := (SL.ν (S_pair p))⁻¹ • SL.ν.restrict (S_pair p)
    have : IsProbabilityMeasure νp :=
      ⟨by dsimp only [νp]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)⟩
    have hSp_m : MeasurableSet (S_pair p) :=
      (measurableSet_r15TagSlice SL β hSel_m D_band J p.1).inter
        ((measurable_r15TileIdx F k_s β a₀ D_band p.1) (measurableSet_singleton p.2))
    let C_sub : LiftState Torus → { c : ℤ // c ∈ 𝒞p } := fun x =>
      if h : r15ColLabelOf SD SL β a₀ D_band p.1 x ∈ 𝒞p then ⟨r15ColLabelOf SD SL β a₀ D_band p.1 x, h⟩ else c₀
    have hC_sub_m : Measurable C_sub := by
      let g : ℤ → { c : ℤ // c ∈ 𝒞p } := fun c => if h : c ∈ 𝒞p then ⟨c, h⟩ else c₀
      exact (measurable_of_countable g).comp (measurable_r15ColLabelOf SD SL β a₀ D_band p.1)
    have hae_Sp : ∀ᵐ x ∂νp, x ∈ S_pair p := by
      rw [ae_iff]; change νp (S_pair p)ᶜ = 0; dsimp only [νp]
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSp_m.compl, compl_inter_self, measure_empty, mul_zero]
    have hmut_eq : mutInfo (νp.map (fun x => (r15RowLabelOf SL a₀ D_band p.1 x, r15ColLabelOf SD SL β a₀ D_band p.1 x))) =
        mutInfo (νp.map (fun x => (r15RowLabelOf SL a₀ D_band p.1 x, C_sub x))) := by
      have hcongr : νp.map (fun x => (r15RowLabelOf SL a₀ D_band p.1 x, r15ColLabelOf SD SL β a₀ D_band p.1 x)) =
          νp.map (fun x => (r15RowLabelOf SL a₀ D_band p.1 x, (C_sub x).1)) :=
        Measure.map_congr (hae_Sp.mono fun x hx => Prod.ext rfl (by dsimp only [C_sub]; simp only [hC_in x hx, ↓reduceDIte]))
      rw [hcongr]
      let g : ℤ → { c : ℤ // c ∈ 𝒞p } := fun c => if h : c ∈ 𝒞p then ⟨c, h⟩ else c₀
      exact mutInfo_map_inj_ae νp (measurable_r15RowLabelOf SL a₀ D_band p.1) hC_sub_m
        measurable_id (measurable_of_countable Subtype.val) measurable_id (measurable_of_countable g)
        (ae_of_all _ fun _ => rfl) (ae_of_all _ fun x => by dsimp only [g]; simp [(C_sub x).2])
    change mutInfo (νp.map (fun x => (r15RowLabelOf SL a₀ D_band p.1 x, r15ColLabelOf SD SL β a₀ D_band p.1 x))) ≠ ⊤
    rw [hmut_eq]
    have : IsProbabilityMeasure (νp.map (fun x => (r15RowLabelOf SL a₀ D_band p.1 x, C_sub x))) :=
      ⟨by rw [Measure.map_apply ((measurable_r15RowLabelOf SL a₀ D_band p.1).prodMk hC_sub_m) MeasurableSet.univ]; exact measure_univ⟩
    exact (lt_of_le_of_lt (mutInfo_le_finEnt _) ENNReal.ofReal_lt_top).ne
  · -- Total weight `∑ p ∈ F_act, w p = m_D`
    have hsum_sig : ∑ p ∈ F_act, (SL.ν (S_pair p)).toReal =
        ∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ, (SL.ν (S_pair ⟨θ, T⟩)).toReal := by
      rw [← Finset.sum_sigma (s := Θ) (t := fun θ => r15ActiveTileFinset SD β a₀ D_band θ)
        (f := fun p => (SL.ν (S_pair p)).toReal)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hp_not => ?_
      have hnot : ¬ 0 < SL.ν (S_pair p) := fun hpos => hp_not (Finset.mem_filter.mpr ⟨hp, hpos⟩)
      rw [le_antisymm (not_lt.mp hnot) zero_le, ENNReal.toReal_zero]
    rw [hsum_sig]
    have hinner : ∀ θ ∈ Θ,
        ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ, (SL.ν (S_pair ⟨θ, T⟩)).toReal =
          (SL.ν (r15TagSlice SL β Sel D_band J θ)).toReal := fun θ _ => by
      by_cases hθ0 : SL.ν (r15TagSlice SL β Sel D_band J θ) = 0
      · rw [hθ0, ENNReal.toReal_zero]
        refine Finset.sum_eq_zero fun T _ => ?_
        have h0 : SL.ν (S_pair ⟨θ, T⟩) = 0 := le_antisymm ((measure_mono inter_subset_left).trans_eq hθ0) zero_le
        rw [h0, ENNReal.toReal_zero]
      · have hne : (r15TagSlice SL β Sel D_band J θ).Nonempty := by
          by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; rw [hem, measure_empty] at hθ0; exact hθ0 rfl
        obtain ⟨x₀, hx₀⟩ := hne
        have hspec := r15ActiveTileFinset_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small ha₀_lo hW1 hGD htri_all hDb_frame
          ⟨x₀, hx₀.1.1, hx₀.1.2.1, hx₀.2⟩
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top SL.ν _),
          ← measure_biUnion_finset (f := fun T => S_pair ⟨θ, T⟩)
            (fun T₁ _ T₂ _ hne => disjoint_left.mpr fun x h1 h2 => hne (h1.2.symm.trans h2.2))
            (fun T _ => (measurableSet_r15TagSlice SL β hSel_m D_band J θ).inter
              ((measurable_r15TileIdx F k_s β a₀ D_band θ) (measurableSet_singleton T)))]
        congr 2; ext x
        simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hx => ⟨_, hspec.1 x hx.1.1 hx.1.2.1 hx.2, hx, rfl⟩⟩
    rw [Finset.sum_congr rfl hinner, ← ENNReal.toReal_sum (fun _ _ => measure_ne_top SL.ν _),
      ← measure_biUnion_finset (f := r15TagSlice SL β Sel D_band J)
        (fun θ₁ _ θ₂ _ hne => disjoint_left.mpr fun x h1 h2 => hne (h1.2.symm.trans h2.2))
        (fun θ _ => measurableSet_r15TagSlice SL β hSel_m D_band J θ)]
    congr 2; ext x
    simp only [r15TagSlice, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hx => ⟨r15TagOf SL β x, hΘ_spec.1 x hx.1 hx.2.1, hx, rfl⟩⟩
  · -- Total `W_def` bound = `r15_weighted_mutInfo_sum_le` + `r15_weighted_AK_deficiency_sum_le` + `hΘ_spec.2.2`!
    have hsum_split : ∑ p ∈ F_act, (SL.ν (S_pair p)).toReal *
          ((mutInfo ((L_fam p).μE.map (fun e => ((L_fam p).R_of e, (L_fam p).C_of e)))).toReal +
            (2 * ((L_fam p).K : ℝ) * Real.log 2 - finEnt ((L_fam p).μE.map ((L_fam p).sqMap (L_fam p).K)))) =
        (∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ,
          (let S_θT := r15TagSlice SL β Sel D_band J θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
           if 0 < SL.ν S_θT then
             (SL.ν S_θT).toReal *
               (mutInfo (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
                 (fun x => (r15RowLabelOf SL a₀ D_band θ x, r15ColLabelOf SD SL β a₀ D_band θ x)))).toReal
           else 0)) +
        (∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ,
          (let S_θT := r15TagSlice SL β Sel D_band J θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
           if 0 < SL.ν S_θT then
             (SL.ν S_θT).toReal *
               (2 * ((r15TileDepth D_band : ℝ)) * Real.log 2 -
                 finEnt (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
                   (fun x => dyadicSq (r15TileDepth D_band) (r15TileUnitCoord F k_s β a₀ D_band θ x))))
           else 0)) := by
      let f1 : (Σ _θ : R15Tag, ℤ × ℤ) → ℝ := fun p =>
        if 0 < SL.ν (S_pair p) then
          (SL.ν (S_pair p)).toReal *
            (mutInfo (((SL.ν (S_pair p))⁻¹ • SL.ν.restrict (S_pair p)).map
              (fun x => (r15RowLabelOf SL a₀ D_band p.1 x, r15ColLabelOf SD SL β a₀ D_band p.1 x)))).toReal
        else 0
      let f2 : (Σ _θ : R15Tag, ℤ × ℤ) → ℝ := fun p =>
        if 0 < SL.ν (S_pair p) then
          (SL.ν (S_pair p)).toReal *
            (2 * ((r15TileDepth D_band : ℝ)) * Real.log 2 -
              finEnt (((SL.ν (S_pair p))⁻¹ • SL.ν.restrict (S_pair p)).map
                (fun x => dyadicSq (r15TileDepth D_band) (r15TileUnitCoord F k_s β a₀ D_band p.1 x))))
        else 0
      change _ = (∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ, f1 ⟨θ, T⟩) +
          (∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ, f2 ⟨θ, T⟩)
      rw [← Finset.sum_sigma (s := Θ) (t := fun θ => r15ActiveTileFinset SD β a₀ D_band θ) (f := f1),
        ← Finset.sum_sigma (s := Θ) (t := fun θ => r15ActiveTileFinset SD β a₀ D_band θ) (f := f2),
        ← Finset.sum_add_distrib]
      symm
      rw [← Finset.sum_filter_of_ne (p := fun p => 0 < SL.ν (S_pair p)) (fun p _ hne => by
        by_contra hnot; dsimp only [f1, f2] at hne; simp only [hnot, ↓reduceIte, add_zero] at hne; exact hne rfl)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpos : 0 < SL.ν (S_pair p) := (Finset.mem_filter.mp hp).2
      have hLp : L_fam p = r15TileDyadicLawData SD SL hD hBm hGDm hB0 hB_step hB_avoid hdet_step
          hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hβ_arm ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big J p.1 p.2 hpos := by
        dsimp only [L_fam]; simp only [hpos, ↓reduceDIte]
      rw [hLp]
      dsimp only [f1, f2]
      simp only [hpos, ↓reduceIte]
      have hsq : (r15TileDyadicLawData SD SL hD hBm hGDm hB0 hB_step hB_avoid hdet_step
          hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hβ_arm ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big J p.1 p.2 hpos).sqMap
          (r15TileDepth D_band) = fun x => dyadicSq (r15TileDepth D_band) (r15TileUnitCoord F k_s β a₀ D_band p.1 x) :=
        funext fun _ => rfl
      change _ = (SL.ν (S_pair p)).toReal *
          ((mutInfo (((SL.ν (S_pair p))⁻¹ • SL.ν.restrict (S_pair p)).map
            (fun x => (r15RowLabelOf SL a₀ D_band p.1 x, r15ColLabelOf SD SL β a₀ D_band p.1 x)))).toReal +
          (2 * ((r15TileDepth D_band : ℝ)) * Real.log 2 -
            finEnt (((SL.ν (S_pair p))⁻¹ • SL.ν.restrict (S_pair p)).map
              ((r15TileDyadicLawData SD SL hD hBm hGDm hB0 hB_step hB_avoid hdet_step
                hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hβ_arm ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big J p.1 p.2 hpos).sqMap
                (r15TileDepth D_band)))))
      rw [hsq]; ring
    have hI := r15_weighted_mutInfo_sum_le (SL := SL) (C₃ := C₃) (C₄ := C₄) (m₀ := m₀)
      hD hBm hGDm hB0 hB_step hB_avoid hdet_step
      hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hβ_arm ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big J
    have hAK := r15_weighted_AK_deficiency_sum_le (SD := SD) (SL := SL) (C₃ := C₃) (C₄ := C₄) (m₀ := m₀)
      hD hBm hGDm hCB6 hCT2 hL2 ha hd_nn hd_le hρ
      hβ_pos hβ_small ha₀_lo hW1 hGD htri_all hDb_frame J
    dsimp only at hI hAK
    have hlogΘ := hΘ_spec.2.2
    have hmD_nn : 0 ≤ m_D := ENNReal.toReal_nonneg
    rw [hsum_split]
    calc _ ≤ (8 * (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
              8 * C_tot / (Real.exp 1 * D_band)) +
            m_D * (1 + Real.log (Θ.card : ℝ) + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43)) +
            (m_D * (Real.log (Θ.card : ℝ) + Real.log D_band) + 4 / (Real.exp 1 * D_band)) :=
          add_le_add hI hAK
      _ ≤ 8 * (2000 * ((8 * C_tot / D_band) * (1 + Real.log D_band) + C_tot / (Real.exp 1 * D_band)) +
            8 * C_tot / (Real.exp 1 * D_band)) + 4 / (Real.exp 1 * D_band) +
          m_D * (2 * ((40 + 4 * C_T) * (Real.log (2 + C_T) + Real.log (2 + D_band)) + 6 * r15LD β D_band) +
            Real.log D_band + 1 + Real.log 2 + Real.log 4 + Real.log 165 + Real.log 43) := by
          nlinarith only [hlogΘ, hmD_nn]

end

end SmallParameterStandardMap.TwoPeak.R18
