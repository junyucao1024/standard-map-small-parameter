module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a3a2b2_ColFibersAndFineP
public import SmallParameterStandardMap.TwoPeak.R18.Step9a3b1_CondEntChainRule

@[expose] public section

/-!
# `R18` Step 9a3b2a: `U⁻¹`-Tile Area Domination, Active Tile Count & `(T, A_K)` Entropy Budget (`R15` L169–180)

1. `r15BandSlice`, `r15TagSlice`, `r15TagJSlice`, `r15TileDepth` (`K = ⌈3 D_band / log 2⌉₊`),
   `r15TileSet`, `r15SubSqSet`, `r15TileBoxFinset`, `r15ActiveTileFinset`.
2. `map_r15ValleyPhysCoord_le_sheetRectMeas` and `volume_matApp_image`: exact physical-area
   domination of valley coordinates and Jacobian volume scaling `|U.det|` under `matApp U`.
3. `r15ActiveTileFinset_spec`: every `x ∈ S_{D,θ,J}` has `r15TileIdx ... x ∈ 𝒯_act`, and the
   exact product cancellation `𝒯_act.card * (sheetAreaCoeff SD * |U.det| * d_tile^2) ≤ 4`.
4. `r15_tag_AK_deficiency_le`: for every active tag `θ` (`SL.ν S_{D,θ,J} > 0`),
   `2 K log 2 - H_{μ_{D,θ}}(A_K | T) ≤ log (4 / m_{D,θ})`.
5. `r15_weighted_AK_deficiency_sum_le`: summing over `θ ∈ r15TagFinset C_T D_band β` yields
   `∑_θ m_{D,θ} (2 K log 2 - H_{μ_{D,θ}}(A_K | T)) ≤ m_D (log |Θ| + log D_band) + 4 / (e D_band)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Band/Tag/Height-Bin Slices, Tile Depth & `matApp` Volume Scaling -/

/-- Dyadic-band and finite higher-peak height-group slice `S_{D,J} ⊆ Sel`. -/
def r15BandSlice {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (Sel : Set (LiftState Torus)) (D_band : ℝ) (J : ℕ) : Set (LiftState Torus) :=
  Sel ∩ { x | dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band ∧
    Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8)) ∈ Finset.Ico 8 J }

/-- Tag slice `S_{D,J,θ} = r15BandSlice SL Sel D_band J ∩ r15TagOf SL β ⁻¹' {θ}`. -/
def r15TagSlice {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ)
    (Sel : Set (LiftState Torus)) (D_band : ℝ) (J : ℕ) (θ : R15Tag) : Set (LiftState Torus) :=
  r15BandSlice SL Sel D_band J ∩ r15TagOf SL β ⁻¹' {θ}

/-- Fixed height-group slice `S_{D,j}` at band `D_band` and higher-peak bin `j`. -/
def r15BandJSlice {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (Sel : Set (LiftState Torus)) (D_band : ℝ) (j : ℕ) : Set (LiftState Torus) :=
  Sel ∩ { x | dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band ∧
    Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8)) = j }

/-- Fixed `(D_band, j, θ)` slice `S_{D,j,θ}`. -/
def r15TagJSlice {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ)
    (Sel : Set (LiftState Torus)) (D_band : ℝ) (j : ℕ) (θ : R15Tag) : Set (LiftState Torus) :=
  r15BandJSlice SL Sel D_band j ∩ r15TagOf SL β ⁻¹' {θ}

lemma measurable_valleyPHeightGroup {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (D_band : ℝ) :
    Measurable fun x : LiftState Torus =>
      Nat.floor (SL.H x (valleyPDate (SL.H x) x.2.2) / (D_band / 8)) := by
  have hm_P : Measurable fun x : LiftState Torus => valleyPDate (SL.H x) x.2.2 :=
    measurable_valleyPDate SL
  have hm_B : Measurable fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2) := by
    intro S hS
    have heq : (fun x : LiftState Torus => SL.H x (valleyPDate (SL.H x) x.2.2)) ⁻¹' S =
        ⋃ t : ℤ, (fun x => valleyPDate (SL.H x) x.2.2) ⁻¹' {t} ∩ (fun x => SL.H x t) ⁻¹' S := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨t, ht, h⟩ => ht ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun t => (hm_P (measurableSet_singleton t)).inter (SL.measurable_H t hS)
  exact Nat.measurable_floor.comp (hm_B.div_const _)

lemma measurableSet_r15BandSlice {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {Sel : Set (LiftState Torus)} (hSel : MeasurableSet Sel) (D_band : ℝ) (J : ℕ) :
    MeasurableSet (r15BandSlice SL Sel D_band J) := by
  have hDb_m : Measurable fun x : LiftState Torus =>
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal :=
    measurable_dyadicBand.comp (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL))
  exact hSel.inter ((hDb_m (measurableSet_singleton D_band)).inter
    ((measurable_valleyPHeightGroup SL D_band) (Finset.Ico 8 J).measurableSet))

lemma measurableSet_r15TagSlice {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ)
    {Sel : Set (LiftState Torus)} (hSel : MeasurableSet Sel) (D_band : ℝ) (J : ℕ) (θ : R15Tag) :
    MeasurableSet (r15TagSlice SL β Sel D_band J θ) :=
  (measurableSet_r15BandSlice SL hSel D_band J).inter
    ((measurable_r15TagOf SL β) (measurableSet_singleton θ))

lemma measurableSet_r15BandJSlice {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {Sel : Set (LiftState Torus)} (hSel : MeasurableSet Sel) (D_band : ℝ) (j : ℕ) :
    MeasurableSet (r15BandJSlice SL Sel D_band j) := by
  have hDb_m : Measurable fun x : LiftState Torus =>
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal :=
    measurable_dyadicBand.comp (ENNReal.measurable_toReal.comp (measurable_valleySmallerRise SL))
  exact hSel.inter ((hDb_m (measurableSet_singleton D_band)).inter
    ((measurable_valleyPHeightGroup SL D_band) (measurableSet_singleton j)))

lemma measurableSet_r15TagJSlice {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (β : ℝ)
    {Sel : Set (LiftState Torus)} (hSel : MeasurableSet Sel) (D_band : ℝ) (j : ℕ) (θ : R15Tag) :
    MeasurableSet (r15TagJSlice SL β Sel D_band j θ) :=
  (measurableSet_r15BandJSlice SL hSel D_band j).inter
    ((measurable_r15TagOf SL β) (measurableSet_singleton θ))

/-- Per-tile dyadic depth `K = ⌈3 * D_band / log 2⌉₊` (`R15` L169), ensuring
`2^{-K} > exp (-3 D_band) / 2` and `2 K log 2 ≥ 6 D_band`. -/
def r15TileDepth (D_band : ℝ) : ℕ :=
  Nat.ceil (3 * D_band / Real.log 2)

lemma r15TileDepth_spec {D_band : ℝ} (hDb : 1 ≤ D_band) :
    0 < r15TileDepth D_band ∧
    3 * D_band / Real.log 2 ≤ (r15TileDepth D_band : ℝ) ∧
    (r15TileDepth D_band : ℝ) < 3 * D_band / Real.log 2 + 1 ∧
    Real.exp (-3 * D_band) / 2 < (2 : ℝ) ^ (-(r15TileDepth D_band : ℤ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 3 * D_band / Real.log 2 := by positivity
  have hge : 3 * D_band / Real.log 2 ≤ (r15TileDepth D_band : ℝ) := Nat.le_ceil _
  have hlt : (r15TileDepth D_band : ℝ) < 3 * D_band / Real.log 2 + 1 := Nat.ceil_lt_add_one hpos.le
  have hKpos : 0 < r15TileDepth D_band := Nat.ceil_pos.mpr hpos
  have h2eq : (2 : ℝ) ^ (-(r15TileDepth D_band : ℤ)) =
      Real.exp (-(r15TileDepth D_band : ℝ) * Real.log 2) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(r15TileDepth D_band : ℤ))), Real.log_zpow]
    congr 1; push_cast; ring
  have hmul_lt : (r15TileDepth D_band : ℝ) * Real.log 2 < 3 * D_band + Real.log 2 := by
    have h := mul_lt_mul_of_pos_right hlt hlog2
    rwa [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at h
  have hexp_half : Real.exp (-3 * D_band) / 2 = Real.exp (-3 * D_band - Real.log 2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), div_eq_mul_inv]
  refine ⟨hKpos, hge, hlt, ?_⟩
  rw [h2eq, hexp_half]; exact Real.exp_lt_exp.mpr (by linarith only [hmul_lt])

/-- Tile square `Q_T = [T.1 d_tile, (T.1 + 1) d_tile) × [T.2 d_tile, (T.2 + 1) d_tile)` in `U⁻¹`-coords. -/
def r15TileSet (a₀ D_band : ℝ) (T : ℤ × ℤ) : Set (ℝ × ℝ) :=
  let d := r15TileScale a₀ D_band
  Ico ((T.1 : ℝ) * d) (((T.1 : ℝ) + 1) * d) ×ˢ Ico ((T.2 : ℝ) * d) (((T.2 : ℝ) + 1) * d)

/-- Depth-`K` subsquare `Q_{T,a}` inside tile `T` in `U⁻¹`-coords. -/
def r15SubSqSet (a₀ D_band : ℝ) (K : ℕ) (T : ℤ × ℤ) (a : Fin (2 ^ K) × Fin (2 ^ K)) : Set (ℝ × ℝ) :=
  let d := r15TileScale a₀ D_band
  let h : ℝ := d / (2 : ℝ) ^ K
  Ico ((T.1 : ℝ) * d + (a.1.1 : ℝ) * h) ((T.1 : ℝ) * d + ((a.1.1 : ℝ) + 1) * h) ×ˢ
    Ico ((T.2 : ℝ) * d + (a.2.1 : ℝ) * h) ((T.2 : ℝ) * d + ((a.2.1 : ℝ) + 1) * h)

lemma volume_r15TileSet (a₀ D_band : ℝ) (T : ℤ × ℤ) :
    volume (r15TileSet a₀ D_band T) = ENNReal.ofReal ((r15TileScale a₀ D_band) ^ 2) := by
  have hd : 0 < r15TileScale a₀ D_band := r15TileScale_pos a₀ D_band
  unfold r15TileSet
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by linarith only [hd])]
  congr 1; ring

lemma volume_r15SubSqSet (a₀ D_band : ℝ) (K : ℕ) (T : ℤ × ℤ) (a : Fin (2 ^ K) × Fin (2 ^ K)) :
    volume (r15SubSqSet a₀ D_band K T a) =
      ENNReal.ofReal ((r15TileScale a₀ D_band) ^ 2 * (2 : ℝ) ^ (-(2 * K : ℤ))) := by
  have hd : 0 < r15TileScale a₀ D_band := r15TileScale_pos a₀ D_band
  have h2 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hh : 0 < r15TileScale a₀ D_band / (2 : ℝ) ^ K := div_pos hd h2
  unfold r15SubSqSet
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by linarith only [hh])]
  congr 1
  have hsub : ∀ (c r s : ℝ), (c + (r + 1) * s) - (c + r * s) = s := fun _ _ _ => by ring
  rw [hsub, hsub, zpow_neg, show (2 * (K : ℤ)) = ((2 * K : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, pow_mul]
  field_simp; rw [← pow_mul, ← pow_mul, mul_comm]

lemma r15ValleyUCoord_mem_r15TileSet {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β a₀ D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) :
    r15ValleyUCoord F k_s β D_band θ x ∈
      r15TileSet a₀ D_band (r15TileIdx F k_s β a₀ D_band θ x) := by
  have hd : 0 < r15TileScale a₀ D_band := r15TileScale_pos a₀ D_band
  have hm := r15TileUnitCoord_mem F k_s β a₀ D_band θ x
  dsimp only [r15TileUnitCoord, mem_prod, mem_Ico] at hm
  dsimp only [r15TileSet, mem_prod, mem_Ico]
  set u := r15ValleyUCoord F k_s β D_band θ x
  set T := r15TileIdx F k_s β a₀ D_band θ x
  set d := r15TileScale a₀ D_band
  have h1 : (T.1 : ℝ) * d ≤ u.1 ∧ u.1 < ((T.1 : ℝ) + 1) * d :=
    ⟨by have := mul_le_mul_of_nonneg_right hm.1.1 hd.le; rw [sub_mul, div_mul_cancel₀ _ hd.ne', zero_mul] at this; linarith,
     by have := mul_lt_mul_of_pos_right hm.1.2 hd; rw [sub_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this; linarith⟩
  have h2 : (T.2 : ℝ) * d ≤ u.2 ∧ u.2 < ((T.2 : ℝ) + 1) * d :=
    ⟨by have := mul_le_mul_of_nonneg_right hm.2.1 hd.le; rw [sub_mul, div_mul_cancel₀ _ hd.ne', zero_mul] at this; linarith,
     by have := mul_lt_mul_of_pos_right hm.2.2 hd; rw [sub_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this; linarith⟩
  exact ⟨h1, h2⟩

lemma r15ValleyUCoord_mem_r15SubSqSet {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s β a₀ D_band : ℝ) (θ : R15Tag)
    (K : ℕ) (x : LiftState Torus) :
    r15ValleyUCoord F k_s β D_band θ x ∈
      r15SubSqSet a₀ D_band K (r15TileIdx F k_s β a₀ D_band θ x)
        (dyadicSq K (r15TileUnitCoord F k_s β a₀ D_band θ x)) := by
  have hd : 0 < r15TileScale a₀ D_band := r15TileScale_pos a₀ D_band
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hm := r15TileUnitCoord_mem F k_s β a₀ D_band θ x
  rw [mem_prod, mem_Ico, mem_Ico] at hm
  set w := r15TileUnitCoord F k_s β a₀ D_band θ x
  set u := r15ValleyUCoord F k_s β D_band θ x
  set T := r15TileIdx F k_s β a₀ D_band θ x
  set d := r15TileScale a₀ D_band
  have hcell : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ((dyadicCell K r).1 : ℝ) ≤ r * (2 : ℝ) ^ K ∧ r * (2 : ℝ) ^ K < ((dyadicCell K r).1 : ℝ) + 1 := fun r hr0 hr1 => by
    have hfl_nn : 0 ≤ Int.floor ((2 : ℝ) ^ K * r) := Int.floor_nonneg.mpr (mul_nonneg h2K.le hr0)
    have hfl_lt_int : Int.floor ((2 : ℝ) ^ K * r) < ((2 ^ K : ℕ) : ℤ) :=
      Int.floor_lt.mpr (by push_cast; nlinarith only [hr1, h2K])
    have hfl_lt : (Int.floor ((2 : ℝ) ^ K * r)).toNat < 2 ^ K := by
      exact_mod_cast (show ((Int.floor ((2 : ℝ) ^ K * r)).toNat : ℤ) < ((2 ^ K : ℕ) : ℤ) by
        rw [Int.toNat_of_nonneg hfl_nn]; exact hfl_lt_int)
    have hval : ((dyadicCell K r).1 : ℝ) = (Int.floor ((2 : ℝ) ^ K * r) : ℝ) := by
      have hnat : (dyadicCell K r).1 = (Int.floor ((2 : ℝ) ^ K * r)).toNat := by
        unfold dyadicCell; dsimp only; omega
      rw [hnat, ← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
    rw [hval, mul_comm r ((2 : ℝ) ^ K)]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hc1 := hcell w.1 hm.1.1 hm.1.2
  have hc2 := hcell w.2 hm.2.1 hm.2.2
  have hd_ne : r15TileScale a₀ D_band ≠ 0 := hd.ne'
  have hu1 : u.1 = (T.1 : ℝ) * d + w.1 * d := by
    dsimp only [w, u, T, d, r15TileUnitCoord]; field_simp [hd_ne]; ring
  have hu2 : u.2 = (T.2 : ℝ) * d + w.2 * d := by
    dsimp only [w, u, T, d, r15TileUnitCoord]; field_simp [hd_ne]; ring
  have hsc : ∀ (a_nat : ℕ) (r : ℝ),
      (a_nat : ℝ) ≤ r * (2 : ℝ) ^ K → r * (2 : ℝ) ^ K < (a_nat : ℝ) + 1 →
      (a_nat : ℝ) * (d / (2 : ℝ) ^ K) ≤ r * d ∧ r * d < ((a_nat : ℝ) + 1) * (d / (2 : ℝ) ^ K) := fun a_nat r h1 h2 => by
    have hh : 0 < d / (2 : ℝ) ^ K := div_pos hd h2K
    have hm1 := mul_le_mul_of_nonneg_right h1 hh.le
    have hm2 := mul_lt_mul_of_pos_right h2 hh
    have heq : r * (2 : ℝ) ^ K * (d / (2 : ℝ) ^ K) = r * d := by field_simp [h2K.ne']
    rw [heq] at hm1 hm2
    exact ⟨hm1, hm2⟩
  have hb1 := hsc (dyadicCell K w.1).1 w.1 hc1.1 hc1.2
  have hb2 := hsc (dyadicCell K w.2).1 w.2 hc2.1 hc2.2
  dsimp only [r15SubSqSet, dyadicSq]
  rw [mem_prod, mem_Ico, mem_Ico]
  exact ⟨⟨by rw [show (r15ValleyUCoord F k_s β D_band θ x).1 = u.1 from rfl, hu1]; linarith only [hb1.1],
          by rw [show (r15ValleyUCoord F k_s β D_band θ x).1 = u.1 from rfl, hu1]; linarith only [hb1.2]⟩,
         ⟨by rw [show (r15ValleyUCoord F k_s β D_band θ x).2 = u.2 from rfl, hu2]; linarith only [hb2.1],
          by rw [show (r15ValleyUCoord F k_s β D_band θ x).2 = u.2 from rfl, hu2]; linarith only [hb2.2]⟩⟩

/-- Physical valley-coordinate area domination: directly `signedAxisCoord F k_s 3 = r15ValleyPhysCoord F k_s`. -/
lemma map_r15ValleyPhysCoord_le_sheetRectMeas {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    {μ : Measure (LiftState Torus)} (hμ_le : μ ≤ SL.ν) (sh : Bool) :
    Measure.map (r15ValleyPhysCoord F k_s) (μ.restrict { x | (F.sec k_s).sheet (x.1 0) = sh }) ≤
      sheetRectMeas SD 3 := by
  have heq : r15ValleyPhysCoord F k_s = fun x => signedAxisCoord F k_s 3 (x.1 0) := by
    funext x
    simp [r15ValleyPhysCoord, signedAxisCoord, unitSectorSign, sheetActiveCoord, sheetTransCoord]
  rw [heq]
  exact map_signedAxisCoord_le_sheetRectMeas SD SL hμ_le sh 3

/-- `LinearMap.det` of `(matCLM U).toLinearMap` on `ℝ × ℝ` equals `U.det`. -/
lemma linearMap_det_matCLM (U : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (matCLM U).toLinearMap = U.det := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
  rw [← LinearMap.det_conj (matCLM U).toLinearMap e]
  have hconj : e.toLinearMap.comp ((matCLM U).toLinearMap.comp e.symm.toLinearMap) = Matrix.toLin' U := by
    ext v i
    fin_cases i <;>
      simp [e, LinearMap.comp_apply, matCLM_apply, matApp,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hconj, LinearMap.det_toLin']

/-- Planar Lebesgue measure scales by `|U.det|` under `matApp U`. -/
lemma volume_matApp_image (U : Matrix (Fin 2) (Fin 2) ℝ) (S : Set (ℝ × ℝ)) :
    volume (matApp U '' S) = ENNReal.ofReal |U.det| * volume S := by
  have heq : matApp U '' S = (matCLM U).toLinearMap '' S := rfl
  rw [heq, Measure.addHaar_image_linearMap (μ := volume) (matCLM U).toLinearMap S,
    linearMap_det_matCLM]

/-! ## 2. Explicit Active Tile Finset & Exact Area-Cancellation Bound (`R15` L169–176) -/

/-- Explicit finite bounding box of tile indices containing every tile that meets the physical chart. -/
def r15TileBoxFinset {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (a₀ D_band : ℝ) : Finset (ℤ × ℤ) :=
  let R_int : ℤ := sheetEnergyIntRad SD
  let d := r15TileScale a₀ D_band
  let B_tile : ℤ := Int.ceil (Real.exp ((1 / 10000 : ℝ) * D_band) * ((R_int : ℝ) + 2) / d) + 2
  Finset.Icc (-B_tile) B_tile ×ˢ Finset.Icc (-B_tile) B_tile

/-- Active tile finset `𝒯_act`: tiles in `r15TileBoxFinset` whose `matApp U`-image intersects the
physical chart rectangle `[0, 1) × [-R_int, R_int]`. -/
def r15ActiveTileFinset {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (β a₀ D_band : ℝ) (θ : R15Tag) : Finset (ℤ × ℤ) := by
  classical
  let R_int : ℤ := sheetEnergyIntRad SD
  let U := r15TagU β D_band θ
  exact (r15TileBoxFinset SD a₀ D_band).filter fun T =>
    ∃ u ∈ r15TileSet a₀ D_band T,
      (matApp U u).1 ∈ Ico (0 : ℝ) 1 ∧ |(matApp U u).2| ≤ (R_int : ℝ)

/-- Every `x ∈ R15ValleySelection` at `(D_band, θ)` lands in `r15ActiveTileFinset`, and the active
tile count satisfies the exact product cancellation `𝒯_act.card * (sheetAreaCoeff SD * |U.det| * d_tile^2) ≤ 4`. -/
lemma r15ActiveTileFinset_spec {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D) {B_torus GoodDisk : Set Torus}
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000) (ha₀_lo : 1 / 128 ≤ a₀)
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
    (hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band)
    {θ : R15Tag}
    (hθ_hit : ∃ x₀ ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β,
      dyadicBand (valleySmallerRise (SL.H x₀) x₀.2.2).toReal = D_band ∧ r15TagOf SL β x₀ = θ) :
    let 𝒯 := r15ActiveTileFinset SD β a₀ D_band θ
    let U := r15TagU β D_band θ
    let d := r15TileScale a₀ D_band
    (∀ x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β,
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band →
      r15TagOf SL β x = θ →
      r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯) ∧
    0 < |U.det| ∧
    (𝒯.card : ℝ) * (sheetAreaCoeff SD * |U.det| * d ^ 2) ≤ 4 := by
  classical
  intro 𝒯 U d
  obtain ⟨x₀, hx₀, hDb₀, hθ₀⟩ := hθ_hit
  have hfr := r15Tag_frame_U_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hW1 hGD htri_all
    hx₀ (hDb₀.symm ▸ hDb_frame)
  rw [hDb₀, hθ₀] at hfr
  dsimp only at hfr
  obtain ⟨hUdet_lo, hUinvU, hUUinv, _, _, hU_op, hUi_op, _, hUi_exp, _, _, _⟩ := hfr
  have hd_pos : 0 < d := r15TileScale_pos a₀ D_band
  have hUdet_pos : 0 < |U.det| := lt_of_lt_of_le (by positivity) hUdet_lo
  set R_int : ℤ := sheetEnergyIntRad SD
  have hRw_nn : 0 ≤ C / h_mult k_s + M₀ := add_nonneg (div_nonneg SD.hC_pos.le SD.hh_pos.le) SD.hM₀_nn
  have hR_ge : C / h_mult k_s + M₀ ≤ (R_int : ℝ) := Int.le_ceil _
  have hR_lt : (R_int : ℝ) < C / h_mult k_s + M₀ + 1 := Int.ceil_lt_add_one _
  have hR_nn : (0 : ℝ) ≤ (R_int : ℝ) := hRw_nn.trans hR_ge
  -- 1. Membership in `𝒯` for every `x ∈ R15ValleySelection` at `(D_band, θ)`
  have hmem : ∀ x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β,
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band →
      r15TagOf SL β x = θ →
      r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 := fun x hx _ _ => by
    have hcons := isConsistentSectionOrbit_of_lowerPair SL hx.1.2.2.2.2.2.2.1.2.2.2.2.1
    have hgood0 : x.1 0 ∈ F.goodCarrier k_s := (hcons.2 0).1
    have hE_lt : |(F.sec k_s).energy (x.1 0)| < C / h_mult k_s + M₀ := (SD.emb_good (x.1 0) hgood0).1
    have hph_mem : F.phaseLift k_s (x.1 0) ∈ Ico (0 : ℝ) 1 := F.phaseLift_mem k_s (x.1 0)
    set p := r15ValleyPhysCoord F k_s x
    set u := r15ValleyUCoord F k_s β D_band θ x
    have hUu : matApp U u = p := by
      dsimp only [u, r15ValleyUCoord]
      rw [show matApp U (matApp (r15TagUInv β D_band θ) p) = matApp (U * r15TagUInv β D_band θ) p from
        (sl2MatApp_mul U (r15TagUInv β D_band θ) p).symm, hUUinv]
      ext <;> simp [matApp]
    have hp_norm : norm2 p ≤ (R_int : ℝ) + 2 := by
      have hp1_mem : p.1 ∈ Ico (0 : ℝ) 1 := hph_mem
      have hp1 : |p.1| ≤ 1 := abs_le.mpr ⟨by linarith only [hp1_mem.1], hp1_mem.2.le⟩
      have hp2 : |p.2| ≤ (R_int : ℝ) := hE_lt.le.trans hR_ge
      have hsq : normSq2 p ≤ ((R_int : ℝ) + 2) ^ 2 := by
        unfold normSq2
        have h1s : p.1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hp1, abs_nonneg p.1]
        have h2s : p.2 ^ 2 ≤ (R_int : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hp2, abs_nonneg p.2]
        nlinarith only [h1s, h2s, hR_nn]
      unfold norm2; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith only [hR_nn]))
    have hu_norm : norm2 u ≤ Real.exp ((1 / 10000 : ℝ) * D_band) * ((R_int : ℝ) + 2) := by
      calc norm2 u = norm2 (matApp (r15TagUInv β D_band θ) p) := rfl
        _ ≤ eucOpNorm (r15TagUInv β D_band θ) * norm2 p := norm2_matApp_le_eucOpNorm _ _
        _ ≤ Real.exp ((1 / 10000 : ℝ) * D_band) * ((R_int : ℝ) + 2) :=
            mul_le_mul (hUi_op.trans hUi_exp) hp_norm (norm2_nonneg' _) (Real.exp_pos _).le
    have hcoord_le : ∀ r : ℝ, |r| ≤ Real.exp ((1 / 10000 : ℝ) * D_band) * ((R_int : ℝ) + 2) →
        Int.floor (r / d) ∈ Finset.Icc
          (-(Int.ceil (Real.exp ((1 / 10000 : ℝ) * D_band) * ((R_int : ℝ) + 2) / d) + 2))
          (Int.ceil (Real.exp ((1 / 10000 : ℝ) * D_band) * ((R_int : ℝ) + 2) / d) + 2) := fun r hr => by
      set B_r := Real.exp ((1 / 10000 : ℝ) * D_band) * ((R_int : ℝ) + 2) / d
      have hrd : |r / d| ≤ B_r := by rw [abs_div, abs_of_pos hd_pos]; exact div_le_div_of_nonneg_right hr hd_pos.le
      have hce : B_r ≤ (Int.ceil B_r : ℝ) := Int.le_ceil _
      rw [Finset.mem_Icc]
      refine ⟨by exact_mod_cast (show (-(Int.ceil B_r + 2) : ℝ) ≤ (Int.floor (r / d) : ℝ) by
                have := Int.sub_one_lt_floor (r / d); have := (abs_le.mp hrd).1; linarith),
              by exact_mod_cast (show (Int.floor (r / d) : ℝ) ≤ ((Int.ceil B_r + 2 : ℤ) : ℝ) by
                have := Int.floor_le (r / d); have := (abs_le.mp hrd).2; push_cast; linarith)⟩
    have hu1 : |u.1| ≤ Real.exp ((1 / 10000 : ℝ) * D_band) * ((R_int : ℝ) + 2) :=
      le_trans (by simpa [Real.norm_eq_abs] using (norm_fst_le u).trans (norm_le_norm2' u)) hu_norm
    have hu2 : |u.2| ≤ Real.exp ((1 / 10000 : ℝ) * D_band) * ((R_int : ℝ) + 2) :=
      le_trans (by simpa [Real.norm_eq_abs] using (norm_snd_le u).trans (norm_le_norm2' u)) hu_norm
    unfold 𝒯 r15ActiveTileFinset
    rw [Finset.mem_filter]
    refine ⟨?_, u, r15ValleyUCoord_mem_r15TileSet F k_s β a₀ D_band θ x, ?_, ?_⟩
    · unfold r15TileBoxFinset r15TileIdx; rw [Finset.mem_product]
      exact ⟨hcoord_le u.1 hu1, hcoord_le u.2 hu2⟩
    · rw [hUu]; exact hph_mem
    · rw [hUu]; exact hE_lt.le.trans hR_ge
  -- 2. Disjoint tile images inside `[-1, 2] × [-R_int - 1, R_int + 1]`
  have hUd_lt : (6 * C_T * (2 + D_band) ^ C_T) * d < 1 / 128 :=
    r15_Unorm_mul_dTile_lt hCT2 hβ_pos hβ_small ha₀_lo hDb_frame
  let BigBox : Set (ℝ × ℝ) := Icc (-1 : ℝ) 2 ×ˢ Icc (-(R_int : ℝ) - 1) ((R_int : ℝ) + 1)
  have hsub_box : ∀ T ∈ 𝒯, matApp U '' r15TileSet a₀ D_band T ⊆ BigBox := fun T hT p hp => by
    rcases hp with ⟨u, hu, rfl⟩
    obtain ⟨u₀, hu₀, hUu₀_1, hUu₀_2⟩ := (Finset.mem_filter.mp hT).2
    have hdiff_norm : norm2 (u - u₀) ≤ 2 * d := by
      have h1 : |u.1 - u₀.1| ≤ d := by
        dsimp only [r15TileSet, mem_prod, mem_Ico] at hu hu₀
        exact abs_le.mpr ⟨by linarith [hu.1.1, hu₀.1.2], by linarith [hu.1.2, hu₀.1.1]⟩
      have h2 : |u.2 - u₀.2| ≤ d := by
        dsimp only [r15TileSet, mem_prod, mem_Ico] at hu hu₀
        exact abs_le.mpr ⟨by linarith [hu.2.1, hu₀.2.2], by linarith [hu.2.2, hu₀.2.1]⟩
      have hsq : normSq2 (u - u₀) ≤ (2 * d) ^ 2 := by
        unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
        have h1s : (u.1 - u₀.1) ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u.1 - u₀.1)]
        have h2s : (u.2 - u₀.2) ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u.2 - u₀.2)]
        nlinarith only [h1s, h2s, hd_pos]
      unfold norm2; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hUdiff : norm2 (matApp U u - matApp U u₀) ≤ 1 := by
      have hlin : matApp U u - matApp U u₀ = matApp U (u - u₀) := by ext <;> simp [matApp] <;> ring
      rw [hlin]
      calc norm2 (matApp U (u - u₀)) ≤ eucOpNorm U * norm2 (u - u₀) := norm2_matApp_le_eucOpNorm _ _
        _ ≤ (6 * C_T * (2 + D_band) ^ C_T) * (2 * d) :=
            mul_le_mul hU_op hdiff_norm (norm2_nonneg' _) (by positivity)
        _ ≤ 1 := by linarith only [hUd_lt]
    have hd1 : |(matApp U u).1 - (matApp U u₀).1| ≤ 1 :=
      le_trans (by simpa [Real.norm_eq_abs] using (norm_fst_le (matApp U u - matApp U u₀)).trans (norm_le_norm2' _)) hUdiff
    have hd2 : |(matApp U u).2 - (matApp U u₀).2| ≤ 1 :=
      le_trans (by simpa [Real.norm_eq_abs] using (norm_snd_le (matApp U u - matApp U u₀)).trans (norm_le_norm2' _)) hUdiff
    exact ⟨⟨by linarith [(abs_le.mp hd1).1, hUu₀_1.1], by linarith [(abs_le.mp hd1).2, hUu₀_1.2]⟩,
      ⟨by linarith [(abs_le.mp hd2).1, (abs_le.mp hUu₀_2).1],
       by linarith [(abs_le.mp hd2).2, (abs_le.mp hUu₀_2).2]⟩⟩
  have hU_inj : Function.Injective (matApp U) := fun u₁ u₂ h => by
    have h1 := congrArg (matApp (r15TagUInv β D_band θ)) h
    rw [show matApp (r15TagUInv β D_band θ) (matApp U u₁) = matApp (r15TagUInv β D_band θ * U) u₁ from
          (sl2MatApp_mul _ _ _).symm,
        show matApp (r15TagUInv β D_band θ) (matApp U u₂) = matApp (r15TagUInv β D_band θ * U) u₂ from
          (sl2MatApp_mul _ _ _).symm, hUinvU] at h1
    simpa [matApp] using h1
  have htile_disj : ∀ T₁ T₂ : ℤ × ℤ, T₁ ≠ T₂ →
      Disjoint (matApp U '' r15TileSet a₀ D_band T₁) (matApp U '' r15TileSet a₀ D_band T₂) := fun T₁ T₂ hne => by
    refine disjoint_left.mpr fun p hp1 hp2 => ?_
    rcases hp1 with ⟨u₁, hu₁, rfl⟩; rcases hp2 with ⟨u₂, hu₂, heq⟩
    have hu_eq : u₁ = u₂ := hU_inj heq.symm
    subst hu_eq
    have hfl : ∀ T : ℤ × ℤ, u₁ ∈ r15TileSet a₀ D_band T →
        Int.floor (u₁.1 / d) = T.1 ∧ Int.floor (u₁.2 / d) = T.2 := fun T hT => by
      dsimp only [r15TileSet, mem_prod, mem_Ico] at hT
      exact ⟨Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hd_pos).mpr hT.1.1, (div_lt_iff₀ hd_pos).mpr hT.1.2⟩,
             Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hd_pos).mpr hT.2.1, (div_lt_iff₀ hd_pos).mpr hT.2.2⟩⟩
    have h1 := hfl T₁ hu₁; have h2 := hfl T₂ hu₂
    exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hvol_sum : ENNReal.ofReal ((𝒯.card : ℝ) * (|U.det| * d ^ 2)) ≤
      ENNReal.ofReal (6 * ((R_int : ℝ) + 1)) := by
    have hmeas_im : ∀ T : ℤ × ℤ, MeasurableSet (matApp U '' r15TileSet a₀ D_band T) := fun T => by
      have hpre : matApp U '' r15TileSet a₀ D_band T = matApp (r15TagUInv β D_band θ) ⁻¹' r15TileSet a₀ D_band T := by
        ext p; constructor
        · rintro ⟨u, hu, rfl⟩
          rw [mem_preimage, show matApp (r15TagUInv β D_band θ) (matApp U u) = matApp (r15TagUInv β D_band θ * U) u from
            (sl2MatApp_mul _ _ _).symm, hUinvU]
          simpa [matApp] using hu
        · intro hp
          refine ⟨matApp (r15TagUInv β D_band θ) p, hp, ?_⟩
          rw [show matApp U (matApp (r15TagUInv β D_band θ) p) = matApp (U * r15TagUInv β D_band θ) p from
            (sl2MatApp_mul _ _ _).symm, hUUinv]
          simp [matApp]
      rw [hpre]
      exact (matCLM (r15TagUInv β D_band θ)).continuous.measurable (measurableSet_Ico.prod measurableSet_Ico)
    have hvol_each : ∀ T ∈ 𝒯, volume (matApp U '' r15TileSet a₀ D_band T) = ENNReal.ofReal (|U.det| * d ^ 2) := fun T _ => by
      rw [volume_matApp_image, volume_r15TileSet, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have hvol_box : volume BigBox = ENNReal.ofReal (6 * ((R_int : ℝ) + 1)) := by
      dsimp only [BigBox]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    calc ENNReal.ofReal ((𝒯.card : ℝ) * (|U.det| * d ^ 2))
        = ∑ T ∈ 𝒯, volume (matApp U '' r15TileSet a₀ D_band T) := by
            rw [Finset.sum_congr rfl hvol_each, Finset.sum_const, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = volume (⋃ T ∈ 𝒯, matApp U '' r15TileSet a₀ D_band T) := by
            rw [measure_biUnion_finset (fun T₁ _ T₂ _ hne => htile_disj T₁ T₂ hne) (fun T _ => hmeas_im T)]
      _ ≤ volume BigBox := measure_mono (iUnion₂_subset hsub_box)
      _ = ENNReal.ofReal (6 * ((R_int : ℝ) + 1)) := hvol_box
  have hcard_le : (𝒯.card : ℝ) * (|U.det| * d ^ 2) ≤ 6 * ((R_int : ℝ) + 1) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_sum
  -- 3. Exact cancellation `sheetAreaCoeff SD * 6 * (R_int + 1) ≤ 4`
  have hc := sheetAreaCoeff_bounds SD
  have hsmall : M₀ + 2 ≤ C / (12 * h_mult k_s) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) SD.hh_pos)]
    linarith [SD.hh_small_chart]
  have hprod_le : sheetAreaCoeff SD * (6 * ((R_int : ℝ) + 1)) ≤ 4 := by
    have h1 : sheetAreaCoeff SD * ((R_int : ℝ) + 1) ≤ 13 / 24 := by
      calc sheetAreaCoeff SD * ((R_int : ℝ) + 1)
          ≤ (h_mult k_s / (2 * C)) * (C / h_mult k_s + C / (12 * h_mult k_s)) :=
            mul_le_mul hc.2 (by linarith only [hR_lt, hsmall]) (by linarith only [hR_nn])
              (div_nonneg SD.hh_pos.le (by linarith [SD.hC_pos]))
        _ = 13 / 24 := by have := SD.hC_pos; have := SD.hh_pos; field_simp; ring
    linarith only [h1]
  refine ⟨hmem, hUdet_pos, ?_⟩
  calc (𝒯.card : ℝ) * (sheetAreaCoeff SD * |U.det| * d ^ 2)
      = sheetAreaCoeff SD * ((𝒯.card : ℝ) * (|U.det| * d ^ 2)) := by
          rw [mul_assoc (sheetAreaCoeff SD), mul_left_comm (𝒯.card : ℝ)]
    _ ≤ sheetAreaCoeff SD * (6 * ((R_int : ℝ) + 1)) := mul_le_mul_of_nonneg_left hcard_le hc.1.le
    _ ≤ 4 := hprod_le

/-! ## 3. Per-Tag & Weighted `(T, A_K)` Entropy Deficiency Bounds (`R15` L173–180) -/

/-- **Per-tag `(T, A_K)` entropy deficiency (`R15` L173–176)**:
for every active tag `θ` (`SL.ν S_{D,J,θ} > 0`), with `μ_{D,θ} = (SL.ν S_{D,J,θ})⁻¹ • SL.ν.restrict S_{D,J,θ}`,
`2 K log 2 - H_{μ_{D,θ}}(A_K | T) ≤ log (4 / m_{D,θ})`. -/
theorem r15_tag_AK_deficiency_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D) {B_torus GoodDisk : Set Torus}
    (hBm : MeasurableSet B_torus) (hGDm : MeasurableSet GoodDisk)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000) (ha₀_lo : 1 / 128 ≤ a₀)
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
    (hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band)
    (J : ℕ) (θ : R15Tag)
    (hpos : 0 < SL.ν (r15TagSlice SL β
      (R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β) D_band J θ)) :
    let Sel := R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β
    let S_θ := r15TagSlice SL β Sel D_band J θ
    let μ_θ := (SL.ν S_θ)⁻¹ • (SL.ν.restrict S_θ)
    let K := r15TileDepth D_band
    let 𝒯 := r15ActiveTileFinset SD β a₀ D_band θ
    ∀ (t₀ : { t : ℤ × ℤ // t ∈ 𝒯 }),
      let T_map : LiftState Torus → { t : ℤ × ℤ // t ∈ 𝒯 } := fun x =>
        if h : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 then ⟨r15TileIdx F k_s β a₀ D_band θ x, h⟩ else t₀
      let A_map : LiftState Torus → Fin (2 ^ K) × Fin (2 ^ K) := fun x =>
        dyadicSq K (r15TileUnitCoord F k_s β a₀ D_band θ x)
      2 * (K : ℝ) * Real.log 2 - condFinEnt (μ_θ.map (fun x => (T_map x, A_map x))) ≤
        Real.log (4 / (SL.ν S_θ).toReal) := by
  classical
  intro Sel S_θ μ_θ K 𝒯 t₀ T_map A_map
  have := SL.isProb
  have hSel_m : MeasurableSet Sel := measurableSet_r15ValleySelection SD SL hBm hGDm C_B C₃ C₄ m₀ a_ref d_shape ρ β
  have _hSθ_m : MeasurableSet S_θ := measurableSet_r15TagSlice SL β hSel_m D_band J θ
  change 0 < SL.ν S_θ at hpos
  have hSθ_ne : S_θ.Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; rw [hem, measure_empty] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨x₀, hx₀⟩ := hSθ_ne
  have hspec := r15ActiveTileFinset_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small ha₀_lo hW1 hGD htri_all hDb_frame
    ⟨x₀, hx₀.1.1, hx₀.1.2.1, hx₀.2⟩
  dsimp only at hspec
  obtain ⟨hT_mem, hUdet_pos, hcard_prod_le⟩ := hspec
  have hSθ_lt : SL.ν S_θ < ⊤ := measure_lt_top _ _
  have hmθ_pos : 0 < (SL.ν S_θ).toReal := ENNReal.toReal_pos hpos.ne' hSθ_lt.ne
  have hμθ_prob : IsProbabilityMeasure μ_θ :=
    ⟨by dsimp only [μ_θ]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hpos.ne' hSθ_lt.ne⟩
  have hT_meas : Measurable T_map := by
    have hm_idx := measurable_r15TileIdx F k_s β a₀ D_band θ
    let g : ℤ × ℤ → { t : ℤ × ℤ // t ∈ 𝒯 } := fun T => if h : T ∈ 𝒯 then ⟨T, h⟩ else t₀
    exact (measurable_of_countable g).comp hm_idx
  have hA_meas : Measurable A_map :=
    ((measurable_dyadicCell K).comp (measurable_r15TileUnitCoord F k_s β a₀ D_band θ).fst).prodMk
      ((measurable_dyadicCell K).comp (measurable_r15TileUnitCoord F k_s β a₀ D_band θ).snd)
  set U := r15TagU β D_band θ
  set d := r15TileScale a₀ D_band
  have hd_pos : 0 < d := r15TileScale_pos a₀ D_band
  have hc_pos : 0 < sheetAreaCoeff SD := (sheetAreaCoeff_bounds SD).1
  set c_atom : ℝ := sheetAreaCoeff SD * |U.det| * d ^ 2
  have hc_atom_pos : 0 < c_atom := by positivity
  -- 1. Atom upper bound on `(T_map, A_map)` under `μ_θ`: every atom has mass `≤ c_atom * 2^{-2K} / m_θ`
  have hfr := r15Tag_frame_U_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hW1 hGD htri_all
    hx₀.1.1 (hx₀.1.2.1.symm ▸ hDb_frame)
  rw [hx₀.1.2.1, hx₀.2] at hfr; dsimp only at hfr
  have hUUinv : U * r15TagUInv β D_band θ = 1 := hfr.2.2.1
  have hatom_le : ∀ p : { t : ℤ × ℤ // t ∈ 𝒯 } × (Fin (2 ^ K) × Fin (2 ^ K)),
      ((μ_θ.map (fun x => (T_map x, A_map x))) {p}).toReal ≤
        c_atom * (2 : ℝ) ^ (-(2 * K : ℤ)) / (SL.ν S_θ).toReal := fun ⟨T_sub, a⟩ => by
    rw [Measure.map_apply (hT_meas.prodMk hA_meas) (measurableSet_singleton _)]
    dsimp only [μ_θ]
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply ((hT_meas.prodMk hA_meas) (measurableSet_singleton _))]
    have hpre_sub : (fun x => (T_map x, A_map x)) ⁻¹' {(T_sub, a)} ∩ S_θ ⊆
        (r15ValleyPhysCoord F k_s ⁻¹' (matApp U '' r15SubSqSet a₀ D_band K T_sub.1 a)) ∩
          { x | (F.sec k_s).sheet (x.1 0) = θ.sh_z } := by
      intro x ⟨hpair, hxS⟩
      have hTx_in : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 := hT_mem x hxS.1.1 hxS.1.2.1 hxS.2
      have hTeq : r15TileIdx F k_s β a₀ D_band θ x = T_sub.1 := by
        have h1 : T_map x = T_sub := congrArg Prod.fst hpair
        dsimp only [T_map] at h1; simp only [hTx_in, ↓reduceDIte] at h1
        exact congrArg Subtype.val h1
      have hAeq : dyadicSq K (r15TileUnitCoord F k_s β a₀ D_band θ x) = a := congrArg Prod.snd hpair
      have hu_in : r15ValleyUCoord F k_s β D_band θ x ∈ r15SubSqSet a₀ D_band K T_sub.1 a := by
        rw [← hTeq, ← hAeq]; exact r15ValleyUCoord_mem_r15SubSqSet F k_s β a₀ D_band θ K x
      have hUu : matApp U (r15ValleyUCoord F k_s β D_band θ x) = r15ValleyPhysCoord F k_s x := by
        dsimp only [r15ValleyUCoord]
        rw [show matApp U (matApp (r15TagUInv β D_band θ) _) = matApp (U * r15TagUInv β D_band θ) _ from
          (sl2MatApp_mul _ _ _).symm, hUUinv]
        ext <;> simp [matApp]
      have hsh : (F.sec k_s).sheet (x.1 0) = θ.sh_z := congrArg R15Tag.sh_z hxS.2
      exact ⟨⟨r15ValleyUCoord F k_s β D_band θ x, hu_in, hUu⟩, hsh⟩
    have hmeas_im : MeasurableSet (matApp U '' r15SubSqSet a₀ D_band K T_sub.1 a) := by
      have hpre : matApp U '' r15SubSqSet a₀ D_band K T_sub.1 a =
          matApp (r15TagUInv β D_band θ) ⁻¹' r15SubSqSet a₀ D_band K T_sub.1 a := by
        ext q; constructor
        · rintro ⟨u, hu, rfl⟩
          rw [mem_preimage, show matApp (r15TagUInv β D_band θ) (matApp U u) = matApp (r15TagUInv β D_band θ * U) u from
            (sl2MatApp_mul _ _ _).symm, hfr.2.1]
          simpa [matApp] using hu
        · intro hq
          refine ⟨matApp (r15TagUInv β D_band θ) q, hq, ?_⟩
          rw [show matApp U (matApp (r15TagUInv β D_band θ) q) = matApp (U * r15TagUInv β D_band θ) q from
            (sl2MatApp_mul _ _ _).symm, hUUinv]
          simp [matApp]
      rw [hpre]
      exact (matCLM (r15TagUInv β D_band θ)).continuous.measurable (measurableSet_Ico.prod measurableSet_Ico)
    have hν_le : SL.ν ((fun x => (T_map x, A_map x)) ⁻¹' {(T_sub, a)} ∩ S_θ) ≤
        ENNReal.ofReal (c_atom * (2 : ℝ) ^ (-(2 * K : ℤ))) := by
      have hdom := Measure.le_iff.mp (map_r15ValleyPhysCoord_le_sheetRectMeas SD SL le_rfl θ.sh_z) _ hmeas_im
      rw [Measure.map_apply (measurable_r15ValleyPhysCoord F k_s) hmeas_im,
        Measure.restrict_apply ((measurable_r15ValleyPhysCoord F k_s) hmeas_im)] at hdom
      have hrect_le : sheetRectMeas SD 3 (matApp U '' r15SubSqSet a₀ D_band K T_sub.1 a) ≤
          ENNReal.ofReal (sheetAreaCoeff SD) * volume (matApp U '' r15SubSqSet a₀ D_band K T_sub.1 a) := by
        unfold sheetRectMeas rectAreaMeas
        rw [Measure.smul_apply, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [Measure.volume_eq_prod]
        exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self _
      calc SL.ν ((fun x => (T_map x, A_map x)) ⁻¹' {(T_sub, a)} ∩ S_θ)
          ≤ SL.ν (r15ValleyPhysCoord F k_s ⁻¹' (matApp U '' r15SubSqSet a₀ D_band K T_sub.1 a) ∩
              { x | (F.sec k_s).sheet (x.1 0) = θ.sh_z }) := measure_mono hpre_sub
        _ ≤ sheetRectMeas SD 3 (matApp U '' r15SubSqSet a₀ D_band K T_sub.1 a) := hdom
        _ ≤ ENNReal.ofReal (sheetAreaCoeff SD) * volume (matApp U '' r15SubSqSet a₀ D_band K T_sub.1 a) := hrect_le
        _ = ENNReal.ofReal (c_atom * (2 : ℝ) ^ (-(2 * K : ℤ))) := by
            rw [volume_matApp_image, volume_r15SubSqSet, ← ENNReal.ofReal_mul (abs_nonneg _),
              ← ENNReal.ofReal_mul hc_pos.le]
            congr 1; dsimp only [c_atom]; ring
    have hmul_le : (SL.ν S_θ)⁻¹ * SL.ν ((fun x => (T_map x, A_map x)) ⁻¹' {(T_sub, a)} ∩ S_θ) ≤
        ENNReal.ofReal (c_atom * (2 : ℝ) ^ (-(2 * K : ℤ)) / (SL.ν S_θ).toReal) := by
      have hinv : (SL.ν S_θ)⁻¹ = ENNReal.ofReal ((SL.ν S_θ).toReal)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hmθ_pos, ENNReal.ofReal_toReal hSθ_lt.ne]
      calc (SL.ν S_θ)⁻¹ * SL.ν ((fun x => (T_map x, A_map x)) ⁻¹' {(T_sub, a)} ∩ S_θ)
          ≤ ENNReal.ofReal ((SL.ν S_θ).toReal)⁻¹ * ENNReal.ofReal (c_atom * (2 : ℝ) ^ (-(2 * K : ℤ))) := by
            rw [hinv]; exact mul_le_mul_of_nonneg_left hν_le zero_le
        _ = ENNReal.ofReal (c_atom * (2 : ℝ) ^ (-(2 * K : ℤ)) / (SL.ν S_θ).toReal) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hmθ_pos.le), inv_mul_eq_div]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_le).trans_eq (ENNReal.toReal_ofReal (by positivity))
  -- 2. Apply `finEnt_ge_neg_log_of_atom_le`, `finEnt_le_log_card`, and `finEnt_prod_eq_add_condFinEnt`!
  have hP_TA : IsProbabilityMeasure (μ_θ.map (fun x => (T_map x, A_map x))) :=
    ⟨by rw [Measure.map_apply (hT_meas.prodMk hA_meas) MeasurableSet.univ]; exact measure_univ⟩
  have hP_T : IsProbabilityMeasure ((μ_θ.map (fun x => (T_map x, A_map x))).fst) := inferInstance
  have hH_TA_ge : -Real.log (c_atom * (2 : ℝ) ^ (-(2 * K : ℤ)) / (SL.ν S_θ).toReal) ≤
      finEnt (μ_θ.map (fun x => (T_map x, A_map x))) :=
    finEnt_ge_neg_log_of_atom_le _ (by positivity) hatom_le
  have : Nonempty { t : ℤ × ℤ // t ∈ 𝒯 } := ⟨t₀⟩
  have hH_T_le : finEnt ((μ_θ.map (fun x => (T_map x, A_map x))).fst) ≤ Real.log (𝒯.card : ℝ) := by
    have h1 := finEnt_le_log_card ((μ_θ.map (fun x => (T_map x, A_map x))).fst)
    rwa [Fintype.card_coe] at h1
  have hcard_pos : 0 < (𝒯.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t₀.1, t₀.2⟩)
  have hlog_card_le : Real.log (𝒯.card : ℝ) ≤ Real.log (4 / c_atom) := by
    refine Real.log_le_log hcard_pos ?_
    rw [le_div_iff₀ hc_atom_pos]; exact hcard_prod_le
  have hlog_cancel : -Real.log (c_atom * (2 : ℝ) ^ (-(2 * K : ℤ)) / (SL.ν S_θ).toReal) -
      Real.log (4 / c_atom) = 2 * (K : ℝ) * Real.log 2 - Real.log (4 / (SL.ν S_θ).toReal) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * K : ℤ)) := by positivity
    rw [Real.log_div (by positivity) hmθ_pos.ne', Real.log_mul hc_atom_pos.ne' h2pos.ne',
      Real.log_zpow, Real.log_div (by norm_num) hc_atom_pos.ne', Real.log_div (by norm_num) hmθ_pos.ne']
    push_cast; ring
  have hchain := finEnt_prod_eq_add_condFinEnt (μ_θ.map (fun x => (T_map x, A_map x)))
  linarith only [hH_TA_ge, hH_T_le, hlog_card_le, hlog_cancel, hchain]

/-- Elementary convex log bound: `m * log (4 / m) ≤ m * log D + 4 / (e * D)` for `m ≥ 0`, `D > 0`. -/
lemma mul_log_four_div_le {m D : ℝ} (hm : 0 ≤ m) (hD : 0 < D) :
    m * Real.log (4 / m) ≤ m * Real.log D + 4 / (Real.exp 1 * D) := by
  by_cases hm0 : m = 0
  · subst hm0; simp; positivity
  · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hlog_t : ∀ t : ℝ, 0 < t → Real.log t ≤ t / Real.exp 1 := fun t ht => by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ht (Real.exp_pos 1))
      rw [Real.log_div ht.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith only [h1]
    have h1 := hlog_t (4 / (m * D)) (by positivity)
    rw [Real.log_div (by norm_num) (mul_pos hm_pos hD).ne', Real.log_mul hm_pos.ne' hD.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
    have h3 : m * (Real.log 4 - (Real.log m + Real.log D)) = m * Real.log (4 / m) - m * Real.log D := by
      rw [Real.log_div (by norm_num) hm_pos.ne']; ring
    have h4 : m * (4 / (m * D) / Real.exp 1) = 4 / (Real.exp 1 * D) := by
      field_simp [hm_pos.ne', hD.ne', (Real.exp_pos 1).ne']
    rw [h3, h4] at h2; linarith only [h2]

/-- Weighted sum of `m_θ * log (4 / m_θ)` over any finite tag set `Θ`:
`∑_{θ ∈ Θ} m_θ * log (4 / m_θ) ≤ M * (log |Θ| + log D) + 4 / (e * D)`. -/
lemma sum_mul_log_four_div_le {α : Type*} (Θ : Finset α) (m : α → ℝ)
    (hm : ∀ θ ∈ Θ, 0 ≤ m θ) {D : ℝ} (hD : 0 < D) (hΘ : 1 ≤ Θ.card) :
    let M := ∑ θ ∈ Θ, m θ
    ∑ θ ∈ Θ, m θ * Real.log (4 / m θ) ≤
      M * (Real.log (Θ.card : ℝ) + Real.log D) + 4 / (Real.exp 1 * D) := by
  classical
  intro M
  have hM_nn : 0 ≤ M := Finset.sum_nonneg hm
  by_cases hM0 : M = 0
  · have hzero : ∀ θ ∈ Θ, m θ = 0 := fun θ hθ =>
      le_antisymm ((Finset.single_le_sum hm hθ).trans_eq hM0) (hm θ hθ)
    have hsum0 : ∑ θ ∈ Θ, m θ * Real.log (4 / m θ) = 0 :=
      Finset.sum_eq_zero fun θ hθ => by rw [hzero θ hθ, zero_mul]
    rw [hsum0, hM0, zero_mul, zero_add]; positivity
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    let _ : MeasurableSpace { θ : α // θ ∈ Θ } := ⊤
    have : DiscreteMeasurableSpace { θ : α // θ ∈ Θ } := ⟨fun _ => trivial⟩
    have : Nonempty { θ : α // θ ∈ Θ } := by
      obtain ⟨θ, hθ⟩ := Finset.card_pos.mp (by omega : 0 < Θ.card); exact ⟨⟨θ, hθ⟩⟩
    let ν : Measure { θ : α // θ ∈ Θ } :=
      ∑ x : { θ : α // θ ∈ Θ }, ENNReal.ofReal (m x.1 / M) • Measure.dirac x
    have hν_prob : IsProbabilityMeasure ν := by
      constructor
      simp only [ν, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (mem_univ _), Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hm x.1 x.2) hM_pos.le)]
      have hsum1 : ∑ x : { θ : α // θ ∈ Θ }, m x.1 / M = 1 := by
        rw [← Finset.sum_div, Finset.sum_coe_sort Θ m, div_self hM_pos.ne']
      rw [hsum1, ENNReal.ofReal_one]
    have hν_sing : ∀ x : { θ : α // θ ∈ Θ }, (ν {x}).toReal = m x.1 / M := fun x => by
      simp only [ν, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton x)]
      have hsum_single : ∑ y : { θ : α // θ ∈ Θ }, ENNReal.ofReal (m y.1 / M) * ({x} : Set _).indicator 1 y =
          ENNReal.ofReal (m x.1 / M) := by
        rw [Finset.sum_eq_single x]
        · rw [Set.indicator_of_mem (mem_singleton x), Pi.one_apply, mul_one]
        · intro y _ hy; rw [Set.indicator_of_notMem (mt mem_singleton_iff.mp hy), mul_zero]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      rw [hsum_single, ENNReal.toReal_ofReal (div_nonneg (hm x.1 x.2) hM_pos.le)]
    have hH_le : finEnt ν ≤ Real.log (Θ.card : ℝ) := by
      have h1 := finEnt_le_log_card ν; rwa [Fintype.card_coe] at h1
    have hH_eq : M * finEnt ν + M * Real.log (4 / M) = ∑ θ ∈ Θ, m θ * Real.log (4 / m θ) := by
      unfold finEnt
      rw [Finset.mul_sum, ← Finset.sum_coe_sort Θ (fun θ => m θ * Real.log (4 / m θ))]
      have hM_sum : M * Real.log (4 / M) = ∑ x : { θ : α // θ ∈ Θ }, m x.1 * Real.log (4 / M) := by
        rw [← Finset.sum_mul, Finset.sum_coe_sort Θ m]
      rw [hM_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hν_sing x]
      by_cases hx0 : m x.1 = 0
      · simp [hx0]
      · have hx_pos : 0 < m x.1 := lt_of_le_of_ne (hm x.1 x.2) (Ne.symm hx0)
        rw [Real.log_div hx_pos.ne' hM_pos.ne', Real.log_div (by norm_num) hM_pos.ne',
          Real.log_div (by norm_num) hx_pos.ne']
        field_simp [hM_pos.ne']; ring
    have h2 := mul_log_four_div_le hM_nn hD
    have h3 : M * finEnt ν ≤ M * Real.log (Θ.card : ℝ) := mul_le_mul_of_nonneg_left hH_le hM_pos.le
    linarith only [hH_eq, h2, h3]

/-- For finite `β, γ`, `H(A | T) = ∑_t P(T = t) * H(A | T = t)` as a finite weighted sum of `finEnt`. -/
lemma condFinEnt_fin_fst_eq_sum_finEnt {Ω β γ : Type*} [Fintype β] [Fintype γ] [Nonempty γ]
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : Ω → β} {A : Ω → γ}
    (hT : Measurable T) (hA : Measurable A) :
    let ρTA := μ.map (fun x => (T x, A x))
    condFinEnt ρTA = ∑ t : β, (ρTA.fst {t}).toReal * finEnt (condAtom (measSwap ρTA) t) := by
  classical
  intro ρTA
  have hρTA_prob : IsProbabilityMeasure ρTA :=
    ⟨by rw [Measure.map_apply (hT.prodMk hA) MeasurableSet.univ]; exact measure_univ⟩
  let κfun : β → Measure γ := fun t => if ρTA.fst {t} = 0 then ρTA.snd else condAtom (measSwap ρTA) t
  let κA : Kernel β γ :=
    { toFun := κfun
      measurable' := measurable_of_countable κfun }
  have hκA_markov : IsMarkovKernel κA := ⟨fun t => by
    change IsProbabilityMeasure (κfun t)
    dsimp only [κfun]
    by_cases ht0 : ρTA.fst {t} = 0
    · simp only [ht0, ↓reduceIte]; infer_instance
    · simp only [ht0, ↓reduceIte]
      exact isProbabilityMeasure_condAtom _ t⟩
  have hdisint : ρTA.fst ⊗ₘ κA = ρTA := by
    ext s hs
    rw [Measure.compProd_apply hs]
    have hdecomp_fst : ρTA.fst = ∑ t : β, (ρTA.fst {t}) • Measure.dirac t := by
      ext u hu
      simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hu]
      have hsum : ρTA.fst u = ∑ t ∈ Finset.univ.filter (· ∈ u), ρTA.fst {t} := by
        rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
          (fun a _ => measurableSet_singleton a)]
        congr 1; ext y; simp
      rw [hsum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t ∈ u
      · simp only [ht, ↓reduceIte, Set.indicator_of_mem ht, Pi.one_apply, mul_one]
      · simp only [ht, ↓reduceIte, Set.indicator_of_notMem ht, mul_zero]
    have hL : ∫⁻ t, κA t (Prod.mk t ⁻¹' s) ∂ρTA.fst =
        ∑ t : β, ρTA.fst {t} * κA t (Prod.mk t ⁻¹' s) := by
      refine (congrArg (fun ν => ∫⁻ t, κA t (Prod.mk t ⁻¹' s) ∂ν) hdecomp_fst).trans ?_
      rw [lintegral_finsetSum_measure]
      refine Finset.sum_congr rfl fun t _ => by
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [hL]
    have hR : ρTA s = ∑ t : β, ρTA (s ∩ ({t} ×ˢ univ)) := by
      rw [← measure_biUnion_finset (f := fun t => s ∩ (({t} : Set β) ×ˢ univ))
        (fun a _ b _ hab => disjoint_left.mpr fun p h1 h2 => hab (h1.2.1.symm.trans h2.2.1))
        (fun a _ => hs.inter ((measurableSet_singleton a).prod MeasurableSet.univ))]
      congr 1; ext ⟨t, a⟩; simp
    rw [hR]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht0 : ρTA.fst {t} = 0
    · rw [ht0, zero_mul]
      have hsub : s ∩ ({t} ×ˢ univ) ⊆ Prod.fst ⁻¹' {t} := fun p hp => hp.2.1
      have hle0 : ρTA (s ∩ ({t} ×ˢ univ)) ≤ 0 := by
        calc ρTA (s ∩ ({t} ×ˢ univ)) ≤ ρTA (Prod.fst ⁻¹' {t}) := measure_mono hsub
          _ = ρTA.fst {t} := (Measure.fst_apply (measurableSet_singleton t)).symm
          _ = 0 := ht0
      exact (le_antisymm hle0 zero_le).symm
    · change ρTA.fst {t} * κfun t (Prod.mk t ⁻¹' s) = _
      have hsw_snd : (measSwap ρTA).snd {t} = ρTA.fst {t} := by rw [snd_measSwap]
      dsimp only [κfun]; simp only [ht0, ↓reduceIte]
      dsimp only [condAtom]
      rw [hsw_snd, ite_eq_right_iff.mpr fun h => (ht0 h).elim, Measure.smul_apply, smul_eq_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel ht0 (measure_ne_top _ _), one_mul,
        Measure.fst_apply (measurable_prodMk_left hs),
        Measure.restrict_apply (measurable_fst (measurable_prodMk_left hs)),
        measSwap, Measure.map_apply measurable_swap
          ((measurable_fst (measurable_prodMk_left hs)).inter (MeasurableSet.univ.prod (measurableSet_singleton t)))]
      congr 1; ext ⟨t', a'⟩
      simp only [mem_preimage, Prod.swap_prod_mk, mem_inter_iff, mem_prod, mem_univ, true_and,
        mem_singleton_iff, and_true]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h2.symm ▸ h1, h2⟩⟩
  have hce := (condFinEnt_eq_integral_disint ρTA κA hdisint).1
  rw [hce]
  have hdecomp_fst : ρTA.fst = ∑ t : β, (ρTA.fst {t}) • Measure.dirac t := by
    ext u hu
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hu]
    have hsum : ρTA.fst u = ∑ t ∈ Finset.univ.filter (· ∈ u), ρTA.fst {t} := by
      rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun a _ => measurableSet_singleton a)]
      congr 1; ext y; simp
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ u
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem ht, Pi.one_apply, mul_one]
    · simp only [ht, ↓reduceIte, Set.indicator_of_notMem ht, mul_zero]
  refine (congrArg (fun ν => ∫ t, finEnt (κA t) ∂ν) hdecomp_fst).trans ?_
  rw [integral_finsetSum_measure (fun t _ => Integrable.smul_measure (integrable_dirac (by simp)) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]
  change (ρTA.fst {t}).toReal * finEnt (κfun t) = _
  dsimp only [κfun]
  by_cases ht0 : ρTA.fst {t} = 0
  · simp [ht0]
  · simp only [ht0, ↓reduceIte]

/-- **Weighted `(T, A_K)` deficiency sum over `Θ = r15TagFinset C_T D_band β` (`R15` L177–180)**. -/
theorem r15_weighted_AK_deficiency_sum_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D) {B_torus GoodDisk : Set Torus}
    (hBm : MeasurableSet B_torus) (hGDm : MeasurableSet GoodDisk)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β a₀ D_band : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ))
    (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000) (ha₀_lo : 1 / 128 ≤ a₀)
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
    (hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band)
    (J : ℕ) :
    let Sel := R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β
    let Θ := r15TagFinset C_T D_band β
    let K := r15TileDepth D_band
    let m_D := (SL.ν (r15BandSlice SL Sel D_band J)).toReal
    ∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ,
      (let S_θT := r15TagSlice SL β Sel D_band J θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
       if 0 < SL.ν S_θT then
         (SL.ν S_θT).toReal *
           (2 * (K : ℝ) * Real.log 2 -
             finEnt (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
               (fun x => dyadicSq K (r15TileUnitCoord F k_s β a₀ D_band θ x))))
       else 0) ≤
      m_D * (Real.log (Θ.card : ℝ) + Real.log D_band) + 4 / (Real.exp 1 * D_band) := by
  classical
  intro Sel Θ K m_D
  have hSLp := SL.isProb
  have hSel_m : MeasurableSet Sel := measurableSet_r15ValleySelection SD SL hBm hGDm C_B C₃ C₄ m₀ a_ref d_shape ρ β
  have hDb_win : max (max (blockWinThreshold C_B) (d_shape + 10)) 100 ≤ D_band := by
    have h1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hDb_frame
    have h2 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
    exact max_le h1 (by linarith only [h2])
  have hDb_pos : 0 < D_band := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hDb_win)
  have hΘ_spec := r15Tag_finset_cover_and_card (SD := SD) (SL := SL) (B_torus := B_torus)
    (C₃ := C₃) (C₄ := C₄) (m₀ := m₀) hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos
    (by linarith only [hβ_small]) hW1 hGD htri_all hDb_win
  -- For each `θ ∈ Θ`, rewrite inner sum over `T ∈ 𝒯_θ` as `m_θ * (2 K log 2 - H_{μ_θ}(A_K | T))`!
  have hinner_le : ∀ θ ∈ Θ,
      ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ,
        (let S_θT := r15TagSlice SL β Sel D_band J θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
         if 0 < SL.ν S_θT then
           (SL.ν S_θT).toReal *
             (2 * (K : ℝ) * Real.log 2 -
               finEnt (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
                 (fun x => dyadicSq K (r15TileUnitCoord F k_s β a₀ D_band θ x))))
         else 0) ≤
        (SL.ν (r15TagSlice SL β Sel D_band J θ)).toReal *
          Real.log (4 / (SL.ν (r15TagSlice SL β Sel D_band J θ)).toReal) := fun θ _ => by
    set S_θ := r15TagSlice SL β Sel D_band J θ
    set 𝒯 := r15ActiveTileFinset SD β a₀ D_band θ
    by_cases hθ0 : SL.ν S_θ = 0
    · have hzero : ∀ T ∈ 𝒯,
          (let S_θT := S_θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
           if 0 < SL.ν S_θT then
             (SL.ν S_θT).toReal *
               (2 * (K : ℝ) * Real.log 2 -
                 finEnt (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map
                   (fun x => dyadicSq K (r15TileUnitCoord F k_s β a₀ D_band θ x))))
           else 0) = 0 := fun T _ => by
        dsimp only
        have hle0 : SL.ν (S_θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}) = 0 :=
          le_antisymm ((measure_mono inter_subset_left).trans_eq hθ0) zero_le
        rw [hle0]; simp
      rw [Finset.sum_eq_zero hzero, hθ0]; simp
    · have hθ_pos : 0 < SL.ν S_θ := pos_iff_ne_zero.mpr hθ0
      have hSθ_lt : SL.ν S_θ < ⊤ := measure_lt_top _ _
      have hmθ_pos : 0 < (SL.ν S_θ).toReal := ENNReal.toReal_pos hθ0 hSθ_lt.ne
      have hSθ_ne : S_θ.Nonempty := by
        by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; rw [hem, measure_empty] at hθ_pos; exact lt_irrefl 0 hθ_pos
      obtain ⟨x₀, hx₀⟩ := hSθ_ne
      have hspec := r15ActiveTileFinset_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small ha₀_lo hW1 hGD htri_all hDb_frame
        ⟨x₀, hx₀.1.1, hx₀.1.2.1, hx₀.2⟩
      dsimp only at hspec
      let t₀ : { t : ℤ × ℤ // t ∈ 𝒯 } := ⟨r15TileIdx F k_s β a₀ D_band θ x₀, hspec.1 x₀ hx₀.1.1 hx₀.1.2.1 hx₀.2⟩
      let μ_θ := (SL.ν S_θ)⁻¹ • (SL.ν.restrict S_θ)
      have hμθ_prob : IsProbabilityMeasure μ_θ :=
        ⟨by dsimp only [μ_θ]; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hθ0 hSθ_lt.ne⟩
      let T_map : LiftState Torus → { t : ℤ × ℤ // t ∈ 𝒯 } := fun x =>
        if h : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 then ⟨r15TileIdx F k_s β a₀ D_band θ x, h⟩ else t₀
      let A_map : LiftState Torus → Fin (2 ^ K) × Fin (2 ^ K) := fun x =>
        dyadicSq K (r15TileUnitCoord F k_s β a₀ D_band θ x)
      have hT_meas : Measurable T_map := by
        let g : ℤ × ℤ → { t : ℤ × ℤ // t ∈ 𝒯 } := fun T => if h : T ∈ 𝒯 then ⟨T, h⟩ else t₀
        exact (measurable_of_countable g).comp (measurable_r15TileIdx F k_s β a₀ D_band θ)
      have hA_meas : Measurable A_map :=
        ((measurable_dyadicCell K).comp (measurable_r15TileUnitCoord F k_s β a₀ D_band θ).fst).prodMk
          ((measurable_dyadicCell K).comp (measurable_r15TileUnitCoord F k_s β a₀ D_band θ).snd)
      have hdef_le := r15_tag_AK_deficiency_le hD hBm hGDm hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small ha₀_lo hW1 hGD htri_all hDb_frame J θ hθ_pos t₀
      -- Express `condFinEnt (μ_θ.map (T_map, A_map))` as weighted sum of `finEnt (condAtom ...)`!
      let ρTA := μ_θ.map (fun x => (T_map x, A_map x))
      have hρTA_prob : IsProbabilityMeasure ρTA :=
        ⟨by rw [Measure.map_apply (hT_meas.prodMk hA_meas) MeasurableSet.univ]; exact measure_univ⟩
      have hcond_eq : condFinEnt ρTA =
          ∑ t : { t : ℤ × ℤ // t ∈ 𝒯 }, (ρTA.fst {t}).toReal * finEnt (condAtom (measSwap ρTA) t) :=
        condFinEnt_fin_fst_eq_sum_finEnt μ_θ hT_meas hA_meas
      -- Match each `t : { t // t ∈ 𝒯 }` term with `S_θT`!
      have hterm_eq : ∀ t : { t : ℤ × ℤ // t ∈ 𝒯 },
          (SL.ν S_θ).toReal * ((ρTA.fst {t}).toReal * (2 * (K : ℝ) * Real.log 2 - finEnt (condAtom (measSwap ρTA) t))) =
          (let S_θT := S_θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {t.1}
           if 0 < SL.ν S_θT then
             (SL.ν S_θT).toReal *
               (2 * (K : ℝ) * Real.log 2 -
                 finEnt (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map A_map))
           else 0) := fun t => by
        dsimp only
        set S_θT := S_θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {t.1}
        have hpre_eq : T_map ⁻¹' {t} ∩ S_θ = S_θT := by
          ext x; constructor
          · rintro ⟨ht, hxS⟩
            have hin : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 := hspec.1 x hxS.1.1 hxS.1.2.1 hxS.2
            change T_map x = t at ht; dsimp only [T_map] at ht
            simp only [hin, ↓reduceDIte] at ht
            exact ⟨hxS, congrArg Subtype.val ht⟩
          · rintro ⟨hxS, hidx⟩
            have hin : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 := hspec.1 x hxS.1.1 hxS.1.2.1 hxS.2
            refine ⟨?_, hxS⟩
            change T_map x = t; dsimp only [T_map]
            simp only [hin, ↓reduceDIte]; exact Subtype.ext hidx
        have hprob_t : ρTA.fst {t} = (SL.ν S_θ)⁻¹ * SL.ν S_θT := by
          rw [Measure.fst, Measure.map_map measurable_fst (hT_meas.prodMk hA_meas)]
          change (μ_θ.map T_map) {t} = _
          rw [Measure.map_apply hT_meas (measurableSet_singleton t)]
          dsimp only [μ_θ]
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hT_meas (measurableSet_singleton t)), hpre_eq]
        have hprob_t_real : (SL.ν S_θ).toReal * (ρTA.fst {t}).toReal = (SL.ν S_θT).toReal := by
          rw [hprob_t, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
            mul_inv_cancel₀ hmθ_pos.ne', one_mul]
        by_cases hTpos : 0 < SL.ν S_θT
        · rw [ite_eq_left_iff.mpr fun h => (h hTpos).elim, ← mul_assoc, hprob_t_real]
          refine congrArg (fun ν => (SL.ν S_θT).toReal * (2 * (K : ℝ) * Real.log 2 - finEnt ν)) ?_
          have hTne : SL.ν S_θT ≠ 0 := hTpos.ne'
          have hTlt : SL.ν S_θT < ⊤ := measure_lt_top _ _
          have hsw_snd : (measSwap ρTA).snd {t} = (SL.ν S_θ)⁻¹ * SL.ν S_θT := by rw [snd_measSwap, hprob_t]
          have hsw_ne : (measSwap ρTA).snd {t} ≠ 0 := by
            rw [hsw_snd]; exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hSθ_lt.ne) hTne
          ext s hs
          have hmsw : MeasurableSet (Prod.swap ⁻¹' (Prod.fst ⁻¹' s ∩ (univ ×ˢ {t}))) :=
            measurable_swap ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton t)))
          dsimp only [condAtom]
          rw [ite_eq_right_iff.mpr fun h => (hsw_ne h).elim, hsw_snd,
            Measure.smul_apply, smul_eq_mul, Measure.fst_apply hs,
            Measure.restrict_apply (measurable_fst hs), measSwap,
            Measure.map_apply measurable_swap ((measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton t))),
            Measure.map_apply (hT_meas.prodMk hA_meas) hmsw,
            Measure.map_apply hA_meas hs]
          dsimp only [μ_θ]
          rw [Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
            Measure.restrict_apply ((hT_meas.prodMk hA_meas) hmsw), Measure.restrict_apply (hA_meas hs)]
          have hset_eq : (fun x => (T_map x, A_map x)) ⁻¹'
              (Prod.swap ⁻¹' (Prod.fst ⁻¹' s ∩ (univ ×ˢ {t}))) ∩ S_θ = A_map ⁻¹' s ∩ S_θT := by
            ext x; simp only [mem_inter_iff, mem_preimage, Prod.swap_prod_mk, mem_prod, mem_univ,
              true_and, mem_singleton_iff]
            constructor
            · rintro ⟨⟨hA, hT⟩, hxS⟩
              have hin : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 := hspec.1 x hxS.1.1 hxS.1.2.1 hxS.2
              dsimp only [T_map] at hT; simp only [hin, ↓reduceDIte] at hT
              exact ⟨hA, hxS, congrArg Subtype.val hT⟩
            · rintro ⟨hA, hxS, hidx⟩
              have hin : r15TileIdx F k_s β a₀ D_band θ x ∈ 𝒯 := hspec.1 x hxS.1.1 hxS.1.2.1 hxS.2
              refine ⟨⟨hA, ?_⟩, hxS⟩
              dsimp only [T_map]; simp only [hin, ↓reduceDIte]; exact Subtype.ext hidx
          rw [hset_eq, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hSθ_lt.ne)) (Or.inl (ENNReal.inv_ne_top.mpr hθ0)),
            inv_inv, ← mul_assoc, mul_comm (SL.ν S_θ) (SL.ν S_θT)⁻¹, mul_assoc (SL.ν S_θT)⁻¹,
            ENNReal.mul_inv_cancel hθ0 hSθ_lt.ne, mul_one]
        · rw [ite_eq_right_iff.mpr fun h => (hTpos h).elim]
          have hT0 : SL.ν S_θT = 0 := le_antisymm (not_lt.mp hTpos) zero_le
          rw [← mul_assoc, hprob_t_real, hT0, ENNReal.toReal_zero, zero_mul]
      have hsum_prob : ∑ t : { t : ℤ × ℤ // t ∈ 𝒯 }, (ρTA.fst {t}).toReal = 1 := by
        have h1 : ∑ t : { t : ℤ × ℤ // t ∈ 𝒯 }, ρTA.fst {t} = 1 := by
          rw [← measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
            (fun a _ => measurableSet_singleton a)]
          have hu : (⋃ t ∈ (Finset.univ : Finset { t : ℤ × ℤ // t ∈ 𝒯 }), ({t} : Set _)) = univ := by ext y; simp
          rw [hu, measure_univ]
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
      have hlhs_eq : ∑ T ∈ 𝒯,
          (let S_θT := S_θ ∩ r15TileIdx F k_s β a₀ D_band θ ⁻¹' {T}
           if 0 < SL.ν S_θT then
             (SL.ν S_θT).toReal *
               (2 * (K : ℝ) * Real.log 2 -
                 finEnt (((SL.ν S_θT)⁻¹ • SL.ν.restrict S_θT).map A_map))
           else 0) =
          (SL.ν S_θ).toReal * (2 * (K : ℝ) * Real.log 2 - condFinEnt ρTA) := by
        rw [← Finset.sum_coe_sort 𝒯, Finset.sum_congr rfl fun t _ => (hterm_eq t).symm,
          ← Finset.mul_sum, hcond_eq]
        congr 1
        rw [Finset.sum_congr rfl fun t _ => mul_sub _ _ _, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hsum_prob, one_mul]
      rw [hlhs_eq]
      exact mul_le_mul_of_nonneg_left hdef_le hmθ_pos.le
  -- Sum over `θ ∈ Θ` and apply `sum_mul_log_four_div_le`!
  have hsum_mass : ∑ θ ∈ Θ, (SL.ν (r15TagSlice SL β Sel D_band J θ)).toReal = m_D := by
    rw [← ENNReal.toReal_sum (fun θ _ => measure_ne_top SL.ν _),
      ← measure_biUnion_finset (f := r15TagSlice SL β Sel D_band J)
        (fun θ₁ _ θ₂ _ hne => disjoint_left.mpr fun x h1 h2 => hne (h1.2.symm.trans h2.2))
        (fun θ _ => measurableSet_r15TagSlice SL β hSel_m D_band J θ)]
    congr 2; ext x
    simp only [r15TagSlice, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun hx => ⟨r15TagOf SL β x, hΘ_spec.1 x hx.1 hx.2.1, hx, rfl⟩⟩
  calc ∑ θ ∈ Θ, ∑ T ∈ r15ActiveTileFinset SD β a₀ D_band θ, _
      ≤ ∑ θ ∈ Θ, (SL.ν (r15TagSlice SL β Sel D_band J θ)).toReal *
          Real.log (4 / (SL.ν (r15TagSlice SL β Sel D_band J θ)).toReal) :=
        Finset.sum_le_sum hinner_le
    _ ≤ (∑ θ ∈ Θ, (SL.ν (r15TagSlice SL β Sel D_band J θ)).toReal) *
          (Real.log (Θ.card : ℝ) + Real.log D_band) + 4 / (Real.exp 1 * D_band) :=
        sum_mul_log_four_div_le Θ _ (fun _ _ => ENNReal.toReal_nonneg) hDb_pos hΘ_spec.2.1
    _ = m_D * (Real.log (Θ.card : ℝ) + Real.log D_band) + 4 / (Real.exp 1 * D_band) := by
        rw [hsum_mass]

end

end SmallParameterStandardMap.TwoPeak.R18
