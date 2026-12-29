module

public import SmallParameterStandardMap.Convergence.R22.Step0b2_TwoPeakGridGood
public import SmallParameterStandardMap.Convergence.R22.Step2b2b2b2_ExteriorConvergence

@[expose] public section

/-!
# R22 Step 6a1a: Universal Degrees, Good Realization `ω`, and Deep-Arm Helpers

Sets up the deterministic foundation for the final `R21` + `R22` assembly:
1. `R22Degrees` & `mkR22Degrees`: universal degrees `(κ, q, c_disk, n_deg, c_col, C_star, m_col,
   m_grid)` depending ONLY on `lam ∈ [1, 2)` (with `δ₀ = 1 / 32`).
2. `GoodTwoPeakOmega` & `ae_goodTwoPeakOmega`: bundles all almost-sure hypotheses of a fixed
   `ω : T.Ω` at index horizon `M_idx`.
3. `eucOpNorm_returnDeriv_le_two_mul_stepBound` and `DeepArmMotionOutput.mono_Ctr`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Universal Degrees Depending Only on `lam ∈ [1, 2)` -/

/-- Universal degrees and disk exponents for `R20`/`R21`/`R22`, depending only on `lam ∈ [1, 2)`. -/
structure R22Degrees (lam : ℝ) where
  κ : ℝ
  q : ℕ
  c_disk : ℝ
  n_deg : ℕ
  c_col : ℝ
  C_star : ℝ
  m_col : ℕ
  m_grid : ℕ
  hκ_eq : κ = (2 - lam) / 1000
  hκ_pos : 0 < κ
  hq_ge4 : 4 ≤ q
  hqκ : 4 < (q + 1 : ℝ) * κ
  hqκ_neg : 3 - (q + 1 : ℝ) * κ < -1
  hc_pos : 0 < c_disk
  hc_lt : c_disk < 1 / 1000
  hqc_lt : (q : ℝ) * c_disk < 5 / 1000
  hn_ge1 : 1 ≤ n_deg
  hnc_gt2 : 2 < (n_deg + 1 : ℝ) * c_disk
  hccol_pos : 0 < c_col
  hccol_lt_c : c_col < c_disk
  hccol_lt_lam : c_col < (2 - lam) / 300
  hCstar_eq : C_star = 704
  hmcol_ge1 : 1 ≤ m_col
  hmcol_rate : max (max (2 : ℝ) ((n_deg : ℝ) * c_disk)) (C_star - 1) < (m_col + 1 : ℝ) * c_col
  hmgrid_ge4 : 4 ≤ m_grid
  hq_le_mgrid : q ≤ m_grid
  hn_le_mgrid : n_deg ≤ m_grid
  hmcol_le_mgrid : m_col ≤ m_grid

def mkR22Degrees {lam : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) : R22Degrees lam :=
  let κ : ℝ := (2 - lam) / 1000
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  let hq_ex := exists_central_disk_degree lam hlam1 hlam2
  let q : ℕ := hq_ex.choose
  have hq_spec := hq_ex.choose_spec
  let c_disk : ℝ := min (1 / 2000 : ℝ) (1 / (300 * ((q : ℝ) + 1)))
  have hc_pos : 0 < c_disk := lt_min (by norm_num) (by positivity)
  have hc_lt : c_disk < 1 / 1000 := (min_le_left _ _).trans_lt (by norm_num)
  have hqc_lt : (q : ℝ) * c_disk < 5 / 1000 := by
    have hle : c_disk ≤ 1 / (300 * ((q : ℝ) + 1)) := min_le_right _ _
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    calc (q : ℝ) * c_disk ≤ (q : ℝ) * (1 / (300 * ((q : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg q)
      _ = ((q : ℝ) / ((q : ℝ) + 1)) / 300 := by field_simp [hq1.ne']
      _ ≤ 1 / 300 := by
          have : (q : ℝ) / ((q : ℝ) + 1) ≤ 1 := (div_le_one hq1).mpr (by linarith)
          linarith
      _ < 5 / 1000 := by norm_num
  let n_deg : ℕ := Nat.ceil (2 / c_disk) + 1
  have hnc_gt2 : 2 < (n_deg + 1 : ℝ) * c_disk := by
    have h1 : 2 / c_disk ≤ (Nat.ceil (2 / c_disk) : ℝ) := Nat.le_ceil _
    have h2 : 2 / c_disk < (n_deg + 1 : ℝ) := by dsimp [n_deg]; push_cast; linarith
    exact (div_lt_iff₀ hc_pos).mp h2
  let c_col : ℝ := min (c_disk / 2) ((2 - lam) / 400)
  have hccol_pos : 0 < c_col := lt_min (by linarith) (by linarith)
  have hccol_lt_c : c_col < c_disk := (min_le_left _ _).trans_lt (by linarith)
  have hccol_lt_lam : c_col < (2 - lam) / 300 := (min_le_right _ _).trans_lt (by linarith)
  let C_star : ℝ := 704
  let B_col : ℝ := max (max (2 : ℝ) ((n_deg : ℝ) * c_disk)) (C_star - 1)
  let m_col : ℕ := Nat.ceil (B_col / c_col) + 1
  have hmcol_rate : B_col < (m_col + 1 : ℝ) * c_col := by
    have h1 : B_col / c_col ≤ (Nat.ceil (B_col / c_col) : ℝ) := Nat.le_ceil _
    have h2 : B_col / c_col < (m_col + 1 : ℝ) := by dsimp [m_col]; push_cast; linarith
    exact (div_lt_iff₀ hccol_pos).mp h2
  let m_grid : ℕ := max q (max n_deg m_col)
  { κ := κ, q := q, c_disk := c_disk, n_deg := n_deg, c_col := c_col,
    C_star := C_star, m_col := m_col, m_grid := m_grid,
    hκ_eq := rfl, hκ_pos := hκ_pos, hq_ge4 := hq_spec.1,
    hqκ := hq_spec.2.1, hqκ_neg := hq_spec.2.2.1,
    hc_pos := hc_pos, hc_lt := hc_lt, hqc_lt := hqc_lt,
    hn_ge1 := Nat.le_add_left 1 _, hnc_gt2 := hnc_gt2,
    hccol_pos := hccol_pos, hccol_lt_c := hccol_lt_c, hccol_lt_lam := hccol_lt_lam,
    hCstar_eq := rfl, hmcol_ge1 := Nat.le_add_left 1 _, hmcol_rate := hmcol_rate,
    hmgrid_ge4 := hq_spec.1.trans (le_max_left _ _),
    hq_le_mgrid := le_max_left _ _,
    hn_le_mgrid := (le_max_left _ _).trans (le_max_right _ _),
    hmcol_le_mgrid := (le_max_right _ _).trans (le_max_right _ _) }

/-! ## 2. Good Realization Event `GoodTwoPeakOmega` -/

/-! The prelimit hypothesis is a long conjunction. Package it once so
that the estimates below can use individual entries without repeatedly
eliminating all the unrelated bounds. -/

section ArrayEntry

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (M_idx : ℕ) (ω : T.Ω) (C_B c_vel : ℝ) (n r c : ℕ)

local notation "k" => ks (T.sub n)
local notation "orb" => T.mainOrb n r c ω
local notation "h" => T.mainH n r c ω
local notation "e" => T.mainVec n r c ω
local notation "tP" => T.dateP n r c ω
local notation "tQ" => T.dateQ n r c ω
local notation "oP" => T.extP_x n r c ω
local notation "oQ" => T.extQ_x n r c ω
local notation "aP" => T.extP_X n r c ω
local notation "aQ" => T.extQ_X n r c ω
local notation "X_off" => (99 / 100 : ℝ) * T.x_off n ω
local notation "ℓ_n" => T.b_edge n ω - T.x_off n ω
local notation "W_zP" => matApp (transferMat (ReturnSection.returnDeriv (F.sec k)) orb tP 0)
    ((Real.exp (-(h tP)) / det2 (e tP) (T.axisP n ω)) • T.axisP n ω)
local notation "W_zQ" => matApp (transferMat (ReturnSection.returnDeriv (F.sec k)) orb tQ 0)
    ((Real.exp (-(h tQ)) / det2 (e tQ) (T.axisQ n ω)) • T.axisQ n ω)
local notation "orb00" => T.mainOrb n 0 0 ω
local notation "h00" => T.mainH n 0 0 ω
local notation "e00" => T.mainVec n 0 0 ω
local notation "tP00" => T.dateP n 0 0 ω
local notation "tQ00" => T.dateQ n 0 0 ω
local notation "W_zP00" => matApp (transferMat (ReturnSection.returnDeriv (F.sec k)) orb00 tP00 0)
    ((Real.exp (-(h00 tP00)) / det2 (e00 tP00) (T.axisP n ω)) • T.axisP n ω)
local notation "W_zQ00" => matApp (transferMat (ReturnSection.returnDeriv (F.sec k)) orb00 tQ00 0)
    ((Real.exp (-(h00 tQ00)) / det2 (e00 tQ00) (T.axisQ n ω)) • T.axisQ n ω)

section Tiny
variable (l : Fin 216)

local notation "tOrb" => T.tinyOrbP n r c l ω
local notation "th" => T.tinyH n r c l ω
local notation "te" => T.tinyVecP n r c l ω
local notation "toP" => T.tinyExtP n r c l ω
local notation "toQ" => T.tinyExtQ n r c l ω

/-- Bounds for the small displacement experiments at a single grid entry. -/
structure TinyEntry : Prop where
  consistent : IsConsistentSectionOrbit F k tOrb th te
  param_lower : Real.exp (-1.8 * ℓ_n) ≤ |T.tinyParam n r c l ω|
  param_upper : |T.tinyParam n r c l ω| ≤ Real.exp (-1.6 * ℓ_n)
  heightP_close : |th tP - h tP| ≤ (T.D_band n ω)⁻¹
  detP_close : |det2 (te tP) (T.axisP n ω) - det2 (e tP) (T.axisP n ω)| ≤ (T.D_band n ω)⁻¹
  heightQ_close : |th tQ - h tQ| ≤ (T.D_band n ω)⁻¹
  detQ_close : |det2 (te tQ) (T.axisQ n ω) - det2 (e tQ) (T.axisQ n ω)| ≤ (T.D_band n ω)⁻¹
  outerP_index : |(toP - oP : ℤ)| ≤ (⌈C_B⌉₊ : ℤ)
  outerQ_index : |(toQ - oQ : ℤ)| ≤ (⌈C_B⌉₊ : ℤ)
  outerP_height : |th toP + T.x_off n ω| ≤ C_B
  outerQ_height : |th toQ + T.x_off n ω| ≤ C_B
  vector_close : norm2 (te 0 - e 0) ≤ C_B * Real.exp (-Real.sqrt (T.D_band n ω))
  step_bound :
    ∀ t : ℤ, (F.sec k).stepBound (tOrb t) ≤ C_B * (2 + (min (t - toP).natAbs (t - toQ).natAbs : ℝ)) ^ C_B
  outerP_shape :
    ∀ t : ℤ, min (min 0 tP) toP ≤ t → t ≤ max (max 0 tP) toP →
        th t ≤ th tP + C_B ∧ ∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
          T.x_off n ω + th t ≤ T.lam * (T.x_off n ω + th s) + C_B
  outerQ_shape :
    ∀ t : ℤ, min (min 0 tQ) toQ ≤ t → t ≤ max (max 0 tQ) toQ →
        th t ≤ th tQ + C_B ∧ ∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
          T.x_off n ω + th t ≤ T.lam * (T.x_off n ω + th s) + C_B
  outer_ends :
    ∀ t : ℤ, min toP toQ ≤ t → t ≤ max toP toQ →
        ((min (t - toP).natAbs (t - toQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ T.x_off n ω + th t
  sheetP : (F.sec k).sheet (tOrb tP) = (F.sec k).sheet (orb tP)
  moveP :
    ∃ m_turn : ℤ,
        let dP := det2 (e tP) (T.axisP n ω)
        let disp := (Real.exp (-(h tP) - T.x_off n ω) * T.tinyParam n r c l ω / dP) • T.axisP n ω
        (F.phaseLift k (tOrb tP) + (m_turn : ℝ) - F.phaseLift k (orb tP),
          (F.sec k).energy (tOrb tP) - (F.sec k).energy (orb tP)) = disp
  decayQ :
    ∀ t : ℤ, min tQ toQ ≤ t → t ≤ max tQ toQ →
        let dQ := det2 (te tQ) (T.axisQ n ω)
        let T_Qt := transferMat ((F.sec k).returnDeriv) tOrb tQ t
        norm2 (matApp T_Qt ((Real.exp (-(th tQ) - T.x_off n ω) / dQ) • T.axisQ n ω)) ≤
          C_B * Real.exp (-c_vel * (T.x_off n ω + th t))
  recordP : IsOutwardRecordAt F k tOrb (te toP) toP T.pOnLeft ℓ_n C_B
  recordQ : IsOutwardRecordAt F k tOrb (te toQ) toQ (!T.pOnLeft) ℓ_n C_B
  mainRecordP : IsOutwardRecordAt F k tOrb (te oP) oP T.pOnLeft ℓ_n C_B
  mainRecordQ : IsOutwardRecordAt F k tOrb (te oQ) oQ (!T.pOnLeft) ℓ_n C_B

end Tiny

/-- All prelimit estimates for one row and column of the grid. -/
structure ArrayEntry : Prop where
  consistent : IsConsistentSectionOrbit F k orb h e
  dateQ_eq : tQ = tQ00
  order :
    (if T.pOnLeft then oP < aP ∧ aP < tP ∧ tP < 0 ∧ 0 < tQ ∧ tQ < aQ ∧ aQ < oQ
      else oQ < aQ ∧ aQ < tQ ∧ tQ < 0 ∧ 0 < tP ∧ tP < aP ∧ aP < oP)
  heightQ : |h tQ - T.b_edge n ω| ≤ (T.D_band n ω)⁻¹
  heightQP : h tQ ≤ h tP
  detP : (1 / Real.sqrt 2 : ℝ) ≤ det2 (e tP) (T.axisP n ω)
  detQ : (1 / Real.sqrt 2 : ℝ) ≤ det2 (e tQ) (T.axisQ n ω)
  detP_close :
    |det2 (e tP) (T.axisP n ω) - det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω)| ≤ (T.D_band n ω)⁻¹
  heightP_close : |h tP - T.mainH n r 0 ω (T.dateP n r 0 ω)| ≤ (T.D_band n ω)⁻¹
  detQ_close :
    |det2 (e tQ) (T.axisQ n ω) - det2 (T.mainVec n 0 c ω tQ) (T.axisQ n ω)| ≤ (T.D_band n ω)⁻¹
  heightQ_close : |h tQ - T.mainH n 0 c ω tQ| ≤ (T.D_band n ω)⁻¹
  sheet_zero : (F.sec k).sheet (orb 0) = (F.sec k).sheet (orb00 0)
  base_close :
    ∃ m_val : ℤ, norm2 ((F.phaseLift k (orb 0) + (m_val : ℝ) - F.phaseLift k (orb00 0),
      (F.sec k).energy (orb 0) - (F.sec k).energy (orb00 0))) ≤ (T.D_band n ω)⁻¹
  vector_close : norm2 (e 0 - e00 0) ≤ C_B * Real.exp (-Real.sqrt (T.D_band n ω))
  transportP_close : norm2 (W_zP - W_zP00) ≤ C_B * Real.exp (-Real.sqrt (T.D_band n ω))
  transportQ_close : norm2 (W_zQ - W_zQ00) ≤ C_B * Real.exp (-Real.sqrt (T.D_band n ω))
  transverse : det2 W_zP W_zQ ≠ 0
  det_bound : |Real.log (|det2 W_zP W_zQ|)| ≤ T.x_off n ω / (M_idx + 1000 : ℝ) + C_B
  outerP_height : |h oP + T.x_off n ω| ≤ C_B
  outerQ_height : |h oQ + T.x_off n ω| ≤ C_B
  innerP_height : |h aP + X_off| ≤ C_B
  innerQ_height : |h aQ + X_off| ≤ C_B
  outerP_min : ∀ s : ℤ, min tP oP ≤ s → s ≤ max tP oP → h oP ≤ h s
  outerQ_min : ∀ s : ℤ, min tQ oQ ≤ s → s ≤ max tQ oQ → h oQ ≤ h s
  innerP_min : ∀ s : ℤ, min tP aP ≤ s → s ≤ max tP aP → h aP ≤ h s
  innerQ_min : ∀ s : ℤ, min tQ aQ ≤ s → s ≤ max tQ aQ → h aQ ≤ h s
  outerP_index : |(oP - T.extP_x n r 0 ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ)
  outerQ_index : |(oQ - T.extQ_x n 0 c ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ)
  innerP_index : |(aP - T.extP_X n r 0 ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ)
  innerQ_index : |(aQ - T.extQ_X n 0 c ω : ℤ)| ≤ (⌈C_B⌉₊ : ℤ)
  step_bounds :
    ∀ t : ℤ,
      (F.sec k).stepBound (orb t) ≤ C_B * (2 + (min (t - oP).natAbs (t - oQ).natAbs : ℝ)) ^ C_B ∧
      (F.sec k).stepBound (orb t) ≤ C_B * (2 + (min (t - aP).natAbs (t - aQ).natAbs : ℝ)) ^ C_B
  outerP_shape :
    ∀ t : ℤ, min (min 0 tP) oP ≤ t → t ≤ max (max 0 tP) oP →
      h t ≤ h tP + C_B ∧ ∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
        T.x_off n ω + h t ≤ T.lam * (T.x_off n ω + h s) + C_B
  outerQ_shape :
    ∀ t : ℤ, min (min 0 tQ) oQ ≤ t → t ≤ max (max 0 tQ) oQ →
      h t ≤ h tQ + C_B ∧ ∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
        T.x_off n ω + h t ≤ T.lam * (T.x_off n ω + h s) + C_B
  innerP_shape :
    ∀ t : ℤ, min (min 0 tP) aP ≤ t → t ≤ max (max 0 tP) aP →
      h t ≤ h tP + C_B ∧ ∀ s : ℤ, min tP t ≤ s → s ≤ max tP t →
        X_off + h t ≤ T.lam * (X_off + h s) + C_B
  innerQ_shape :
    ∀ t : ℤ, min (min 0 tQ) aQ ≤ t → t ≤ max (max 0 tQ) aQ →
      h t ≤ h tQ + C_B ∧ ∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t →
        X_off + h t ≤ T.lam * (X_off + h s) + C_B
  inwardP :
    ∀ t : ℤ, min 0 tP ≤ t → t ≤ max 0 tP →
      0 ≤ h t ∧ ∀ s : ℤ, min tP t ≤ s → s ≤ max tP t → h t ≤ 2 * h s + T.x_off n ω / 12 + C_B
  inwardQ :
    ∀ t : ℤ, min 0 tQ ≤ t → t ≤ max 0 tQ →
      0 ≤ h t ∧ ∀ s : ℤ, min tQ t ≤ s → s ≤ max tQ t → h t ≤ 2 * h s + T.x_off n ω / 12 + C_B
  outer_ends :
    ∀ t : ℤ, min oP oQ ≤ t → t ≤ max oP oQ →
      ((min (t - oP).natAbs (t - oQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ T.x_off n ω + h t
  inner_ends :
    ∀ t : ℤ, min aP aQ ≤ t → t ≤ max aP aQ →
      ((min (t - aP).natAbs (t - aQ).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ X_off + h t
  outerP_disks : HasScaleTransferDisks F k orb oP ((M_idx + 1 : ℕ) : ℝ) C_B
  outerQ_disks : HasScaleTransferDisks F k orb oQ ((M_idx + 1 : ℕ) : ℝ) C_B
  innerP_disks : HasScaleTransferDisks F k orb aP ((M_idx + 1 : ℕ) : ℝ) C_B
  innerQ_disks : HasScaleTransferDisks F k orb aQ ((M_idx + 1 : ℕ) : ℝ) C_B
  moveP :
    let zP := orb tP; let zP0 := T.mainOrb n r 0 ω (T.dateP n r 0 ω)
      T.dateP n r 0 ω = tP ∧ (F.sec k).sheet zP = (F.sec k).sheet zP0 ∧
      ∃ m_turn : ℤ,
        let dP := det2 (T.mainVec n r 0 ω tP) (T.axisP n ω)
        let disp := (Real.exp (-(T.mainH n r 0 ω tP) - T.x_off n ω) * T.t_move n r c ω / dP) • T.axisP n ω
        (F.phaseLift k zP + (m_turn : ℝ) - F.phaseLift k zP0, (F.sec k).energy zP - (F.sec k).energy zP0) = disp
  moveQ :
    let zQ := orb tQ; let zQ0 := T.mainOrb n 0 c ω tQ
      (F.sec k).sheet zQ = (F.sec k).sheet zQ0 ∧
      ∃ m_turn : ℤ,
        let dQ := det2 (T.mainVec n 0 c ω tQ) (T.axisQ n ω)
        let disp := (Real.exp (-(T.mainH n 0 c ω tQ) - T.x_off n ω) * T.s_move n r c ω / dQ) • T.axisQ n ω
        norm2 ((F.phaseLift k zQ + (m_turn : ℝ) - F.phaseLift k zQ0,
          (F.sec k).energy zQ - (F.sec k).energy zQ0) - disp) ≤ C_B * Real.exp (-196 * T.D_band n ω)
  probe :
    ∀ u ≤ M_idx,
      let pOrbP := T.probeOrbP_X n r c u ω; let pHP := T.probeHP_X n r c u ω
      let pVecP := T.probeVecP_X n r c u ω; let pExtP := T.probeExtP_X n r c u ω
      let pOrbQ := T.probeOrbQ_X n r c u ω; let pHQ := T.probeHQ_X n r c u ω
      let pVecQ := T.probeVecQ_X n r c u ω; let pExtQ := T.probeExtQ_X n r c u ω
      IsConsistentSectionOrbit F k pOrbP pHP pVecP ∧ IsConsistentSectionOrbit F k pOrbQ pHQ pVecQ ∧
      |pHP tP - h tP| ≤ (T.D_band n ω)⁻¹ ∧
      |det2 (pVecP tP) (T.axisP n ω) - det2 (e tP) (T.axisP n ω)| ≤ (T.D_band n ω)⁻¹ ∧
      |(pExtP - aP : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧ |pHP pExtP + X_off| ≤ C_B ∧ |pHP aP + X_off| ≤ C_B ∧
      |pHQ tQ - h tQ| ≤ (T.D_band n ω)⁻¹ ∧
      |det2 (pVecQ tQ) (T.axisQ n ω) - det2 (e tQ) (T.axisQ n ω)| ≤ (T.D_band n ω)⁻¹ ∧
      |(pExtQ - aQ : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) ∧ |pHQ pExtQ + X_off| ≤ C_B ∧ |pHQ aQ + X_off| ≤ C_B ∧
      (F.sec k).sheet (pOrbP tP) = (F.sec k).sheet (orb tP) ∧
      (F.sec k).sheet (pOrbQ tQ) = (F.sec k).sheet (orb tQ) ∧
      (∃ m_turn : ℤ,
        let dP := det2 (e tP) (T.axisP n ω)
        let disp := (Real.exp (-(h tP) - X_off) * T.probeParamP_X n r c u ω / dP) • T.axisP n ω
        (F.phaseLift k (pOrbP tP) + (m_turn : ℝ) - F.phaseLift k (orb tP),
          (F.sec k).energy (pOrbP tP) - (F.sec k).energy (orb tP)) = disp) ∧
      (∃ m_turn : ℤ,
        let dQ := det2 (e tQ) (T.axisQ n ω)
        let disp := (Real.exp (-(h tQ) - X_off) * T.probeParamQ_X n r c u ω / dQ) • T.axisQ n ω
        (F.phaseLift k (pOrbQ tQ) + (m_turn : ℝ) - F.phaseLift k (orb tQ),
          (F.sec k).energy (pOrbQ tQ) - (F.sec k).energy (orb tQ)) = disp)
  tiny : ∀ l : Fin 216, TinyEntry T ω C_B c_vel n r c l
  recordP : IsOutwardRecordAt F k orb (e oP) oP T.pOnLeft ℓ_n C_B
  recordQ : IsOutwardRecordAt F k orb (e oQ) oQ (!T.pOnLeft) ℓ_n C_B

end ArrayEntry

/-- Bounds valid at a single sufficiently large index. -/
structure ArrayStage {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (M_idx : ℕ) (ω : T.Ω) (C_B c_vel : ℝ) (n : ℕ) : Prop where
  size : M_idx < T.arrSize n
  band_lower : 1 ≤ T.D_band n ω
  band_upper : T.D_band n ω ≤ T.b_edge n ω
  edge_upper : T.b_edge n ω < 2 * T.D_band n ω
  width : (1 / 32 : ℝ) * T.D_band n ω ≤ min (T.x_off n ω) (T.b_edge n ω - T.x_off n ω)
  axisP_unit : norm2 (T.axisP n ω) = 1
  axisQ_unit : norm2 (T.axisQ n ω) = 1
  t_zero : ∀ r ≤ M_idx, T.t_move n r 0 ω = 0
  s_zero : ∀ c ≤ M_idx, T.s_move n 0 c ω = 0
  cell : ∀ r ≤ M_idx, ∀ c ≤ M_idx, ArrayEntry T M_idx ω C_B c_vel n r c

/-- Almost-sure bundle of all regularity, distinctness, interval, label, and prelimit two-peak
array properties at a single sample `ω : T.Ω` for index horizon `M_idx`. -/
structure GoodTwoPeakOmega {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (D_exc : Set ℝ) (M_idx : ℕ) (ω : T.Ω) : Prop where
  intervals : -3 ≤ T.aL ω ∧ T.aL ω < T.bL ω ∧ T.bL ω ≤ 3 ∧
    -3 ≤ T.aR ω ∧ T.aR ω < T.bR ω ∧ T.bR ω ≤ 3 ∧
    (∀ i, T.s_pos i ω ∈ Ioo (T.aL ω) (T.bL ω)) ∧
    (∀ j, T.t_pos j ω ∈ Ioo (T.aR ω) (T.bR ω))
  labels : (T.P_mark 0 ω).label = (T.X ω).label ∧
    (T.Q_mark 0 ω).label = (T.Z ω).label ∧
    (∀ i, T.sP i ω ≠ 0 ∧ |T.sP i ω| < C ∧
      (T.P_mark i ω).label.multiplier = (if T.pOnLeft then -1 else 1) * T.sP i ω / (2 * Real.pi) ^ 2 ∧
      (T.P_mark i ω).label.schedule = (if 0 < T.sP i ω then .constant else .alternating (D_minus / D_plus)) ∧
      ((T.P_mark i ω).label.scale = 2 * Real.pi * D_plus / |T.sP i ω| ∨
        (T.P_mark i ω).label.scale = 2 * Real.pi * D_minus / |T.sP i ω|)) ∧
    (∀ j, T.sQ j ω ≠ 0 ∧ |T.sQ j ω| < C ∧
      (T.Q_mark j ω).label.multiplier = (if T.pOnLeft then 1 else -1) * T.sQ j ω / (2 * Real.pi) ^ 2 ∧
      (T.Q_mark j ω).label.schedule = (if 0 < T.sQ j ω then .constant else .alternating (D_minus / D_plus)) ∧
      ((T.Q_mark j ω).label.scale = 2 * Real.pi * D_plus / |T.sQ j ω| ∨
        (T.Q_mark j ω).label.scale = 2 * Real.pi * D_minus / |T.sQ j ω|))
  reg_marks :
    (∀ i, (T.P_mark i ω).label.scale ∉ D_exc ∧
      (r22FrameFamily D_plus D_minus (r22FrameIdx D_plus D_minus (!T.pOnLeft) (T.P_mark i ω).encode)
        (T.P_mark i ω).label.scale).det = (T.P_mark i ω).label.multiplier ∧
      ∃ χ : ℝ, IsScheduleRegular (T.P_mark i ω).label.scale (T.P_mark i ω).label.schedule
        (T.P_mark i ω).point (T.P_mark i ω).E (T.P_mark i ω).Y χ) ∧
    (∀ j, (T.Q_mark j ω).label.scale ∉ D_exc ∧
      (r22FrameFamily D_plus D_minus (r22FrameIdx D_plus D_minus T.pOnLeft (T.Q_mark j ω).encode)
        (T.Q_mark j ω).label.scale).det = (T.Q_mark j ω).label.multiplier ∧
      ∃ χ : ℝ, IsScheduleRegular (T.Q_mark j ω).label.scale (T.Q_mark j ω).label.schedule
        (T.Q_mark j ω).point (T.Q_mark j ω).E (T.Q_mark j ω).Y χ)
  distinct_s : ∀ i₁ i₂, i₁ ≠ i₂ → T.s_pos i₁ ω ≠ T.s_pos i₂ ω
  distinct_t : ∀ j₁ j₂, j₁ ≠ j₂ → T.t_pos j₁ ω ≠ T.t_pos j₂ ω
  cross_P : ∀ i j : ℕ,
    let W := T.P_mark i ω
    let B := r22FrameFamily D_plus D_minus (r22FrameIdx D_plus D_minus (!T.pOnLeft) W.encode) W.label.scale
    let z₀ := canonicalRadianLift W.point.2
    let z_t := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 (T.t_pos j ω)))
    let y_t := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 (T.t_pos j ω)
    let e_t := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y (T.t_pos j ω)
    B.det * det2 e_t y_t = 1 ∧ ∃ χ_t : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_t e_t y_t χ_t
  cross_Q : ∀ i j : ℕ,
    let W := T.Q_mark j ω
    let B := r22FrameFamily D_plus D_minus (r22FrameIdx D_plus D_minus T.pOnLeft W.encode) W.label.scale
    let z₀ := canonicalRadianLift W.point.2
    let z_s := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 (T.s_pos i ω)))
    let y_s := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 (T.s_pos i ω)
    let e_s := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y (T.s_pos i ω)
    B.det * det2 e_s y_s = 1 ∧ ∃ χ_s : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_s e_s y_s χ_s
  D_top : Tendsto (fun n => T.D_band n ω) atTop atTop
  moves : ∀ r ≤ M_idx, ∀ c ≤ M_idx,
    (1 ≤ r → Tendsto (fun n => T.s_move n r c ω) atTop (𝓝 (T.s_pos (r - 1) ω))) ∧
    (1 ≤ c → Tendsto (fun n => T.t_move n r c ω) atTop (𝓝 (T.t_pos (c - 1) ω))) ∧
    (∀ u ≤ M_idx, T.probeLimP_X r c u ω ≠ 0 ∧ T.probeLimQ_X r c u ω ≠ 0 ∧
      Tendsto (fun n => T.probeParamP_X n r c u ω) atTop (𝓝 (T.probeLimP_X r c u ω)) ∧
      Tendsto (fun n => T.probeParamQ_X n r c u ω) atTop (𝓝 (T.probeLimQ_X r c u ω))) ∧
    (∀ u₁ ≤ M_idx, ∀ u₂ ≤ M_idx, u₁ ≠ u₂ →
      T.probeLimP_X r c u₁ ω ≠ T.probeLimP_X r c u₂ ω ∧
      T.probeLimQ_X r c u₁ ω ≠ T.probeLimQ_X r c u₂ ω) ∧
    (∀ l : Fin 215, Tendsto (fun n =>
      |T.tinyParam n r c ⟨l.val, Nat.lt_trans l.isLt (by omega)⟩ ω| /
        |T.tinyParam n r c ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ ω|) atTop atTop)
  anchor_P : ∀ i < M_idx, ∃ sh₀ : Bool,
    let sh_in : Bool := if T.pOnLeft then sh₀ else (if 0 < T.sP i ω then sh₀ else !sh₀)
    (∀ᶠ n in atTop, (F.sec (ks (T.sub n))).sheet (T.mainOrb n (i + 1) 0 ω (T.extP_x n (i + 1) 0 ω)) = sh₀) ∧
    (T.P_mark i ω).label.scale =
      2 * Real.pi * (if 0 < T.sP i ω then sheetD D_plus D_minus sh_in else D_plus) / |T.sP i ω| ∧
    (T.P_mark i ω).point.1.val = (if 0 < T.sP i ω then 0 else if sh_in then 0 else 1) ∧
    Tendsto (fun n => (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n)))
      (T.mainOrb n (i + 1) 0 ω (T.extP_x n (i + 1) 0 ω))) atTop (𝓝 (T.sP i ω)) ∧
    Tendsto (fun n =>
      let k := ks (T.sub n); let oP := T.extP_x n (i + 1) 0 ω; let z := T.mainOrb n (i + 1) 0 ω oP
      let s := (F.sec k).action (h_mult k) z
      let qr := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
      let pr := qr - 2 * Real.pi * F.delay k ((F.sec k).sheet z) ((F.sec k).energy z)
      if T.pOnLeft then ((qr : RadianCircle), (pr : RadianCircle))
      else (-(pr : RadianCircle), -(qr : RadianCircle))) atTop (𝓝 (T.P_mark i ω).point.2) ∧
    Tendsto (fun n =>
      let k := ks (T.sub n); let oP := T.extP_x n (i + 1) 0 ω; let z := T.mainOrb n (i + 1) 0 ω oP
      let s := (F.sec k).action (h_mult k) z
      let B_in := if T.pOnLeft then actionFrame s else actionFrame s * reversalFrame
      Real.exp (T.mainH n (i + 1) 0 ω oP + T.x_off n ω) •
        matApp B_in⁻¹ (T.mainVec n (i + 1) 0 ω oP)) atTop (𝓝 (T.P_mark i ω).E)
  anchor_Q : ∀ j < M_idx, ∃ sh₀ : Bool,
    let sh_in : Bool := if T.pOnLeft then (if 0 < T.sQ j ω then sh₀ else !sh₀) else sh₀
    (∀ᶠ n in atTop, (F.sec (ks (T.sub n))).sheet (T.mainOrb n 0 (j + 1) ω (T.extQ_x n 0 (j + 1) ω)) = sh₀) ∧
    (T.Q_mark j ω).label.scale =
      2 * Real.pi * (if 0 < T.sQ j ω then sheetD D_plus D_minus sh_in else D_plus) / |T.sQ j ω| ∧
    (T.Q_mark j ω).point.1.val = (if 0 < T.sQ j ω then 0 else if sh_in then 0 else 1) ∧
    Tendsto (fun n => (F.sec (ks (T.sub n))).action (h_mult (ks (T.sub n)))
      (T.mainOrb n 0 (j + 1) ω (T.extQ_x n 0 (j + 1) ω))) atTop (𝓝 (T.sQ j ω)) ∧
    Tendsto (fun n =>
      let k := ks (T.sub n); let oQ := T.extQ_x n 0 (j + 1) ω; let z := T.mainOrb n 0 (j + 1) ω oQ
      let s := (F.sec k).action (h_mult k) z
      let qr := 2 * Real.pi * (F.phaseLift k z + if s < 0 then (1 / 2 : ℝ) else 0)
      let pr := qr - 2 * Real.pi * F.delay k ((F.sec k).sheet z) ((F.sec k).energy z)
      if T.pOnLeft then (-(pr : RadianCircle), -(qr : RadianCircle))
      else ((qr : RadianCircle), (pr : RadianCircle))) atTop (𝓝 (T.Q_mark j ω).point.2) ∧
    Tendsto (fun n =>
      let k := ks (T.sub n); let oQ := T.extQ_x n 0 (j + 1) ω; let z := T.mainOrb n 0 (j + 1) ω oQ
      let s := (F.sec k).action (h_mult k) z
      let B_in := if T.pOnLeft then actionFrame s * reversalFrame else actionFrame s
      Real.exp (T.mainH n 0 (j + 1) ω oQ + T.x_off n ω) •
        matApp B_in⁻¹ (T.mainVec n 0 (j + 1) ω oQ)) atTop (𝓝 (T.Q_mark j ω).E)
  array_laws : ∃ (C_B c_vel : ℝ) (n₀ : ℕ), 1 ≤ C_B ∧ 0 < c_vel ∧ ∀ n ≥ n₀,
    ArrayStage T M_idx ω C_B c_vel n

theorem ae_goodTwoPeakOmega {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hR23 : RegularProfilesProp) (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    {D_exc : Set ℝ} (hD_cnt : D_exc.Countable) (M_idx : ℕ) :
    ∀ᵐ ω ∂T.π, GoodTwoPeakOmega T D_exc M_idx ω := by
  let _ := T.mΩ
  obtain ⟨hreg_ae, _, hgrid_ae⟩ := ae_twoPeak_grid_good hR23 hDp hDm T hD_cnt
  filter_upwards [T.intervals_sub, T.action_labels, hreg_ae, hgrid_ae,
    T.prelimit_two_peak_laws M_idx] with ω hiv hlab hreg hgrid hpre
  obtain ⟨hDtop, hmoves, hancP, hancQ, hlaw⟩ := hpre
  refine ⟨hiv, hlab, ⟨hreg.2.2.1, hreg.2.2.2.1⟩, hgrid.1, hgrid.2.1, hgrid.2.2.1, hgrid.2.2.2,
    hDtop, hmoves, hancP, hancQ, ?_⟩
  obtain ⟨C_B, c_vel, n₀, hB, hv, hL⟩ := hlaw
  refine ⟨C_B, c_vel, n₀, hB, hv, fun n hn => ?_⟩
  have a := hL n hn
  refine ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1,
    a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.1, fun r hr c hc => ?_⟩
  have entry := a.2.2.2.2.2.2.2.2.2 r hr c hc
  have comparison := entry.2.2.2.2.2.2.2
  have velocity := comparison.2.2.2.2.2.2
  have heights := velocity.2.2.2.2.2
  have minima := heights.2.2.2.2
  have indices := minima.2.2.2.2
  have shape := indices.2.2.2.2
  have inward := shape.2.2.2.2.2
  have disks := inward.2.2.2.2
  have motion := disks.2.2.2.2
  refine ⟨entry.1, entry.2.1, entry.2.2.1, entry.2.2.2.1, entry.2.2.2.2.1, entry.2.2.2.2.2.1, entry.2.2.2.2.2.2.1,
    comparison.1, comparison.2.1, comparison.2.2.1, comparison.2.2.2.1, comparison.2.2.2.2.1, comparison.2.2.2.2.2.1,
    velocity.1, velocity.2.1, velocity.2.2.1, velocity.2.2.2.1, velocity.2.2.2.2.1,
    heights.1, heights.2.1, heights.2.2.1, heights.2.2.2.1,
    minima.1, minima.2.1, minima.2.2.1, minima.2.2.2.1,
    indices.1, indices.2.1, indices.2.2.1, indices.2.2.2.1,
    shape.1, shape.2.1, shape.2.2.1, shape.2.2.2.1, shape.2.2.2.2.1,
    inward.1, inward.2.1, inward.2.2.1, inward.2.2.2.1,
    disks.1, disks.2.1, disks.2.2.1, disks.2.2.2.1,
    motion.1, motion.2.1, motion.2.2.1, ?_, motion.2.2.2.2.1, motion.2.2.2.2.2⟩
  intro l
  have tiny := motion.2.2.2.1 l
  have outer := tiny.2.2.2.2.2.2.2
  have shape := outer.2.2.2.2.2
  have records := shape.2.2.2.2.2.2.2
  exact ⟨tiny.1, tiny.2.1, tiny.2.2.1, tiny.2.2.2.1, tiny.2.2.2.2.1, tiny.2.2.2.2.2.1, tiny.2.2.2.2.2.2.1,
    outer.1, outer.2.1, outer.2.2.1, outer.2.2.2.1, outer.2.2.2.2.1,
    shape.1, shape.2.1, shape.2.2.1, shape.2.2.2.1, shape.2.2.2.2.1, shape.2.2.2.2.2.1, shape.2.2.2.2.2.2.1,
    records.1, records.2.1, records.2.2.1, records.2.2.2⟩

/-! ## 3. Operator Norm Bound & `DeepArmMotionOutput` Monotonicity -/

lemma eucOpNorm_returnDeriv_le_two_mul_stepBound {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e) (t : ℤ) :
    eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ 2 * (F.sec k).stepBound (orb t) := by
  have hBz : 0 ≤ (F.sec k).stepBound (orb t) := by linarith [(hcons.2 t).2.2.2.2.2.2.1]
  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact (eucOpNorm_returnDeriv_le_stepBound hcons t).trans (mul_le_mul_of_nonneg_right hsq2 hBz)

/-- Monotonicity of `DeepArmMotionOutput` in `C_tr` whenever all stop heights satisfy `0 ≤ H u_s`. -/
def deepArmMotionOutput_mono_Ctr {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {J_peak : ℤ} {goNeg : Bool} {armLen splitIdx : ℕ}
    {v_J : ℝ × ℝ} {d_J κ C_tr₁ C_tr₂ C_adj M_cut : ℝ}
    (h1 : 1 ≤ C_tr₁) (hle : C_tr₁ ≤ C_tr₂)
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J d_J κ C_tr₁ C_adj M_cut)
    (hH_nn : ∀ s : Fin (out.numBlocks + 1),
      0 ≤ H (if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ))) :
    DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J d_J κ C_tr₂ C_adj M_cut :=
  have hAle : max (4 * Real.sqrt 2 * C_tr₁) C_tr₁ + 1 ≤ max (4 * Real.sqrt 2 * C_tr₂) C_tr₂ + 1 := by
    have hmul : 4 * Real.sqrt 2 * C_tr₁ ≤ 4 * Real.sqrt 2 * C_tr₂ :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith [max_le_max hmul hle]
  have hA1_pos : 0 ≤ max (4 * Real.sqrt 2 * C_tr₁) C_tr₁ + 1 := by
    have : 0 ≤ C_tr₁ := by linarith
    linarith [le_max_right (4 * Real.sqrt 2 * C_tr₁) C_tr₁]
  { numBlocks := out.numBlocks, idx := out.idx, idx_zero := out.idx_zero,
    idx_strictMono := out.idx_strictMono, idx_le := out.idx_le, u_arm := out.u_arm,
    boundary_running_min := out.boundary_running_min, boundary_deep := out.boundary_deep,
    boundary_drop := out.boundary_drop, last_stop := out.last_stop, split_mem := out.split_mem,
    u_arm_peak := out.u_arm_peak,
    boundary_bounds := fun s => by
      have hb := out.boundary_bounds s
      refine ⟨hb.1, hb.2.1, hb.2.2.1, fun t ht => ⟨(hb.2.2.2.1 t ht).1, (hb.2.2.2.1 t ht).2.trans ?_⟩, hb.2.2.2.2⟩
      set m_s := H (if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ))
      have hm_ge : (1 : ℝ) ≤ 2 + m_s := by linarith [hH_nn s]
      have hpow := Real.rpow_le_rpow_of_exponent_le hm_ge hAle
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hAle hpow (Real.rpow_nonneg (by linarith) _) (by linarith)) (Real.exp_pos _).le) (norm_nonneg t),
    block_bounds := fun r => by
      have hb := out.block_bounds r
      set m_r := H (if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ))
      have hm_ge : (1 : ℝ) ≤ 2 + m_r := by linarith [hH_nn r.castSucc]
      have hpow := Real.rpow_le_rpow_of_exponent_le hm_ge hAle
      have hA_mul : (max (4 * Real.sqrt 2 * C_tr₁) C_tr₁ + 1) * (2 + m_r) ^ (max (4 * Real.sqrt 2 * C_tr₁) C_tr₁ + 1) ≤
          (max (4 * Real.sqrt 2 * C_tr₂) C_tr₂ + 1) * (2 + m_r) ^ (max (4 * Real.sqrt 2 * C_tr₂) C_tr₂ + 1) :=
        mul_le_mul hAle hpow (Real.rpow_nonneg (by linarith) _) (by linarith)
      refine ⟨fun i hi => ?_, hb.2⟩
      have hbi := hb.1 i hi
      refine ⟨hbi.1, hbi.2.1, hbi.2.2.1, fun t ht => ⟨(hbi.2.2.2.1 t ht).1.trans ?_, (hbi.2.2.2.1 t ht).2.trans ?_⟩,
        fun t ht => (hbi.2.2.2.2 t ht).trans ?_⟩
      · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (eucOpNorm_nonneg _)
        have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_mul (by norm_num : (0 : ℝ) ≤ 4))
          (mul_nonneg (Real.exp_pos (-m_r - 24 * κ * m_r)).le (norm_nonneg t))
        dsimp only [m_r] at h1'; linarith
      · have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_mul (by norm_num : (0 : ℝ) ≤ 2))
          (mul_nonneg (mul_nonneg (eucOpNorm_nonneg (transferMat (F.sec k).returnDeriv orb
            (if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ)) i))
            (Real.exp_pos (-m_r)).le) (norm_nonneg t))
        dsimp only [m_r] at h1'; linarith
      · have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_mul (by positivity : (0 : ℝ) ≤ 8 * Real.sqrt 2))
          (mul_nonneg (eucOpNorm_nonneg (transferMat (F.sec k).returnDeriv orb
            (if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ)) i))
            (Real.exp_pos (-m_r)).le)
        dsimp only [m_r] at h1'; linarith }

end

end SmallParameterStandardMap.R22.Step6
