module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2a_StageProbeLaw

@[expose] public section

/-!
# `R18` Step 9b3b2b: Exact Almost-Sure Probe Geometry & Rescaled-Coordinate Comparison

Proves `xProbe_param_bounds_and_rescale` and `AsymptoticMainArraySeq.stageLaw_ae_probe_geometry`:
almost surely under `A.stageLaw hℓ_nn hℓ_lt n`, every `X`-probe (`P` and `Q`) and every tiny
`P`-probe (`l : Fin 216`) locks its peak dates (`tP`, `tQ`), sheet, height bin, transverse
determinant, valley vector `e 0`, exact signed-axis displacement, compact `X`-probe parameters
in `[-2, 2]`, and the `4 * η` rescaled-coordinate comparison.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## 5. Exact Probe Geometry & Rescaled-Coordinate Comparison -/

/-- Pure real arithmetic lemma for `X`-probe parameters: for two points in the same depth-`n_X`
dyadic cell with `n_X = ⌈(H_hat + X_off) / log 2⌉`, `H ∈ [H_hat, H_hat + 1 / D_band)`,
`100 ≤ D_band`, and `d ∈ [1 / √2, 1]`, we have `|param| ≤ 2`, and `|param| ≤ η` implies
`|dyadicFloorRescale n_X y' - dyadicFloorRescale n_X y| ≤ 4 * η`. -/
lemma xProbe_param_bounds_and_rescale {D_band H_hat H X_off d y y' : ℝ} {n_X : ℕ}
    (hDb100 : 100 ≤ D_band) (hd_lo : 1 / Real.sqrt 2 ≤ d) (hd_hi : d ≤ 1)
    (hH_lo : H_hat ≤ H) (hH_hi : H < H_hat + 1 / D_band)
    (hHX_nn : 0 ≤ H_hat + X_off)
    (hnX : n_X = Nat.ceil ((H_hat + X_off) / Real.log 2))
    (hsame : dyadicFloor n_X y' = dyadicFloor n_X y) :
    let param := d * Real.exp (H + X_off) * (y' - y)
    |param| ≤ 2 ∧
    (∀ η : ℝ, |param| ≤ η →
      |dyadicFloorRescale n_X y' - dyadicFloorRescale n_X y| ≤ 4 * η) := by
  intro param
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n_X := by positivity
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_lo
  have hdiff_eq : y' - y = ((2 : ℝ) ^ n_X)⁻¹ * (dyadicFloorRescale n_X y' - dyadicFloorRescale n_X y) := by
    unfold dyadicFloorRescale
    rw [hsame]
    have hsub : (2 : ℝ) ^ n_X * y' - (dyadicFloor n_X y : ℝ) - ((2 : ℝ) ^ n_X * y - (dyadicFloor n_X y : ℝ)) =
        (2 : ℝ) ^ n_X * (y' - y) := by ring
    rw [hsub]; field_simp [h2n_pos.ne']
  have hresc_le1 : |dyadicFloorRescale n_X y' - dyadicFloorRescale n_X y| ≤ 1 := by
    have h1 := dyadicFloorRescale_mem_Ico n_X y
    have h2 := dyadicFloorRescale_mem_Ico n_X y'
    exact abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hpow_eq : ((2 : ℝ) ^ n_X)⁻¹ = Real.exp (-(n_X : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos]
  have hnX_ge : H_hat + X_off ≤ (n_X : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp (hnX ▸ Nat.le_ceil _)
  have hnX_lt : (n_X : ℝ) * Real.log 2 < H_hat + X_off + Real.log 2 := by
    have h1 : (n_X : ℝ) < (H_hat + X_off) / Real.log 2 + 1 :=
      hnX ▸ Nat.ceil_lt_add_one (div_nonneg hHX_nn hlog2.le)
    have h2 := (lt_div_iff₀ hlog2).mp (by linarith : (n_X : ℝ) - 1 < (H_hat + X_off) / Real.log 2)
    linarith
  have he100 : Real.exp (1 / D_band) ≤ 2 := by
    have h1 : 1 / D_band ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hDb100
    have h2 := Real.exp_bound (x := (1 / 100 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h2
    exact (Real.exp_le_exp.mpr h1).trans (by linarith [(abs_le.mp h2).2])
  let coeff := d * Real.exp (H + X_off) * ((2 : ℝ) ^ n_X)⁻¹
  have hcoeff_pos : 0 < coeff := by positivity
  have hparam_eq : param = coeff * (dyadicFloorRescale n_X y' - dyadicFloorRescale n_X y) := by
    dsimp only [param, coeff]; rw [hdiff_eq]; ring
  have hcoeff_le2 : coeff ≤ 2 := by
    dsimp only [coeff]; rw [hpow_eq]
    calc d * Real.exp (H + X_off) * Real.exp (-(n_X : ℝ) * Real.log 2)
        ≤ 1 * Real.exp (H + X_off - (n_X : ℝ) * Real.log 2) := by
          rw [mul_assoc, ← Real.exp_add, show H + X_off + -(n_X : ℝ) * Real.log 2 = H + X_off - (n_X : ℝ) * Real.log 2 by ring]
          exact mul_le_mul_of_nonneg_right hd_hi (Real.exp_pos _).le
      _ ≤ Real.exp (1 / D_band) := by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := he100
  have hcoeff_ge : 1 / 4 ≤ coeff := by
    dsimp only [coeff]; rw [hpow_eq]
    have hsqrt2 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
      rw [div_le_div_iff₀ two_pos (Real.sqrt_pos.mpr two_pos)]
      have : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left two_pos.le]; norm_num
      linarith
    have hexp_ge : 1 / 2 ≤ Real.exp (H + X_off - (n_X : ℝ) * Real.log 2) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ d * Real.exp (H + X_off - (n_X : ℝ) * Real.log 2) :=
          mul_le_mul (hsqrt2.trans hd_lo) hexp_ge (by norm_num) hd_pos.le
      _ = d * Real.exp (H + X_off) * Real.exp (-(n_X : ℝ) * Real.log 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ⟨?_, fun η hη => ?_⟩
  · rw [hparam_eq, abs_mul, abs_of_pos hcoeff_pos]
    exact (mul_le_mul_of_nonneg_left hresc_le1 hcoeff_pos.le).trans (by linarith)
  · rw [hparam_eq, abs_mul, abs_of_pos hcoeff_pos] at hη
    have : (1 / 4 : ℝ) * |dyadicFloorRescale n_X y' - dyadicFloorRescale n_X y| ≤ η :=
      (mul_le_mul_of_nonneg_right hcoeff_ge (abs_nonneg _)).trans hη
    linarith

/-- Helper extracting `H`, `d`, `e 0`, and `sheet` comparisons from shared `(D_band, θ)` (and `j` at `P`). -/
private lemma r15Tag_pair_comparisons {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} {B_torus GoodDisk : Set Torus} {C_B C₃ C₄ : ℝ} {m₀ : ℕ}
    {a_ref d_shape ρ β D_band : ℝ} (hDb100 : 100 ≤ D_band) (hβ_nn : 0 ≤ β)
    {θ : R15Tag} {x x' : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hx' : x' ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDbx : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band)
    (hDbx' : dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal = D_band)
    (hθx : r15TagOf SL β x = θ) (hθx' : r15TagOf SL β x' = θ) :
    let tP := valleyPDate (SL.H x) x.2.2
    let tP' := valleyPDate (SL.H x') x'.2.2
    let tQ := valleyQDate (SL.H x) x.2.2
    let tQ' := valleyQDate (SL.H x') x'.2.2
    tQ' = tQ ∧
    (F.sec k_s).sheet (x'.1 tP') = (F.sec k_s).sheet (x.1 tP) ∧
    (F.sec k_s).sheet (x'.1 tQ) = (F.sec k_s).sheet (x.1 tQ) ∧
    θ.bHat D_band ≤ SL.H x tQ ∧ SL.H x tQ < θ.bHat D_band + 1 / D_band ∧
    |SL.H x' tQ - SL.H x tQ| ≤ D_band⁻¹ ∧
    1 / Real.sqrt 2 ≤ det2 (x.2.1 tP) (unitSectorAxis θ.s_P) ∧ det2 (x.2.1 tP) (unitSectorAxis θ.s_P) ≤ 1 ∧
    1 / Real.sqrt 2 ≤ det2 (x.2.1 tQ) (unitSectorAxis θ.s_Q) ∧ det2 (x.2.1 tQ) (unitSectorAxis θ.s_Q) ≤ 1 ∧
    |det2 (x'.2.1 tP') (unitSectorAxis θ.s_P) - det2 (x.2.1 tP) (unitSectorAxis θ.s_P)| ≤ D_band⁻¹ ∧
    |det2 (x'.2.1 tQ) (unitSectorAxis θ.s_Q) - det2 (x.2.1 tQ) (unitSectorAxis θ.s_Q)| ≤ D_band⁻¹ ∧
    norm2 (x'.2.1 0 - x.2.1 0) ≤ 2 * Real.exp (-Real.sqrt D_band) := by
  intro tP tP' tQ tQ'
  have hDb_pos : 0 < D_band := by linarith
  have htQ_eq : tQ' = tQ := (congrArg R15Tag.tQ hθx').trans (congrArg R15Tag.tQ hθx).symm
  have hshP : (F.sec k_s).sheet (x'.1 tP') = (F.sec k_s).sheet (x.1 tP) :=
    (congrArg R15Tag.sh_P hθx').trans (congrArg R15Tag.sh_P hθx).symm
  have hshQ : (F.sec k_s).sheet (x'.1 tQ) = (F.sec k_s).sheet (x.1 tQ) := by
    have h1 := (congrArg R15Tag.sh_Q hθx').trans (congrArg R15Tag.sh_Q hθx).symm
    change (F.sec k_s).sheet (x'.1 tQ') = (F.sec k_s).sheet (x.1 tQ) at h1
    rwa [htQ_eq] at h1
  have hbin_diff : ∀ {u v s : ℝ}, 0 < s → Int.floor (u * s) = Int.floor (v * s) → |u - v| ≤ s⁻¹ := fun {u v s} hs heq => by
    have h1 := Int.floor_le (u * s); have h2 := Int.lt_floor_add_one (u * s)
    have h3 := Int.floor_le (v * s); have h4 := Int.lt_floor_add_one (v * s)
    rw [heq] at h1 h2
    have hab : |(u - v) * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hs] at hab
    have := div_le_div_of_nonneg_right hab hs.le
    rwa [mul_div_cancel_right₀ _ hs.ne', one_div] at this
  have hHQx : SL.H x tQ = (valleySmallerRise (SL.H x) x.2.2).toReal :=
    (valley_H_Q_eq_and_nonneg_H_P SL hx.1.1 (lt_of_le_of_lt bot_le hx.1.2.1) hx.1.2.2.1).1
  have hHQx' : SL.H x' tQ' = (valleySmallerRise (SL.H x') x'.2.2).toReal :=
    (valley_H_Q_eq_and_nonneg_H_P SL hx'.1.1 (lt_of_le_of_lt bot_le hx'.1.2.1) hx'.1.2.2.1).1
  have hb_fl_x : Int.floor (SL.H x tQ * D_band) = θ.b_bin := by
    have h1 := congrArg R15Tag.b_bin hθx; dsimp only [r15TagOf] at h1; rwa [hDbx, ← hHQx] at h1
  have hb_fl_x' : Int.floor (SL.H x' tQ * D_band) = θ.b_bin := by
    have h1 := congrArg R15Tag.b_bin hθx'; dsimp only [r15TagOf] at h1; rwa [hDbx', ← hHQx', htQ_eq] at h1
  have hb_lo : θ.bHat D_band ≤ SL.H x tQ := by
    unfold R15Tag.bHat; rw [div_le_iff₀ hDb_pos, ← hb_fl_x]; exact Int.floor_le _
  have hb_hi : SL.H x tQ < θ.bHat D_band + 1 / D_band := by
    unfold R15Tag.bHat; rw [← add_div, lt_div_iff₀ hDb_pos, ← hb_fl_x]; exact Int.lt_floor_add_one _
  have hHQ_diff : |SL.H x' tQ - SL.H x tQ| ≤ D_band⁻¹ := hbin_diff hDb_pos (hb_fl_x'.trans hb_fl_x.symm)
  have hunit_x : ∀ t : ℤ, normSq2 (x.2.1 t) = 1 := fun t => by
    have hcons := isConsistentSectionOrbit_of_lowerPair SL hx.1.2.2.2.2.2.2.1.2.2.2.2.1
    have hsq := congrArg (· ^ 2) (hcons.2 t).2.2.2.2.1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
  have hdet_bounds : ∀ (t : ℤ) (s : Fin 4), signedPeakSector (x.2.1 t) = s →
      1 / Real.sqrt 2 ≤ det2 (x.2.1 t) (unitSectorAxis s) ∧ det2 (x.2.1 t) (unitSectorAxis s) ≤ 1 := fun t s hs => by
    have hsp := signedPeakSector_spec (hunit_x t); rw [hs] at hsp
    refine ⟨hsp.2.1, ?_⟩
    have hvsq : normSq2 (unitSectorAxis s) = 1 := by
      have h1 := hsp.1; unfold norm2 at h1
      have hsq := congrArg (· ^ 2) h1
      rwa [Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
    have hcs : (det2 (x.2.1 t) (unitSectorAxis s)) ^ 2 ≤ normSq2 (x.2.1 t) * normSq2 (unitSectorAxis s) := by
      unfold det2 normSq2; nlinarith [sq_nonneg ((x.2.1 t).1 * (unitSectorAxis s).1 + (x.2.1 t).2 * (unitSectorAxis s).2)]
    rw [hunit_x t, hvsq, mul_one] at hcs
    nlinarith [sq_nonneg (det2 (x.2.1 t) (unitSectorAxis s) - 1)]
  have hsPx : signedPeakSector (x.2.1 tP) = θ.s_P := congrArg R15Tag.s_P hθx
  have hsPx' : signedPeakSector (x'.2.1 tP') = θ.s_P := congrArg R15Tag.s_P hθx'
  have hsQx : signedPeakSector (x.2.1 tQ) = θ.s_Q := congrArg R15Tag.s_Q hθx
  have hsQx' : signedPeakSector (x'.2.1 tQ') = θ.s_Q := congrArg R15Tag.s_Q hθx'
  have hdP_b := hdet_bounds tP θ.s_P hsPx
  have hdQ_b := hdet_bounds tQ θ.s_Q hsQx
  have hdP_diff : |det2 (x'.2.1 tP') (unitSectorAxis θ.s_P) - det2 (x.2.1 tP) (unitSectorAxis θ.s_P)| ≤ D_band⁻¹ := by
    have h1 := congrArg R15Tag.dP_bin hθx; have h2 := congrArg R15Tag.dP_bin hθx'
    dsimp only [r15TagOf] at h1 h2
    rw [hDbx, hsPx] at h1; rw [hDbx', hsPx'] at h2
    exact hbin_diff hDb_pos (h2.trans h1.symm)
  have hdQ_diff : |det2 (x'.2.1 tQ) (unitSectorAxis θ.s_Q) - det2 (x.2.1 tQ) (unitSectorAxis θ.s_Q)| ≤ D_band⁻¹ := by
    have h1 := congrArg R15Tag.dQ_bin hθx; have h2 := congrArg R15Tag.dQ_bin hθx'
    dsimp only [r15TagOf] at h1 h2
    change Int.floor (det2 (x.2.1 tQ) (unitSectorAxis (signedPeakSector (x.2.1 tQ))) *
      dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) = θ.dQ_bin at h1
    change Int.floor (det2 (x'.2.1 tQ') (unitSectorAxis (signedPeakSector (x'.2.1 tQ'))) *
      dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal) = θ.dQ_bin at h2
    rw [hDbx, hsQx] at h1; rw [hDbx', hsQx', htQ_eq] at h2
    exact hbin_diff hDb_pos (h2.trans h1.symm)
  have hez_diff : norm2 (x'.2.1 0 - x.2.1 0) ≤ 2 * Real.exp (-Real.sqrt D_band) := by
    have h1 := congrArg R15Tag.ez_bin hθx; have h2 := congrArg R15Tag.ez_bin hθx'
    dsimp only [r15TagOf] at h1 h2
    rw [hDbx] at h1; rw [hDbx'] at h2
    have hfst := hbin_diff (Real.exp_pos (r15LD β D_band)) ((congrArg Prod.fst h2).trans (congrArg Prod.fst h1).symm)
    have hsnd := hbin_diff (Real.exp_pos (r15LD β D_band)) ((congrArg Prod.snd h2).trans (congrArg Prod.snd h1).symm)
    rw [← Real.exp_neg] at hfst hsnd
    have he_le : Real.exp (-r15LD β D_band) ≤ Real.exp (-Real.sqrt D_band) :=
      Real.exp_le_exp.mpr (by unfold r15LD; nlinarith)
    have hsq : normSq2 (x'.2.1 0 - x.2.1 0) ≤ (2 * Real.exp (-Real.sqrt D_band)) ^ 2 := by
      unfold normSq2
      have ha : |(x'.2.1 0 - x.2.1 0).1| ≤ Real.exp (-Real.sqrt D_band) := hfst.trans he_le
      have hb : |(x'.2.1 0 - x.2.1 0).2| ≤ Real.exp (-Real.sqrt D_band) := hsnd.trans he_le
      have hsq1 : ((x'.2.1 0 - x.2.1 0).1) ^ 2 ≤ (Real.exp (-Real.sqrt D_band)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      have hsq2 : ((x'.2.1 0 - x.2.1 0).2) ^ 2 ≤ (Real.exp (-Real.sqrt D_band)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      nlinarith [sq_nonneg (Real.exp (-Real.sqrt D_band))]
    unfold norm2
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
  exact ⟨htQ_eq, hshP, hshQ, hb_lo, hb_hi, hHQ_diff, hdP_b.1, hdP_b.2, hdQ_b.1, hdQ_b.2, hdP_diff, hdQ_diff, hez_diff⟩

/-- **Almost-sure exact probe geometry on `A.stageLaw n`**:
every `X`-probe (`P` & `Q`) and every tiny `P`-probe (`l : Fin 216`) locks its peak dates (`tP`, `tQ`),
sheet, height bin, transverse determinant, valley vector `e 0`, exact signed-axis displacement,
compact `X`-probe parameters in `[-2, 2]`, and `4 * η` rescaled-coordinate comparison. -/
theorem AsymptoticMainArraySeq.stageLaw_ae_probe_geometry {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hℓ_nn : 0 ≤ ℓ)
    (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S) (n : ℕ) :
    let SL := L.SL (S.sub' (A.sub₀ n))
    let k_s := ks (L.sub (S.sub' (A.sub₀ n)))
    let β := A.β_seq (A.sub₀ n)
    let Λ := A.stageLaw hℓ_nn hℓ_lt n
    ∀ᵐ ω ∂Λ, ∃ idx ∈ A.I_act n,
      let D_b : ℝ := (2 : ℝ) ^ idx.1
      let θ := idx.2.1
      let x_off := ω.1.2.1
      let X_off := (99 / 100 : ℝ) * x_off
      ω.1.1 = D_b ∧
      x_off ∈ r15TagTrimIoo D_b θ ∧
      (∀ r c : Fin (n + 2), ω.1.2.2 r c ∈ r15BandTileSlice SL β (A.valSel n) (A.J n) idx) ∧
      (∀ r c : Fin (n + 2),
        let x := ω.1.2.2 r c
        let tP := valleyPDate (SL.H x) x.2.2
        let tQ := valleyQDate (SL.H x) x.2.2
        let jP := r15JOf SL x
        let dP := det2 (x.2.1 tP) (unitSectorAxis θ.s_P)
        let dQ := det2 (x.2.1 tQ) (unitSectorAxis θ.s_Q)
        -- Main cell height bins & transverse determinant bounds
        (θ.BHatP D_b jP ≤ SL.H x tP ∧ SL.H x tP < θ.BHatP D_b jP + 1 / D_b ∧
          θ.bHat D_b ≤ SL.H x tQ ∧ SL.H x tQ < θ.bHat D_b + 1 / D_b ∧
          1 / Real.sqrt 2 ≤ dP ∧ dP ≤ 1 ∧ 1 / Real.sqrt 2 ≤ dQ ∧ dQ ≤ 1) ∧
        -- `X`-probes at `P` and `Q` (`u : Fin (n + 2)`)
        (∀ u : Fin (n + 2),
          let xP := ω.2.1 (r, c) u
          let xQ := ω.2.2.1 (r, c) u
          xP ∈ A.valSel n ∧ xQ ∈ A.valSel n ∧
          valleyPDate (SL.H xP) xP.2.2 = tP ∧
          valleyQDate (SL.H xQ) xQ.2.2 = tQ ∧
          |SL.H xP tP - SL.H x tP| ≤ D_b⁻¹ ∧
          |det2 (xP.2.1 tP) (unitSectorAxis θ.s_P) - dP| ≤ D_b⁻¹ ∧
          |SL.H xQ tQ - SL.H x tQ| ≤ D_b⁻¹ ∧
          |det2 (xQ.2.1 tQ) (unitSectorAxis θ.s_Q) - dQ| ≤ D_b⁻¹ ∧
          (F.sec k_s).sheet (xP.1 tP) = (F.sec k_s).sheet (x.1 tP) ∧
          (F.sec k_s).sheet (xQ.1 tQ) = (F.sec k_s).sheet (x.1 tQ) ∧
          ((F.phaseLift k_s (xP.1 tP) - F.phaseLift k_s (x.1 tP),
            (F.sec k_s).energy (xP.1 tP) - (F.sec k_s).energy (x.1 tP)) =
            (Real.exp (-SL.H x tP - X_off) * stageProbeParamP_X SL β r c u ω / dP) • unitSectorAxis θ.s_P) ∧
          ((F.phaseLift k_s (xQ.1 tQ) - F.phaseLift k_s (x.1 tQ),
            (F.sec k_s).energy (xQ.1 tQ) - (F.sec k_s).energy (x.1 tQ)) =
            (Real.exp (-SL.H x tQ - X_off) * stageProbeParamQ_X SL β r c u ω / dQ) • unitSectorAxis θ.s_Q) ∧
          |stageProbeParamP_X SL β r c u ω| ≤ 2 ∧
          |stageProbeParamQ_X SL β r c u ω| ≤ 2 ∧
          (∀ η : ℝ, |stageProbeParamP_X SL β r c u ω| ≤ η →
            |dyadicFloorRescale (r15DepthXP idx.1 jP θ x_off) (r15YCoordP SL θ xP) -
              dyadicFloorRescale (r15DepthXP idx.1 jP θ x_off) (r15YCoordP SL θ x)| ≤ 4 * η) ∧
          (∀ η : ℝ, |stageProbeParamQ_X SL β r c u ω| ≤ η →
            |dyadicFloorRescale (r15DepthXQ idx.1 θ x_off) (r15YCoordQ SL θ xQ) -
              dyadicFloorRescale (r15DepthXQ idx.1 θ x_off) (r15YCoordQ SL θ x)| ≤ 4 * η)) ∧
        -- Pairwise `X`-probe rescaled comparison (`u₁, u₂ : Fin (n + 2)`)
        (∀ u₁ u₂ : Fin (n + 2), ∀ η : ℝ,
          (|stageProbeParamP_X SL β r c u₁ ω - stageProbeParamP_X SL β r c u₂ ω| ≤ η →
            |dyadicFloorRescale (r15DepthXP idx.1 jP θ x_off) (r15YCoordP SL θ (ω.2.1 (r, c) u₁)) -
              dyadicFloorRescale (r15DepthXP idx.1 jP θ x_off) (r15YCoordP SL θ (ω.2.1 (r, c) u₂))| ≤ 4 * η) ∧
          (|stageProbeParamQ_X SL β r c u₁ ω - stageProbeParamQ_X SL β r c u₂ ω| ≤ η →
            |dyadicFloorRescale (r15DepthXQ idx.1 θ x_off) (r15YCoordQ SL θ (ω.2.2.1 (r, c) u₁)) -
              dyadicFloorRescale (r15DepthXQ idx.1 θ x_off) (r15YCoordQ SL θ (ω.2.2.1 (r, c) u₂))| ≤ 4 * η)) ∧
        -- Tiny `P`-probes (`l : Fin 216`)
        (∀ l : Fin 216,
          let xT := ω.2.2.2 (r, c, l)
          xT ∈ A.valSel n ∧
          valleyPDate (SL.H xT) xT.2.2 = tP ∧
          valleyQDate (SL.H xT) xT.2.2 = tQ ∧
          |SL.H xT tP - SL.H x tP| ≤ D_b⁻¹ ∧
          |det2 (xT.2.1 tP) (unitSectorAxis θ.s_P) - dP| ≤ D_b⁻¹ ∧
          |SL.H xT tQ - SL.H x tQ| ≤ D_b⁻¹ ∧
          |det2 (xT.2.1 tQ) (unitSectorAxis θ.s_Q) - dQ| ≤ D_b⁻¹ ∧
          norm2 (xT.2.1 0 - x.2.1 0) ≤ 2 * Real.exp (-Real.sqrt D_b) ∧
          (F.sec k_s).sheet (xT.1 tP) = (F.sec k_s).sheet (x.1 tP) ∧
          ((F.phaseLift k_s (xT.1 tP) - F.phaseLift k_s (x.1 tP),
            (F.sec k_s).energy (xT.1 tP) - (F.sec k_s).energy (x.1 tP)) =
            (Real.exp (-SL.H x tP - x_off) * stageTinyParam SL β r c l ω / dP) • unitSectorAxis θ.s_P) ∧
          dyadicFloor (r15DepthTiny1 l idx.1 jP θ x_off) (r15YCoordP SL θ xT) =
            dyadicFloor (r15DepthTiny1 l idx.1 jP θ x_off) (r15YCoordP SL θ x))) := by
  intro SL k_s β Λ
  have hb := A.stageLaw_basic_props hℓ_nn hℓ_lt n
  have hmain := A.mainLaw_props hℓ_nn hℓ_lt n
  have hSel_m : MeasurableSet (A.valSel n) :=
    measurableSet_r15ValleySelection (SD_all (S.sub' (A.sub₀ n))) SL (A.hBm n) (A.hGDm n)
      A.C_B0 A.C₃0 A.C₄0 A.m₀0 A.a_ref (A.d_shape : ℝ) (A.ρ_n n) β
  -- Pull back `A.mainLaw n` a.e. event and `A.domAct n` membership of every probe
  have hae_main : ∀ᵐ ω ∂Λ, ∃ idx ∈ A.I_act n,
      ω.1.1 = (2 : ℝ) ^ idx.1 ∧
      ω.1.2.1 ∈ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ∧
      (∀ r c : Fin (n + 2), ω.1.2.2 r c ∈ r15BandTileSlice SL β (A.valSel n) (A.J n) idx) := by
    have h1 := hmain.2.2.2.2.1
    rw [← hb.2.1] at h1
    have hmeas_ev : MeasurableSet { m : MainOmega n | ∃ idx ∈ A.I_act n,
        m.1 = (2 : ℝ) ^ idx.1 ∧ m.2.1 ∈ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ∧
        ∀ r c : Fin (n + 2), m.2.2 r c ∈ r15BandTileSlice SL β (A.valSel n) (A.J n) idx } := by
      have hset : { m : MainOmega n | ∃ idx ∈ A.I_act n,
          m.1 = (2 : ℝ) ^ idx.1 ∧ m.2.1 ∈ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ∧
          ∀ r c : Fin (n + 2), m.2.2 r c ∈ r15BandTileSlice SL β (A.valSel n) (A.J n) idx } =
          ⋃ idx ∈ A.I_act n,
            (Prod.fst ⁻¹' {((2 : ℝ) ^ idx.1)} ∩
              (Prod.fst ∘ Prod.snd) ⁻¹' r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1) ∩
            ⋂ r : Fin (n + 2), ⋂ c : Fin (n + 2),
              (fun m : MainOmega n => m.2.2 r c) ⁻¹' r15BandTileSlice SL β (A.valSel n) (A.J n) idx := by
        ext m
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter,
          Function.comp_apply]
        constructor
        · rintro ⟨idx, hi, hd, htr, hmem⟩
          exact ⟨idx, hi, ⟨hd, htr⟩, hmem⟩
        · rintro ⟨idx, hi, ⟨hd, htr⟩, hmem⟩
          exact ⟨idx, hi, hd, htr, hmem⟩
      rw [hset]
      refine Finset.measurableSet_biUnion (A.I_act n) fun idx _ =>
        ((measurable_fst (measurableSet_singleton _)).inter
          ((measurable_fst.comp measurable_snd) (measurableSet_r15TagTrimIoo _ _))).inter
          (MeasurableSet.iInter fun r => MeasurableSet.iInter fun c => ?_)
      have hm_rc : Measurable fun m : MainOmega n => m.2.2 r c :=
        (measurable_pi_apply c).comp ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
      exact hm_rc ((measurableSet_r15TagSlice SL β hSel_m ((2 : ℝ) ^ idx.1) (A.J n) idx.2.1).inter
        ((measurable_r15TileIdx F k_s β (1 / 128) ((2 : ℝ) ^ idx.1) idx.2.1) (measurableSet_singleton idx.2.2)))
    have h1' : ∀ᵐ m ∂(Λ.map Prod.fst), ∃ idx ∈ A.I_act n,
        m.1 = (2 : ℝ) ^ idx.1 ∧ m.2.1 ∈ r15TagTrimIoo ((2 : ℝ) ^ idx.1) idx.2.1 ∧
        ∀ r c : Fin (n + 2), m.2.2 r c ∈ r15BandTileSlice SL β (A.valSel n) (A.J n) idx :=
      h1.mono fun m ⟨idx, hi, hd, htr, hmem, _⟩ => ⟨idx, hi, hd, htr, hmem⟩
    exact (ae_map_iff measurable_fst.aemeasurable hmeas_ev).mp h1'
  have hae_trim : ∀ᵐ q ∂(A.trimLaw n), q.1 ∈ A.valSel n := by
    have hsub : A.domAct n ⊆ Prod.fst ⁻¹' A.valSel n := fun q hq => by
      rcases mem_iUnion₂.mp hq with ⟨idx, _, hx, _⟩; exact hx.1.1.1
    rw [ae_iff]
    change A.trimLaw n (Prod.fst ⁻¹' A.valSel n)ᶜ = 0
    dsimp only [AsymptoticMainArraySeq.trimLaw]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hSel_m.preimage measurable_fst).compl]
    have hempty : (Prod.fst ⁻¹' A.valSel n)ᶜ ∩ A.domAct n = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun q ⟨hn, hd⟩ => hn (hsub hd)
    rw [hempty, measure_empty, mul_zero]
  have hae_sel_P : ∀ᵐ ω ∂Λ, ∀ r c u : Fin (n + 2), ω.2.1 (r, c) u ∈ A.valSel n :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun u => by
      have hm_pP : Measurable fun ω : StageOmega n => (ω.2.1 (r, c) u, ω.1.2.1) :=
        ((measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp (measurable_fst.comp measurable_snd))).prodMk
          ((measurable_fst.comp measurable_snd).comp measurable_fst)
      have h1 := hae_trim
      rw [← (hb.2.2.1 r c u).1] at h1
      exact (ae_map_iff hm_pP.aemeasurable (hSel_m.preimage measurable_fst)).mp h1
  have hae_sel_Q : ∀ᵐ ω ∂Λ, ∀ r c u : Fin (n + 2), ω.2.2.1 (r, c) u ∈ A.valSel n :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun u => by
      have hm_pQ : Measurable fun ω : StageOmega n => (ω.2.2.1 (r, c) u, ω.1.2.1) :=
        ((measurable_pi_apply u).comp ((measurable_pi_apply (r, c)).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
          ((measurable_fst.comp measurable_snd).comp measurable_fst)
      have h1 := hae_trim
      rw [← (hb.2.2.1 r c u).2] at h1
      exact (ae_map_iff hm_pQ.aemeasurable (hSel_m.preimage measurable_fst)).mp h1
  have hae_sel_T : ∀ᵐ ω ∂Λ, ∀ (r c : Fin (n + 2)) (l : Fin 216), ω.2.2.2 (r, c, l) ∈ A.valSel n :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun l => by
      have hm_pT : Measurable fun ω : StageOmega n => (ω.2.2.2 (r, c, l), ω.1.2.1) :=
        ((measurable_pi_apply (r, c, l)).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_fst.comp measurable_snd).comp measurable_fst)
      have h1 := hae_trim
      rw [← hb.2.2.2.1 r c l] at h1
      exact (ae_map_iff hm_pT.aemeasurable (hSel_m.preimage measurable_fst)).mp h1
  have hae_phi_P : ∀ᵐ ω ∂Λ, ∀ r c u : Fin (n + 2),
      r15PhiXP SL β (ω.2.1 (r, c) u, ω.1.2.1) = r15PhiXP SL β (ω.1.2.2 r c, ω.1.2.1) :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun u => (hb.2.2.2.2.1 r c u).1
  have hae_phi_Q : ∀ᵐ ω ∂Λ, ∀ r c u : Fin (n + 2),
      r15PhiXQ SL β (ω.2.2.1 (r, c) u, ω.1.2.1) = r15PhiXQ SL β (ω.1.2.2 r c, ω.1.2.1) :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun u => (hb.2.2.2.2.1 r c u).2
  have hae_phi_T : ∀ᵐ ω ∂Λ, ∀ (r c : Fin (n + 2)) (l : Fin 216),
      r15PhiTiny SL β l (ω.2.2.2 (r, c, l), ω.1.2.1) = r15PhiTiny SL β l (ω.1.2.2 r c, ω.1.2.1) :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun l => hb.2.2.2.2.2.1 r c l
  -- Combine all a.e. events pointwise!
  filter_upwards [hae_main, hae_sel_P, hae_sel_Q, hae_sel_T, hae_phi_P, hae_phi_Q, hae_phi_T] with
    ω ⟨idx, hi, hd, htrim, hmem⟩ hselP hselQ hselT hphiP hphiQ hphiT
  have hsp := A.hI_spec n idx hi
  set D_b : ℝ := (2 : ℝ) ^ idx.1
  set θ := idx.2.1
  set x_off := ω.1.2.1
  set X_off := (99 / 100 : ℝ) * x_off
  have hDb_pos : 0 < D_b := by positivity
  have hDb128 : (128 : ℝ) ≤ D_b := hsp.2.2.1
  have hDb_ge_bmin : (2 : ℝ) ^ A.b_min n ≤ D_b :=
    pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hsp.1).1
  have hDb_row : r15RowDepthThresh A.C_B0 A.C_T0 (A.d_shape : ℝ) A.a_ref A.L_cut0 ≤ D_b :=
    ((le_max_left _ _).trans (A.hb_thresh n)).trans hDb_ge_bmin
  have hx_lo : (1 / 32 : ℝ) * D_b < x_off := htrim.1
  have hx_hi : x_off < θ.bHat D_b - (1 / 32 : ℝ) * D_b := htrim.2
  have hX_ge : (1 / 128 : ℝ) * D_b ≤ X_off := by dsimp only [X_off]; linarith
  -- Helper: signed-axis displacement identity from `w' = w`
  have haxis_disp : ∀ (s : Fin 4) (z z' : Torus) (H_val shift_val d_val : ℝ),
      d_val ≠ 0 →
      sheetTransCoord F k_s s z' = sheetTransCoord F k_s s z →
      (F.phaseLift k_s z' - F.phaseLift k_s z, (F.sec k_s).energy z' - (F.sec k_s).energy z) =
        (Real.exp (-H_val - shift_val) *
          (d_val * Real.exp (H_val + shift_val) * ((signedAxisCoord F k_s s z').1 - (signedAxisCoord F k_s s z).1)) /
          d_val) • unitSectorAxis s := fun s z z' H_val shift_val d_val hd_ne hw => by
    have h1 := signedAxisCoord_displacement s hw
    rw [h1]; congr 1
    have hexp : Real.exp (-H_val - shift_val) * Real.exp (H_val + shift_val) = 1 := by
      rw [← Real.exp_add, show -H_val - shift_val + (H_val + shift_val) = 0 by ring, Real.exp_zero]
    calc (signedAxisCoord F k_s s z').1 - (signedAxisCoord F k_s s z).1
        = (Real.exp (-H_val - shift_val) * Real.exp (H_val + shift_val)) *
            (d_val / d_val) * ((signedAxisCoord F k_s s z').1 - (signedAxisCoord F k_s s z).1) := by
          rw [hexp, div_self hd_ne]; ring
      _ = Real.exp (-H_val - shift_val) * (d_val * Real.exp (H_val + shift_val) *
            ((signedAxisCoord F k_s s z').1 - (signedAxisCoord F k_s s z).1)) / d_val := by
          field_simp [hd_ne]
  refine ⟨idx, hi, hd, htrim, hmem, fun r c => ?_⟩
  set x := ω.1.2.2 r c
  have hx_sl := hmem r c
  have hx_sel : x ∈ A.valSel n := hx_sl.1.1.1
  have hDb_x : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_b := hx_sl.1.1.2.1
  have hθ_x : r15TagOf SL β x = θ := hx_sl.1.2
  have hb_x : r15BandOf SL x = idx.1 := by
    have hb1 : 1 ≤ (valleySmallerRise (SL.H x) x.2.2).toReal := by
      have h1 := ENNReal.toReal_strict_mono hx_sel.1.2.2.1.ne
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left _ 100)) hx_sel.1.2.1)
      rw [ENNReal.toReal_ofReal (by linarith [A.hD1 n])] at h1; linarith [A.hD1 n]
    have hpow_eq : (2 : ℝ) ^ (r15BandOf SL x) = (2 : ℝ) ^ idx.1 :=
      (dyadicBand_spec hb1).2.2.2.symm.trans hDb_x
    exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) hpow_eq
  set tP := valleyPDate (SL.H x) x.2.2
  set tQ := valleyQDate (SL.H x) x.2.2
  set jP := r15JOf SL x
  set dP := det2 (x.2.1 tP) (unitSectorAxis θ.s_P)
  set dQ := det2 (x.2.1 tQ) (unitSectorAxis θ.s_Q)
  have hjP_eq : jP = Nat.floor (SL.H x tP / (D_b / 8)) := by
    dsimp only [jP, r15JOf]; rw [hb_x]
  have hHP_bin : θ.BHatP D_b jP ≤ SL.H x tP ∧ SL.H x tP < θ.BHatP D_b jP + 1 / D_b := by
    have ha := congrArg R15Tag.a_bin hθ_x; dsimp only [r15TagOf] at ha; rw [hDb_x, ← hjP_eq] at ha
    unfold R15Tag.BHatP R15Tag.aHat
    have h1 := (div_le_iff₀ hDb_pos).mpr (ha ▸ Int.floor_le ((SL.H x tP - (jP : ℝ) * (D_b / 8)) * D_b))
    have h2 := (lt_div_iff₀ hDb_pos).mpr (ha ▸ Int.lt_floor_add_one ((SL.H x tP - (jP : ℝ) * (D_b / 8)) * D_b))
    rw [add_div] at h2; exact ⟨by linarith, by linarith⟩
  have hBHatP_nn : 0 ≤ θ.BHatP D_b jP := by
    have hHP_nn : 0 ≤ SL.H x tP :=
      (valley_H_Q_eq_and_nonneg_H_P SL hx_sel.1.1 (lt_of_le_of_lt bot_le hx_sel.1.2.1) hx_sel.1.2.2.1).2
    have hfl : (jP : ℝ) * (D_b / 8) ≤ SL.H x tP := by
      have := (le_div_iff₀ (by linarith : 0 < D_b / 8)).mp (hjP_eq ▸ Nat.floor_le (div_nonneg hHP_nn (by linarith)))
      linarith
    have ha_nn : (0 : ℤ) ≤ θ.a_bin := by
      have ha := congrArg R15Tag.a_bin hθ_x; dsimp only [r15TagOf] at ha; rw [hDb_x, ← hjP_eq] at ha
      rw [← ha]; exact Int.floor_nonneg.mpr (mul_nonneg (by linarith) hDb_pos.le)
    unfold R15Tag.BHatP R15Tag.aHat
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (div_nonneg (by exact_mod_cast ha_nn) hDb_pos.le)
  -- Helper: P-probe lock & height difference for any `x' ∈ A.valSel n` sharing `(b, j, θ, w_P)` and depth `n_probe ≥ nP0`
  have hP_lock : ∀ (x' : LiftState Torus) (n_probe : ℕ),
      x' ∈ A.valSel n →
      r15BandOf SL x' = r15BandOf SL x →
      r15JOf SL x' = r15JOf SL x →
      r15TagOf SL β x' = r15TagOf SL β x →
      r15WCoordP SL θ x' = r15WCoordP SL θ x →
      θ.nP0 (1 / 128) D_b jP ≤ n_probe →
      dyadicFloor n_probe (r15YCoordP SL θ x') = dyadicFloor n_probe (r15YCoordP SL θ x) →
      valleyPDate (SL.H x') x'.2.2 = tP ∧
      valleyQDate (SL.H x') x'.2.2 = tQ ∧
      |SL.H x' tP - SL.H x tP| ≤ D_b⁻¹ ∧
      |det2 (x'.2.1 tP) (unitSectorAxis θ.s_P) - dP| ≤ D_b⁻¹ ∧
      |SL.H x' tQ - SL.H x tQ| ≤ D_b⁻¹ ∧
      |det2 (x'.2.1 tQ) (unitSectorAxis θ.s_Q) - dQ| ≤ D_b⁻¹ ∧
      norm2 (x'.2.1 0 - x.2.1 0) ≤ 2 * Real.exp (-Real.sqrt D_b) ∧
      (F.sec k_s).sheet (x'.1 tP) = (F.sec k_s).sheet (x.1 tP) ∧
      1 / Real.sqrt 2 ≤ dP ∧ dP ≤ 1 := fun x' n_probe hx'_sel hb_eq hj_eq hθ_eq hw_eq hn_ge hfl_eq => by
    have hDb_x' : dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal = D_b := by
      have hb1' : 1 ≤ (valleySmallerRise (SL.H x') x'.2.2).toReal := by
        have h1 := ENNReal.toReal_strict_mono hx'_sel.1.2.2.1.ne
          (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left _ 100)) hx'_sel.1.2.1)
        rw [ENNReal.toReal_ofReal (by linarith [A.hD1 n])] at h1; linarith [A.hD1 n]
      exact (dyadicBand_spec hb1').2.2.2.trans (by
        change (2 : ℝ) ^ r15BandOf SL x' = D_b
        rw [hb_eq, hb_x])
    have hθ_x' : r15TagOf SL β x' = θ := hθ_eq.trans hθ_x
    have hj_x' : Nat.floor (SL.H x' (valleyPDate (SL.H x') x'.2.2) / (D_b / 8)) = jP := by
      have h1 := hj_eq; dsimp only [r15JOf] at h1
      rw [hb_eq, hb_x] at h1; exact h1.trans hjP_eq.symm
    have hfl0 := dyadicFloor_eq_of_ge hn_ge hfl_eq
    have hR_eq : r15RowLabelOf SL (1 / 128) D_b θ x = r15RowLabelOf SL (1 / 128) D_b θ x' := by
      unfold r15RowLabelOf
      refine Prod.ext (hjP_eq.symm.trans hj_x'.symm) (Prod.ext ?_ hw_eq.symm)
      change dyadicFloor (θ.nP0 (1 / 128) D_b (Nat.floor (SL.H x tP / (D_b / 8)))) (r15YCoordP SL θ x) =
        dyadicFloor (θ.nP0 (1 / 128) D_b (Nat.floor (SL.H x' (valleyPDate (SL.H x') x'.2.2) / (D_b / 8)))) (r15YCoordP SL θ x')
      rw [← hjP_eq, hj_x']; exact hfl0.symm
    have htP_eq : valleyPDate (SL.H x') x'.2.2 = tP :=
      r15_row_P_date_lock (A.hD1 n) (A.hB0 n) (A.hB_step n) (A.hB_avoid n)
        A.hCB6 A.hCT2 A.hL2 A.ha (Nat.cast_nonneg _) (A.hds_le n) (A.hρ n) le_rfl le_rfl
        (A.hGD n) (A.htri_all n) hDb_row hx_sel hx'_sel hDb_x hDb_x' hθ_x hθ_x' hR_eq
    have hcmp := r15Tag_pair_comparisons (by linarith) (A.hβ_pos _).le hx_sel hx'_sel hDb_x hDb_x' hθ_x hθ_x'
    rw [htP_eq] at hcmp
    have hHP'_bin : θ.BHatP D_b jP ≤ SL.H x' tP ∧ SL.H x' tP < θ.BHatP D_b jP + 1 / D_b := by
      have ha' := congrArg R15Tag.a_bin hθ_x'; dsimp only [r15TagOf] at ha'
      rw [hDb_x', htP_eq] at ha'; rw [htP_eq] at hj_x'; rw [hj_x'] at ha'
      unfold R15Tag.BHatP R15Tag.aHat
      have h1 := (div_le_iff₀ hDb_pos).mpr (ha' ▸ Int.floor_le ((SL.H x' tP - (jP : ℝ) * (D_b / 8)) * D_b))
      have h2 := (lt_div_iff₀ hDb_pos).mpr (ha' ▸ Int.lt_floor_add_one ((SL.H x' tP - (jP : ℝ) * (D_b / 8)) * D_b))
      rw [add_div] at h2; exact ⟨by linarith, by linarith⟩
    have hHP_diff : |SL.H x' tP - SL.H x tP| ≤ D_b⁻¹ := by
      rw [← one_div]; exact abs_le.mpr ⟨by linarith [hHP_bin.2, hHP'_bin.1], by linarith [hHP'_bin.2, hHP_bin.1]⟩
    exact ⟨htP_eq, hcmp.1, hHP_diff, hcmp.2.2.2.2.2.2.2.2.2.2.1, hcmp.2.2.2.2.2.1,
      hcmp.2.2.2.2.2.2.2.2.2.2.2.1, hcmp.2.2.2.2.2.2.2.2.2.2.2.2, hcmp.2.1,
      hcmp.2.2.2.2.2.2.1, hcmp.2.2.2.2.2.2.2.1⟩
  have hnXP_ge : θ.nP0 (1 / 128) D_b jP ≤ r15DepthXP idx.1 jP θ x_off :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le)
  -- Helper for Q-probes
  have hcmp_self := r15Tag_pair_comparisons (by linarith) (A.hβ_pos _).le hx_sel hx_sel hDb_x hDb_x hθ_x hθ_x
  have hbHat_nn : 0 ≤ θ.bHat D_b := by linarith [hcmp_self.2.2.2.1, htrim.1, htrim.2]
  have hθ_rc : r15TagOf SL β (ω.1.2.2 r c) = θ := hθ_x
  have hb_rc : r15BandOf SL (ω.1.2.2 r c) = idx.1 := hb_x
  have hj_rc : r15JOf SL (ω.1.2.2 r c) = jP := rfl
  refine ⟨⟨hHP_bin.1, hHP_bin.2, hcmp_self.2.2.2.1, hcmp_self.2.2.2.2.1,
      hcmp_self.2.2.2.2.2.2.1, hcmp_self.2.2.2.2.2.2.2.1,
      hcmp_self.2.2.2.2.2.2.2.2.1, hcmp_self.2.2.2.2.2.2.2.2.2.1⟩,
    fun u => ?_, fun u₁ u₂ η => ?_, fun l => ?_⟩
  · -- Single `X`-probe `u` at `P` and `Q`
    have hpP : r15PhiXP SL β (ω.2.1 (r, c) u, x_off) = r15PhiXP SL β (x, x_off) := hphiP r c u
    have hpQ : r15PhiXQ SL β (ω.2.2.1 (r, c) u, x_off) = r15PhiXQ SL β (x, x_off) := hphiQ r c u
    have hP_b : r15BandOf SL (ω.2.1 (r, c) u) = r15BandOf SL x := congrArg (fun v => v.1.1) hpP
    have hP_j : r15JOf SL (ω.2.1 (r, c) u) = r15JOf SL x := congrArg (fun v => v.1.2.1) hpP
    have hP_θ : r15TagOf SL β (ω.2.1 (r, c) u) = r15TagOf SL β x := congrArg (fun v => v.1.2.2) hpP
    have hP_w : r15WCoordP SL θ (ω.2.1 (r, c) u) = r15WCoordP SL θ x := by
      have hw := congrArg (fun v => v.2.2.1) hpP
      change r15WCoordP SL (r15TagOf SL β (ω.2.1 (r, c) u)) (ω.2.1 (r, c) u) = r15WCoordP SL (r15TagOf SL β x) x at hw
      rwa [hP_θ, hθ_x] at hw
    have hflP_eq : dyadicFloor (r15DepthXP idx.1 jP θ x_off) (r15YCoordP SL θ (ω.2.1 (r, c) u)) =
        dyadicFloor (r15DepthXP idx.1 jP θ x_off) (r15YCoordP SL θ x) := by
      have hc := congrArg (fun v => v.2.2.2) hpP
      change dyadicFloor (r15DepthXP (r15BandOf SL (ω.2.1 (r, c) u)) (r15JOf SL (ω.2.1 (r, c) u))
            (r15TagOf SL β (ω.2.1 (r, c) u)) x_off)
            (r15YCoordP SL (r15TagOf SL β (ω.2.1 (r, c) u)) (ω.2.1 (r, c) u)) =
          dyadicFloor (r15DepthXP (r15BandOf SL x) (r15JOf SL x) (r15TagOf SL β x) x_off)
            (r15YCoordP SL (r15TagOf SL β x) x) at hc
      rwa [hP_b, hP_j, hP_θ, hb_x, hθ_x] at hc
    have hlockP := hP_lock (ω.2.1 (r, c) u) (r15DepthXP idx.1 jP θ x_off) (hselP r c u)
      hP_b hP_j hP_θ hP_w hnXP_ge hflP_eq
    have hQ_b : r15BandOf SL (ω.2.2.1 (r, c) u) = r15BandOf SL x := congrArg (fun v => v.1.1) hpQ
    have hQ_θ : r15TagOf SL β (ω.2.2.1 (r, c) u) = r15TagOf SL β x := congrArg (fun v => v.1.2) hpQ
    have hDb_xQ : dyadicBand (valleySmallerRise (SL.H (ω.2.2.1 (r, c) u)) (ω.2.2.1 (r, c) u).2.2).toReal = D_b := by
      have hxQ_sel := hselQ r c u
      have hb1' : 1 ≤ (valleySmallerRise (SL.H (ω.2.2.1 (r, c) u)) (ω.2.2.1 (r, c) u).2.2).toReal := by
        have h1 := ENNReal.toReal_strict_mono hxQ_sel.1.2.2.1.ne
          (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left _ 100)) hxQ_sel.1.2.1)
        rw [ENNReal.toReal_ofReal (by linarith [A.hD1 n])] at h1; linarith [A.hD1 n]
      exact (dyadicBand_spec hb1').2.2.2.trans (by
        change (2 : ℝ) ^ r15BandOf SL (ω.2.2.1 (r, c) u) = D_b; rw [hQ_b, hb_x])
    have hθ_xQ : r15TagOf SL β (ω.2.2.1 (r, c) u) = θ := hQ_θ.trans hθ_x
    have hcmpQ := r15Tag_pair_comparisons (by linarith) (A.hβ_pos _).le hx_sel (hselQ r c u) hDb_x hDb_xQ hθ_x hθ_xQ
    have hwP_eq : sheetTransCoord F k_s θ.s_P ((ω.2.1 (r, c) u).1 tP) = sheetTransCoord F k_s θ.s_P (x.1 tP) := by
      unfold r15WCoordP at hP_w; rwa [hlockP.1] at hP_w
    have hwQ_eq : sheetTransCoord F k_s θ.s_Q ((ω.2.2.1 (r, c) u).1 tQ) = sheetTransCoord F k_s θ.s_Q (x.1 tQ) := by
      have hw := congrArg (fun v => v.2.2.1) hpQ
      change r15WCoordQ SL (r15TagOf SL β (ω.2.2.1 (r, c) u)) (ω.2.2.1 (r, c) u) = r15WCoordQ SL (r15TagOf SL β x) x at hw
      rw [hQ_θ, hθ_x] at hw; unfold r15WCoordQ at hw; rwa [hcmpQ.1] at hw
    have hflQ_eq : dyadicFloor (r15DepthXQ idx.1 θ x_off) (r15YCoordQ SL θ (ω.2.2.1 (r, c) u)) =
        dyadicFloor (r15DepthXQ idx.1 θ x_off) (r15YCoordQ SL θ x) := by
      have hc := congrArg (fun v => v.2.2.2) hpQ
      change dyadicFloor (r15DepthXQ (r15BandOf SL (ω.2.2.1 (r, c) u)) (r15TagOf SL β (ω.2.2.1 (r, c) u)) x_off)
            (r15YCoordQ SL (r15TagOf SL β (ω.2.2.1 (r, c) u)) (ω.2.2.1 (r, c) u)) =
          dyadicFloor (r15DepthXQ (r15BandOf SL x) (r15TagOf SL β x) x_off)
            (r15YCoordQ SL (r15TagOf SL β x) x) at hc
      rwa [hQ_b, hQ_θ, hb_x, hθ_x] at hc
    have hXP_bd := xProbe_param_bounds_and_rescale (by linarith) hlockP.2.2.2.2.2.2.2.2.1 hlockP.2.2.2.2.2.2.2.2.2
      hHP_bin.1 hHP_bin.2 (by linarith) rfl hflP_eq
    have hXQ_bd := xProbe_param_bounds_and_rescale (by linarith) hcmpQ.2.2.2.2.2.2.2.2.1 hcmpQ.2.2.2.2.2.2.2.2.2.1
      hcmpQ.2.2.2.1 hcmpQ.2.2.2.2.1 (by linarith) rfl hflQ_eq
    have hparamP_eq : stageProbeParamP_X SL β r c u ω =
        dP * Real.exp (SL.H x tP + X_off) * (r15YCoordP SL θ (ω.2.1 (r, c) u) - r15YCoordP SL θ x) := by
      unfold stageProbeParamP_X; simp only [hθ_rc]; rfl
    have hparamQ_eq : stageProbeParamQ_X SL β r c u ω =
        dQ * Real.exp (SL.H x tQ + X_off) * (r15YCoordQ SL θ (ω.2.2.1 (r, c) u) - r15YCoordQ SL θ x) := by
      unfold stageProbeParamQ_X; simp only [hθ_rc]; rfl
    have hdP_ne : dP ≠ 0 := (lt_of_lt_of_le (by positivity) hlockP.2.2.2.2.2.2.2.2.1).ne'
    have hdQ_ne : dQ ≠ 0 := (lt_of_lt_of_le (by positivity) hcmpQ.2.2.2.2.2.2.2.2.1).ne'
    refine ⟨hselP r c u, hselQ r c u, hlockP.1, hcmpQ.1, hlockP.2.2.1, hlockP.2.2.2.1,
      hcmpQ.2.2.2.2.2.1, hcmpQ.2.2.2.2.2.2.2.2.2.2.2.1, hlockP.2.2.2.2.2.2.2.1, hcmpQ.2.2.1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hparamP_eq]; unfold r15YCoordP; rw [hlockP.1]
      exact haxis_disp θ.s_P (x.1 tP) ((ω.2.1 (r, c) u).1 tP) (SL.H x tP) X_off dP hdP_ne hwP_eq
    · rw [hparamQ_eq]; unfold r15YCoordQ; rw [hcmpQ.1]
      exact haxis_disp θ.s_Q (x.1 tQ) ((ω.2.2.1 (r, c) u).1 tQ) (SL.H x tQ) X_off dQ hdQ_ne hwQ_eq
    · rw [hparamP_eq]; exact hXP_bd.1
    · rw [hparamQ_eq]; exact hXQ_bd.1
    · intro η hη; rw [hparamP_eq] at hη; exact hXP_bd.2 η hη
    · intro η hη; rw [hparamQ_eq] at hη; exact hXQ_bd.2 η hη
  · -- Pairwise `X`-probe rescaled comparison
    have hflP_u : ∀ u, dyadicFloor (r15DepthXP idx.1 jP θ x_off) (r15YCoordP SL θ (ω.2.1 (r, c) u)) =
        dyadicFloor (r15DepthXP idx.1 jP θ x_off) (r15YCoordP SL θ x) := fun u => by
      have hpP : r15PhiXP SL β (ω.2.1 (r, c) u, x_off) = r15PhiXP SL β (x, x_off) := hphiP r c u
      have hc := congrArg (fun v => v.2.2.2) hpP
      change dyadicFloor (r15DepthXP (r15BandOf SL (ω.2.1 (r, c) u)) (r15JOf SL (ω.2.1 (r, c) u))
            (r15TagOf SL β (ω.2.1 (r, c) u)) x_off)
            (r15YCoordP SL (r15TagOf SL β (ω.2.1 (r, c) u)) (ω.2.1 (r, c) u)) =
          dyadicFloor (r15DepthXP (r15BandOf SL x) (r15JOf SL x) (r15TagOf SL β x) x_off)
            (r15YCoordP SL (r15TagOf SL β x) x) at hc
      have hP_b : r15BandOf SL (ω.2.1 (r, c) u) = r15BandOf SL x := congrArg (fun v => v.1.1) hpP
      have hP_j : r15JOf SL (ω.2.1 (r, c) u) = r15JOf SL x := congrArg (fun v => v.1.2.1) hpP
      have hP_θ : r15TagOf SL β (ω.2.1 (r, c) u) = r15TagOf SL β x := congrArg (fun v => v.1.2.2) hpP
      rwa [hP_b, hP_j, hP_θ, hb_x, hθ_x] at hc
    have hflQ_u : ∀ u, dyadicFloor (r15DepthXQ idx.1 θ x_off) (r15YCoordQ SL θ (ω.2.2.1 (r, c) u)) =
        dyadicFloor (r15DepthXQ idx.1 θ x_off) (r15YCoordQ SL θ x) := fun u => by
      have hpQ : r15PhiXQ SL β (ω.2.2.1 (r, c) u, x_off) = r15PhiXQ SL β (x, x_off) := hphiQ r c u
      have hc := congrArg (fun v => v.2.2.2) hpQ
      change dyadicFloor (r15DepthXQ (r15BandOf SL (ω.2.2.1 (r, c) u)) (r15TagOf SL β (ω.2.2.1 (r, c) u)) x_off)
            (r15YCoordQ SL (r15TagOf SL β (ω.2.2.1 (r, c) u)) (ω.2.2.1 (r, c) u)) =
          dyadicFloor (r15DepthXQ (r15BandOf SL x) (r15TagOf SL β x) x_off)
            (r15YCoordQ SL (r15TagOf SL β x) x) at hc
      have hQ_b : r15BandOf SL (ω.2.2.1 (r, c) u) = r15BandOf SL x := congrArg (fun v => v.1.1) hpQ
      have hQ_θ : r15TagOf SL β (ω.2.2.1 (r, c) u) = r15TagOf SL β x := congrArg (fun v => v.1.2) hpQ
      rwa [hQ_b, hQ_θ, hb_x, hθ_x] at hc
    have hXP_pair := xProbe_param_bounds_and_rescale (by linarith) hcmp_self.2.2.2.2.2.2.1 hcmp_self.2.2.2.2.2.2.2.1
      hHP_bin.1 hHP_bin.2 (by linarith) rfl ((hflP_u u₁).trans (hflP_u u₂).symm)
    have hXQ_pair := xProbe_param_bounds_and_rescale (by linarith) hcmp_self.2.2.2.2.2.2.2.2.1 hcmp_self.2.2.2.2.2.2.2.2.2.1
      hcmp_self.2.2.2.1 hcmp_self.2.2.2.2.1 (by linarith) rfl ((hflQ_u u₁).trans (hflQ_u u₂).symm)
    refine ⟨fun hη => hXP_pair.2 η ?_, fun hη => hXQ_pair.2 η ?_⟩
    · have heq : dP * Real.exp (SL.H x tP + X_off) *
          (r15YCoordP SL θ (ω.2.1 (r, c) u₁) - r15YCoordP SL θ (ω.2.1 (r, c) u₂)) =
          stageProbeParamP_X SL β r c u₁ ω - stageProbeParamP_X SL β r c u₂ ω := by
        unfold stageProbeParamP_X; simp only [hθ_rc]; change _ = dP * Real.exp (SL.H x tP + X_off) *
          (r15YCoordP SL θ (ω.2.1 (r, c) u₁) - r15YCoordP SL θ x) - dP * Real.exp (SL.H x tP + X_off) *
          (r15YCoordP SL θ (ω.2.1 (r, c) u₂) - r15YCoordP SL θ x); ring
      rwa [heq]
    · have heq : dQ * Real.exp (SL.H x tQ + X_off) *
          (r15YCoordQ SL θ (ω.2.2.1 (r, c) u₁) - r15YCoordQ SL θ (ω.2.2.1 (r, c) u₂)) =
          stageProbeParamQ_X SL β r c u₁ ω - stageProbeParamQ_X SL β r c u₂ ω := by
        unfold stageProbeParamQ_X; simp only [hθ_rc]; change _ = dQ * Real.exp (SL.H x tQ + X_off) *
          (r15YCoordQ SL θ (ω.2.2.1 (r, c) u₁) - r15YCoordQ SL θ x) - dQ * Real.exp (SL.H x tQ + X_off) *
          (r15YCoordQ SL θ (ω.2.2.1 (r, c) u₂) - r15YCoordQ SL θ x); ring
      rwa [heq]
  · -- Tiny `P`-probe `l : Fin 216`
    have hpT : r15PhiTiny SL β l (ω.2.2.2 (r, c, l), x_off) = r15PhiTiny SL β l (x, x_off) := hphiT r c l
    have htb := tinyBand_params_spec l
    have hnT_ge : θ.nP0 (1 / 128) D_b jP ≤ r15DepthTiny1 l idx.1 jP θ x_off :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by nlinarith [htb.1, htb.2.1, hx_lo, hx_hi]) (Real.log_pos (by norm_num)).le)
    have hT_b : r15BandOf SL (ω.2.2.2 (r, c, l)) = r15BandOf SL x := congrArg (fun v => v.1.1) hpT
    have hT_j : r15JOf SL (ω.2.2.2 (r, c, l)) = r15JOf SL x := congrArg (fun v => v.1.2.1) hpT
    have hT_θ : r15TagOf SL β (ω.2.2.2 (r, c, l)) = r15TagOf SL β x := congrArg (fun v => v.1.2.2) hpT
    have hT_w : r15WCoordP SL θ (ω.2.2.2 (r, c, l)) = r15WCoordP SL θ x := by
      have hw := congrArg (fun v => v.2.2.1) hpT
      change r15WCoordP SL (r15TagOf SL β (ω.2.2.2 (r, c, l))) (ω.2.2.2 (r, c, l)) = r15WCoordP SL (r15TagOf SL β x) x at hw
      rwa [hT_θ, hθ_x] at hw
    have hflT_eq : dyadicFloor (r15DepthTiny1 l idx.1 jP θ x_off) (r15YCoordP SL θ (ω.2.2.2 (r, c, l))) =
        dyadicFloor (r15DepthTiny1 l idx.1 jP θ x_off) (r15YCoordP SL θ x) := by
      have hc := congrArg (fun v => v.2.2.2) hpT
      change dyadicFloor (r15DepthTiny1 l (r15BandOf SL (ω.2.2.2 (r, c, l))) (r15JOf SL (ω.2.2.2 (r, c, l)))
            (r15TagOf SL β (ω.2.2.2 (r, c, l))) x_off)
            (r15YCoordP SL (r15TagOf SL β (ω.2.2.2 (r, c, l))) (ω.2.2.2 (r, c, l))) =
          dyadicFloor (r15DepthTiny1 l (r15BandOf SL x) (r15JOf SL x) (r15TagOf SL β x) x_off)
            (r15YCoordP SL (r15TagOf SL β x) x) at hc
      rwa [hT_b, hT_j, hT_θ, hb_x, hθ_x] at hc
    have hlockT := hP_lock (ω.2.2.2 (r, c, l)) (r15DepthTiny1 l idx.1 jP θ x_off) (hselT r c l)
      hT_b hT_j hT_θ hT_w hnT_ge hflT_eq
    have hwT_eq : sheetTransCoord F k_s θ.s_P ((ω.2.2.2 (r, c, l)).1 tP) = sheetTransCoord F k_s θ.s_P (x.1 tP) := by
      unfold r15WCoordP at hT_w; rwa [hlockT.1] at hT_w
    have hparamT_eq : stageTinyParam SL β r c l ω =
        dP * Real.exp (SL.H x tP + x_off) * (r15YCoordP SL θ (ω.2.2.2 (r, c, l)) - r15YCoordP SL θ x) := by
      unfold stageTinyParam; simp only [hθ_rc]; rfl
    have hdP_ne : dP ≠ 0 := (lt_of_lt_of_le (by positivity) hlockT.2.2.2.2.2.2.2.2.1).ne'
    refine ⟨hselT r c l, hlockT.1, hlockT.2.1, hlockT.2.2.1, hlockT.2.2.2.1,
      hlockT.2.2.2.2.1, hlockT.2.2.2.2.2.1, hlockT.2.2.2.2.2.2.1, hlockT.2.2.2.2.2.2.2.1, ?_, hflT_eq⟩
    rw [hparamT_eq]; unfold r15YCoordP; rw [hlockT.1]
    exact haxis_disp θ.s_P (x.1 tP) ((ω.2.2.2 (r, c, l)).1 tP) (SL.H x tP) x_off dP hdP_ne hwT_eq

end

end SmallParameterStandardMap.TwoPeak.R18
