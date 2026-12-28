module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a3a2b1_ColMidline

@[expose] public section

/-!
# `R18` Step 9a3a2b2: Column Fiber Slope, `Q`-Cylinder Lift & Fine `P`-Fiber Bound (`R15` L147–164)

1. `r15_col_fiber_slope_and_Q_lift` (`R15` L147–161): for any two entries sharing `(D_band, θ, T, C')`,
   proves `Q' = Q`, column slope `|u'.1 - u.1| ≤ 2 * ζ_D * |u'.2 - u.2| + 2 * exp (-200 * D_band)`,
   vertical `Q`-parameter `|(u'.2 - u.2) - s_Q| ≤ ζ_D * |s_Q|`, and `Q`-cylinder error
   `≤ exp (-196 * D_band)`.
2. `r15FinePCellCover` (`card ≤ 43`) and `r15_fineP_fiber_bound` (`R15` L163): given `(D_band, θ, R, C', T)`,
   the fine `P`-cell `F_P` takes at most `43` values.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma col_qArm_mvt {G_Q : ℝ × ℝ → ℝ × ℝ} {DG_Q : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {U_inv : Matrix (Fin 2) (Fin 2) ℝ} {w_Q : ℝ × ℝ} {d_tile b₀ ζ_q s_Q : ℝ}
    (hd_pos : 0 < d_tile) (hsQ_le : |s_Q| ≤ 6 * d_tile) (hwQ_norm : norm2 w_Q ≤ 2 * Real.exp (-b₀))
    (hG0 : G_Q (0, 0) = (0, 0))
    (hG_fd : ∀ y : ℝ × ℝ, norm2 y ≤ 50 * d_tile * Real.exp (-b₀) →
      HasFDerivAt G_Q (matCLM (DG_Q y)) y ∧ norm2 (matApp U_inv (matApp (DG_Q y) w_Q) - (0, 1)) ≤ ζ_q) :
    |((matApp U_inv (G_Q (s_Q • w_Q))).2) - s_Q| ≤ ζ_q * |s_Q| ∧
    |(matApp U_inv (G_Q (s_Q • w_Q))).1| ≤ ζ_q * |s_Q| := by
  let F_arc : ℝ → ℝ × ℝ := fun t => matApp U_inv (G_Q (t • w_Q))
  have hF0 : F_arc 0 = (0, 0) := by
    dsimp only [F_arc]; rw [zero_smul, show (0 : ℝ × ℝ) = (0, 0) from rfl, hG0]; simp [matApp]
  have hder : ∀ t : ℝ, |t| ≤ |s_Q| →
      HasDerivAt F_arc (matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)) t ∧
      |(matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)).1| ≤ ζ_q ∧
      |(matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)).2 - 1| ≤ ζ_q := fun t ht => by
    have ht_in : norm2 (t • w_Q) ≤ 50 * d_tile * Real.exp (-b₀) := by
      rw [norm2_smul_eq']
      calc |t| * norm2 w_Q ≤ (6 * d_tile) * (2 * Real.exp (-b₀)) :=
            mul_le_mul (ht.trans hsQ_le) hwQ_norm (norm2_nonneg' _) (by positivity)
        _ ≤ 50 * d_tile * Real.exp (-b₀) := by nlinarith only [hd_pos, Real.exp_pos (-b₀)]
    have hfd := hG_fd (t • w_Q) ht_in
    have hlin : HasDerivAt (fun r : ℝ => r • w_Q) w_Q t := by simpa using (hasDerivAt_id t).smul_const w_Q
    have hcomp : HasDerivAt (fun r : ℝ => G_Q (r • w_Q)) (matApp (DG_Q (t • w_Q)) w_Q) t := by
      simpa only [Function.comp_def, matCLM_apply] using hfd.1.comp_hasDerivAt t hlin
    have hU : HasDerivAt F_arc (matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)) t := by
      simpa only [F_arc, Function.comp_def, matCLM_apply] using (matCLM U_inv).hasFDerivAt.comp_hasDerivAt t hcomp
    have h1 : |(matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)).1| ≤ ζ_q := by
      have hle := (norm_fst_le (matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q) - (0, 1))).trans (norm_le_norm2' _)
      simp only [Prod.fst_sub, sub_zero, Real.norm_eq_abs] at hle; exact hle.trans hfd.2
    have h2 : |(matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)).2 - 1| ≤ ζ_q := by
      have hle := (norm_snd_le (matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q) - (0, 1))).trans (norm_le_norm2' _)
      simp only [Prod.snd_sub, Real.norm_eq_abs] at hle; exact hle.trans hfd.2
    exact ⟨hU, h1, h2⟩
  have hseg : ∀ t ∈ Icc (min 0 s_Q) (max 0 s_Q), |t| ≤ |s_Q| := fun t ht => by
    rcases le_total 0 s_Q with h | h
    · rw [min_eq_left h, max_eq_right h] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h]; exact ht.2
    · rw [min_eq_right h, max_eq_left h] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos h]; linarith [ht.1]
  have hm1 := (convex_Icc (min 0 s_Q) (max 0 s_Q)).norm_image_sub_le_of_norm_deriv_le
    (f := fun t => (F_arc t).2 - t) (C := ζ_q)
    (fun t ht => (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder t (hseg t ht)).1).sub (hasDerivAt_id t)).differentiableAt)
    (fun t ht => by
      have hd := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder t (hseg t ht)).1).sub (hasDerivAt_id t)).deriv
      change deriv (fun r => (F_arc r).2 - r) t = (matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)).2 - 1 at hd
      rw [hd, Real.norm_eq_abs]; exact (hder t (hseg t ht)).2.2)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hm2 := (convex_Icc (min 0 s_Q) (max 0 s_Q)).norm_image_sub_le_of_norm_deriv_le
    (f := fun t => (F_arc t).1) (C := ζ_q)
    (fun t ht => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder t (hseg t ht)).1).differentiableAt)
    (fun t ht => by
      have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder t (hseg t ht)).1).deriv
      change deriv (fun r => (F_arc r).1) t = (matApp U_inv (matApp (DG_Q (t • w_Q)) w_Q)).1 at hd
      rw [hd, Real.norm_eq_abs]; exact (hder t (hseg t ht)).2.1)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [hF0] at hm1 hm2; dsimp only at hm1 hm2
  simp only [Real.norm_eq_abs, sub_zero] at hm1 hm2
  exact ⟨hm1, hm2⟩

/-- Uniform frame-times-tile contraction bound `6 * C_T * (2 + D_band)^C_T * d_tile < 1 / 128`. -/
lemma r15_Unorm_mul_dTile_lt {C_B C_T d_shape β a₀ D_band : ℝ}
    (hCT2 : 2 ≤ C_T) (hβ_pos : 0 < β) (hβ_small : β ≤ 1 / 200000) (ha₀_lo : 1 / 128 ≤ a₀)
    (hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band) :
    (6 * C_T * (2 + D_band) ^ C_T) * r15TileScale a₀ D_band < 1 / 128 := by
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hdt_pos : 0 < r15TileScale a₀ D_band := r15TileScale_pos a₀ D_band
  have hDb_poly : (polyExpThresh (48 * C_T) (2 * C_T) (1 / 10 : ℝ)) ^ 2 ≤ D_band := (le_max_right _ _).trans hDb_frame
  set rt := Real.sqrt D_band
  have hrt_ge : polyExpThresh (48 * C_T) (2 * C_T) (1 / 10 : ℝ) ≤ rt :=
    (Real.sqrt_sq (le_trans (by norm_num) (le_max_left _ _))).symm.trans_le (Real.sqrt_le_sqrt hDb_poly)
  have h2D : (2 + D_band) ^ C_T ≤ (2 + rt) ^ (2 * C_T) := by
    have hle : 2 + D_band ≤ (2 + rt) ^ 2 := by nlinarith only [Real.sq_sqrt hDb_pos.le, Real.sqrt_nonneg D_band]
    calc (2 + D_band) ^ C_T ≤ ((2 + rt) ^ (2 : ℕ)) ^ C_T := Real.rpow_le_rpow (by linarith only [hDb12]) hle (by linarith only [hCT2])
      _ = (2 + rt) ^ (2 * C_T) := by rw [← Real.rpow_natCast (2 + rt) 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  have hpoly : 6 * C_T * (2 + D_band) ^ C_T ≤ Real.exp ((1 / 10 : ℝ) * r15LD β D_band) := by
    have h1 : 0 ≤ C_T * (2 + D_band) ^ C_T := by positivity
    have hpe := poly_le_exp_of_ge (by positivity : 0 ≤ 48 * C_T) (by linarith only [hCT2]) (by norm_num) hrt_ge
    calc 6 * C_T * (2 + D_band) ^ C_T ≤ 48 * C_T * (2 + D_band) ^ C_T := by nlinarith only [h1]
      _ ≤ 48 * C_T * (2 + rt) ^ (2 * C_T) := mul_le_mul_of_nonneg_left h2D (by positivity)
      _ ≤ Real.exp ((1 / 10 : ℝ) * rt) := hpe
      _ ≤ Real.exp ((1 / 10 : ℝ) * r15LD β D_band) := Real.exp_le_exp.mpr (by unfold r15LD; nlinarith only [hβ_pos, hDb_pos])
  have hLD_hi : r15LD β D_band ≤ (1 / 100000 : ℝ) * D_band := by
    have hrt : Real.sqrt D_band ≤ (1 / 1000000 : ℝ) * D_band := by
      have hsq : D_band ≤ ((1 / 1000000 : ℝ) * D_band) ^ 2 := by
        have : (10 : ℝ) ^ (12 : ℕ) = 1000000 ^ 2 := by norm_num
        nlinarith only [hDb12, this]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    unfold r15LD; nlinarith only [hrt, hβ_small, hDb_pos]
  have hdt_le := (r15TileScale_bounds (by linarith only [ha₀_lo] : 0 ≤ a₀) hDb_pos.le).2
  have h128 : (128 : ℝ) < Real.exp 10 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith only [he]
    have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by nlinarith only [h2]
    have h8 : (2.7 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by nlinarith only [h4]
    rw [h10]; nlinarith only [h2, h8]
  calc (6 * C_T * (2 + D_band) ^ C_T) * r15TileScale a₀ D_band
      ≤ Real.exp ((1 / 10 : ℝ) * r15LD β D_band) * Real.exp (-a₀ * D_band) :=
        mul_le_mul hpoly hdt_le hdt_pos.le (Real.exp_pos _).le
    _ = Real.exp ((1 / 10 : ℝ) * r15LD β D_band - a₀ * D_band) := by rw [← Real.exp_add]; congr 1; ring
    _ < Real.exp (-10 : ℝ) := Real.exp_lt_exp.mpr (by
        have ha₀_lo' : (1 / 512 : ℝ) * D_band ≤ a₀ * D_band := mul_le_mul_of_nonneg_right (by linarith only [ha₀_lo]) hDb_pos.le
        linarith only [hLD_hi, ha₀_lo', hDb12])
    _ < 1 / 128 := by rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) h128

/-- **Rounded Column Fiber Slope & `Q`-Cylinder Lift Theorem (`R15` L147–161)**:
For any two `x, x' ∈ R15ValleySelection` sharing `(D_band, θ, T, C')` with `D_band ≥ r15ColDepthThresh`:
1. `valleyQDate (SL.H x') x'.2.2 = Q` (where `Q = θ.tQ`),
2. Column slope `|u'.1 - u.1| ≤ 2 * ζ_D * |u'.2 - u.2| + 2 * exp (-200 * D_band)`,
3. There exists `s_Q : ℝ` (`|s_Q| ≤ 4 * d_tile`) such that `|(u'.2 - u.2) - s_Q| ≤ ζ_D * |s_Q|` and
   the actual `Q`-point `x'.1 Q` differs from `x.1 Q + s_Q • w_Q` by at most `exp (-196 * D_band)`
   in lifted cylinder distance. -/
theorem r15_col_fiber_slope_and_Q_lift {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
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
    {θ : R15Tag} {x x' : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hx' : x' ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDbx : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band)
    (hDbx' : dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal = D_band)
    (hθx : r15TagOf SL β x = θ) (hθx' : r15TagOf SL β x' = θ)
    (hTx : r15TileIdx F k_s β a₀ D_band θ x' = r15TileIdx F k_s β a₀ D_band θ x)
    (hCx : r15ColLabelOf SD SL β a₀ D_band θ x' = r15ColLabelOf SD SL β a₀ D_band θ x) :
    let u := r15ValleyUCoord F k_s β D_band θ x
    let u' := r15ValleyUCoord F k_s β D_band θ x'
    let ζ_D := r15SlopeBound β a_ref D_band
    let d_tile := r15TileScale a₀ D_band
    let w_Q := r15QWVec SL θ x
    valleyQDate (SL.H x') x'.2.2 = θ.tQ ∧
    |u'.1 - u.1| ≤ 2 * ζ_D * |u'.2 - u.2| + 2 * Real.exp (-200 * D_band) ∧
    ∃ s_Q : ℝ, |s_Q| ≤ 4 * d_tile ∧ |(u'.2 - u.2) - s_Q| ≤ ζ_D * |s_Q| ∧
      ∃ m_Q : ℤ,
        norm2 ((F.phaseLift k_s (x'.1 θ.tQ) + (m_Q : ℝ) - F.phaseLift k_s (x.1 θ.tQ),
                (F.sec k_s).energy (x'.1 θ.tQ) - (F.sec k_s).energy (x.1 θ.tQ)) - s_Q • w_Q) ≤
          Real.exp (-196 * D_band) := by
  intro u u' ζ_D d_tile w_Q
  have hQ_x : valleyQDate (SL.H x) x.2.2 = θ.tQ := congrArg R15Tag.tQ hθx
  have hQ_x' : valleyQDate (SL.H x') x'.2.2 = θ.tQ := congrArg R15Tag.tQ hθx'
  have hDb_row : r15RowDepthThresh C_B C_T d_shape a_ref L_cut ≤ D_band := (le_max_left _ _).trans hDb_big
  have hDb_q : qDiskDepthThresh C_B C_T d_shape L_cut ≤ D_band := (le_max_right _ _).trans hDb_big
  have hDb_frame : r15FrameDepthThresh C_B C_T d_shape ≤ D_band :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hDb_row
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band := ((le_max_right _ _).trans (le_max_left _ _)).trans hDb_frame
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hdt_pos : 0 < d_tile := r15TileScale_pos a₀ D_band
  have ha₀_2ρ : 2 * ρ + 1 / 512 ≤ a₀ := by linarith [hρ.2, ha₀_lo]
  -- Apply `r15_midline_spec_and_range` to both `x` and `x'`
  have hmid := r15_midline_spec_and_range hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small
    ha₀_2ρ ha₀_hi hW1 hGD htri_all hDb_big hx hDbx hθx
  have hmid' := r15_midline_spec_and_range hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small
    ha₀_2ρ ha₀_hi hW1 hGD htri_all hDb_big hx' hDbx' hθx'
  dsimp only at hmid hmid'
  set s_mid := r15MidlineS SD SL β a₀ D_band θ x
  set s'_mid := r15MidlineS SD SL β a₀ D_band θ x'
  set h_mid := r15MidlineH SD SL β a₀ D_band θ x
  set h'_mid := r15MidlineH SD SL β a₀ D_band θ x'
  set T := r15TileIdx F k_s β a₀ D_band θ x
  set v_mid := r15TileMidV a₀ D_band T
  have hh_sep : |h'_mid - h_mid| ≤ Real.exp (-200 * D_band) := by
    have h1 := Int.floor_le (h_mid * Real.exp (200 * D_band))
    have h2 := Int.lt_floor_add_one (h_mid * Real.exp (200 * D_band))
    have h3 := Int.floor_le (h'_mid * Real.exp (200 * D_band))
    have h4 := Int.lt_floor_add_one (h'_mid * Real.exp (200 * D_band))
    change Int.floor (h'_mid * Real.exp (200 * D_band)) = Int.floor (h_mid * Real.exp (200 * D_band)) at hCx
    rw [hCx] at h3 h4
    have hab : |(h'_mid - h_mid) * Real.exp (200 * D_band)| ≤ 1 := by
      rw [sub_mul]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hab
    rw [show -200 * D_band = -(200 * D_band) by ring, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hab
  -- Frame `U`, `U_inv` & `r15_Q_disk_and_column_lift` for BOTH `x` and `x'`
  have hU_spec := r15Tag_frame_U_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hW1 hGD htri_all hx (hDbx.symm ▸ hDb_frame)
  dsimp only at hU_spec; rw [hDbx, hθx] at hU_spec
  obtain ⟨_, hUU, hUU', hUn_pos, hUin_pos, hU_op, hUi_op, h2U_exp, hUi_exp, hη_le, _, hWQ_close⟩ := hU_spec
  have hU_spec' := r15Tag_frame_U_spec hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hβ_pos hβ_small hW1 hGD htri_all hx' (hDbx'.symm ▸ hDb_frame)
  dsimp only at hU_spec'; rw [hDbx', hθx'] at hU_spec'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hWQ_close'⟩ := hU_spec'
  set U := r15TagU β D_band θ; set U_inv := r15TagUInv β D_band θ
  set U_norm := 6 * C_T * (2 + D_band) ^ C_T
  -- Extract `Q`-disk data for `x` and `x'`
  have hmk_q : ∀ {z : LiftState Torus},
      z ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β →
      dyadicBand (valleySmallerRise (SL.H z) z.2.2).toReal = D_band →
      r15TagOf SL β z = θ →
      norm2 (matApp U_inv (heightFrameVec SL z (valleyQDate (SL.H z) z.2.2) 0) - (0, 1)) ≤
        Real.exp (-(1 / 2 : ℝ) * r15LD β D_band) →
      let b_z := (valleySmallerRise (SL.H z) z.2.2).toReal
      let w_z := r15QWVec SL θ z
      SL.H z θ.tQ = b_z ∧ 1 / Real.sqrt 2 ≤ det2 (z.2.1 θ.tQ) (unitSectorAxis θ.s_Q) ∧
      det2 (z.2.1 θ.tQ) (unitSectorAxis θ.s_Q) ≤ 1 ∧ norm2 w_z ≤ 2 * Real.exp (-b_z) ∧
      ∃ (Φ_z : ℤ → ℂ × ℂ → ℂ × ℂ) (DG_z : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        let G_z : ℝ × ℝ → ℝ × ℝ := fun y => ((Φ_z 0 ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ_z 0 ((y.1 : ℂ), (y.2 : ℂ))).2.re)
        G_z (0, 0) = (0, 0) ∧
        (∀ y : ℝ × ℝ, norm2 y ≤ 50 * d_tile * Real.exp (-b_z) →
          HasFDerivAt G_z (matCLM (DG_z y)) y ∧ (DG_z y).det = 1 ∧
          eucOpNorm (DG_z y) ≤ Real.exp (3 * D_band) ∧ eucOpNorm (adj2 (DG_z y)) ≤ Real.exp (3 * D_band) ∧
          norm2 (matApp U_inv (matApp (DG_z y) w_z) - (0, 1)) ≤ Real.exp (-(1 / 2 : ℝ) * r15LD β D_band) + Real.exp (-(1 / 2000 : ℝ) * D_band)) ∧
        (∀ {orb' : ℤ → Torus} {y : ℝ × ℝ}, norm2 y ≤ 50 * d_tile * Real.exp (-b_z) →
          (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
          orb' θ.tQ ∉ B_torus → (F.sec k_s).sheet (orb' θ.tQ) = (F.sec k_s).sheet (z.1 θ.tQ) →
          (F.sec k_s).energy (orb' θ.tQ) - (F.sec k_s).energy (z.1 θ.tQ) = y.2 →
          (∃ m₀ : ℤ, F.phaseLift k_s (orb' θ.tQ) + (m₀ : ℝ) - F.phaseLift k_s (z.1 θ.tQ) = y.1) →
          ∀ i : ℤ, min θ.tQ 0 ≤ i → i ≤ max θ.tQ 0 →
            (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (z.1 i) ∧
            (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (z.1 i) = (Φ_z i ((y.1 : ℂ), (y.2 : ℂ))).2.re ∧
            ∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (z.1 i) = (Φ_z i ((y.1 : ℂ), (y.2 : ℂ))).1.re) ∧
        (∀ {y₁ : ℝ × ℝ} {h₁ h₂ v₀ : ℝ}, norm2 y₁ ≤ 10 * d_tile * Real.exp (-b_z) →
          G_z y₁ = matApp U (h₁, v₀) → |h₂ - h₁| ≤ Real.exp (-200 * D_band) →
          ∃ γ : ℝ → ℝ × ℝ, γ h₁ = y₁ ∧
            (∀ h ∈ Icc (min h₁ h₂) (max h₁ h₂), G_z (γ h) = matApp U (h, v₀) ∧ norm2 (γ h - y₁) ≤ Real.exp (-196 * D_band)) ∧
            ∀ v : ℝ, |v - v₀| ≤ 2 * d_tile →
              ∃ s : ℝ → ℝ,
                (∀ h ∈ Icc (min h₁ h₂) (max h₁ h₂), |s h| ≤ 4 * d_tile ∧ (matApp U_inv (G_z (γ h + s h • w_z))).2 = v ∧
                  ∀ s' : ℝ, |s'| ≤ 4 * d_tile → (matApp U_inv (G_z (γ h + s' • w_z))).2 = v → s' = s h) ∧
                |(matApp U_inv (G_z (γ h₂ + s h₂ • w_z))).1 - (matApp U_inv (G_z (γ h₁ + s h₁ • w_z))).1| ≤ 2 * Real.exp (-200 * D_band) ∧
                norm2 ((γ h₂ + s h₂ • w_z) - (γ h₁ + s h₁ • w_z)) ≤ Real.exp (-196 * D_band)) ∧
        (∀ y : ℝ × ℝ, norm2 y ≤ 50 * d_tile * Real.exp (-b_z) →
          Φ_z θ.tQ ((y.1 : ℂ), (y.2 : ℂ)) = ((y.1 : ℂ), (y.2 : ℂ)) ∧
          ∀ i : ℤ, min θ.tQ 0 ≤ i → i ≤ max θ.tQ 0 →
            (Φ_z i ((y.1 : ℂ), (y.2 : ℂ))).1.im = 0 ∧ (Φ_z i ((y.1 : ℂ), (y.2 : ℂ))).2.im = 0 ∧
            cNorm (Φ_z i ((y.1 : ℂ), (y.2 : ℂ))) ≤ Real.exp (-(5 / 10000 : ℝ) * D_band) ∧
            (F.sec k_s).stepBound (z.1 i) ≤ Real.exp ((1 / 10000 : ℝ) * D_band) ∧
            (i < max θ.tQ 0 → Φ_z (i + 1) ((y.1 : ℂ), (y.2 : ℂ)) = SD.germFwd (z.1 i) (Φ_z i ((y.1 : ℂ), (y.2 : ℂ))))) := by
    intro z hz hDbz hθz hWQz
    set dir_z := valleyQDir (SL.H z) z.2.2
    have hdir_z : dir_z = -1 ∨ dir_z = 1 := valleyQDir_eq_neg_one_or_one _ _
    have hQz : sidePeakDate (SL.H z) z.2.2 dir_z = θ.tQ := by rw [← hθz]; rfl
    have hHQz : SL.H z (sidePeakDate (SL.H z) z.2.2 dir_z) = (valleySmallerRise (SL.H z) z.2.2).toReal :=
      (valley_H_Q_eq_and_nonneg_H_P SL hz.1.1 (lt_of_le_of_lt bot_le hz.1.2.1) hz.1.2.2.1).1
    have hcz := isConsistentSectionOrbit_of_lowerPair SL hz.1.2.2.2.2.2.2.1.2.2.2.2.1
    have hez : normSq2 (z.2.1 θ.tQ) = 1 := by
      have hsq := congrArg (· ^ 2) (hcz.2 θ.tQ).2.2.2.2.1
      rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
    have hsz := signedPeakSector_spec hez
    have hsQz : signedPeakSector (z.2.1 θ.tQ) = θ.s_Q := by rw [← hθz]; rfl
    rw [hsQz] at hsz
    have hd_le1 : det2 (z.2.1 θ.tQ) (unitSectorAxis θ.s_Q) ≤ 1 := by
      have hcs : det2 (z.2.1 θ.tQ) (unitSectorAxis θ.s_Q) ^ 2 ≤ normSq2 (z.2.1 θ.tQ) * normSq2 (unitSectorAxis θ.s_Q) := by
        unfold det2 normSq2
        nlinarith only [sq_nonneg ((z.2.1 θ.tQ).1 * (unitSectorAxis θ.s_Q).1 + (z.2.1 θ.tQ).2 * (unitSectorAxis θ.s_Q).2)]
      have hv1 : normSq2 (unitSectorAxis θ.s_Q) = 1 := by
        have h1 := congrArg (· ^ 2) hsz.1
        rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at h1
      rw [hez, hv1, mul_one] at hcs
      nlinarith only [hcs, sq_nonneg (det2 (z.2.1 θ.tQ) (unitSectorAxis θ.s_Q) - 1)]
    have hHQz' : SL.H z θ.tQ = (valleySmallerRise (SL.H z) z.2.2).toReal := by rwa [← hQz]
    have hwz_eq : (Real.exp (-(valleySmallerRise (SL.H z) z.2.2).toReal) /
        det2 (z.2.1 θ.tQ) (unitSectorAxis θ.s_Q)) • unitSectorAxis θ.s_Q = r15QWVec SL θ z := by
      dsimp only [r15QWVec]; rw [hHQz']
    have hwz_n : norm2 (r15QWVec SL θ z) ≤ 2 * Real.exp (-(valleySmallerRise (SL.H z) z.2.2).toReal) := by
      rw [← hwz_eq]
      have hd_pos : 0 < det2 (z.2.1 θ.tQ) (unitSectorAxis θ.s_Q) := lt_of_lt_of_le (by positivity) hsz.2.1
      rw [norm2_smul_eq', abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hd_pos, norm2_unitSectorAxis, mul_one, div_eq_mul_inv]
      have h1 : (det2 (z.2.1 θ.tQ) (unitSectorAxis θ.s_Q))⁻¹ ≤ Real.sqrt 2 := by
        simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hsz.2.1
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      nlinarith only [h1.trans h2, Real.exp_pos (-(valleySmallerRise (SL.H z) z.2.2).toReal)]
    have hWQz_eq : matApp (transferMat (F.sec k_s).returnDeriv z.1 (sidePeakDate (SL.H z) z.2.2 dir_z) 0)
        ((Real.exp (-(valleySmallerRise (SL.H z) z.2.2).toReal) /
          det2 (z.2.1 (sidePeakDate (SL.H z) z.2.2 dir_z)) (unitSectorAxis θ.s_Q)) • unitSectorAxis θ.s_Q) =
        heightFrameVec SL z (valleyQDate (SL.H z) z.2.2) 0 := by
      have hhf := heightFrameVec_eq_signedPeakSector SL (J := θ.tQ) (i := 0) hez
      dsimp only at hhf; rw [hsQz, ← hQz, hHQz] at hhf; exact hhf.symm
    have hqd := r15_Q_disk_and_column_lift hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all
      hz hdir_z hHQz (norm2_unitSectorAxis θ.s_Q).le (by rw [hQz]; exact hsz.2.1)
      ha₀_2ρ ha₀_hi hUn_pos hUin_pos hUU hUU' hU_op hUi_op (by rw [hDbz]; exact h2U_exp)
      (by rw [hDbz]; exact hUi_exp) (Real.exp_pos _).le hη_le (by dsimp only; rw [hWQz_eq]; exact hWQz) (hDbz.symm ▸ hDb_q)
    dsimp only at hqd; rw [hDbz, hQz, hwz_eq] at hqd
    exact ⟨hHQz', hsz.2.1, hd_le1, hwz_n, hqd⟩
  obtain ⟨hHQx, hdQx_lo, _, hwQ_norm, Φ_Q, DG_Q, hG0, hG_props, hmatch_x, hlift_x, hgerm_x⟩ := hmk_q hx hDbx hθx hWQ_close
  obtain ⟨hHQx', hdQx'_lo, _, hwQ'_norm, Φ_Q', _, _, _, _, _, hgerm_x'⟩ := hmk_q hx' hDbx' hθx' hWQ_close'
  set b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
  set b₀' := (valleySmallerRise (SL.H x') x'.2.2).toReal
  set w'_Q := r15QWVec SL θ x'
  let G_Q : ℝ × ℝ → ℝ × ℝ := fun y => ((Φ_Q 0 ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ_Q 0 ((y.1 : ℂ), (y.2 : ℂ))).2.re)
  let G_Q' : ℝ × ℝ → ℝ × ℝ := fun y => ((Φ_Q' 0 ((y.1 : ℂ), (y.2 : ℂ))).1.re, (Φ_Q' 0 ((y.1 : ℂ), (y.2 : ℂ))).2.re)
  -- Check `y₁ := s_mid • w_Q` hits `(h_mid - u.1, v_mid - u.2)` under `U⁻¹ ∘ G_Q`
  have hcons_x := isConsistentSectionOrbit_of_lowerPair SL hx.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hcons_x' := isConsistentSectionOrbit_of_lowerPair SL hx'.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hy1_le10 : norm2 (s_mid • w_Q) ≤ 10 * d_tile * Real.exp (-b₀) := by
    rw [norm2_smul_eq']
    calc |s_mid| * norm2 w_Q ≤ (2 * d_tile) * (2 * Real.exp (-b₀)) := mul_le_mul hmid.1 hwQ_norm (norm2_nonneg' _) (by positivity)
      _ ≤ 10 * d_tile * Real.exp (-b₀) := by nlinarith only [hdt_pos, Real.exp_pos (-b₀)]
  have hy1'_le50 : norm2 (s'_mid • w'_Q) ≤ 50 * d_tile * Real.exp (-b₀') := by
    rw [norm2_smul_eq']
    calc |s'_mid| * norm2 w'_Q ≤ (2 * d_tile) * (2 * Real.exp (-b₀')) := mul_le_mul hmid'.1 hwQ'_norm (norm2_nonneg' _) (by positivity)
      _ ≤ 50 * d_tile * Real.exp (-b₀') := by nlinarith only [hdt_pos, Real.exp_pos (-b₀')]
  have hGq_y1 : G_Q (s_mid • w_Q) = matApp U (h_mid - u.1, v_mid - u.2) := by
    have hrec := hgerm_x (s_mid • w_Q) (hy1_le10.trans (by nlinarith only [hdt_pos, Real.exp_pos (-b₀)]))
    have hqp := qArmRealPass_eq_G_Q SD (fun i => (hcons_x.2 i).1) (by linarith only [hDb12]) hrec.1 hrec.2
    have hUinv : matApp U_inv (G_Q (s_mid • w_Q)) = (h_mid - u.1, v_mid - u.2) := by
      have hm := hmid.2.1; dsimp only [r15QArmU] at hm; rw [hqp] at hm
      have h1 := congrArg Prod.fst hm; have h2 := congrArg Prod.snd hm
      simp only [Prod.fst_add, Prod.snd_add] at h1 h2; ext <;> linarith
    have hback := congrArg (matApp U) hUinv
    rw [show matApp U (matApp U_inv _) = matApp (U * U_inv) _ from (sl2MatApp_mul U U_inv _).symm, hUU'] at hback
    simpa [matApp] using hback
  have hGq'_y1' : G_Q' (s'_mid • w'_Q) = matApp U (h'_mid - u'.1, v_mid - u'.2) := by
    have hrec := hgerm_x' (s'_mid • w'_Q) hy1'_le50
    have hqp := qArmRealPass_eq_G_Q SD (fun i => (hcons_x'.2 i).1) (by linarith only [hDb12]) hrec.1 hrec.2
    have hUinv : matApp U_inv (G_Q' (s'_mid • w'_Q)) = (h'_mid - u'.1, v_mid - u'.2) := by
      have hm := hmid'.2.1; dsimp only [r15QArmU] at hm; rw [hqp, hTx] at hm
      have h1 := congrArg Prod.fst hm; have h2 := congrArg Prod.snd hm
      simp only [Prod.fst_add, Prod.snd_add] at h1 h2; ext <;> linarith
    have hback := congrArg (matApp U) hUinv
    rw [show matApp U (matApp U_inv _) = matApp (U * U_inv) _ from (sl2MatApp_mul U U_inv _).symm, hUU'] at hback
    simpa [matApp] using hback
  -- Invoke `hlift_x` on `[h_mid - u.1, h'_mid - u.1]` at target vertical shift `v := u'.2 - u.2`!
  set h₁ := h_mid - u.1; set h₂ := h'_mid - u.1; set v₀ := v_mid - u.2
  have hv_in : |(u'.2 - u.2) - v₀| ≤ 2 * d_tile := by
    have hfl1 := Int.floor_le (u'.2 / d_tile); have hfl2 := Int.lt_floor_add_one (u'.2 / d_tile)
    have ht2 : Int.floor (u'.2 / d_tile) = T.2 := congrArg Prod.snd hTx
    rw [ht2] at hfl1 hfl2
    have h1 : (T.2 : ℝ) * d_tile ≤ u'.2 := (le_div_iff₀ hdt_pos).mp hfl1
    have h2 : u'.2 < ((T.2 : ℝ) + 1) * d_tile := (div_lt_iff₀ hdt_pos).mp hfl2
    dsimp only [v₀, v_mid, r15TileMidV]; rw [abs_le]; constructor <;> linarith
  obtain ⟨γ, hγ_start, hγ_all, hγ_v⟩ := hlift_x hy1_le10 hGq_y1 (by rwa [show h₂ - h₁ = h'_mid - h_mid by ring])
  obtain ⟨s_fn, hs_all, hL_sep, hQ_sep⟩ := hγ_v (u'.2 - u.2) hv_in
  have hh2_mem : h₂ ∈ Icc (min h₁ h₂) (max h₁ h₂) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hh1_mem : h₁ ∈ Icc (min h₁ h₂) (max h₁ h₂) := ⟨min_le_left _ _, le_max_left _ _⟩
  -- Match `x.1 Q + γ h₂` with `x'.1 Q + s'_mid • w'_Q` via `r15_midline_orbit_match_at_Q`!
  have hγh2_le50 : norm2 (γ h₂) ≤ 50 * d_tile * Real.exp (-b₀) := by
    have h1 := (hγ_all h₂ hh2_mem).2
    have htri : norm2 (γ h₂) ≤ norm2 (s_mid • w_Q) + norm2 (γ h₂ - s_mid • w_Q) := by
      have hrew : γ h₂ = s_mid • w_Q + (γ h₂ - s_mid • w_Q) := by abel
      conv_lhs => rw [hrew]
      exact norm2_add_le' _ _
    have hexp_le : Real.exp (-196 * D_band) ≤ d_tile * Real.exp (-b₀) := by
      have hdt_lo := (r15TileScale_bounds (by linarith only [ha₀_lo] : 0 ≤ a₀) hDb_pos.le).1
      have hb_lt : b₀ < 2 * D_band := by
        have hb1 : 1 ≤ b₀ := by
          have := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hx.1.2.1
          rw [ENNReal.toReal_ofReal (by linarith only [le_max_left D 100, hD])] at this
          linarith only [this, le_max_right D 100]
        exact (dyadicBand_spec hb1).2.2.1.trans_eq (by rw [hDbx])
      have h2 : (2 : ℝ) * Real.exp (-196 * D_band) ≤ Real.exp (-a₀ * D_band) * Real.exp (-b₀) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc 2 * Real.exp (-196 * D_band) ≤ Real.exp 1 * Real.exp (-196 * D_band) := mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
          _ = Real.exp (1 - 196 * D_band) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-a₀ * D_band + -b₀) := Real.exp_le_exp.mpr (by nlinarith only [hb_lt, ha₀_hi, hDb12])
          _ = Real.exp (-a₀ * D_band) * Real.exp (-b₀) := Real.exp_add _ _
      nlinarith only [h2, hdt_lo, Real.exp_pos (-b₀)]
    nlinarith only [htri, hy1_le10, h1, hexp_le, hdt_pos, Real.exp_pos (-b₀)]
  have hmid_eq0 : r15ValleyPhysCoord F k_s x + G_Q (γ h₂) = r15ValleyPhysCoord F k_s x' + G_Q' (s'_mid • w'_Q) := by
    have hphys_diff : r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x = matApp U (u' - u) := by
      have h1 : u' - u = matApp U_inv (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x) := by
        dsimp only [u', u, r15ValleyUCoord]; ext <;> simp [matApp] <;> ring
      rw [h1, show matApp U (matApp U_inv _) = matApp (U * U_inv) _ from (sl2MatApp_mul U U_inv _).symm, hUU']
      ext <;> simp [matApp]
    have hγ2_eq : G_Q (γ h₂) = matApp U (h₂, v₀) := (hγ_all h₂ hh2_mem).1
    rw [hγ2_eq, hGq'_y1']
    have hsum : matApp U (u' - u) + matApp U (h'_mid - u'.1, v_mid - u'.2) = matApp U (h₂, v₀) := by
      dsimp only [h₂, v₀]; ext <;> simp [matApp] <;> ring
    have hadd : r15ValleyPhysCoord F k_s x' = r15ValleyPhysCoord F k_s x + matApp U (u' - u) := by
      rw [← hphys_diff]; abel
    rw [hadd, add_assoc, hsum]
  have hshz_eq : (F.sec k_s).sheet (x'.1 0) = (F.sec k_s).sheet (x.1 0) :=
    (congrArg R15Tag.sh_z hθx').trans (congrArg R15Tag.sh_z hθx).symm
  have hrec_γ := hgerm_x (γ h₂) hγh2_le50
  have hrec_s' := hgerm_x' (s'_mid • w'_Q) hy1'_le50
  have hQ_match := r15_midline_orbit_match_at_Q hB0 hB_step hB_avoid (by linarith only [hDb12])
    (fun i => ⟨(hcons_x.2 i).1, (hcons_x.2 i).2.2.1⟩) (fun i => ⟨(hcons_x'.2 i).1, (hcons_x'.2 i).2.2.1⟩)
    hx'.2.1 hrec_γ.1 hrec_s'.1 hrec_γ.2 hrec_s'.2 hshz_eq
    (congrArg Prod.snd hmid_eq0) ⟨0, by
      have h := congrArg Prod.fst hmid_eq0
      simp only [Prod.fst_add, r15ValleyPhysCoord, G_Q, G_Q'] at h
      simpa only [Int.cast_zero, add_zero] using h⟩
  -- Express `w'_Q = lam_Q • w_Q` with `1 / 2 ≤ lam_Q ≤ 2`, so `x'.1 Q - x.1 Q = γ h₂ + (-lam_Q * s'_mid) • w_Q`!
  set lam_Q : ℝ := Real.exp (b₀ - b₀') * (det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) / det2 (x'.2.1 θ.tQ) (unitSectorAxis θ.s_Q))
  have hw'_eq_lam : w'_Q = lam_Q • w_Q := by
    have hd_ne : det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) ≠ 0 := (lt_of_lt_of_le (by positivity) hdQx_lo).ne'
    have hd'_ne : det2 (x'.2.1 θ.tQ) (unitSectorAxis θ.s_Q) ≠ 0 := (lt_of_lt_of_le (by positivity) hdQx'_lo).ne'
    dsimp only [w'_Q, w_Q, r15QWVec, lam_Q]; rw [hHQx, hHQx', smul_smul]; congr 1
    rw [show b₀ - b₀' = b₀ + -b₀' by ring, Real.exp_add]
    have hex : Real.exp b₀ * Real.exp (-b₀) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hd_ne, hd'_ne]; exact hex.symm
  have hlam_bd : |lam_Q| ≤ 2 := by
    have hb_diff : |b₀ - b₀'| ≤ 1 / D_band := by
      have h1 : Int.floor (b₀ * D_band) = θ.b_bin := by have := congrArg R15Tag.b_bin hθx; dsimp only [r15TagOf] at this; rwa [hDbx] at this
      have h2 : Int.floor (b₀' * D_band) = θ.b_bin := by have := congrArg R15Tag.b_bin hθx'; dsimp only [r15TagOf] at this; rwa [hDbx'] at this
      have hf1 := Int.floor_le (b₀ * D_band); have hf2 := Int.lt_floor_add_one (b₀ * D_band)
      have hf3 := Int.floor_le (b₀' * D_band); have hf4 := Int.lt_floor_add_one (b₀' * D_band)
      rw [h1] at hf1 hf2; rw [h2] at hf3 hf4
      have hab : |(b₀ - b₀') * D_band| ≤ 1 := by rw [sub_mul]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos hDb_pos] at hab; exact (le_div_iff₀ hDb_pos).mpr (by linarith)
    have hd_diff : |det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) - det2 (x'.2.1 θ.tQ) (unitSectorAxis θ.s_Q)| ≤ 1 / D_band := by
      have hs1 : signedPeakSector (x.2.1 θ.tQ) = θ.s_Q := by rw [← hθx]; rfl
      have hs2 : signedPeakSector (x'.2.1 θ.tQ) = θ.s_Q := by rw [← hθx']; rfl
      have h1 : Int.floor (det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) * D_band) = θ.dQ_bin := by
        have := congrArg R15Tag.dQ_bin hθx; dsimp only [r15TagOf] at this; rw [hDbx, hQ_x, hs1] at this; exact this
      have h2 : Int.floor (det2 (x'.2.1 θ.tQ) (unitSectorAxis θ.s_Q) * D_band) = θ.dQ_bin := by
        have := congrArg R15Tag.dQ_bin hθx'; dsimp only [r15TagOf] at this; rw [hDbx', hQ_x', hs2] at this; exact this
      have hf1 := Int.floor_le (det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) * D_band)
      have hf2 := Int.lt_floor_add_one (det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) * D_band)
      have hf3 := Int.floor_le (det2 (x'.2.1 θ.tQ) (unitSectorAxis θ.s_Q) * D_band)
      have hf4 := Int.lt_floor_add_one (det2 (x'.2.1 θ.tQ) (unitSectorAxis θ.s_Q) * D_band)
      rw [h1] at hf1 hf2; rw [h2] at hf3 hf4
      have hab : |(det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) - det2 (x'.2.1 θ.tQ) (unitSectorAxis θ.s_Q)) * D_band| ≤ 1 := by
        rw [sub_mul]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos hDb_pos] at hab; exact (le_div_iff₀ hDb_pos).mpr (by linarith)
    have hlam_pos : 0 < lam_Q := by
      dsimp only [lam_Q]; exact mul_pos (Real.exp_pos _) (div_pos (lt_of_lt_of_le (by positivity) hdQx_lo) (lt_of_lt_of_le (by positivity) hdQx'_lo))
    rw [abs_of_pos hlam_pos]
    have he1 : Real.exp (b₀ - b₀') ≤ 4 / 3 := by
      have h1 : b₀ - b₀' ≤ 1 / 100 := (abs_le.mp hb_diff).2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hDb12]))
      have h2 := Real.exp_bound (x := (1 / 100 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      exact (Real.exp_le_exp.mpr h1).trans (by linarith [(abs_le.mp h2).2])
    have hrat : det2 (x.2.1 θ.tQ) (unitSectorAxis θ.s_Q) / det2 (x'.2.1 θ.tQ) (unitSectorAxis θ.s_Q) ≤ 3 / 2 := by
      have hd'_pos : 0 < det2 (x'.2.1 θ.tQ) (unitSectorAxis θ.s_Q) := lt_of_lt_of_le (by positivity) hdQx'_lo
      rw [div_le_iff₀ hd'_pos]
      have hhi := (abs_le.mp hd_diff).2
      have h1D : 1 / D_band ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hDb12])
      have hrt2 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
        have hsq : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
        exact one_div_le_one_div_of_le (by positivity) hsq
      linarith only [hhi, h1D, hrt2, hdQx'_lo]
    dsimp only [lam_Q]; nlinarith only [he1, hrat, Real.exp_pos (b₀ - b₀')]
  set s_cand : ℝ := -lam_Q * s'_mid
  have hs_cand_le : |s_cand| ≤ 4 * d_tile := by
    dsimp only [s_cand]; rw [abs_mul, abs_neg]
    calc |lam_Q| * |s'_mid| ≤ 2 * (2 * d_tile) := mul_le_mul hlam_bd hmid'.1 (abs_nonneg _) zero_le_two
      _ = 4 * d_tile := by ring
  -- Apply `hmatch_x` to `orb' = x'.1` and `y_cand := γ h₂ + s_cand • w_Q`!
  set y_cand : ℝ × ℝ := γ h₂ + s_cand • w_Q
  have hy_cand_eq : y_cand = γ h₂ - s'_mid • w'_Q := by
    dsimp only [y_cand, s_cand]; rw [hw'_eq_lam, smul_smul]; ext <;> simp <;> ring
  have hy_cand_le50 : norm2 y_cand ≤ 50 * d_tile * Real.exp (-b₀) := by
    have htri : norm2 y_cand ≤ norm2 (γ h₂) + norm2 (s_cand • w_Q) := norm2_add_le' _ _
    have h1 : norm2 (γ h₂) ≤ 11 * d_tile * Real.exp (-b₀) := by
      have hd1 := (hγ_all h₂ hh2_mem).2
      have htri2 : norm2 (γ h₂) ≤ norm2 (s_mid • w_Q) + norm2 (γ h₂ - s_mid • w_Q) := by
        have hrew : γ h₂ = s_mid • w_Q + (γ h₂ - s_mid • w_Q) := by abel
        conv_lhs => rw [hrew]
        exact norm2_add_le' _ _
      have hexp_le : Real.exp (-196 * D_band) ≤ d_tile * Real.exp (-b₀) := by
        have hdt_lo := (r15TileScale_bounds (by linarith only [ha₀_lo] : 0 ≤ a₀) hDb_pos.le).1
        have hb_lt : b₀ < 2 * D_band := by
          have hb1 : 1 ≤ b₀ := by
            have := ENNReal.toReal_strict_mono hx.1.2.2.1.ne hx.1.2.1
            rw [ENNReal.toReal_ofReal (by linarith only [le_max_left D 100, hD])] at this
            linarith only [this, le_max_right D 100]
          exact (dyadicBand_spec hb1).2.2.1.trans_eq (by rw [hDbx])
        have h2 : (2 : ℝ) * Real.exp (-196 * D_band) ≤ Real.exp (-a₀ * D_band) * Real.exp (-b₀) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          calc 2 * Real.exp (-196 * D_band) ≤ Real.exp 1 * Real.exp (-196 * D_band) := mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
            _ = Real.exp (1 - 196 * D_band) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-a₀ * D_band + -b₀) := Real.exp_le_exp.mpr (by nlinarith only [hb_lt, ha₀_hi, hDb12])
            _ = Real.exp (-a₀ * D_band) * Real.exp (-b₀) := Real.exp_add _ _
        nlinarith only [h2, hdt_lo, Real.exp_pos (-b₀)]
      linarith only [htri2, hy1_le10, hd1, hexp_le]
    have h2 : norm2 (s_cand • w_Q) ≤ 8 * d_tile * Real.exp (-b₀) := by
      rw [norm2_smul_eq']
      calc |s_cand| * norm2 w_Q ≤ (4 * d_tile) * (2 * Real.exp (-b₀)) := mul_le_mul hs_cand_le hwQ_norm (norm2_nonneg' _) (by positivity)
        _ = 8 * d_tile * Real.exp (-b₀) := by ring
    nlinarith only [htri, h1, h2, hdt_pos, Real.exp_pos (-b₀)]
  have hshQ_eq : (F.sec k_s).sheet (x'.1 θ.tQ) = (F.sec k_s).sheet (x.1 θ.tQ) := by
    have h1 := congrArg R15Tag.sh_Q hθx; have h2 := congrArg R15Tag.sh_Q hθx'
    dsimp only [r15TagOf] at h1 h2; rw [hQ_x] at h1; rw [hQ_x'] at h2; exact h2.trans h1.symm
  obtain ⟨m_Q, hm_Q⟩ := hQ_match.2
  have hm0_x' := hmatch_x (orb' := x'.1) (y := y_cand) hy_cand_le50
    (fun i => ⟨(hcons_x'.2 i).1, (hcons_x'.2 i).2.2.1⟩) (hx'.2.1 θ.tQ) hshQ_eq
    (by rw [hy_cand_eq]; exact hQ_match.1) ⟨m_Q, by rw [hy_cand_eq]; exact hm_Q⟩
    0 (min_le_right _ _) (le_max_right _ _)
  obtain ⟨_, hen0_cand, m0_cand, hph0_cand⟩ := hm0_x'
  -- Deduce `m0_cand = 0`, hence `G_Q y_cand = matApp U (u' - u)` and `s_cand = s_fn h₂`!
  have hm0_zero : m0_cand = 0 := by
    have hU_dt_small : U_norm * d_tile < 1 / 128 :=
      r15_Unorm_mul_dTile_lt hCT2 hβ_pos hβ_small ha₀_lo hDb_frame
    have hGc_small : norm2 (G_Q y_cand) < 1 / 16 := by
      have hrec := hgerm_x y_cand hy_cand_le50
      have h0 := (hrec.2 0 (min_le_right _ _) (le_max_right _ _))
      have hn : norm2 (G_Q y_cand) = cNorm (Φ_Q 0 ((y_cand.1 : ℂ), (y_cand.2 : ℂ))) := by
        dsimp only [G_Q]; unfold cNorm cNormSq norm2 normSq2
        rw [Complex.sq_norm, Complex.normSq_apply, h0.1, Complex.sq_norm, Complex.normSq_apply, h0.2.1]; congr 1; ring
      rw [hn]; refine h0.2.2.1.trans_lt ?_
      have h16 : (16 : ℝ) < Real.exp 16 := by have := Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0); linarith
      calc Real.exp (-(5 / 10000 : ℝ) * D_band) ≤ Real.exp (-16 : ℝ) := Real.exp_le_exp.mpr (by linarith only [hDb12])
        _ = (Real.exp 16)⁻¹ := Real.exp_neg 16
        _ < 1 / 16 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) h16
    have hsame : ∀ a b : ℝ, Int.floor (a / d_tile) = Int.floor (b / d_tile) → |a - b| ≤ d_tile := fun a b heq => by
      have h1 := Int.floor_le (b / d_tile); have h2 := Int.lt_floor_add_one (b / d_tile)
      have h3 := Int.floor_le (a / d_tile); have h4 := Int.lt_floor_add_one (a / d_tile); rw [heq] at h3 h4
      have hab : |(a - b) / d_tile| ≤ 1 := by rw [sub_div]; exact abs_le.mpr ⟨by linarith only [h2, h3], by linarith only [h1, h4]⟩
      rwa [abs_div, abs_of_pos hdt_pos, div_le_one hdt_pos] at hab
    have hu_in : norm2 (u' - u) ≤ 2 * d_tile := by
      have hd1 := hsame u'.1 u.1 (congrArg Prod.fst hTx); have hd2 := hsame u'.2 u.2 (congrArg Prod.snd hTx)
      have hsq : normSq2 (u' - u) ≤ (2 * d_tile) ^ 2 := by
        unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]
        have s1 : (u'.1 - u.1) ^ 2 ≤ d_tile ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (u'.1 - u.1), hd1]) hd1
        have s2 : (u'.2 - u.2) ^ 2 ≤ d_tile ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (u'.2 - u.2), hd2]) hd2
        nlinarith only [s1, s2, hdt_pos]
      unfold norm2; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg zero_le_two hdt_pos.le))
    have hphys_n : norm2 (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x) < 1 / 16 := by
      have hU_eq : r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x = matApp U (u' - u) := by
        have h1 : u' - u = matApp U_inv (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x) := by
          dsimp only [u', u, r15ValleyUCoord]; ext <;> simp [matApp] <;> ring
        rw [h1, show matApp U (matApp U_inv _) = matApp (U * U_inv) _ from (sl2MatApp_mul U U_inv _).symm, hUU']
        ext <;> simp [matApp]
      calc norm2 (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x)
          = norm2 (matApp U (u' - u)) := congrArg norm2 hU_eq
        _ ≤ eucOpNorm U * norm2 (u' - u) := norm2_matApp_le_eucOpNorm _ _
        _ ≤ U_norm * (2 * d_tile) := mul_le_mul hU_op hu_in (norm2_nonneg' _) hUn_pos.le
        _ = 2 * (U_norm * d_tile) := by ring
        _ < 1 / 16 := by linarith only [hU_dt_small]
    have hm_abs : |(m0_cand : ℝ)| < 1 := by
      have h1 : (m0_cand : ℝ) = (G_Q y_cand).1 - (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x).1 := by
        simp only [Prod.fst_sub, G_Q, r15ValleyPhysCoord]; linarith only [hph0_cand]
      have h2 : |(G_Q y_cand).1| < 1 / 16 :=
        lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using (norm_fst_le (G_Q y_cand)).trans (norm_le_norm2' _)) hGc_small
      have h3 : |(r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x).1| < 1 / 16 :=
        lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using (norm_fst_le (r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x)).trans (norm_le_norm2' _)) hphys_n
      rw [h1]; exact (abs_sub _ _).trans_lt (by linarith only [h2, h3])
    have hm_int : |m0_cand| < 1 := by exact_mod_cast hm_abs
    rw [abs_lt] at hm_int; omega
  have hG_cand_eq : matApp U_inv (G_Q y_cand) = u' - u := by
    have hphys : G_Q y_cand = r15ValleyPhysCoord F k_s x' - r15ValleyPhysCoord F k_s x := by
      rw [hm0_zero, Int.cast_zero, add_zero] at hph0_cand
      ext
      · dsimp only [G_Q, r15ValleyPhysCoord]; exact hph0_cand.symm
      · dsimp only [G_Q, r15ValleyPhysCoord]; exact hen0_cand.symm
    rw [hphys]; dsimp only [u', u, r15ValleyUCoord]; ext <;> simp [matApp] <;> ring
  have hs_eq_h2 : s_cand = s_fn h₂ :=
    (hs_all h₂ hh2_mem).2.2 s_cand hs_cand_le (congrArg Prod.snd hG_cand_eq)
  -- Set `s_Q := s_mid + s_fn h₁`! Then `γ h₁ + s_fn h₁ • w_Q = s_Q • w_Q`!
  set s_Q : ℝ := s_mid + s_fn h₁
  have hγ1_eq : γ h₁ + s_fn h₁ • w_Q = s_Q • w_Q := by
    rw [hγ_start, ← add_smul]
  have hsQ_le : |s_Q| ≤ 6 * d_tile := by
    have h1 := (hs_all h₁ hh1_mem).1
    exact (abs_add_le _ _).trans (by linarith only [hmid.1, h1])
  -- Check velocity MVT along `t ↦ U⁻¹ (G_Q (t • w_Q))` on `[0, s_Q]` (actually `|s_Q| ≤ 4 * d_tile`!)
  set ζ_q : ℝ := Real.exp (-(1 / 2 : ℝ) * r15LD β D_band) + Real.exp (-(1 / 2000 : ℝ) * D_band)
  have hζq_le_ζ : ζ_q ≤ ζ_D := by
    dsimp only [ζ_q, ζ_D, r15SlopeBound]; linarith only [Real.exp_pos (-armPropEps ((2 - (1 + 1 / a_ref)) / 4) * (D_band / 512))]
  have hζq_le_q : ζ_q ≤ 1 / 4 := by
    have h16 : (16 : ℝ) ≤ Real.exp 16 := by have := Real.add_one_le_exp (16 : ℝ); linarith only [this]
    have he2 : Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ 1 / 16 := by
      calc Real.exp (-(1 / 2000 : ℝ) * D_band) ≤ Real.exp (-16 : ℝ) := Real.exp_le_exp.mpr (by linarith only [hDb12])
        _ = (Real.exp 16)⁻¹ := Real.exp_neg 16
        _ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) h16
    dsimp only [ζ_q]; linarith only [hη_le, he2]
  -- Apply 1D MVT directly on `t ↦ U⁻¹ (G_Q (t • w_Q))` for `|t| ≤ 6 * d_tile` (since `6 * 2 = 12 ≤ 50`!)
  have hmvt_sQ : |((matApp U_inv (G_Q (s_Q • w_Q))).2) - s_Q| ≤ ζ_q * |s_Q| ∧
      |(matApp U_inv (G_Q (s_Q • w_Q))).1| ≤ ζ_q * |s_Q| :=
    col_qArm_mvt (G_Q := G_Q) (DG_Q := DG_Q) hdt_pos hsQ_le hwQ_norm hG0
      (fun y hy => ⟨(hG_props y hy).1, (hG_props y hy).2.2.2.2⟩)
  have hv_eq_sQ : (matApp U_inv (G_Q (s_Q • w_Q))).2 = u'.2 - u.2 := by
    rw [← hγ1_eq]; exact (hs_all h₁ hh1_mem).2.1
  rw [hv_eq_sQ] at hmvt_sQ
  have hq_mul : ζ_q * |s_Q| ≤ (1 / 4 : ℝ) * |s_Q| := mul_le_mul_of_nonneg_right hζq_le_q (abs_nonneg _)
  have hsQ_le4 : |s_Q| ≤ 4 * d_tile := by
    have hu2_le : |u'.2 - u.2| ≤ d_tile := by
      have ht2 : Int.floor (u'.2 / d_tile) = Int.floor (u.2 / d_tile) := congrArg Prod.snd hTx
      have h1 := Int.floor_le (u.2 / d_tile); have h2 := Int.lt_floor_add_one (u.2 / d_tile)
      have h3 := Int.floor_le (u'.2 / d_tile); have h4 := Int.lt_floor_add_one (u'.2 / d_tile); rw [ht2] at h3 h4
      have hab : |(u'.2 - u.2) / d_tile| ≤ 1 := by rw [sub_div]; exact abs_le.mpr ⟨by linarith only [h2, h3], by linarith only [h1, h4]⟩
      rwa [abs_div, abs_of_pos hdt_pos, div_le_one hdt_pos] at hab
    have hsub := abs_sub_abs_le_abs_sub s_Q (u'.2 - u.2)
    rw [abs_sub_comm s_Q (u'.2 - u.2)] at hsub
    linarith only [hsub, hmvt_sQ.1, hq_mul, hu2_le, hdt_pos]
  have hcol_slope : |u'.1 - u.1| ≤ 2 * ζ_D * |u'.2 - u.2| + 2 * Real.exp (-200 * D_band) := by
    rw [← hs_eq_h2, hγ1_eq] at hL_sep
    have hL2 : (matApp U_inv (G_Q (γ h₂ + s_cand • w_Q))).1 = u'.1 - u.1 := congrArg Prod.fst hG_cand_eq
    rw [hL2] at hL_sep
    have htri := abs_sub_abs_le_abs_sub (u'.1 - u.1) (matApp U_inv (G_Q (s_Q • w_Q))).1
    have hlo : (1 / 2 : ℝ) * |s_Q| ≤ |u'.2 - u.2| := by
      have hsub := abs_sub_abs_le_abs_sub s_Q (u'.2 - u.2)
      rw [abs_sub_comm s_Q (u'.2 - u.2)] at hsub
      linarith only [hsub, hmvt_sQ.1, hq_mul, abs_nonneg s_Q]
    have h1 : |u'.1 - u.1| ≤ ζ_q * |s_Q| + 2 * Real.exp (-200 * D_band) := by linarith only [htri, hL_sep, hmvt_sQ.2]
    have h2 : ζ_q * |s_Q| ≤ 2 * ζ_D * |u'.2 - u.2| := by
      calc ζ_q * |s_Q| ≤ ζ_D * |s_Q| := mul_le_mul_of_nonneg_right hζq_le_ζ (abs_nonneg _)
        _ = 2 * ζ_D * ((1 / 2 : ℝ) * |s_Q|) := by ring
        _ ≤ 2 * ζ_D * |u'.2 - u.2| := mul_le_mul_of_nonneg_left hlo (by linarith only [r15SlopeBound_pos β a_ref D_band])
    linarith only [h1, h2]
  refine ⟨hQ_x', hcol_slope, s_Q, hsQ_le4, hmvt_sQ.1.trans (mul_le_mul_of_nonneg_right hζq_le_ζ (abs_nonneg _)), m_Q, ?_⟩
  rw [← hs_eq_h2, hγ1_eq] at hQ_sep
  have hpt_eq : (F.phaseLift k_s (x'.1 θ.tQ) + (m_Q : ℝ) - F.phaseLift k_s (x.1 θ.tQ),
      (F.sec k_s).energy (x'.1 θ.tQ) - (F.sec k_s).energy (x.1 θ.tQ)) = γ h₂ + s_cand • w_Q := by
    ext <;> [exact hm_Q.trans (congrArg Prod.fst hy_cand_eq.symm); exact hQ_match.1.trans (congrArg Prod.snd hy_cand_eq.symm)]
  rw [hpt_eq]; exact hQ_sep

/-! ## 5. Bounded Fine `P`-Cell Fiber Given `(R, C', T)` (`R15` L163) -/

/-- Explicit finite cover (`card ≤ 43`) of fine `P`-cells `F_P` sharing `(D_band, θ, R, C', T)`. -/
def r15FinePCellCover {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) : Finset ℤ :=
  let c := r15FinePCellOf SL D_band θ x
  Finset.Icc (c - 21) (c + 21)

lemma r15FinePCellCover_card_le {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (D_band : ℝ) (θ : R15Tag)
    (x : LiftState Torus) :
    (r15FinePCellCover SL D_band θ x).card ≤ 43 := by
  unfold r15FinePCellCover; rw [Int.card_Icc]
  set c := r15FinePCellOf SL D_band θ x
  rw [show c + 21 + 1 - (c - 21) = 43 by omega]; norm_num

/-- **Bounded `F_P` Fiber Theorem (`R15` L163)**:
any two entries `x, x' ∈ R15ValleySelection` sharing `(D_band, θ, R, C', T)` satisfy
`r15FinePCellOf SL D_band θ x' ∈ r15FinePCellCover SL D_band θ x` (`card ≤ 43`). -/
theorem r15_fineP_fiber_bound {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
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
    {θ : R15Tag} {x x' : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hx' : x' ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    (hDbx : dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal = D_band)
    (hDbx' : dyadicBand (valleySmallerRise (SL.H x') x'.2.2).toReal = D_band)
    (hθx : r15TagOf SL β x = θ) (hθx' : r15TagOf SL β x' = θ)
    (hRx : r15RowLabelOf SL a₀ D_band θ x = r15RowLabelOf SL a₀ D_band θ x')
    (hTx : r15TileIdx F k_s β a₀ D_band θ x' = r15TileIdx F k_s β a₀ D_band θ x)
    (hCx : r15ColLabelOf SD SL β a₀ D_band θ x' = r15ColLabelOf SD SL β a₀ D_band θ x) :
    r15FinePCellOf SL D_band θ x' ∈ r15FinePCellCover SL D_band θ x := by
  have hrow := r15_row_fiber_tile_count_and_slope hD hB0 hB_step hB_avoid hCB6 hCT2 hL2 ha hd_nn hd_le hρ
    hβ_pos hβ_small hβ_arm ha₀_lo hW1 hGD htri_all ((le_max_left _ _).trans hDb_big) hx hx' hDbx hDbx' hθx hθx' hRx
  dsimp only at hrow
  obtain ⟨hP_lock, _, hζ_le, _, hrow_T⟩ := hrow
  obtain ⟨hrow_u1, _, hrow_sl⟩ := hrow_T hTx
  have hcol := r15_col_fiber_slope_and_Q_lift hD hB0 hB_step hB_avoid hdet_step hCB6 hCT2 hL2 ha hd_nn hd_le hρ
    hβ_pos hβ_small ha₀_lo ha₀_hi hW1 hGD htri_all hDb_big hx hx' hDbx hDbx' hθx hθx' hTx hCx
  dsimp only at hcol
  set u := r15ValleyUCoord F k_s β D_band θ x; set u' := r15ValleyUCoord F k_s β D_band θ x'
  set ζ_D := r15SlopeBound β a_ref D_band
  have hdu1_le : |u'.1 - u.1| ≤ 4 * Real.exp (-200 * D_band) := by
    have h1 : |u'.2 - u.2| ≤ (1 / 2 : ℝ) * |u'.1 - u.1| := by nlinarith only [hrow_sl, hζ_le, abs_nonneg (u'.1 - u.1)]
    have h2 : |u'.1 - u.1| ≤ (1 / 2 : ℝ) * |u'.2 - u.2| + 2 * Real.exp (-200 * D_band) := by
      nlinarith only [hcol.2.1, hζ_le, abs_nonneg (u'.2 - u.2)]
    linarith only [h1, h2, Real.exp_pos (-200 * D_band)]
  set P := valleyPDate (SL.H x) x.2.2; set B := SL.H x P
  set v_P := unitSectorAxis θ.s_P; set d_P := det2 (x.2.1 P) v_P
  set y_P := (signedAxisCoord F k_s θ.s_P (x.1 P)).1; set y_P' := (signedAxisCoord F k_s θ.s_P (x'.1 P)).1
  set s := d_P * Real.exp B * (y_P' - y_P)
  have hs_le : |s| ≤ 6 * Real.exp (-200 * D_band) := by
    have hsub := abs_sub_abs_le_abs_sub s (u'.1 - u.1); rw [abs_sub_comm s (u'.1 - u.1)] at hsub
    nlinarith only [hsub, hrow_u1, hζ_le, hdu1_le, abs_nonneg s]
  -- Convert `|s| ≤ 6 * exp (-200 D_band)` to `|2^{n_{P,1}} * (y_P' - y_P)| ≤ 20`
  have hcons_x := isConsistentSectionOrbit_of_lowerPair SL hx.1.2.2.2.2.2.2.1.2.2.2.2.1
  have heP_unit : normSq2 (x.2.1 P) = 1 := by
    have hsq := congrArg (· ^ 2) (hcons_x.2 P).2.2.2.2.1
    rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
  have hdP_lo : 1 / Real.sqrt 2 ≤ d_P := by
    have hs := signedPeakSector_spec heP_unit
    have hsp : signedPeakSector (x.2.1 P) = θ.s_P := by rw [← hθx]; rfl
    rw [hsp] at hs; exact hs.2.1
  set j : ℕ := Nat.floor (B / (D_band / 8))
  have hj_eq : Nat.floor (SL.H x' (valleyPDate (SL.H x') x'.2.2) / (D_band / 8)) = j := (congrArg Prod.fst hRx).symm
  have hDb12 : (10 : ℝ) ^ (12 : ℕ) ≤ D_band :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans
      ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hDb_big))
  have hDb_pos : 0 < D_band := by linarith only [hDb12]
  have hBHat_le_B : θ.BHatP D_band j ≤ B := by
    unfold R15Tag.BHatP R15Tag.aHat
    have ha : Int.floor ((B - (j : ℝ) * (D_band / 8)) * D_band) = θ.a_bin := by
      have := congrArg R15Tag.a_bin hθx; dsimp only [r15TagOf] at this; rwa [hDbx] at this
    have := (div_le_iff₀ hDb_pos).mpr (ha ▸ Int.floor_le ((B - (j : ℝ) * (D_band / 8)) * D_band))
    linarith
  have hB_nn : 0 ≤ B := (valley_H_Q_eq_and_nonneg_H_P SL hx.1.1 (lt_of_le_of_lt bot_le hx.1.2.1) hx.1.2.2.1).2
  have hBHat_nn : 0 ≤ θ.BHatP D_band j + 200 * D_band := by
    have h1 : θ.BHatP D_band j ≤ B := hBHat_le_B
    have hfl : (j : ℝ) * (D_band / 8) ≤ B := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (div_nonneg hB_nn (by positivity)))
    have ha_nn : 0 ≤ (θ.a_bin : ℝ) := by
      have ha : Int.floor ((B - (j : ℝ) * (D_band / 8)) * D_band) = θ.a_bin := by
        have := congrArg R15Tag.a_bin hθx; dsimp only [r15TagOf] at this; rwa [hDbx] at this
      exact_mod_cast (ha ▸ Int.floor_nonneg.mpr (mul_nonneg (by linarith) hDb_pos.le))
    unfold R15Tag.BHatP R15Tag.aHat; positivity
  set n1 : ℕ := θ.nP1 D_band j
  have h2n1_le : (2 : ℝ) ^ n1 ≤ 2 * Real.exp (θ.BHatP D_band j + 200 * D_band) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt := Nat.ceil_lt_add_one (div_nonneg hBHat_nn hlog2.le)
    have hmul := mul_lt_mul_of_pos_right hlt hlog2
    rw [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at hmul
    have heq : (2 : ℝ) ^ n1 = Real.exp ((n1 : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n1), Real.log_pow]
    have h2e : 2 * Real.exp (θ.BHatP D_band j + 200 * D_band) = Real.exp (θ.BHatP D_band j + 200 * D_band + Real.log 2) := by
      rw [Real.exp_add (θ.BHatP D_band j + 200 * D_band) (Real.log 2), Real.exp_log (by norm_num), mul_comm]
    rw [heq, h2e]; exact Real.exp_le_exp.mpr hmul.le
  have hscale_diff : (2 : ℝ) ^ n1 * |y_P' - y_P| ≤ 20 := by
    have hdP_pos : 0 < d_P := lt_of_lt_of_le (by positivity) hdP_lo
    have hdP_inv : d_P⁻¹ ≤ Real.sqrt 2 := by simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hdP_lo
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hy_le : |y_P' - y_P| ≤ 9 * Real.exp (-B - 200 * D_band) := by
      have hs_eq : |s| = d_P * Real.exp B * |y_P' - y_P| := by
        dsimp only [s]; rw [abs_mul, abs_mul, abs_of_pos hdP_pos, abs_of_pos (Real.exp_pos _)]
      rw [hs_eq] at hs_le
      calc |y_P' - y_P| = d_P⁻¹ * Real.exp (-B) * (d_P * Real.exp B * |y_P' - y_P|) := by
            have hex : Real.exp (-B) * Real.exp B = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            calc |y_P' - y_P| = (d_P⁻¹ * d_P) * (Real.exp (-B) * Real.exp B) * |y_P' - y_P| := by
                  rw [inv_mul_cancel₀ hdP_pos.ne', hex]; ring
              _ = _ := by ring
        _ ≤ (3 / 2) * Real.exp (-B) * (6 * Real.exp (-200 * D_band)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hdP_inv.trans hrt2) (Real.exp_pos _).le) hs_le (by positivity) (by positivity)
        _ = 9 * Real.exp (-B - 200 * D_band) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    calc (2 : ℝ) ^ n1 * |y_P' - y_P|
        ≤ (2 * Real.exp (θ.BHatP D_band j + 200 * D_band)) * (9 * Real.exp (-B - 200 * D_band)) :=
          mul_le_mul h2n1_le hy_le (abs_nonneg _) (by positivity)
      _ = 18 * Real.exp (θ.BHatP D_band j - B) := by
          calc _ = 18 * (Real.exp (θ.BHatP D_band j + 200 * D_band) * Real.exp (-B - 200 * D_band)) := by ring
            _ = 18 * Real.exp (θ.BHatP D_band j - B) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ 18 * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith only [hBHat_le_B])) (by norm_num)
      _ ≤ 20 := by norm_num
  -- Conclude `dyadicFloor n1 y_P' ∈ Icc (dyadicFloor n1 y_P - 21) (dyadicFloor n1 y_P + 21)`
  have hfl_x' : r15FinePCellOf SL D_band θ x' = dyadicFloor n1 y_P' := by
    dsimp only [r15FinePCellOf, n1, y_P']; rw [hj_eq, hP_lock]
  have hfl_x : r15FinePCellOf SL D_band θ x = dyadicFloor n1 y_P := rfl
  unfold r15FinePCellCover; rw [hfl_x', hfl_x, Finset.mem_Icc]
  have h1 := Int.floor_le ((2 : ℝ) ^ n1 * y_P); have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ n1 * y_P)
  have h3 := Int.floor_le ((2 : ℝ) ^ n1 * y_P'); have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ n1 * y_P')
  have hab : |(2 : ℝ) ^ n1 * y_P' - (2 : ℝ) ^ n1 * y_P| ≤ 20 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]; exact hscale_diff
  have h5 := abs_le.mp hab
  exact ⟨by exact_mod_cast (show ((dyadicFloor n1 y_P - 21 : ℤ) : ℝ) ≤ (dyadicFloor n1 y_P' : ℝ) by dsimp only [dyadicFloor]; push_cast; linarith),
    by exact_mod_cast (show (dyadicFloor n1 y_P' : ℝ) ≤ ((dyadicFloor n1 y_P + 21 : ℤ) : ℝ) by dsimp only [dyadicFloor]; push_cast; linarith)⟩

end

end SmallParameterStandardMap.TwoPeak.R18
