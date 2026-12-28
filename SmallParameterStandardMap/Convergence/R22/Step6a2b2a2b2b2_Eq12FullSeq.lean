module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2b2b1_LamXBounds
public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2a2_GlobalA
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# R22 Step 6a2b2a2b2b2: Full-Sequence `R21` Eq. (12) Bounds on `U_az`

Upgrades `build_lambda_X_package` + `eq12_probe_transfers_and_bound` + `lam_X_vandermonde_small_bound`
via subsequence contradiction to full-sequence (`∀ᶠ n in atTop`) smallness of `e^{-2 x} U_az t` on
both `closedBall 0 (exp (deg.c_disk * x))` and `closedBall 0 R_fix` (`R21` L131–133, `R22` L57–64).
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

private lemma eq12_bound_on_disks {q : ℕ} {c_disk R_X r_X x R_fix M_lam_rem B₀ C_V K_tot : ℝ}
    {lam_X U_az : ℂ → ℂ}
    (hRX : 1 ≤ R_X) (hrX : 0 < r_X) (hrX_le : r_X ≤ 1 / 4) (hMlam_nn : 0 ≤ M_lam_rem)
    (hB0_nn : 0 ≤ B₀) (hCV_pos : 0 < C_V) (hKtot_pos : 0 < K_tot)
    (hKtot_ge : B₀ + M_lam_rem + (q : ℝ) * (10 * C_V) * max 1 R_fix ≤ K_tot)
    (hc_pos : 0 < c_disk) (hc_lt : c_disk < 1 / 1000) (hx_pos : 0 < x)
    (hx_5 : 200 * (Real.log (1 / r_X) + Real.log (max 1 R_fix) + 1) < x)
    (hx_6 : 2000 * (Real.log K_tot + 1) < x)
    (hx_8 : Real.log (max 1 R_fix) / (2 * c_disk) + 1 < x)
    (hvand : ∀ w ∈ openBox R_X (r_X / 2), ‖w‖ ≤ 1 →
      ‖(Real.exp (-2 * ((99 / 100 : ℝ) * x)) : ℂ) * lam_X w‖ ≤
        (B₀ + M_lam_rem) * Real.exp (-2 * ((99 / 100 : ℝ) * x)) + (q : ℝ) * (10 * C_V) * ‖w‖)
    (hmatch : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * c_disk * x)),
      (Real.exp (-2 * ((99 / 100 : ℝ) * x)) : ℂ) * lam_X ((Real.exp (-(x / 100)) : ℂ) * t) =
        (Real.exp (-2 * x) : ℂ) * U_az t) :
    (∀ t ∈ closedBall (0 : ℂ) (Real.exp (c_disk * x)),
      ‖(Real.exp (-2 * x) : ℂ) * U_az t‖ ≤ Real.exp (-(85 / 10000 : ℝ) * x)) ∧
    (∀ t ∈ closedBall (0 : ℂ) R_fix,
      ‖(Real.exp (-2 * x) : ℂ) * U_az t‖ ≤ Real.exp (-(95 / 10000 : ℝ) * x)) := by
  let d := x / 100; let X_off := (99 / 100 : ℝ) * x
  have hlogK : Real.log K_tot < (5 / 10000 : ℝ) * x := by linarith only [hx_6]
  have hK_le : K_tot < Real.exp ((5 / 10000 : ℝ) * x) := by
    rw [← Real.exp_log hKtot_pos]; exact Real.exp_lt_exp.mpr hlogK
  have hRfix_rad : R_fix < Real.exp (2 * c_disk * x) := by
    have h2 : Real.log (max 1 R_fix) / (2 * c_disk) < x := by linarith only [hx_8]
    have h1 : Real.log (max 1 R_fix) < 2 * c_disk * x :=
      ((div_lt_iff₀ (by linarith : 0 < 2 * c_disk)).mp h2).trans_eq (mul_comm _ _)
    calc R_fix ≤ max 1 R_fix := le_max_right _ _
      _ = Real.exp (Real.log (max 1 R_fix)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
      _ < Real.exp (2 * c_disk * x) := Real.exp_lt_exp.mpr h1
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have ht_ball : t ∈ ball (0 : ℂ) (Real.exp (2 * c_disk * x)) :=
      closedBall_subset_ball (Real.exp_lt_exp.mpr (by nlinarith only [hc_pos, hx_pos])) ht
    rw [← hmatch t ht_ball]
    set w := (Real.exp (-d) : ℂ) * t
    have hw_norm : ‖w‖ ≤ Real.exp (-(9 / 1000 : ℝ) * x) := by
      have ht_le : ‖t‖ ≤ Real.exp (c_disk * x) := by simpa [mem_closedBall, dist_zero_right] using ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-d) * ‖t‖ ≤ Real.exp (-d) * Real.exp (c_disk * x) :=
            mul_le_mul_of_nonneg_left ht_le (Real.exp_pos _).le
        _ = Real.exp (-d + c_disk * x) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(9 / 1000 : ℝ) * x) := Real.exp_le_exp.mpr (by dsimp [d]; nlinarith only [hc_lt, hx_pos])
    have hw_le1 : ‖w‖ ≤ 1 := hw_norm.trans (Real.exp_le_one_iff.mpr (by linarith only [hx_pos]))
    have hw_box : w ∈ openBox R_X (r_X / 2) := by
      have h1 : ‖w‖ < r_X / 2 := by
        have hlt : Real.exp (-(9 / 1000 : ℝ) * x) < r_X / 2 := by
          have hlog : Real.log (1 / r_X) + Real.log 2 < (9 / 1000 : ℝ) * x := by
            have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
            have hmr : 0 ≤ Real.log (max 1 R_fix) := Real.log_nonneg (le_max_left _ _)
            linarith only [hx_5, hlog2, hmr, hx_pos]
          calc Real.exp (-(9 / 1000 : ℝ) * x) < Real.exp (-(Real.log (1 / r_X) + Real.log 2)) :=
                Real.exp_lt_exp.mpr (by linarith only [hlog])
            _ = r_X / 2 := by
                rw [Real.exp_neg, Real.exp_add, Real.exp_log (div_pos one_pos hrX),
                  Real.exp_log zero_lt_two, mul_inv, one_div, inv_inv, div_eq_mul_inv]
        exact hw_norm.trans_lt hlt
      exact ⟨(Complex.abs_re_le_norm w).trans_lt (by linarith), (Complex.abs_im_le_norm w).trans_lt h1⟩
    have hbd := hvand w hw_box hw_le1
    have hexp_le : Real.exp (-2 * X_off) ≤ Real.exp (-(9 / 1000 : ℝ) * x) :=
      Real.exp_le_exp.mpr (by dsimp [X_off]; linarith only [hx_pos])
    calc ‖(Real.exp (-2 * X_off) : ℂ) * lam_X w‖
        ≤ (B₀ + M_lam_rem) * Real.exp (-(9 / 1000 : ℝ) * x) +
            (q : ℝ) * (10 * C_V) * Real.exp (-(9 / 1000 : ℝ) * x) :=
          hbd.trans (add_le_add (mul_le_mul_of_nonneg_left hexp_le (by linarith))
            (mul_le_mul_of_nonneg_left hw_norm (by positivity)))
      _ ≤ K_tot * Real.exp (-(9 / 1000 : ℝ) * x) := by
          have hm1 : 1 ≤ max 1 R_fix := le_max_left _ _
          have hqCV : 0 ≤ (q : ℝ) * (10 * C_V) := by positivity
          have : (B₀ + M_lam_rem) + (q : ℝ) * (10 * C_V) ≤ K_tot := by nlinarith only [hKtot_ge, hm1, hqCV]
          nlinarith only [this, Real.exp_pos (-(9 / 1000 : ℝ) * x)]
      _ ≤ Real.exp ((5 / 10000 : ℝ) * x) * Real.exp (-(9 / 1000 : ℝ) * x) :=
          mul_le_mul_of_nonneg_right hK_le.le (Real.exp_pos _).le
      _ = Real.exp (-(85 / 10000 : ℝ) * x) := by rw [← Real.exp_add]; congr 1; ring
  · have ht_ball : t ∈ ball (0 : ℂ) (Real.exp (2 * c_disk * x)) := closedBall_subset_ball hRfix_rad ht
    rw [← hmatch t ht_ball]
    set w := (Real.exp (-d) : ℂ) * t
    have hw_norm : ‖w‖ ≤ max 1 R_fix * Real.exp (-d) := by
      have ht_le : ‖t‖ ≤ R_fix := by simpa [mem_closedBall, dist_zero_right] using ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (ht_le.trans (le_max_right _ _)) (Real.exp_pos _).le
    have hw_lt : max 1 R_fix * Real.exp (-d) < r_X / 2 := by
      have hlog : Real.log (max 1 R_fix) + Real.log (1 / r_X) + Real.log 2 < d := by
        have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        dsimp [d]; linarith only [hx_5, hlog2, hx_pos]
      calc max 1 R_fix * Real.exp (-d)
          = Real.exp (Real.log (max 1 R_fix) - d) := by
            rw [Real.exp_sub, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), div_eq_mul_inv, Real.exp_neg]
        _ < Real.exp (-(Real.log (1 / r_X) + Real.log 2)) := Real.exp_lt_exp.mpr (by linarith only [hlog])
        _ = r_X / 2 := by
            rw [Real.exp_neg, Real.exp_add, Real.exp_log (div_pos one_pos hrX),
              Real.exp_log zero_lt_two, mul_inv, one_div, inv_inv, div_eq_mul_inv]
    have hw_le1 : ‖w‖ ≤ 1 := (hw_norm.trans_lt hw_lt).le.trans (by linarith only [hrX_le])
    have hw_box : w ∈ openBox R_X (r_X / 2) :=
      ⟨(Complex.abs_re_le_norm w).trans_lt (by linarith [hw_norm.trans_lt hw_lt]),
       (Complex.abs_im_le_norm w).trans_lt (hw_norm.trans_lt hw_lt)⟩
    have hbd := hvand w hw_box hw_le1
    have hexp_le : Real.exp (-2 * X_off) ≤ Real.exp (-d) :=
      Real.exp_le_exp.mpr (by dsimp [X_off, d]; linarith only [hx_pos])
    calc ‖(Real.exp (-2 * X_off) : ℂ) * lam_X w‖
        ≤ (B₀ + M_lam_rem) * Real.exp (-d) + (q : ℝ) * (10 * C_V) * (max 1 R_fix * Real.exp (-d)) :=
          hbd.trans (add_le_add (mul_le_mul_of_nonneg_left hexp_le (by linarith))
            (mul_le_mul_of_nonneg_left hw_norm (by positivity)))
      _ ≤ K_tot * Real.exp (-d) := by nlinarith only [hKtot_ge, Real.exp_pos (-d)]
      _ ≤ Real.exp ((5 / 10000 : ℝ) * x) * Real.exp (-d) :=
          mul_le_mul_of_nonneg_right hK_le.le (Real.exp_pos _).le
      _ = Real.exp (-(95 / 10000 : ℝ) * x) := by rw [← Real.exp_add]; dsimp [d]; congr 1; ring

private lemma eq12_probe_ratio_ge_half {d_J pHJ hJ det_pJ D : ℝ}
    (hD : 10 < D) (hdJ : 1 / Real.sqrt 2 ≤ d_J)
    (hpHJ : |pHJ - hJ| ≤ D⁻¹) (hpDetJ : |det_pJ - d_J| ≤ D⁻¹) :
    (1 / 2 : ℝ) ≤ |Real.exp (pHJ - hJ) * (det_pJ / d_J)| := by
  have hd_pos : 0 < d_J := lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)) hdJ
  have hD_inv : D⁻¹ < 1 / 10 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  have hexp_ge : 4 / 5 ≤ Real.exp (pHJ - hJ) := by
    have h1 : -(1 / 10 : ℝ) ≤ pHJ - hJ := by linarith only [(abs_le.mp hpHJ).1, hD_inv]
    have h2 := Real.add_one_le_exp (pHJ - hJ); linarith only [h1, h2]
  have hrat_ge : 4 / 5 ≤ det_pJ / d_J := by
    rw [le_div_iff₀ hd_pos]
    have hsq2 : (1 / 2 : ℝ) ≤ d_J := by
      have : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
      have : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr zero_lt_two) this
      linarith
    linarith only [(abs_le.mp hpDetJ).1, hD_inv, hsq2]
  exact (by nlinarith only [hexp_ge, hrat_ge] : (1 / 2 : ℝ) ≤ Real.exp (pHJ - hJ) * (det_pJ / d_J)).trans (le_abs_self _)

private lemma det2_unit_le_two {u v : ℝ × ℝ} (hu : norm2 u = 1) (hv : norm2 v = 1) :
    |det2 u v| ≤ 2 := by
  have h1 : ‖Step3.det2C (ofReal2 u) (ofReal2 v)‖ ≤ 2 * norm2C (ofReal2 u) * norm2C (ofReal2 v) := norm_det2C_le _ _
  have huC : norm2C (ofReal2 u) = 1 := by unfold norm2C ofReal2; unfold norm2 normSq2 at hu; simpa [Complex.norm_real] using hu
  have hvC : norm2C (ofReal2 v) = 1 := by unfold norm2C ofReal2; unfold norm2 normSq2 at hv; simpa [Complex.norm_real] using hv
  have heq : ‖Step3.det2C (ofReal2 u) (ofReal2 v)‖ = |det2 u v| := by
    have h2 : Step3.det2C (ofReal2 u) (ofReal2 v) = (det2 u v : ℂ) := by unfold Step3.det2C ofReal2 det2; push_cast; rfl
    rw [h2, Complex.norm_real, Real.norm_eq_abs]
  rw [heq, huC, hvC] at h1; linarith only [h1]

/-- Pointwise `R21` eq. (12) witness property at index `n` for fixed arm parameters. -/
def Eq12At {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (ω : T.Ω) (r c : ℕ) (isP : Bool)
    (R_fix C_tr_out C_adj_out M_cut_out C_tr_in_g C_adj_in_g M_cut_in_g : ℝ) (n : ℕ) : Prop :=
  let k := ks (T.sub n); let x := T.x_off n ω
  let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
  let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
  let o := if isP then T.extP_x n r c ω else T.extQ_x n r c ω
  let v := if isP then T.axisP n ω else T.axisQ n ω
  let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
  let d_J := det2 (e J) v
  let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
  let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
  ∀ (out_out : DeepArmMotionOutput F k orb (fun t => h t + x) J goNeg_out
      (J - o).natAbs (J - a).natAbs v d_J ((2 - T.lam) / 1000) C_tr_out C_adj_out M_cut_out)
    (s_a : Fin (out_out.numBlocks + 1))
    (out_in_g : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v d_J ((2 - T.lam) / 1000) C_tr_in_g C_adj_in_g M_cut_in_g)
    (L_aJ_g L_Jz_g : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (U_az u_poly : ℂ → ℂ),
    (if goNeg_out then J - (out_out.idx s_a : ℤ) else J + (out_out.idx s_a : ℤ)) = a →
    out_in_g.idx (Fin.last out_in_g.numBlocks) = J.natAbs →
    (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * deg.c_disk * x)),
      let Y := deriv (out_out.u_arm a); let D_0 := fun s => eucCompC (Y s)
      let D_1 := fun s => D_0 s + u_poly s • Y s
      let Z_in := fun s => out_in_g.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)
      let B_z := fun s => (Real.exp x : ℂ) • deriv Z_in s
      let T_az := fun s => (L_Jz_g s).comp (L_aJ_g s)
      T_az t (Y t) = deriv Z_in t ∧
      (Real.exp (-x) : ℂ) • T_az t (D_1 t) =
        ((Step3.det2C (ofReal2 (e 0)) (B_z t))⁻¹ • ofReal2 (e 0)) +
        (((Real.exp (-2 * x) : ℂ) * (U_az t + u_poly t)) • B_z t) ∧
      (if goNeg_out then
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
          (out_out.u_arm (a + (s : ℤ)) t)) (J - a).toNat = L_aJ_g t
      else
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_out.u_arm (J + (s : ℤ)) t)) (a - J).toNat).comp (L_aJ_g t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
      (if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in_g.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) J.toNat).comp (L_Jz_g t) =
            ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz_g t = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_in_g.u_arm (J + (s : ℤ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) (-J).toNat)) →
    (∀ t ∈ closedBall (0 : ℂ) (Real.exp (deg.c_disk * x)),
      ‖(Real.exp (-2 * x) : ℂ) * U_az t‖ ≤ Real.exp (-(85 / 10000 : ℝ) * x)) ∧
    (∀ t ∈ closedBall (0 : ℂ) R_fix,
      ‖(Real.exp (-2 * x) : ℂ) * U_az t‖ ≤ Real.exp (-(95 / 10000 : ℝ) * x))

private lemma eq12_pointwise_assemble {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) {ω : T.Ω} {r c K_fix n : ℕ} {isP : Bool}
    {R_X r_X M_D M_lam_rem C_tr_X C_adj_X M_X C_tr_in C_adj_in M_cut_in C_B C_V R_fix : ℝ}
    {C_tr_out C_adj_out M_cut_out C_tr_in_g C_adj_in_g M_cut_in_g : ℝ}
    {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ} {t_nodes : Fin (deg.q + 1) → ℝ}
    (hRX : 1 ≤ R_X) (hrX_pos : 0 < r_X) (hrX_le : r_X ≤ 1 / 4) (hMD_nn : 0 ≤ M_D)
    (hMlam_nn : 0 ≤ M_lam_rem) (hCV_pos : 0 < C_V) (hK_ge1 : 1 ≤ K_fix)
    (hcons : IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n r c ω) (T.mainH n r c ω) (T.mainVec n r c ω))
    (hord_out : if (if isP then T.pOnLeft else !T.pOnLeft) then
      (if isP then T.extP_X n r c ω else T.extQ_X n r c ω) < (if isP then T.dateP n r c ω else T.dateQ n r c ω)
      else (if isP then T.dateP n r c ω else T.dateQ n r c ω) < (if isP then T.extP_X n r c ω else T.extQ_X n r c ω))
    (hord_in : if (if isP then !T.pOnLeft else T.pOnLeft) then
      0 < (if isP then T.dateP n r c ω else T.dateQ n r c ω)
      else (if isP then T.dateP n r c ω else T.dateQ n r c ω) < 0)
    (hha_bd : |T.mainH n r c ω (if isP then T.extP_X n r c ω else T.extQ_X n r c ω) + (99 / 100 : ℝ) * T.x_off n ω| ≤ C_B)
    (hx_pos : 0 < T.x_off n ω)
    (hx_4 : Real.log (max 1 (4 * M_D * Real.exp C_B + M_lam_rem + 1)) + 1 < T.x_off n ω)
    (hx_5 : 200 * (Real.log (1 / r_X) + Real.log (max 1 R_fix) + 1) < T.x_off n ω)
    (hx_6 : 2000 * (Real.log (4 * M_D * Real.exp C_B + M_lam_rem + (deg.q : ℝ) * (10 * C_V) * max 1 R_fix + 1) + 1) < T.x_off n ω)
    (hx_7 : 200 * (C_B + 1) + 1 < T.x_off n ω)
    (hx_8 : Real.log (max 1 R_fix) / (2 * deg.c_disk) + 1 < T.x_off n ω)
    (hinj : ∀ i : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ, ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 →
      ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω i) ζ₁ =
        centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω i) ζ₂ → ζ₁ = ζ₂)
    (hV : ∀ (c0 : Fin (deg.q + 1) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ u : Fin (deg.q + 1), |∑ k : Fin (deg.q + 1), c0 k * (t_nodes u) ^ k.val| ≤ B) →
      ∀ k : Fin (deg.q + 1), |c0 k| ≤ C_V * B)
    (hnodes_in : ∀ u : Fin (deg.q + 1), |t_nodes u| < R_X)
    (out_X : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
      (fun t => T.mainH n r c ω t + (99 / 100 : ℝ) * T.x_off n ω)
      (if isP then T.dateP n r c ω else T.dateQ n r c ω) (if isP then T.pOnLeft else !T.pOnLeft)
      ((if isP then T.dateP n r c ω else T.dateQ n r c ω) -
        (if isP then T.extP_X n r c ω else T.extQ_X n r c ω)).natAbs 0
      (if isP then T.axisP n ω else T.axisQ n ω)
      (det2 (T.mainVec n r c ω (if isP then T.dateP n r c ω else T.dateQ n r c ω))
        (if isP then T.axisP n ω else T.axisQ n ω))
      ((2 - T.lam) / 1000) C_tr_X C_adj_X M_X)
    (out_in : DeepArmMotionOutput F (ks (T.sub n)) (T.mainOrb n r c ω)
      (fun t => T.mainH n r c ω t + T.x_off n ω / 6)
      (if isP then T.dateP n r c ω else T.dateQ n r c ω) (if isP then !T.pOnLeft else T.pOnLeft)
      (if isP then T.dateP n r c ω else T.dateQ n r c ω).natAbs 0
      (if isP then T.axisP n ω else T.axisQ n ω)
      (det2 (T.mainVec n r c ω (if isP then T.dateP n r c ω else T.dateQ n r c ω))
        (if isP then T.axisP n ω else T.axisQ n ω))
      ((2 - T.lam) / 1000) C_tr_in C_adj_in M_cut_in)
    (L_aJ_X L_Jz_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (lam_X : ℂ → ℂ)
    (hX_match :
      let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
      let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
      let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
      let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
      let k := ks (T.sub n); let x := T.x_off n ω; let X_off := (99 / 100 : ℝ) * x
      let s_X := Real.exp (x / 6 - X_off)
      let orb := T.mainOrb n r c ω; let e := T.mainVec n r c ω
      let u_last := inwardDate a goNeg_out K_fix
      let γ := xArmCurve out_X.u_arm Ψ a u_last K_fix
      let u_X_a := fun w => Ψ 0 (out_X.u_arm u_last w)
      let X_a_X := deriv u_X_a; let D_a_X := fun w => eucCompC (X_a_X w)
      let Z_in_X := fun w => out_in.u_arm 0 ((s_X : ℂ) * w)
      let B_z_X := fun w => (Real.exp X_off : ℂ) • deriv Z_in_X w
      let T_az_X := fun w => (L_Jz_X w).comp (L_aJ_X w)
      (J - a).natAbs - out_X.idx (Fin.last out_X.numBlocks) = K_fix ∧
      (if goNeg_out then J - (out_X.idx (Fin.last out_X.numBlocks) : ℤ)
        else J + (out_X.idx (Fin.last out_X.numBlocks) : ℤ)) = u_last ∧
      out_in.idx (Fin.last out_in.numBlocks) = J.natAbs ∧
      (∀ i ∈ Set.Icc (min J a) (max J a), DifferentiableOn ℂ (γ i) (ball (0 : ℂ) (R_X + 1)) ∧ γ i 0 = (0, 0)) ∧
      (∀ i : ℤ, min J a ≤ i → i < max J a → ∀ w ∈ ball (0 : ℂ) (R_X + 1),
        γ (i + 1) w = centeredSectionLiftStep F k (orb i) (γ i w)) ∧
      (∀ w ∈ openBox R_X r_X,
        Step3.det2C (ofReal2 (e 0)) (B_z_X w) ≠ 0 ∧
        (Real.exp (-X_off) : ℂ) • T_az_X w (D_a_X w) =
          ((Step3.det2C (ofReal2 (e 0)) (B_z_X w))⁻¹ • ofReal2 (e 0)) +
          (((Real.exp (-2 * X_off) : ℂ) * lam_X w) • B_z_X w) ∧
        (if goNeg_out then
          blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
            (γ (a + (s : ℤ)) w)) (J - a).toNat = L_aJ_X w
        else
          (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
            (γ (J + (s : ℤ)) w)) (a - J).toNat).comp (L_aJ_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
        (if goNeg_in then
          (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
            (out_in.u_arm (s : ℤ) ((s_X : ℂ) * w))) J.toNat).comp (L_Jz_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
        else
          L_Jz_X w = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
            (out_in.u_arm (J + (s : ℤ)) ((s_X : ℂ) * w))) (-J).toNat)))
    (hlam_diff : DifferentiableOn ℂ lam_X (openBox R_X r_X))
    (hlam_real : ∀ y : ℝ, |y| < R_X + r_X → (lam_X y).im = 0)
    (hlam_rem : ∀ w ∈ openBox R_X (r_X / 2), ‖taylorRemZero lam_X deg.q w‖ ≤ M_lam_rem)
    (h0_bd : ‖(Real.exp (-2 * ((99 / 100 : ℝ) * T.x_off n ω)) : ℂ) * lam_X 0‖ ≤
      (4 * M_D * Real.exp C_B) * Real.exp (-2 * ((99 / 100 : ℝ) * T.x_off n ω)))
    (hnodes_bd : ∀ u : Fin (deg.q + 1),
      ‖(Real.exp (-2 * ((99 / 100 : ℝ) * T.x_off n ω)) : ℂ) * lam_X (t_nodes u : ℂ)‖ ≤ 9) :
    Eq12At T deg ω r c isP R_fix C_tr_out C_adj_out M_cut_out C_tr_in_g C_adj_in_g M_cut_in_g n := by
  let x := T.x_off n ω; let d := x / 100; let X_off := (99 / 100 : ℝ) * x
  let B₀ : ℝ := 4 * M_D * Real.exp C_B
  let K_tot : ℝ := B₀ + M_lam_rem + (deg.q : ℝ) * (10 * C_V) * max 1 R_fix + 1
  have hKtot_pos : 0 < K_tot := by dsimp [K_tot, B₀]; positivity
  have hmax_exp_le : max 1 (B₀ + M_lam_rem + 1) * Real.exp (-2 * X_off) ≤ 1 := by
    have hlog : Real.log (max 1 (B₀ + M_lam_rem + 1)) ≤ 2 * X_off := by
      have : 0 ≤ Real.log (max 1 (B₀ + M_lam_rem + 1)) := Real.log_nonneg (le_max_left _ _)
      dsimp [X_off, B₀] at this ⊢; linarith only [hx_4, this]
    calc max 1 (B₀ + M_lam_rem + 1) * Real.exp (-2 * X_off)
        = Real.exp (Real.log (max 1 (B₀ + M_lam_rem + 1)) - 2 * X_off) := by
          rw [Real.exp_sub, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), div_eq_mul_inv,
            show -2 * X_off = -(2 * X_off) by ring, Real.exp_neg]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hlog])
      _ = 1 := Real.exp_zero
  have hrem_small : M_lam_rem * Real.exp (-2 * X_off) ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (le_trans (by dsimp [B₀]; linarith [mul_nonneg hMD_nn (Real.exp_pos C_B).le]) (le_max_right _ _))
      (Real.exp_pos _).le).trans hmax_exp_le
  have hvand := lam_X_vandermonde_small_bound hRX hrX_pos hCV_pos hlam_diff hlam_real hlam_rem
    h0_bd hnodes_in hnodes_bd hrem_small hV
  have hgrad_out : Real.exp (2 * deg.c_disk * x) ≤
      Real.exp (8 * deg.κ * (T.mainH n r c ω (if isP then T.extP_X n r c ω else T.extQ_X n r c ω) + x)) := by
    apply Real.exp_le_exp.mpr
    have hha_ge : x / 100 - C_B ≤ T.mainH n r c ω (if isP then T.extP_X n r c ω else T.extQ_X n r c ω) + x := by
      linarith only [(abs_le.mp hha_bd).1]
    have hcd : 2 * deg.c_disk < (4 / 100 : ℝ) * deg.κ := by
      have hq4 : (4 : ℝ) ≤ (deg.q : ℝ) := by exact_mod_cast deg.hq_ge4
      have hq1_pos : (0 : ℝ) < (deg.q : ℝ) + 1 := by linarith
      have hcd_le : deg.c_disk ≤ (deg.q : ℝ) * deg.c_disk / 4 := by nlinarith only [hq4, deg.hc_pos]
      exact lt_of_mul_lt_mul_left (by nlinarith only [deg.hqc_lt, deg.hqκ, hcd_le]) hq1_pos.le
    nlinarith only [hha_ge, hcd, hx_7, deg.hκ_pos, hx_pos]
  have hgrad_in : Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (2 * deg.c_disk * x) ≤ Real.exp (8 * deg.κ * (x / 6)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith only [deg.hc_lt, hx_pos, deg.hκ_pos]
  have hgrad_box : Real.exp (-d) * Real.exp (2 * deg.c_disk * x) < r_X := by
    rw [← Real.exp_add]
    have hlog : Real.log (1 / r_X) < (8 / 1000 : ℝ) * x := by
      have : 0 ≤ Real.log (max 1 R_fix) := Real.log_nonneg (le_max_left _ _); linarith only [hx_5, this, hx_pos]
    have hexp : -d + 2 * deg.c_disk * x < -(Real.log (1 / r_X)) := by
      dsimp [d]; nlinarith only [deg.hc_lt, hlog, hx_pos]
    calc Real.exp (-d + 2 * deg.c_disk * x) < Real.exp (-(Real.log (1 / r_X))) := Real.exp_lt_exp.mpr hexp
      _ = r_X := by rw [Real.exp_neg, Real.exp_log (div_pos one_pos hrX_pos), one_div, inv_inv]
  intro out_out s_a out_in_g L_aJ_g L_Jz_g U_az u_poly hsa_date hin_g_last hg_id
  have hmatch := lambda_X_matches_global_U_az T deg ω r c isP hRX hrX_pos hrX_le hK_ge1 out_out s_a out_in_g
    hcons hord_out hord_in hsa_date hin_g_last hgrad_out hgrad_in hgrad_box hinj hg_id
    out_X out_in L_aJ_X L_Jz_X lam_X hX_match
  exact eq12_bound_on_disks hRX hrX_pos hrX_le hMlam_nn (by positivity) hCV_pos hKtot_pos
    (by linarith) deg.hc_pos deg.hc_lt hx_pos hx_5 hx_6 hx_8 hvand hmatch

private lemma centeredSectionLiftStep_inj_of_germ {f germFwd germInv : ℂ × ℂ → ℂ × ℂ} {B : ℝ}
    (hB : 2 ≤ B)
    (hg_eq : ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < B⁻¹ ^ 2 → germFwd ζ = f ζ)
    (hg_inv : ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * B ^ 2)⁻¹ ^ 2 → germInv (germFwd ζ) = ζ) :
    ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ, ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 →
      ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 → f ζ₁ = f ζ₂ → ζ₁ = ζ₂ := by
  refine ⟨(2 * B ^ 2)⁻¹, by positivity, fun ζ₁ ζ₂ h1 h2 heq => ?_⟩
  have hB_pos : 0 < B := by linarith only [hB]
  have hr2_lt : (2 * B ^ 2)⁻¹ < B⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) hB_pos]; nlinarith only [hB]
  have hr2_pos : 0 < (2 * B ^ 2)⁻¹ := by positivity
  have h1r : ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < B⁻¹ ^ 2 := lt_of_lt_of_le h1 (by nlinarith only [hr2_lt, hr2_pos])
  have h2r : ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < B⁻¹ ^ 2 := lt_of_lt_of_le h2 (by nlinarith only [hr2_lt, hr2_pos])
  have hfeq : germFwd ζ₁ = germFwd ζ₂ := by rw [hg_eq ζ₁ h1r, hg_eq ζ₂ h2r]; exact heq
  rw [← hg_inv ζ₁ h1, ← hg_inv ζ₂ h2, hfeq]

/-- Along any strict subsequence `ψ`, extracts a further sub-subsequence `φ` on which `Eq12At`
holds eventually. -/
private lemma eq12_along_subseq {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool)
    {R_fix C_tr_out C_adj_out M_cut_out C_tr_in_g C_adj_in_g M_cut_in_g : ℝ}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ m in atTop,
      Eq12At T deg ω r c isP R_fix C_tr_out C_adj_out M_cut_out C_tr_in_g C_adj_in_g M_cut_in_g (ψ (φ m)) := by
  let a_lim : Fin (deg.q + 1) → ℝ := fun u => if isP then T.probeLimP_X r c u.val ω else T.probeLimQ_X r c u.val ω
  let R_X : ℝ := 2 + ∑ u : Fin (deg.q + 1), |a_lim u|
  have hRX : 1 ≤ R_X := by
    have : 0 ≤ ∑ u : Fin (deg.q + 1), |a_lim u| := Finset.sum_nonneg fun u _ => abs_nonneg _
    dsimp [R_X]; linarith
  obtain ⟨φ, hφ, S_a, r_X, M_D, M_lam_rem, C_tr_X, C_adj_X, M_X, C_tr_in, C_adj_in, M_cut_in, C_W, C_B_pkg, R_in,
    K_fix, Ψ, R_out, _, _, hSa_ks, hSa_orb, hSa_o, hSa_fwd,
    hrX_pos, hrX_le, hMD_nn, hMlam_nn, _, _, _, hCtr_in1, hCadj_in1, _, _, hCB_pkg1,
    _, hK_ge1, hRout_pos, hΨ_id, _, _, hΨ_bd, _, _, _, hlam_ev⟩ :=
    build_lambda_X_package hSplit hC T hks_pos hks_lim hDp hDm hω deg hr hc isP hRX hψ
  let σ : ℕ → ℕ := fun m => ψ (φ m)
  have hσ : StrictMono σ := hψ.comp hφ
  let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
  let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
  obtain ⟨C_B0, _, n₀, hCB0, _, hlaw⟩ := hω.array_laws
  let C_B := max C_B_pkg C_B0
  have hCB1 : 1 ≤ C_B := le_trans hCB_pkg1 (le_max_left _ _)
  have hCB0_le : C_B0 ≤ C_B := le_max_right _ _
  have hks_σ_pos : ∀ m, 0 < ks (T.sub (σ m)) := fun m => hks_pos _
  have hks_σ_lim : Tendsto (fun m => ks (T.sub (σ m))) atTop (𝓝 0) :=
    hks_lim.comp (T.strictMono_sub.comp hσ).tendsto_atTop
  have hDp_σ : Tendsto (fun m => normSlope d_plus b (ks (T.sub (σ m)))) atTop (𝓝 D_plus) :=
    hDp.comp (T.strictMono_sub.comp hσ).tendsto_atTop
  have hDm_σ : Tendsto (fun m => normSlope d_minus b (ks (T.sub (σ m)))) atTop (𝓝 D_minus) :=
    hDm.comp (T.strictMono_sub.comp hσ).tendsto_atTop
  have hks_nhds : Tendsto (fun m => ks (T.sub (σ m))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_σ_lim (Eventually.of_forall hks_σ_pos)
  have hmoves := hω.moves r hr c hc
  have ha_inj : Function.Injective a_lim := fun u₁ u₂ heq => by
    by_contra hne
    have hdist := hmoves.2.2.2.1 u₁.val (by omega) u₂.val (by omega) (fun h => hne (Fin.ext h))
    dsimp [a_lim] at heq; cases isP; exact hdist.2 heq; exact hdist.1 heq
  let t_nodes : ℕ → Fin (deg.q + 1) → ℝ := fun m u =>
    if isP then T.probeParamP_X (σ m) r c u.val ω else T.probeParamQ_X (σ m) r c u.val ω
  have ht_lim : ∀ u : Fin (deg.q + 1), Tendsto (fun m => t_nodes m u) atTop (𝓝 (a_lim u)) := fun u => by
    have hm := hmoves.2.2.1 u.val (by omega)
    dsimp [t_nodes, a_lim]; cases isP; exact hm.2.2.2.comp hσ.tendsto_atTop; exact hm.2.2.1.comp hσ.tendsto_atTop
  obtain ⟨C_V, hCV_pos, hV_ev⟩ := vandermonde_inv_uniform_bound ha_inj t_nodes ht_lim
  have hnodes_in_ev : ∀ᶠ m in atTop, ∀ u : Fin (deg.q + 1), |t_nodes m u| < R_X := by
    have hfin : ∀ u ∈ (Finset.univ : Finset (Fin (deg.q + 1))), ∀ᶠ m in atTop, |t_nodes m u| < R_X := fun u _ => by
      have hle : |a_lim u| ≤ ∑ v : Fin (deg.q + 1), |a_lim v| :=
        Finset.single_le_sum (f := fun v : Fin (deg.q + 1) => |a_lim v|) (fun v _ => abs_nonneg _) (Finset.mem_univ u)
      exact (ht_lim u).abs.eventually (Iio_mem_nhds (by dsimp [R_X]; linarith))
    exact (Filter.eventually_all_finset Finset.univ).mpr hfin |>.mono fun m hm u => hm u (Finset.mem_univ u)
  let ε : ℝ := min (|S_a.s₀| / 4) (C / 4)
  have hε_pos : 0 < ε := lt_min (by positivity [abs_pos.mpr S_a.hs₀]) (by linarith)
  have hact_term_ev : ∀ᶠ m in atTop, ∀ j ≤ K_fix,
      2 * ε ≤ |(F.sec (ks (T.sub (σ m)))).action (h_mult (ks (T.sub (σ m))))
        (T.mainOrb (σ m) r c ω (inwardDate (if isP then T.extP_X (σ m) r c ω else T.extQ_X (σ m) r c ω) goNeg_out j))| := by
    have hfin : ∀ j ∈ Finset.range (K_fix + 1), ∀ᶠ m in atTop,
        2 * ε ≤ |(F.sec (ks (T.sub (σ m)))).action (h_mult (ks (T.sub (σ m))))
          (T.mainOrb (σ m) r c ω (inwardDate (if isP then T.extP_X (σ m) r c ω else T.extQ_X (σ m) r c ω) goNeg_out j))| :=
      fun j _ => by
        have habs := (inward_fast_state_converges S_a j).2.1.abs
        have hlt : 2 * ε < |S_a.s₀| := by
          have : ε ≤ |S_a.s₀| / 4 := min_le_left _ _; have := abs_pos.mpr S_a.hs₀; linarith
        exact (habs.eventually (Ioi_mem_nhds hlt)).mono fun m hm => by
          rw [hSa_ks, hSa_orb, hSa_o, hSa_fwd] at hm; exact hm.le
    exact (Filter.eventually_all_finset (Finset.range (K_fix + 1))).mpr hfin |>.mono fun m hm j hj =>
      hm j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hFterm_ev : ∀ᶠ m in atTop, ∀ j < K_fix,
      DifferentiableOn ℂ (centeredSectionLiftStep F (ks (T.sub (σ m)))
        (T.mainOrb (σ m) r c ω (if goNeg_out then
          inwardDate (if isP then T.extP_X (σ m) r c ω else T.extQ_X (σ m) r c ω) true j
          else inwardDate (if isP then T.extP_X (σ m) r c ω else T.extQ_X (σ m) r c ω) false (j + 1))))
        (ball ((0 : ℂ), (0 : ℂ)) (R_out (if goNeg_out then j else j + 1) + 1)) := by
    have hfin : ∀ j ∈ Finset.range K_fix, ∀ᶠ m in atTop,
        DifferentiableOn ℂ (centeredSectionLiftStep F (ks (T.sub (σ m)))
          (T.mainOrb (σ m) r c ω (if goNeg_out then
            inwardDate (if isP then T.extP_X (σ m) r c ω else T.extQ_X (σ m) r c ω) true j
            else inwardDate (if isP then T.extP_X (σ m) r c ω else T.extQ_X (σ m) r c ω) false (j + 1))))
          (ball ((0 : ℂ), (0 : ℂ)) (R_out (if goNeg_out then j else j + 1) + 1)) := fun j hj => by
      have hj_lt : j < K_fix := Finset.mem_range.mp hj
      let idx_j : ℕ := if goNeg_out then j else j + 1
      have hidx_le : idx_j ≤ K_fix := by dsimp [idx_j]; split_ifs <;> omega
      have hfast := inward_fast_state_converges S_a idx_j
      have hgl := (centered_germ_limit_eventually F S_a.hks_pos S_a.hks_lim S_a.hDp S_a.hDm S_a.hs₀ S_a.hs₀_le
        (S_a.horb_good.mono fun m hm => hm _) hfast.1 hfast.2.1 hfast.2.2.1 hfast.2.2.2).2.2
        (R_out idx_j + 1) (by linarith [hRout_pos idx_j hidx_le])
      exact hgl.mono fun m hm => by
        rw [hSa_ks, hSa_orb, hSa_o, hSa_fwd] at hm
        have hdate : inwardDate (if isP then T.extP_X (σ m) r c ω else T.extQ_X (σ m) r c ω) goNeg_out idx_j =
            if goNeg_out then inwardDate (if isP then T.extP_X (σ m) r c ω else T.extQ_X (σ m) r c ω) true j
            else inwardDate (if isP then T.extP_X (σ m) r c ω else T.extQ_X (σ m) r c ω) false (j + 1) := by
          rcases Bool.eq_false_or_eq_true isP with hi | hi <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
            simp [goNeg_out, idx_j, hi, hpl]
        rw [hdate] at hm; exact hm.1
    exact (Filter.eventually_all_finset (Finset.range K_fix)).mpr hfin |>.mono fun m hm j hj => hm j (Finset.mem_range.mpr hj)
  have hΨ_bd_all : ∀ᶠ m in atTop, ∀ j ≤ K_fix, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ m j ζ‖ < R_out j :=
    ((Filter.eventually_all_finset (Finset.range (K_fix + 1))).mpr fun j hj =>
      hΨ_bd j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mono fun m hm j hj =>
        hm j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨M₀, _, hfc_ev⟩ := F.flat_chart
  obtain ⟨C₁, _, hC₁, _, hsb_ev⟩ := F.stepBound_tail
  obtain ⟨_, _, _, _, _, hgerm_ev⟩ := F.analytic_germs
  have hback_ev := real_orbit_step_backward hSplit hC F hks_σ_pos hks_σ_lim hDp_σ hDm_σ
  have hsh_ev := sheet_and_action_returnMap_of_action_ge hSplit F hks_σ_pos hks_σ_lim hDp_σ hDm_σ hε_pos
  have hh_zero : Tendsto (fun m => h_mult (ks (T.sub (σ m)))) atTop (𝓝 0) :=
    (h_mult_tendsto_zero hSplit).comp hks_nhds
  let R_max : ℝ := 1 + ∑ j : Fin (K_fix + 1), R_out j.val
  have hh_small : ∀ᶠ m in atTop,
      0 < h_mult (ks (T.sub (σ m))) ∧ h_mult (ks (T.sub (σ m))) < 1 ∧
      (M₀ + 2) * h_mult (ks (T.sub (σ m))) < C / 4 ∧
      h_mult (ks (T.sub (σ m))) * R_max < min (ε / 2) (C / 4) := by
    have h1 : ∀ᶠ m in atTop, (M₀ + 2) * h_mult (ks (T.sub (σ m))) < C / 4 := by
      have ht := hh_zero.const_mul (M₀ + 2); rw [mul_zero] at ht; exact ht.eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ m in atTop, h_mult (ks (T.sub (σ m))) * R_max < min (ε / 2) (C / 4) := by
      have ht := hh_zero.mul_const R_max; rw [zero_mul] at ht
      exact ht.eventually (gt_mem_nhds (lt_min (by linarith) (by linarith)))
    filter_upwards [hks_nhds.eventually hSplit.pos_h, hh_zero.eventually (gt_mem_nhds zero_lt_one), h1, h2] with m a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨M_poly, hM_poly⟩ := exists_inner_poly_exp_threshold hCB1 hCtr_in1 hCadj_in1 T.lam_lt_two
  have hx_top : Tendsto (fun m => T.x_off (σ m) ω) atTop atTop := (goodOmega_x_off_top hω).1.comp hσ.tendsto_atTop
  have hD_top : Tendsto (fun m => T.D_band (σ m) ω) atTop atTop := hω.D_top.comp hσ.tendsto_atTop
  let B₀ : ℝ := 4 * M_D * Real.exp C_B
  let K_tot : ℝ := B₀ + M_lam_rem + (deg.q : ℝ) * (10 * C_V) * max 1 R_fix + 1
  let X_thr : ℝ := max (6 * M_poly + 1) (max (2 * Real.log (R_X + 1) + 1)
    (max (Real.log 4 / ((15 / 6 : ℝ) * deg.κ) + 1)
      (max (Real.log (max 1 (B₀ + M_lam_rem + 1)) + 1)
        (max (200 * (Real.log (1 / r_X) + Real.log (max 1 R_fix) + 1))
          (max (2000 * (Real.log K_tot + 1))
            (max (200 * (C_B + 1) + 1) (Real.log (max 1 R_fix) / (2 * deg.c_disk) + 1)))))))
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop n₀), hlam_ev, hV_ev, hnodes_in_ev,
    hact_term_ev, hFterm_ev, hΨ_bd_all, hh_small, hks_nhds.eventually hfc_ev, hks_nhds.eventually hsb_ev,
    hks_nhds.eventually hgerm_ev, hback_ev, hsh_ev, hx_top.eventually (eventually_gt_atTop X_thr),
    hD_top.eventually (eventually_gt_atTop 10)] with
    m hn hlam_m hV_m hnodes_m hact_m hFterm_m hΨbd_m hh_m hfc_m hsb_m hgerm_m hback_m hsh_m hx_big hD_big
  let n := σ m; let k := ks (T.sub n); let x := T.x_off n ω; let X_off := (99 / 100 : ℝ) * x
  let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
  let J := if isP then T.dateP n r c ω else T.dateQ n r c ω
  let a := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
  let o := if isP then T.extP_x n r c ω else T.extQ_x n r c ω
  let o_other := if isP then T.extQ_x n r c ω else T.extP_x n r c ω
  let v := if isP then T.axisP n ω else T.axisQ n ω
  let d_J := det2 (e J) v
  have hL := hlaw n hn; have hrc := hL.2.2.2.2.2.2.2.2.2 r hr c hc
  rcases hrc with ⟨hcons, _, hord, _, _, hdP_ge, hdQ_ge, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hhaP, hhaQ, _, _, _, _, _, _, _, _, hsb_all, hshP_x, hshQ_x, _, _, _, _, hend_x_raw, _, _, _, _, _, _, _, hprobes, _, _, _⟩
  have hκ_pos : 0 < deg.κ := deg.hκ_pos
  have hx_1 : 6 * M_poly + 1 < x := lt_of_le_of_lt (le_max_left _ _) hx_big
  have hx_2 : 2 * Real.log (R_X + 1) + 1 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx_big
  have hx_3 : Real.log 4 / ((15 / 6 : ℝ) * deg.κ) + 1 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx_big
  have hx_4 : Real.log (max 1 (B₀ + M_lam_rem + 1)) + 1 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hx_big
  have hx_5 : 200 * (Real.log (1 / r_X) + Real.log (max 1 R_fix) + 1) < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hx_big
  have hx_6 : 2000 * (Real.log K_tot + 1) < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hx_big
  have hx_7 : 200 * (C_B + 1) + 1 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hx_big
  have hx_8 : Real.log (max 1 R_fix) / (2 * deg.c_disk) + 1 < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hx_big
  have hx_pos : 0 < x := by
    have hlog1 : 0 ≤ Real.log (R_X + 1) := Real.log_nonneg (by linarith); linarith only [hx_2, hlog1]
  obtain ⟨_, _, _, _, _, hgc_emb_pair, _, _, _⟩ := hfc_m
  obtain ⟨hsb_gc, _, _⟩ := hsb_m
  obtain ⟨_, _, hper_cyl, hinj_cyl, _, hgerm_raw⟩ := hgerm_m
  have hgerm_gc : ∀ z ∈ F.goodCarrier k,
      let Bz := (F.sec k).stepBound z; let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧ 2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ,
        F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ),
           (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ,
          let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z
          let dv := (F.sec k).energy z' - (F.sec k).energy z
          du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
          (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
          ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
            (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
            (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
             (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r ∧
      (∀ u0 v0 : ℝ,
        let w := matApp ((F.sec k).returnDeriv z) (u0, v0)
        fderiv ℂ (centeredSectionLiftStep F k z) (0, 0) ((u0 : ℂ), (v0 : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) := fun z hz => by
    have hgz := hgerm_raw z hz
    obtain ⟨germFwd, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
    have hUr_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2 } := by
      change ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact sq_pos_of_pos (inv_pos.mpr (by linarith [hgz.2.2.2.2.2.2.1]))
    have hev : centeredSectionLiftStep F k z =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] germFwd :=
      Filter.eventually_of_mem (hUr_open.mem_nhds h0_mem) fun ζ hζ => (hg_eq ζ hζ).symm
    refine ⟨hgz.2.2.1, hgz.2.2.2.2.2.2.1, hgz.2.2.2.2.2.2.2.1, hgz.2.2.2.2.2.2.2.2.1, hgz.2.2.2.2.2.2.2.2.2.1,
      hg_d.congr fun ζ hζ => (hg_eq ζ hζ).symm, fun u0 v0 => by rw [hev.fderiv_eq]; exact hg_fd u0 v0⟩
  have hord_all : (if goNeg_out then a < J else J < a) ∧ (if goNeg_in then 0 < J else J < 0) ∧
      (min o o_other ≤ min J 0 ∧ max J 0 ≤ max o o_other) := by
    rcases Bool.eq_false_or_eq_true isP with hi | hi <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
      simp only [goNeg_out, goNeg_in, a, J, o, o_other, hi, hpl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hsb_x : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
      C_B * (2 + min ((t - o).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ C_B := fun t => by
    have h1 := (hsb_all t).1
    have hmin_eq : min ((t - o).natAbs : ℝ) ((t - o_other).natAbs : ℝ) =
        min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ) := by
      dsimp [o, o_other]; cases isP; exact min_comm _ _; rfl
    rw [hmin_eq]
    have hbase : 1 ≤ 2 + min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ) := by
      have : 0 ≤ min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    exact h1.trans (mul_le_mul hCB0_le (Real.rpow_le_rpow_of_exponent_le hbase hCB0_le) (by positivity) (by linarith))
  have hend_x : ∀ t : ℤ, min o o_other ≤ t → t ≤ max o o_other →
      (min ((t - o).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ x + h t := fun t ht1 ht2 => by
    have hmin_eq : min o o_other = min (T.extP_x n r c ω) (T.extQ_x n r c ω) := by dsimp [o, o_other]; cases isP; exact min_comm _ _; rfl
    have hmax_eq : max o o_other = max (T.extP_x n r c ω) (T.extQ_x n r c ω) := by dsimp [o, o_other]; cases isP; exact max_comm _ _; rfl
    have h1 := hend_x_raw t (hmin_eq ▸ ht1) (hmax_eq ▸ ht2)
    have hdist : min ((t - o).natAbs : ℝ) ((t - o_other).natAbs : ℝ) =
        min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ) := by
      dsimp [o, o_other]; cases isP; exact min_comm _ _; rfl
    rw [hdist]
    have hdiv : (min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B ≤
        (min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B0 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (by linarith) hCB0_le
    linarith only [h1, hdiv, hCB0_le]
  have hsh_x : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
      x + h t ≤ T.lam * (x + h s) + C_B := fun t ht1 ht2 s hs1 hs2 => by
    have h1 : x + h t ≤ T.lam * (x + h s) + C_B0 := by
      dsimp [J] at ht1 ht2 hs1 hs2; cases isP
      · exact (hshQ_x t (le_trans (min_le_left _ _) ht1) (le_trans ht2 (le_max_left _ _))).2 s hs1 hs2
      · exact (hshP_x t (le_trans (min_le_left _ _) ht1) (le_trans ht2 (le_max_left _ _))).2 s hs1 hs2
    linarith only [h1, hCB0_le]
  have hsX_R : Real.exp (x / 6 - X_off) * (R_X + 1) ≤ 1 := by
    have hlog : Real.log (R_X + 1) ≤ (49 / 60 : ℝ) * x := by
      have : 0 ≤ Real.log (R_X + 1) := Real.log_nonneg (by linarith); linarith only [hx_2, this]
    calc Real.exp (x / 6 - X_off) * (R_X + 1)
        = Real.exp (x / 6 - X_off + Real.log (R_X + 1)) := by rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by dsimp [X_off]; linarith only [hlog, hx_pos])
      _ = 1 := Real.exp_zero
  have hdet_small : 2 * Real.exp (-(15 / 6 : ℝ) * deg.κ * x) ≤ 1 / 2 := by
    have h1 : Real.log 4 ≤ (15 / 6 : ℝ) * deg.κ * x := by
      have h2 : Real.log 4 / ((15 / 6 : ℝ) * deg.κ) < x := by linarith only [hx_3]
      exact ((div_lt_iff₀ (by positivity : 0 < (15 / 6 : ℝ) * deg.κ)).mp h2).le.trans_eq (mul_comm _ _)
    have h2 : Real.exp (-(15 / 6 : ℝ) * deg.κ * x) ≤ 1 / 4 := by
      rw [show -(15 / 6 : ℝ) * deg.κ * x = -((15 / 6 : ℝ) * deg.κ * x) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using Real.exp_le_exp.mpr h1
    linarith only [h2]
  have hR_small : ∀ j ≤ K_fix, h_mult k * R_out j < min (ε / 2) (C / 4) := fun j hj => by
    have hle : R_out j ≤ R_max := by
      have h1 : R_out (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (K_fix + 1)).val ≤ ∑ l : Fin (K_fix + 1), R_out l.val :=
        Finset.single_le_sum (f := fun l : Fin (K_fix + 1) => R_out l.val)
          (fun l _ => (hRout_pos l.val (by omega)).le) (Finset.mem_univ _)
      dsimp [R_max]; linarith
    exact (mul_le_mul_of_nonneg_left hle hh_m.1.le).trans_lt hh_m.2.2.2
  obtain ⟨out_X, out_in, L_aJ_X, L_Jz_X, lam_X, hK_eq, hu_last_eq, hlast_in, hγ_holo, hγ_step,
    hlam_diff, hlam_real, hlam_rem, hbox_match, hprobe_det⟩ :=
    eq12_probe_transfers_and_bound T deg ω r c isP hrX_pos (by linarith) hCB1 hC hC₁ hε_pos
      hh_m.1 hh_m.2.1 hh_m.2.2.1 (fun z hz => (hgc_emb_pair z hz).1) hper_cyl hinj_cyl hsb_gc hsh_m
      hback_m hgerm_gc hcons hx_pos hord_all.1 hord_all.2.1 hord_all.2.2 hsb_x hend_x hsh_x
      (fun u hu => hM_poly u (by linarith only [hx_1, hu])) hsX_R hdet_small (hΨ_id m) hΨbd_m hR_small hact_m hFterm_m hlam_m
  have hha_bd : |h a + X_off| ≤ C_B := (by dsimp [a]; cases isP; exact hhaQ; exact hhaP : |h a + X_off| ≤ C_B0).trans hCB0_le
  have hd_J_ge : 1 / Real.sqrt 2 ≤ d_J := by dsimp [d_J, J, v]; cases isP; exact hdQ_ge; exact hdP_ge
  have hd_J_pos : 0 < d_J := lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)) hd_J_ge
  have h0_bd : ‖(Real.exp (-2 * X_off) : ℂ) * lam_X 0‖ ≤ B₀ * Real.exp (-2 * X_off) := by
    have h := hprobe_det orb h e 0 (by simp; linarith) hcons hha_bd
      (by rw [sub_self, Real.exp_zero, div_self hd_J_pos.ne', mul_one, abs_one]; norm_num)
      rfl ⟨0, by dsimp [orb, n]; simp⟩
    have hdet0 : det2 (e 0) (e 0) = 0 := by unfold det2; ring
    rw [hdet0, abs_zero, mul_zero, add_zero] at h; simpa [B₀, X_off] using h
  have hB0_exp_le : B₀ * Real.exp (-2 * X_off) ≤ 1 := by
    have hlog : Real.log (max 1 (B₀ + M_lam_rem + 1)) ≤ 2 * X_off := by
      have : 0 ≤ Real.log (max 1 (B₀ + M_lam_rem + 1)) := Real.log_nonneg (le_max_left _ _)
      dsimp [X_off]; linarith only [hx_4, this]
    calc B₀ * Real.exp (-2 * X_off) ≤ max 1 (B₀ + M_lam_rem + 1) * Real.exp (-2 * X_off) :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith only [hMlam_nn]) (le_max_right _ _)) (Real.exp_pos _).le
      _ = Real.exp (Real.log (max 1 (B₀ + M_lam_rem + 1)) - 2 * X_off) := by
          rw [Real.exp_sub, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), div_eq_mul_inv,
            show -2 * X_off = -(2 * X_off) by ring, Real.exp_neg]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hlog])
      _ = 1 := Real.exp_zero
  have hnodes_bd : ∀ u : Fin (deg.q + 1), ‖(Real.exp (-2 * X_off) : ℂ) * lam_X (t_nodes m u : ℂ)‖ ≤ 9 := fun u => by
    have hpu := hprobes u.val (by omega)
    let pOrb := if isP then T.probeOrbP_X n r c u.val ω else T.probeOrbQ_X n r c u.val ω
    let pH := if isP then T.probeHP_X n r c u.val ω else T.probeHQ_X n r c u.val ω
    let pVec := if isP then T.probeVecP_X n r c u.val ω else T.probeVecQ_X n r c u.val ω
    have hpCons : IsConsistentSectionOrbit F k pOrb pH pVec := by dsimp [pOrb, pH, pVec]; cases isP; exact hpu.2.1; exact hpu.1
    have hpHa : |pH a + X_off| ≤ C_B :=
      (by dsimp [pH, a]; cases isP; exact hpu.2.2.2.2.2.2.2.2.2.2.2.1; exact hpu.2.2.2.2.2.2.1 : |pH a + X_off| ≤ C_B0).trans hCB0_le
    have hdet_p0 : (1 / 2 : ℝ) ≤ |Real.exp (pH J - h J) * (det2 (pVec J) v / d_J)| :=
      eq12_probe_ratio_ge_half hD_big hd_J_ge
        (by dsimp [pH, J]; cases isP; exact hpu.2.2.2.2.2.2.2.1; exact hpu.2.2.1)
        (by dsimp [pVec, J, v, d_J]; cases isP; exact hpu.2.2.2.2.2.2.2.2.1; exact hpu.2.2.2.1)
    have hpShJ : (F.sec k).sheet (pOrb J) = (F.sec k).sheet (orb J) := by
      dsimp [pOrb, J]; cases isP; exact hpu.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact hpu.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpDispJ : ∃ m_turn : ℤ,
        (F.phaseLift k (pOrb J) + (m_turn : ℝ) - F.phaseLift k (orb J),
          (F.sec k).energy (pOrb J) - (F.sec k).energy (orb J)) =
          (Real.exp (-(h J) - X_off) * t_nodes m u / d_J) • v := by
      dsimp [pOrb, J, v, d_J, t_nodes]; cases isP
      · exact hpu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      · exact hpu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbd := hprobe_det pOrb pH pVec (t_nodes m u) (hnodes_m u) hpCons hpHa hdet_p0 hpShJ hpDispJ
    have hdet0_le : |det2 (pVec 0) (e 0)| ≤ 2 := det2_unit_le_two (hpCons.2 0).2.2.2.2.1 (hcons.2 0).2.2.2.2.1
    dsimp [B₀] at hB0_exp_le; linarith only [hbd, hdet0_le, hB0_exp_le]
  have hinj : ∀ i : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ, ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 →
      ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F k (orb i) ζ₁ = centeredSectionLiftStep F k (orb i) ζ₂ → ζ₁ = ζ₂ := fun i => by
    have hgz := hgerm_raw (orb i) (hcons.2 i).1
    obtain ⟨germFwd, germInv, _, _, hg_eq, _, _, hg_inv, _, _, _, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
    exact centeredSectionLiftStep_inj_of_germ hgz.2.2.2.2.2.2.1
      (fun ζ hζ => hg_eq ζ hζ) (fun ζ hζ => (hg_inv ζ hζ).2.1)
  exact eq12_pointwise_assemble T deg hRX hrX_pos hrX_le hMD_nn hMlam_nn hCV_pos hK_ge1
    hcons hord_all.1 hord_all.2.1 hha_bd hx_pos hx_4 hx_5 hx_6 hx_7 hx_8 hinj hV_m hnodes_m
    out_X out_in L_aJ_X L_Jz_X lam_X ⟨hK_eq, hu_last_eq, hlast_in, hγ_holo, hγ_step, hbox_match⟩
    hlam_diff hlam_real hlam_rem h0_bd hnodes_bd

/-- **Full-Sequence `R21` Eq. (12) Bound:** Eventually along the full sequence `n → ∞`, every
`global_motion_at_a_and_N` witness satisfies the exponentially small `U_az` bounds on both
`closedBall 0 (exp (deg.c_disk * x))` and `closedBall 0 R_fix`. -/
theorem eq12_full_sequence_for_any_witness {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool)
    (R_fix C_tr_out C_adj_out M_cut_out C_tr_in_g C_adj_in_g M_cut_in_g : ℝ) :
    ∀ᶠ n in atTop,
      Eq12At T deg ω r c isP R_fix C_tr_out C_adj_out M_cut_out C_tr_in_g C_adj_in_g M_cut_in_g n := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop,
      ¬ Eq12At T deg ω r c isP R_fix C_tr_out C_adj_out M_cut_out C_tr_in_g C_adj_in_g M_cut_in_g n :=
    Filter.not_eventually.mp hnot
  obtain ⟨ψ, hψ, hψ_bad⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨φ, _, hφ_good⟩ := eq12_along_subseq hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le hr hc isP
    (R_fix := R_fix) (C_tr_out := C_tr_out) (C_adj_out := C_adj_out) (M_cut_out := M_cut_out)
    (C_tr_in_g := C_tr_in_g) (C_adj_in_g := C_adj_in_g) (M_cut_in_g := M_cut_in_g) hψ
  obtain ⟨m, hm⟩ := hφ_good.exists
  exact hψ_bad (φ m) hm

end

end SmallParameterStandardMap.R22.Step6
