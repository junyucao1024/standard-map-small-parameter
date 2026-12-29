module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c1b2a_ValleyBranchMatch

@[expose] public section

/-!
# R22 Step 6a2c1b2b: Row/Column Valley Match & Exponential `ΔZ_z`, `Δe_z` Bounds (`R21` L148)

1. `RowColValleyMatchAt` & `row_col_valley_match_at_anchor`: for any `(r, c) ≤ M_idx` and either
   side `isP : Bool` (row anchor `(r, 0)` when `isP = true`, column anchor `(0, c)` when
   `isP = false`), matches ANY `global_motion_at_a_and_N` witness (`u_poly = 0`) at the anchor
   against entry `(r, c)` on `[min a₀ 0, max a₀ 0]`.
2. `all_entries_valley_pos_and_dir_comparison`: full-sequence bounds across all `r, c ≤ M_idx`:
   `norm2 (Z_{r,c}(0) - Z_{0,0}(0)) ≤ exp (-0.999 * x)` and
   `norm2 (e_{r,c} 0 - e_{0,0} 0) ≤ exp (-0.0092 * x)` (`R21` L148).
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Pointwise Valley Match Core -/

private lemma row_col_valley_match_pointwise {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    {k x D lam C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_D0 C_B_eff M₀ C₁ R_mv W_const : ℝ}
    {K_sh : ℕ} {isP goNeg_out goNeg_in : Bool}
    {orb orb' : ℤ → Torus} {h h' : ℤ → ℝ} {e e' : ℤ → ℝ × ℝ}
    {J a o o_other oP' oQ' : ℤ} {v : ℝ × ℝ} {param : ℝ}
    (hC : 0 < C) (hh1 : 0 < h_mult k) (hh2 : h_mult k < 1) (hh3 : (M₀ + 2) * h_mult k < C / 4)
    (hC₁ : 2 ≤ C₁) (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hCtr_o : 0 ≤ C_tr_out) (hCtr_i : 0 ≤ C_tr_in)
    (hCBeff1 : 1 ≤ C_B_eff) (hCD0_le : C_D0 ≤ C_B_eff) (hRmv1 : 1 ≤ R_mv) (hW1 : 1 ≤ W_const)
    (hD20 : 20 ≤ D) (hD_ge_halfx : x / 2 ≤ D) (hparam : |param| ≤ R_mv)
    (hD_5D : C_B_eff ≤ 5 * D) (hD_910 : (5 * D) ^ (9 / 10 : ℝ) ≤ D / 2)
    (hK_W : 2 * ((C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ) + 2) + (K_sh : ℝ) + 1 ≤ W_const * (5 * D) ^ (4 / 3 : ℝ))
    (hD_4CB : 4 * C_B_eff * Real.exp (-D / 2) ≤ 1)
    (hD_196 : C_B_eff * Real.exp (-196 * D) < Real.exp (-9 * D))
    (hD_inv : 8 * Real.exp (8 * D) * Real.exp (-178 * D) ≤ 1 / 2)
    (hD_150 : (Real.exp (8 * D) + Real.exp (-178 * D)) * (64 * (Real.exp (8 * D)) ^ 2 * Real.exp (-178 * D)) +
      Real.exp (-178 * D) * Real.exp (8 * D) ≤ Real.exp (-150 * D))
    (hD_187 : 4 * (C_B_eff * (2 + (2 * (C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5)) ^ C_B_eff) ^ 2 *
      Real.exp (-187 * D) < 1)
    (hx_b : 1000 * (C_B_eff + 1) ≤ x ∧ R_mv ≤ Real.exp ((5 / 6 : ℝ) * x) ∧
      (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + x / 6) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
        R_mv * Real.exp (-x) ≤ Real.exp (-(9995 / 10000 : ℝ) * x) ∧
      Real.exp (-(9995 / 10000 : ℝ) * x) + Real.exp (-187 * (x / 2)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x) ∧
      (∀ m : ℝ, x / 200 ≤ m →
        R_mv ≤ Real.exp (2 * ((2 - lam) / 1000) * m) ∧
        32 * R_mv * (C_B_eff * (2 + (C_B_eff * (2 * m + 2 * C_B_eff)) ^ (5 / 4 : ℝ)) ^ C_B_eff) ^ 2 <
          Real.exp (4 * ((2 - lam) / 1000) * m) ∧
        (max (4 * Real.sqrt 2 * C_tr_out) C_tr_out + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_out) C_tr_out + 1) *
          Real.exp (-(m / 2)) ≤ 1 ∧
        2 + C_adj_out * Real.log (2 + m) ≤ m / 2) ∧
      (∀ m : ℝ, x / 6 ≤ m →
        (1 : ℝ) ≤ Real.exp (2 * ((2 - lam) / 1000) * m) ∧
        32 * 1 * (C_B_eff * (2 + (C_B_eff * (12 * m + 2 * C_B_eff)) ^ (5 / 4 : ℝ)) ^ C_B_eff) ^ 2 <
          Real.exp (4 * ((2 - lam) / 1000) * m) ∧
        (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
          Real.exp (-(m / 2)) ≤ 1 ∧
        2 + C_adj_in * Real.log (2 + m) ≤ m / 2) ∧
      Real.sqrt 2 * (Real.exp (-(95 / 10000 : ℝ) * x) *
          ((max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + x / 6) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) + 2) ^ 2 +
        (4 * Real.exp (x / 100 + C_B_eff)) * Real.exp (-(199 / 100 : ℝ) * x + C_B_eff + (K_sh : ℝ) * Real.log (4 * (C_B_eff * (2 + (K_sh : ℝ)) ^ C_B_eff))) *
          ((max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + x / 6) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) + 2) +
        (1 + Real.exp (-(95 / 10000 : ℝ) * x) *
          ((max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + x / 6) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) + 2) ^ 2) *
          Real.exp (-(99 / 100 : ℝ) * x + C_B_eff + (K_sh : ℝ) * Real.log (4 * (C_B_eff * (2 + (K_sh : ℝ)) ^ C_B_eff))) *
          Real.exp (-150 * (x / 2))) ≤ Real.exp (-(93 / 10000 : ℝ) * x))
    (hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀)
    (hper_cyl : ∀ i : Bool, ∀ x0 w0 : ℝ, |h_mult k * w0| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x0 + 1 : ℝ) : ℂ), (w0 : ℂ)) =
          ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1 + 1, (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2)))
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    (hsb_gc : ∀ z ∈ F.goodCarrier k,
      let s := (F.sec k).action (h_mult k) z; let s' := (F.sec k).action (h_mult k) ((F.sec k).returnMap z)
      s ≠ 0 ∧ s' ≠ 0 ∧ (F.sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹))
    (hback_deep : ∀ z₀ ∈ F.goodCarrier k, ∀ z₀' ∈ F.goodCarrier k,
      let z₁ := (F.sec k).returnMap z₀; let z₁' := (F.sec k).returnMap z₀'; let Bz := (F.sec k).stepBound z₀
      (F.sec k).sheet z₁' = (F.sec k).sheet z₁ → ∀ (m₁ : ℤ) (du' dv' : ℝ),
        F.phaseLift k z₁' + (m₁ : ℝ) = F.phaseLift k z₁ + du' → (F.sec k).energy z₁' = (F.sec k).energy z₁ + dv' →
        du' ^ 2 + dv' ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 →
        ∃ ζ : ℂ × ℂ, ζ.1.im = 0 ∧ ζ.2.im = 0 ∧ ζ.1.re ^ 2 + ζ.2.re ^ 2 < Bz⁻¹ ^ 2 ∧
          centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)) ∧ (F.sec k).sheet z₀' = (F.sec k).sheet z₀ ∧
          (F.sec k).energy z₀' = (F.sec k).energy z₀ + ζ.2.re ∧ ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re)
    (hgerm_gc : ∀ z ∈ F.goodCarrier k,
      let Bz := (F.sec k).stepBound z; let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧ 2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ, F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ, let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z; let dv := (F.sec k).energy z' - (F.sec k).energy z
        du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
        ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r)
    (hfd_zero_rc : ∀ t : ℤ, ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F k (orb' t)) (0, 0) w = matAppComplex ((F.sec k).returnDeriv (orb' t)) w)
    (hcons : IsConsistentSectionOrbit F k orb h e) (hcons' : IsConsistentSectionOrbit F k orb' h' e')
    (hdot_pos : 0 ≤ dot2 (e' 0) (e 0))
    (hord_out : if goNeg_out then a < J else J < a) (hord_in : if goNeg_in then 0 < J else J < 0)
    (hord_anc : (o_other < 0 ∧ 0 < J ∧ J < o ∧ a ∈ Set.Icc J o) ∨ (o < J ∧ J < 0 ∧ 0 < o_other ∧ a ∈ Set.Icc o J))
    (hha_bd : |h a + (99 / 100 : ℝ) * x| ≤ C_B_eff)
    (hh'_a_le : h' a ≤ -(99 / 100 : ℝ) * x + C_B_eff + (K_sh : ℝ) * Real.log (4 * (C_B_eff * (2 + (K_sh : ℝ)) ^ C_B_eff)))
    (hsb_anc : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ C_B_eff * (2 + min ((t - o).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ C_B_eff)
    (hend_anc : ∀ t : ℤ, min o o_other ≤ t → t ≤ max o o_other →
      (min ((t - o).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B_eff - C_B_eff ≤ x + h t)
    (hsh_anc : ∀ t : ℤ, min (min 0 J) o ≤ t → t ≤ max (max 0 J) o →
      ∀ s : ℤ, min J t ≤ s → s ≤ max J t → x + h t ≤ lam * (x + h s) + C_B_eff)
    (hsh_J : (F.sec k).sheet (orb J) = (F.sec k).sheet (orb' J))
    (hbranch : if isP then
      ∃ m_turn : ℤ,
        (F.phaseLift k (orb' J) + (m_turn : ℝ) - F.phaseLift k (orb J),
          (F.sec k).energy (orb' J) - (F.sec k).energy (orb J)) =
          (Real.exp (-(h J) - x) * param / det2 (e J) v) • v
      else
      ((oP' < 0 ∧ 0 < J ∧ J < oQ') ∨ (oQ' < J ∧ J < 0 ∧ 0 < oP')) ∧
      |(oQ' - o : ℤ)| ≤ (K_sh : ℤ) ∧
      J ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0) ∧
      a ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0) ∧
      (0 : ℤ) ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0) ∧
      (∀ i ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0),
        ∀ j ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0),
          eucOpNorm (transferMat (F.sec k).returnDeriv orb' i j) ≤ Real.exp (8 * D)) ∧
      (∀ s : ℤ, min o 0 ≤ s → s ≤ max o 0 → h s + x ≤ 4 * D + C_B_eff) ∧
      (∀ s : ℤ, min oQ' 0 ≤ s → s ≤ max oQ' 0 → h' s + x ≤ 4 * D + C_B_eff) ∧
      (∀ t : ℤ, (F.sec k).stepBound (orb' t) ≤ C_B_eff * (2 + min ((t - oP').natAbs : ℝ) ((t - oQ').natAbs : ℝ)) ^ C_B_eff) ∧
      (∀ s : ℤ, min oP' oQ' ≤ s → s ≤ max oP' oQ' →
        (min ((s - oP').natAbs : ℝ) ((s - oQ').natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B_eff - C_B_eff ≤ h' s + x) ∧
      HasScaleTransferDisks F k orb' oQ' W_const C_B_eff ∧
      ∃ m_turn : ℤ,
        norm2 ((F.phaseLift k (orb' J) + (m_turn : ℝ) - F.phaseLift k (orb J),
          (F.sec k).energy (orb' J) - (F.sec k).energy (orb J)) -
          (Real.exp (-(h J) - x) * param / det2 (e J) v) • v) ≤ C_B_eff * Real.exp (-196 * D))
    (out_out : DeepArmMotionOutput F k orb (fun t => h t + x) J goNeg_out
      (J - o).natAbs (J - a).natAbs v (det2 (e J) v) ((2 - lam) / 1000) C_tr_out C_adj_out M_cut_out)
    (s_a : Fin (out_out.numBlocks + 1))
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v (det2 (e J) v) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in)
    (L_aJ L_Jz : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (U_az : ℂ → ℂ)
    (hsa_eq : (if goNeg_out then J - (out_out.idx s_a : ℤ) else J + (out_out.idx s_a : ℤ)) = a)
    (hlast_in : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs)
    (hEq12_U : ‖(Real.exp (-2 * x) : ℂ) * U_az (param : ℂ)‖ ≤ Real.exp (-(95 / 10000 : ℝ) * x))
    (hreal_p : (eucCompC (deriv (out_out.u_arm a) (param : ℂ))).1.im = 0 ∧
      (eucCompC (deriv (out_out.u_arm a) (param : ℂ))).2.im = 0 ∧ (U_az (param : ℂ)).im = 0)
    (hg_p :
      let Y := deriv (out_out.u_arm a); let D_0 := fun s => eucCompC (Y s)
      let Z_in := fun s => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)
      let B_z := fun s => (Real.exp x : ℂ) • deriv Z_in s
      let T_az := fun s => (L_Jz s).comp (L_aJ s)
      T_az (param : ℂ) (Y (param : ℂ)) = deriv Z_in (param : ℂ) ∧
      Step3.det2C (D_0 (param : ℂ)) (Y (param : ℂ)) = 1 ∧
      Step3.det2C (T_az (param : ℂ) (1, 0)) (T_az (param : ℂ) (0, 1)) = 1 ∧
      (Real.exp (-x) : ℂ) • T_az (param : ℂ) (D_0 (param : ℂ)) =
        ((Step3.det2C (ofReal2 (e 0)) (B_z (param : ℂ)))⁻¹ • ofReal2 (e 0)) +
        (((Real.exp (-2 * x) : ℂ) * U_az (param : ℂ)) • B_z (param : ℂ)) ∧
      norm2C (D_0 (param : ℂ)) ≤ 4 * Real.exp (x / 100 + C_D0) ∧
      (if goNeg_out then
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
          (out_out.u_arm (a + (s : ℤ)) (param : ℂ))) (J - a).toNat = L_aJ (param : ℂ)
      else
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_out.u_arm (J + (s : ℤ)) (param : ℂ))) (a - J).toNat).comp (L_aJ (param : ℂ)) =
            ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
      (if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)))) J.toNat).comp (L_Jz (param : ℂ)) =
            ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz (param : ℂ) = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_in.u_arm (J + (s : ℤ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)))) (-J).toNat)) :
    let Z_in := fun s => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)
    let T_az := fun s => (L_Jz s).comp (L_aJ s)
    (F.sec k).sheet (orb' 0) = (F.sec k).sheet (orb 0) ∧
    (∃ m_z : ℤ,
      norm2 ((F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
        (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) -
        ((Z_in (param : ℂ)).1.re, (Z_in (param : ℂ)).2.re)) ≤ (if isP then 0 else Real.exp (-187 * D)) ∧
      norm2 (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
        (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x)) ∧
    (∃ M_T : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ w : ℂ × ℂ, T_az (param : ℂ) w = matAppComplex M_T w) ∧
      eucOpNorm (M_T - transferMat (F.sec k).returnDeriv orb' a 0) ≤ (if isP then 0 else Real.exp (-150 * D))) ∧
    norm2 (e' 0 - e 0) ≤ Real.exp (-(93 / 10000 : ℝ) * x) := by
  have hx1 : 1 ≤ x := by linarith only [hx_b.1, hCBeff1]
  have hx_pos : 0 < x := by linarith only [hx1]
  have hκ_pos : 0 < (2 - lam) / 1000 := by linarith only [hlam2]
  have hZB := valley_Z_in_and_B_z_bounds out_in hlam1 hlam2 hCtr_i hx1 hcons hord_in hlast_in
    (hparam.trans hx_b.2.1)
  have hZ_norm_le : norm2 ((out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).1.re,
      (out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).2.re) ≤ Real.exp (-(9995 / 10000 : ℝ) * x) := by
    rw [← norm2C_eq_norm2_re hZB.2.1 hZB.2.2.1]
    have hnn : 0 ≤ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + x / 6) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
        Real.exp (-x) := by
      have : 0 ≤ max (4 * Real.sqrt 2 * C_tr_in) C_tr_in := le_trans hCtr_i (le_max_right _ _)
      have : 0 ≤ 2 + x / 6 := by linarith only [hx_pos]
      positivity
    have h2 := mul_le_mul_of_nonneg_left hparam hnn
    exact (hZB.1.trans (by linarith only [h2])).trans hx_b.2.2.1
  have hu0_eq : (if goNeg_in then J - (out_in.idx (Fin.last out_in.numBlocks) : ℤ)
      else J + (out_in.idx (Fin.last out_in.numBlocks) : ℤ)) = 0 := by
    rw [hlast_in]
    rcases Bool.eq_false_or_eq_true goNeg_in with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hord_in ⊢ <;> omega
  have hgo_sign : (o < 0 → goNeg_out = true ∧ goNeg_in = false) ∧ (0 < o → goNeg_out = false ∧ goNeg_in = true) := by
    constructor <;> intro ho <;> rcases hord_anc with ⟨h1, h2, h3, ha1, ha2⟩ | ⟨h1, h2, h3, ha1, ha2⟩
    · omega
    · rcases Bool.eq_false_or_eq_true goNeg_out with hg1 | hg1 <;> rcases Bool.eq_false_or_eq_true goNeg_in with hg2 | hg2 <;>
        simp only [hg1, hg2, Bool.false_eq_true, ↓reduceIte] at hord_out hord_in
      · omega
      · exact ⟨hg1, hg2⟩
      · omega
      · omega
    · rcases Bool.eq_false_or_eq_true goNeg_out with hg1 | hg1 <;> rcases Bool.eq_false_or_eq_true goNeg_in with hg2 | hg2 <;>
        simp only [hg1, hg2, Bool.false_eq_true, ↓reduceIte] at hord_out hord_in
      · omega
      · omega
      · exact ⟨hg1, hg2⟩
      · omega
    · omega
  have hu_out_real : ∀ i ∈ Set.Icc (min J a) (max J a),
      (out_out.u_arm i (param : ℂ)).1.im = 0 ∧ (out_out.u_arm i (param : ℂ)).2.im = 0 := fun i hi => by
    simp only [Set.mem_Icc] at hi
    by_cases heq : i = a
    · rw [heq]
      have hbb := out_out.boundary_bounds s_a; rw [hsa_eq] at hbb
      have hma : x / 200 ≤ h a + x := by linarith only [(abs_le.mp hha_bd).1, hx_b.1, hCBeff1]
      exact hbb.2.2.1 param (hparam.trans_lt ((hx_b.2.2.2.2.1 (h a + x) hma).1.trans_lt
        (Real.exp_lt_exp.mpr (by nlinarith only [hκ_pos, hma, hx_pos]))))
    · have hm_lt : (if goNeg_out then (J - i).toNat else (i - J).toNat) < out_out.idx s_a := by
        rcases Bool.eq_false_or_eq_true goNeg_out with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hsa_eq hord_out hi ⊢ <;> omega
      obtain ⟨r', hr'lt, hr'1, hr'2⟩ := exists_block_covering_idx out_out.idx_zero out_out.idx_strictMono s_a hm_lt
      have hmr : x / 200 ≤ h (if goNeg_out then J - (out_out.idx r'.castSucc : ℤ) else J + (out_out.idx r'.castSucc : ℤ)) + x := by
        have hmin := out_out.boundary_running_min s_a (out_out.idx r'.castSucc) (out_out.idx_strictMono.monotone (Fin.le_of_lt hr'lt))
        rw [hsa_eq] at hmin; linarith only [hmin, (abs_le.mp hha_bd).1, hx_b.1, hCBeff1]
      have hi_blk : i ∈ Finset.Icc (min (if goNeg_out then J - (out_out.idx r'.castSucc : ℤ) else J + (out_out.idx r'.castSucc : ℤ))
          (if goNeg_out then J - (out_out.idx r'.succ : ℤ) else J + (out_out.idx r'.succ : ℤ)))
          (max (if goNeg_out then J - (out_out.idx r'.castSucc : ℤ) else J + (out_out.idx r'.castSucc : ℤ))
          (if goNeg_out then J - (out_out.idx r'.succ : ℤ) else J + (out_out.idx r'.succ : ℤ))) := by
        rw [Finset.mem_Icc]
        rcases Bool.eq_false_or_eq_true goNeg_out with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hi hord_out hr'1 hr'2 ⊢ <;> omega
      exact ((out_out.block_bounds r').1 i hi_blk).2.2.1 param (hparam.trans_lt ((hx_b.2.2.2.2.1 _ hmr).1.trans_lt
        (Real.exp_lt_exp.mpr (by nlinarith only [hκ_pos, hmr, hx_pos]))))
  have hw_eq : (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ) = ((Real.exp (-(5 / 6 : ℝ) * x) * param : ℝ) : ℂ) := by push_cast; rfl
  have hw_abs : |Real.exp (-(5 / 6 : ℝ) * x) * param| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(5 / 6 : ℝ) * x) * |param| ≤ Real.exp (-(5 / 6 : ℝ) * x) * Real.exp ((5 / 6 : ℝ) * x) :=
          mul_le_mul_of_nonneg_left (hparam.trans hx_b.2.1) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show -(5 / 6 : ℝ) * x + (5 / 6 : ℝ) * x = 0 by ring, Real.exp_zero]
  have hu_in_real : ∀ i ∈ Set.Icc (min J 0) (max J 0),
      (out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).1.im = 0 ∧
      (out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).2.im = 0 := fun i hi => by
    simp only [Set.mem_Icc] at hi; rw [hw_eq]
    by_cases heq : i = 0
    · rw [heq, ← hw_eq]; exact ⟨hZB.2.1, hZB.2.2.1⟩
    · have hm_lt : (if goNeg_in then (J - i).toNat else (i - J).toNat) < out_in.idx (Fin.last out_in.numBlocks) := by
        rw [hlast_in]
        rcases Bool.eq_false_or_eq_true goNeg_in with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hord_in hi ⊢ <;> omega
      obtain ⟨r', _, hr'1, hr'2⟩ := exists_block_covering_idx out_in.idx_zero out_in.idx_strictMono (Fin.last out_in.numBlocks) hm_lt
      have hmr : x / 6 ≤ h (if goNeg_in then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ)) + x / 6 := by
        have hmin := out_in.boundary_running_min (Fin.last out_in.numBlocks) (out_in.idx r'.castSucc) (out_in.idx_strictMono.monotone (Fin.le_last _))
        rw [hu0_eq, hcons.1, zero_add] at hmin; exact hmin
      have hi_blk : i ∈ Finset.Icc (min (if goNeg_in then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))
          (if goNeg_in then J - (out_in.idx r'.succ : ℤ) else J + (out_in.idx r'.succ : ℤ)))
          (max (if goNeg_in then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))
          (if goNeg_in then J - (out_in.idx r'.succ : ℤ) else J + (out_in.idx r'.succ : ℤ))) := by
        rw [Finset.mem_Icc]
        rcases Bool.eq_false_or_eq_true goNeg_in with hg | hg <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hi hord_in hr'1 hr'2 ⊢ <;> omega
      exact ((out_in.block_bounds r').1 i hi_blk).2.2.1 _ (hw_abs.trans_lt (Real.one_lt_exp_iff.mpr (by nlinarith only [hκ_pos, hmr, hx_pos])))
  have hout_q := deep_arm_u_small_quarter (o₁ := o) (o₂ := o_other) (x := x) (m_min := x / 200)
    (K_m := 2) (R_z := R_mv) (C_B := C_B_eff) out_out s_a hlam1 hlam2 hCtr_o hCBeff1
    (by linarith only [hx_pos]) (by norm_num) hRmv1
    (by rw [hsa_eq]; linarith only [(abs_le.mp hha_bd).1, hx_b.1, hCBeff1])
    (by rw [hsa_eq]; rcases hord_anc with ⟨h1, h2, h3, ha1, ha2⟩ | ⟨h1, h2, h3, ha1, ha2⟩ <;> omega)
    hsb_anc hend_anc
    (fun r' hr'lt t ht => by
      simp only [Finset.mem_Icc] at ht
      have hle1 := out_out.idx_strictMono.monotone (Fin.castSucc_le_succ r')
      have hle2 : out_out.idx r'.succ ≤ out_out.idx s_a := out_out.idx_strictMono.monotone (Nat.succ_le_of_lt hr'lt)
      have h1 : x + h t ≤ lam * (x + h (if goNeg_out then J - (out_out.idx r'.castSucc : ℤ) else J + (out_out.idx r'.castSucc : ℤ))) + C_B_eff := by
        rcases hord_anc with ⟨h1, h2, h3, ha1, ha2⟩ | ⟨h1, h2, h3, ha1, ha2⟩
        · have hgo := (hgo_sign.2 (by omega)).1
          simp only [hgo, Bool.false_eq_true, ↓reduceIte] at ht hsa_eq ⊢
          exact hsh_anc t (by omega) (by omega) _ (by omega) (by omega)
        · have hgo := (hgo_sign.1 (by omega)).1
          simp only [hgo, ↓reduceIte] at ht hsa_eq ⊢
          exact hsh_anc t (by omega) (by omega) _ (by omega) (by omega)
      have hm_nn : 0 ≤ x + h (if goNeg_out then J - (out_out.idx r'.castSucc : ℤ) else J + (out_out.idx r'.castSucc : ℤ)) := by
        have hmin := out_out.boundary_running_min s_a (out_out.idx r'.castSucc) (out_out.idx_strictMono.monotone (Fin.le_of_lt hr'lt))
        rw [hsa_eq] at hmin; linarith only [hmin, (abs_le.mp hha_bd).1, hx_b.1, hCBeff1]
      nlinarith only [h1, hlam2, hm_nn])
    (fun t => (hgerm_gc (orb t) (hcons.2 t).1).2.1) hx_b.2.2.2.2.1 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hparam)
  have hin_q := deep_arm_u_small_quarter (o₁ := o) (o₂ := o_other) (x := x) (m_min := x / 6)
    (K_m := 12) (R_z := 1) (C_B := C_B_eff) (z := ((Real.exp (-(5 / 6 : ℝ) * x) * param : ℝ) : ℂ))
    out_in (Fin.last out_in.numBlocks) hlam1 hlam2 hCtr_i hCBeff1 (by linarith only [hx_pos]) (by norm_num) le_rfl
    (by rw [hu0_eq, hcons.1, zero_add])
    (by rw [hu0_eq]; rcases hord_anc with ⟨h1, h2, h3, _, _⟩ | ⟨h1, h2, h3, _, _⟩ <;> omega)
    hsb_anc hend_anc
    (fun r' _ t ht => by
      simp only [Finset.mem_Icc] at ht
      have hle1 := out_in.idx_strictMono.monotone (Fin.castSucc_le_succ r')
      have hle2 := out_in.idx_le r'.succ
      have h1 : x + h t ≤ lam * (x + h (if goNeg_in then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ))) + C_B_eff := by
        rcases hord_anc with ⟨h1, h2, h3, _, _⟩ | ⟨h1, h2, h3, _, _⟩
        · have hgi := (hgo_sign.2 (by omega)).2
          simp only [hgi, ↓reduceIte] at ht hlast_in ⊢
          exact hsh_anc t (by omega) (by omega) _ (by omega) (by omega)
        · have hgi := (hgo_sign.1 (by omega)).2
          simp only [hgi, Bool.false_eq_true, ↓reduceIte] at ht hlast_in ⊢
          exact hsh_anc t (by omega) (by omega) _ (by omega) (by omega)
      have hm_nn : x / 6 ≤ h (if goNeg_in then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ)) + x / 6 := by
        have hmin := out_in.boundary_running_min (Fin.last out_in.numBlocks) (out_in.idx r'.castSucc) (out_in.idx_strictMono.monotone (Fin.le_last _))
        rw [hu0_eq, hcons.1, zero_add] at hmin; exact hmin
      nlinarith only [h1, hlam2, hm_nn, hx_pos])
    (fun t => (hgerm_gc (orb t) (hcons.2 t).1).2.1) hx_b.2.2.2.2.2.1 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hw_abs)
  have hu_out_J : out_out.u_arm J (param : ℂ) = ofReal2 ((Real.exp (-(h J) - x) * param / det2 (e J) v) • v) := by
    rw [out_out.u_arm_peak (param : ℂ)]
    ext <;> simp [centralVel, transferMat_self, matApp, ofReal2] <;> ring
  have hu_in_J : out_in.u_arm J ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)) =
      ofReal2 ((Real.exp (-(h J) - x) * param / det2 (e J) v) • v) := by
    rw [out_in.u_arm_peak ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))]
    have hex : Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (-(h J + x / 6)) = Real.exp (-(h J) - x) := by
      rw [← Real.exp_add]; congr 1; ring
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, centralVel, transferMat_self, matApp, ofReal2,
      Matrix.one_apply, Fin.zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, add_zero, zero_add, one_mul]
    · calc (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ) * ((Real.exp (-(h J + x / 6)) / det2 (e J) v * v.1 : ℝ) : ℂ)
          = ((Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (-(h J + x / 6)) * param / det2 (e J) v * v.1 : ℝ) : ℂ) := by push_cast; ring
        _ = ((Real.exp (-(h J) - x) * param / det2 (e J) v * v.1 : ℝ) : ℂ) := by rw [hex]
    · calc (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ) * ((Real.exp (-(h J + x / 6)) / det2 (e J) v * v.2 : ℝ) : ℂ)
          = ((Real.exp (-(5 / 6 : ℝ) * x) * Real.exp (-(h J + x / 6)) * param / det2 (e J) v * v.2 : ℝ) : ℂ) := by push_cast; ring
        _ = ((Real.exp (-(h J) - x) * param / det2 (e J) v * v.2 : ℝ) : ℂ) := by rw [hex]
  have hin_q' : ∀ i : ℤ, min J 0 ≤ i → i < max J 0 →
      norm2C (out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      norm2C (out_in.u_arm (i + 1) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      out_in.u_arm (i + 1) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)) =
        centeredSectionLiftStep F k (orb i) (out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))) := fun i hi1 hi2 => by
    have h1 := hin_q i (by rwa [hu0_eq]) (by rwa [hu0_eq])
      (by rw [← hw_eq]; exact hu_in_real i ⟨hi1, hi2.le⟩) (by rw [← hw_eq]; exact hu_in_real (i + 1) ⟨by omega, hi2⟩)
    rwa [← hw_eq] at h1
  have hT_and_pos :
      (F.sec k).sheet (orb' 0) = (F.sec k).sheet (orb 0) ∧
      (∃ m_z : ℤ,
        norm2 ((F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
          (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) -
          ((out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).1.re,
           (out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ))).2.re)) ≤
          (if isP then 0 else Real.exp (-187 * D)) ∧
        norm2 (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
          (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x)) ∧
      ∃ M_T : Matrix (Fin 2) (Fin 2) ℝ,
        (∀ w : ℂ × ℂ, ((L_Jz (param : ℂ)).comp (L_aJ (param : ℂ))) w = matAppComplex M_T w) ∧
        eucOpNorm (M_T - transferMat (F.sec k).returnDeriv orb' a 0) ≤ (if isP then 0 else Real.exp (-150 * D)) := by
    rcases Bool.eq_false_or_eq_true isP with hisP | hisP
    · simp only [hisP, ↓reduceIte] at hbranch ⊢
      exact valley_row_branch_match F (x := x) (v := v) (param := param)
        (u_out := fun i => out_out.u_arm i (param : ℂ))
        (u_in := fun i => out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)))
        (L_aJ := L_aJ (param : ℂ)) (L_Jz := L_Jz (param : ℂ))
        hC hh1 hh2 hh3 hC₁ hx_pos hgc_emb hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc hfd_zero_rc
        hcons hcons' hord_out hord_in hZ_norm_le hu_out_real hu_in_real
        (fun i hi1 hi2 => hout_q i (by rwa [hsa_eq]) (by rwa [hsa_eq]) (hu_out_real i ⟨hi1, hi2.le⟩) (hu_out_real (i + 1) ⟨by omega, hi2⟩))
        hin_q' hu_out_J hu_in_J hsh_J hbranch hg_p.2.2.2.2.2.1 hg_p.2.2.2.2.2.2
    · simp only [hisP, Bool.false_eq_true, ↓reduceIte] at hbranch ⊢
      rcases hbranch with ⟨hord_Q, hoQ_diff, hJ_I, ha_I, h0_I, hQ_tr, hH_anc_hi, hH'_hi, hsb_rc, hend'_x, hdisk_eff, hdisp_Q⟩
      exact valley_col_branch_match F (x := x) (D := D) (C_B_eff := C_B_eff) (K_sh := K_sh)
        (o := o) (o_other := o_other) (oP' := oP') (oQ' := oQ') (v := v) (param := param)
        (u_out := fun i => out_out.u_arm i (param : ℂ))
        (u_in := fun i => out_in.u_arm i ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * (param : ℂ)))
        (L_aJ := L_aJ (param : ℂ)) (L_Jz := L_Jz (param : ℂ))
        hC hh1 hh2 hh3 hC₁ hCBeff1 hD20 hD_ge_halfx hgc_emb hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc
        hcons hcons' hord_out hord_in
        (by rcases hord_anc with ⟨h1, h2, h3, _, _⟩ | ⟨h1, h2, h3, _, _⟩; exact Or.inl (by omega); exact Or.inr (by omega))
        hord_Q hoQ_diff hJ_I ha_I h0_I hQ_tr hH_anc_hi hH'_hi hsb_anc hsb_rc hend_anc hend'_x
        hW1 hdisk_eff hD_5D hD_910 hK_W hD_4CB hD_196 hD_inv hD_150 hD_187 hx_b.2.2.2.1 hZ_norm_le
        hu_out_real hu_in_real
        (fun i hi1 hi2 => hout_q i (by rwa [hsa_eq]) (by rwa [hsa_eq]) (hu_out_real i ⟨hi1, hi2.le⟩) (hu_out_real (i + 1) ⟨by omega, hi2⟩))
        hin_q' hu_out_J hu_in_J hsh_J hdisp_Q hg_p.2.2.2.2.2.1 hg_p.2.2.2.2.2.2
  obtain ⟨hsh_0, hpos_0, M_T, hMT_eq, hMT_err⟩ := hT_and_pos
  refine ⟨hsh_0, hpos_0, ⟨M_T, hMT_eq, hMT_err⟩, ?_⟩
  have hY_im : (deriv (out_out.u_arm a) (param : ℂ)).1.im = 0 ∧ (deriv (out_out.u_arm a) (param : ℂ)).2.im = 0 := by
    have hbb := out_out.boundary_bounds s_a; rw [hsa_eq] at hbb
    have hma : x / 200 ≤ h a + x := by linarith only [(abs_le.mp hha_bd).1, hx_b.1, hCBeff1]
    have hrad : |param| < Real.exp (8 * ((2 - lam) / 1000) * (h a + x)) :=
      hparam.trans_lt ((hx_b.2.2.2.2.1 (h a + x) hma).1.trans_lt
        (Real.exp_lt_exp.mpr (by nlinarith only [hκ_pos, hma, hx_pos])))
    have hp_b : (param : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) * (h a + x))) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hrad
    have hda_c : HasDerivAt (out_out.u_arm a) (deriv (out_out.u_arm a) (param : ℂ)) (param : ℂ) :=
      (hbb.2.1.differentiableAt (isOpen_ball.mem_nhds hp_b)).hasDerivAt
    have hda_r : HasDerivAt (fun s : ℝ => out_out.u_arm a (s : ℂ)) (deriv (out_out.u_arm a) (param : ℂ)) param := by
      have h1 := (hda_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt param
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt param (hasDerivAt_id param))
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using h1
    have hmem_ev : ∀ᶠ s : ℝ in 𝓝 param, |s| < Real.exp (8 * ((2 - lam) / 1000) * (h a + x)) :=
      continuous_abs.continuousAt.eventually (Iio_mem_nhds hrad)
    refine ⟨?_, ?_⟩
    · have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt param ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt param hda_r)
      exact (by simpa [Function.comp_def] using hd : HasDerivAt _ _ param).unique
        ((hasDerivAt_const param (0 : ℝ)).congr_of_eventuallyEq (hmem_ev.mono fun s hs => (hbb.2.2.1 s hs).1))
    · have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt param ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt param hda_r)
      exact (by simpa [Function.comp_def] using hd : HasDerivAt _ _ param).unique
        ((hasDerivAt_const param (0 : ℝ)).congr_of_eventuallyEq (hmem_ev.mono fun s hs => (hbb.2.2.1 s hs).2))
  have hTtrue : matApp (transferMat (F.sec k).returnDeriv orb' a 0) (e' a) = Real.exp (-(h' a)) • e' 0 := by
    have h1 := transferMat_e_eq hcons' a 0; rwa [hcons'.1, zero_sub] at h1
  have hδT_le : eucOpNorm (M_T - transferMat (F.sec k).returnDeriv orb' a 0) ≤ Real.exp (-150 * (x / 2)) :=
    hMT_err.trans (by
      rcases Bool.eq_false_or_eq_true isP with hisP | hisP <;> simp only [hisP, Bool.false_eq_true, ↓reduceIte]
      · exact (Real.exp_pos _).le
      · exact Real.exp_le_exp.mpr (by linarith only [hD_ge_halfx]))
  exact valley_dir_conclude (hcons'.2 a).2.2.2.2.1 (hcons'.2 0).2.2.2.2.1 (hcons.2 0).2.2.2.2.1 hdot_pos hTtrue
    hY_im ⟨hreal_p.1, hreal_p.2.1⟩ ⟨hZB.2.2.2.1, hZB.2.2.2.2.1⟩ hreal_p.2.2 rfl
    (by rw [← hMT_eq]; exact hg_p.1) hg_p.2.1 (by rw [← hMT_eq (1, 0), ← hMT_eq (0, 1)]; exact hg_p.2.2.1)
    (by rw [← hMT_eq]; exact hg_p.2.2.2.1)
    (hg_p.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hCD0_le])) (by norm_num)))
    hEq12_U hZB.2.2.2.2.2 hh'_a_le hδT_le hx_b.2.2.2.2.2.2

/-! ## 2. Row/Column Valley Match at Anchor & All-Entries Comparison (`R21` L148) -/

/-- Pointwise row/column valley-match property at index `n` for any `u_poly = 0` witness at
anchor `(r₀, c₀)` (`(r, 0)` when `isP = true`, `(0, c)` when `isP = false`). -/
def RowColValleyMatchAt {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (ω : T.Ω) (r c : ℕ) (isP : Bool)
    (C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_D0 : ℝ) (n : ℕ) : Prop :=
  let r₀ : ℕ := if isP then r else 0
  let c₀ : ℕ := if isP then 0 else c
  let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
  let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
  let k := ks (T.sub n); let x := T.x_off n ω; let D := T.D_band n ω
  let orb := T.mainOrb n r₀ c₀ ω; let h := T.mainH n r₀ c₀ ω; let e := T.mainVec n r₀ c₀ ω
  let orb' := T.mainOrb n r c ω; let e' := T.mainVec n r c ω
  let J := if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω
  let a := if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω
  let o := if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω
  let v := if isP then T.axisP n ω else T.axisQ n ω
  let d_J := det2 (e J) v
  let param : ℝ := if isP then T.t_move n r c ω else T.s_move n r c ω
  ∀ (out_out : DeepArmMotionOutput F k orb (fun t => h t + x) J goNeg_out
      (J - o).natAbs (J - a).natAbs v d_J ((2 - T.lam) / 1000) C_tr_out C_adj_out M_cut_out)
    (s_a : Fin (out_out.numBlocks + 1))
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v d_J ((2 - T.lam) / 1000) C_tr_in C_adj_in M_cut_in)
    (L_aJ L_Jz : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (U_az : ℂ → ℂ),
    let Y := deriv (out_out.u_arm a); let D_0 := fun s => eucCompC (Y s)
    let Z_in := fun s => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * s)
    let B_z := fun s => (Real.exp x : ℂ) • deriv Z_in s
    let T_az := fun s => (L_Jz s).comp (L_aJ s)
    (if goNeg_out then J - (out_out.idx s_a : ℤ) else J + (out_out.idx s_a : ℤ)) = a →
    out_in.idx (Fin.last out_in.numBlocks) = J.natAbs →
    (∀ y : ℝ, |y| < Real.exp (2 * deg.c_disk * x) →
      (D_0 y).1.im = 0 ∧ (D_0 y).2.im = 0 ∧ (U_az y).im = 0) →
    (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * deg.c_disk * x)),
      T_az t (Y t) = deriv Z_in t ∧
      Step3.det2C (D_0 t) (Y t) = 1 ∧
      Step3.det2C (T_az t (1, 0)) (T_az t (0, 1)) = 1 ∧
      (Real.exp (-x) : ℂ) • T_az t (D_0 t) =
        ((Step3.det2C (ofReal2 (e 0)) (B_z t))⁻¹ • ofReal2 (e 0)) +
        (((Real.exp (-2 * x) : ℂ) * U_az t) • B_z t) ∧
      norm2C (D_0 t) ≤ 4 * Real.exp (x / 100 + C_D0) ∧
      (if goNeg_out then
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
          (out_out.u_arm (a + (s : ℤ)) t)) (J - a).toNat = L_aJ t
      else
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_out.u_arm (J + (s : ℤ)) t)) (a - J).toNat).comp (L_aJ t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
      (if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) J.toNat).comp (L_Jz t) =
            ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz t = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_in.u_arm (J + (s : ℤ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) (-J).toNat)) →
    (F.sec k).sheet (orb' 0) = (F.sec k).sheet (orb 0) ∧
    (∃ m_z : ℤ,
      norm2 ((F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
        (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) -
        ((Z_in (param : ℂ)).1.re, (Z_in (param : ℂ)).2.re)) ≤
        (if isP then 0 else Real.exp (-187 * D)) ∧
      norm2 (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
        (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x)) ∧
    (∃ M_T : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ w : ℂ × ℂ, T_az (param : ℂ) w = matAppComplex M_T w) ∧
      eucOpNorm (M_T - transferMat (F.sec k).returnDeriv orb' a 0) ≤
        (if isP then 0 else Real.exp (-150 * D))) ∧
    norm2 (e' 0 - e 0) ≤ Real.exp (-(93 / 10000 : ℝ) * x)

theorem row_col_valley_match_at_anchor {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool)
    (C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_D0 : ℝ)
    (hCtr_o : 0 ≤ C_tr_out) (hCtr_i : 0 ≤ C_tr_in) :
    ∀ᶠ n in atTop,
      RowColValleyMatchAt T deg ω r c isP C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_D0 n := by
  let r₀ : ℕ := if isP then r else 0
  let c₀ : ℕ := if isP then 0 else c
  let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
  let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
  have hr₀ : r₀ ≤ M_idx := by dsimp [r₀]; cases isP <;> [exact Nat.zero_le _; exact hr]
  have hc₀ : c₀ ≤ M_idx := by dsimp [c₀]; cases isP <;> [exact hc; exact Nat.zero_le _]
  obtain ⟨C_B, _, n₀, hCB1, _, hlaw⟩ := hω.array_laws
  let R_mv : ℝ := (if isP then (if c = 0 then 0 else |T.t_pos (c - 1) ω|)
      else (if r = 0 then 0 else |T.s_pos (r - 1) ω|)) + 1
  have hRmv1 : 1 ≤ R_mv := by dsimp [R_mv]; split_ifs <;> linarith [abs_nonneg (T.t_pos (c - 1) ω), abs_nonneg (T.s_pos (r - 1) ω)]
  have hparam_ev : ∀ᶠ n in atTop, |(if isP then T.t_move n r c ω else T.s_move n r c ω)| ≤ R_mv := by
    have hmoves := hω.moves r hr c hc
    cases isP
    · by_cases hr0 : r = 0
      · subst hr0; filter_upwards [eventually_ge_atTop n₀] with n hn
        simp only [Bool.false_eq_true, ↓reduceIte, R_mv, (hlaw n hn).s_zero c hc, abs_zero]; norm_num
      · have hlim := hmoves.1 (Nat.pos_of_ne_zero hr0)
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
        rw [Real.dist_eq] at hn; simp only [Bool.false_eq_true, ↓reduceIte, R_mv, hr0]
        have := abs_sub_abs_le_abs_sub (T.s_move n r c ω) (T.s_pos (r - 1) ω); linarith
    · by_cases hc0 : c = 0
      · subst hc0; filter_upwards [eventually_ge_atTop n₀] with n hn
        simp only [↓reduceIte, R_mv, (hlaw n hn).t_zero r hr, abs_zero]; norm_num
      · have hlim := hmoves.2.1 (Nat.pos_of_ne_zero hc0)
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
        rw [Real.dist_eq] at hn; simp only [↓reduceIte, R_mv, hc0]
        have := abs_sub_abs_le_abs_sub (T.t_move n r c ω) (T.t_pos (c - 1) ω); linarith
  have hrad_ev : ∀ᶠ n in atTop, R_mv < Real.exp (2 * deg.c_disk * T.x_off n ω) :=
    ((Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop (by linarith [deg.hc_pos])).comp
      (goodOmega_x_off_top hω).1)).eventually (eventually_gt_atTop R_mv))
  have heq12_ev := eq12_full_sequence_for_any_witness hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le hr₀ hc₀ isP
    R_mv C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in
  obtain ⟨C_B_col, _, hcol_ev⟩ := col_shortOuter_and_peak_perturbation T hω hr hc
  have hks_sub_pos : ∀ n, 0 < ks (T.sub n) := fun n => hks_pos (T.sub n)
  have hks_sub_lim0 : Tendsto (fun n => ks (T.sub n)) atTop (𝓝 0) := hks_lim.comp T.strictMono_sub.tendsto_atTop
  have hks_sub_lim : Tendsto (fun n => ks (T.sub n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_sub_lim0 (Eventually.of_forall hks_sub_pos)
  have hDp_sub : Tendsto (fun n => normSlope d_plus b (ks (T.sub n))) atTop (𝓝 D_plus) := hDp.comp T.strictMono_sub.tendsto_atTop
  have hDm_sub : Tendsto (fun n => normSlope d_minus b (ks (T.sub n))) atTop (𝓝 D_minus) := hDm.comp T.strictMono_sub.tendsto_atTop
  obtain ⟨M₀, _, hfc_ev⟩ := F.flat_chart
  obtain ⟨C₁, _, hC₁, _, hsb_ev⟩ := F.stepBound_tail
  obtain ⟨_, _, _, _, _, hgerm_ev⟩ := F.analytic_germs
  have hback_ev := real_orbit_step_backward hSplit hC F hks_sub_pos hks_sub_lim0 hDp_sub hDm_sub
  have hh_zero : Tendsto (fun n => h_mult (ks (T.sub n))) atTop (𝓝 0) := (h_mult_tendsto_zero hSplit).comp hks_sub_lim
  have hh_ev : ∀ᶠ n in atTop,
      0 < h_mult (ks (T.sub n)) ∧ h_mult (ks (T.sub n)) < 1 ∧ (M₀ + 2) * h_mult (ks (T.sub n)) < C / 4 := by
    have hM_lt := (hh_zero.const_mul (max (M₀ + 2) 1)).eventually
      (gt_mem_nhds (by rw [mul_zero]; positivity : max (M₀ + 2) 1 * (0 : ℝ) < C / 4))
    filter_upwards [hks_sub_lim.eventually hSplit.pos_h, hh_zero.eventually (gt_mem_nhds zero_lt_one), hM_lt] with n hp h1 hm
    exact ⟨hp, h1, (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le).trans_lt hm⟩
  let C_B_eff := max (max C_B C_B_col + 1) (C_D0 + 1)
  have hCBeff1 : 1 ≤ C_B_eff := by
    have h1 := le_max_left C_B C_B_col; have h2 := le_max_left (max C_B C_B_col + 1) (C_D0 + 1)
    linarith only [hCB1, h1, h2]
  let K_sh : ℕ := ⌈C_B_eff⌉₊
  obtain ⟨hD_th, hx_th⟩ := row_col_thresholds (lam := T.lam) (C_B := C_B_eff)
    (C_tr_out := C_tr_out) (C_adj_out := C_adj_out) (C_tr_in := C_tr_in) (C_adj_in := C_adj_in)
    (R_mv := R_mv) K_sh T.lam_ge_one T.lam_lt_two hCBeff1 hCtr_o hCtr_i hRmv1
  filter_upwards [eventually_ge_atTop n₀, hparam_ev, hrad_ev, heq12_ev, hcol_ev,
    hks_sub_lim.eventually hfc_ev, hks_sub_lim.eventually hsb_ev, hks_sub_lim.eventually hgerm_ev,
    hback_ev, hh_ev, hω.D_top.eventually hD_th, (goodOmega_x_off_top hω).1.eventually hx_th] with
    n hn hparam hrad_n heq12 hcol hfc hsb_m hgerm_m hback_deep hh hD_b hx_b
  have hL := hlaw n hn
  have hCB1_le : C_B + 1 ≤ C_B_eff := by
    have h1 := le_max_left C_B C_B_col; have h2 := le_max_left (max C_B C_B_col + 1) (C_D0 + 1)
    linarith only [h1, h2]
  have hCB_le : C_B ≤ C_B_eff := by linarith only [hCB1_le]
  have hCD0_le : C_D0 ≤ C_B_eff := le_trans (by linarith) (le_max_right _ _)
  have hD_ge_halfx : T.x_off n ω / 2 ≤ T.D_band n ω := by
    have hb2 : T.b_edge n ω < 2 * T.D_band n ω := hL.edge_upper
    linarith only [hb2, min_le_right (T.x_off n ω) (T.b_edge n ω - T.x_off n ω), hL.width, hD_b.1]
  have hanchor := hL.cell r₀ hr₀ c₀ hc₀
  have hcons := hanchor.consistent
  have htQ_anc := hanchor.dateQ_eq
  have hord_anc_raw := hanchor.order
  have hhtQ_anc := hanchor.heightQ
  have he00_anc := hanchor.vector_close
  have hhaP_anc := hanchor.innerP_height
  have hhaQ_anc := hanchor.innerQ_height
  have hsb_anc_raw := hanchor.step_bounds
  have hshP_anc := hanchor.outerP_shape
  have hshQ_anc := hanchor.outerQ_shape
  have hend_anc_raw := hanchor.outer_ends
  have hcell := hL.cell r hr c hc
  have hcons' := hcell.consistent
  have htQ_rc := hcell.dateQ_eq
  have hord_rc := hcell.order
  have hhtQ_rc := hcell.heightQ
  have he00_rc := hcell.vector_close
  have hhaP_rc := hcell.innerP_height
  have hhaQ_rc := hcell.innerQ_height
  have hoQ_diff_rc := hcell.outerQ_index
  have haP_diff_rc := hcell.innerP_index
  have haQ_diff_rc := hcell.innerQ_index
  have hsb_rc_raw := hcell.step_bounds
  have hshQ_rc := hcell.outerQ_shape
  have hend_rc_raw := hcell.outer_ends
  have hdisk_oQ_rc := hcell.outerQ_disks
  have hP_mv := hcell.moveP
  have hQ_mv := hcell.moveQ
  obtain ⟨_, _, _, _, _, hgc_emb, _, _, _⟩ := hfc
  obtain ⟨hsb_gc, _, _⟩ := hsb_m
  obtain ⟨_, _, hper_cyl, hinj_cyl, _, hgerm_raw⟩ := hgerm_m
  have hgerm_gc : ∀ z ∈ F.goodCarrier (ks (T.sub n)),
      let k := ks (T.sub n); let Bz := (F.sec k).stepBound z; let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧ 2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ, F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ, let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z; let dv := (F.sec k).energy z' - (F.sec k).energy z
        du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
        (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
        ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
          (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ), (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r := fun z hz => by
    rcases hgerm_raw z hz with ⟨_, _, hri, _, _, _, hBz2, he2, hmstep, hstep_z, germFwd, _, hg_d, _, hg_eq, _⟩
    exact ⟨hri, hBz2, he2, hmstep, hstep_z, hg_d.congr fun ζ hζ => (hg_eq ζ hζ).symm⟩
  have hfd_zero_rc : ∀ t : ℤ, ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F (ks (T.sub n)) (T.mainOrb n r c ω t)) (0, 0) w =
        matAppComplex ((F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n r c ω t)) w := fun t =>
    fderiv_centeredSectionLiftStep_zero F (by
      rcases hgerm_raw (T.mainOrb n r c ω t) (hcons'.2 t).1 with
        ⟨_, _, _, _, _, _, hBz2, _, _, _, germFwd, _, hg_d, _, hg_eq, _, _, _, _, _, hg_fd, _⟩
      exact ⟨hBz2, germFwd, hg_d, hg_eq, hg_fd⟩)
  have hdot_pos : 0 ≤ dot2 (T.mainVec n r c ω 0) (T.mainVec n r₀ c₀ ω 0) := by
    have htri : norm2 (T.mainVec n r c ω 0 - T.mainVec n r₀ c₀ ω 0) ≤ 1 := by
      have hsub : T.mainVec n r c ω 0 - T.mainVec n r₀ c₀ ω 0 =
          (T.mainVec n r c ω 0 - T.mainVec n 0 0 ω 0) + (T.mainVec n 0 0 ω 0 - T.mainVec n r₀ c₀ ω 0) := by ext <;> simp
      rw [hsub]
      have hle := norm2_add_le (T.mainVec n r c ω 0 - T.mainVec n 0 0 ω 0) (T.mainVec n 0 0 ω 0 - T.mainVec n r₀ c₀ ω 0)
      rw [norm2_sub_comm (T.mainVec n 0 0 ω 0)] at hle
      have hcb_exp : 2 * C_B * Real.exp (-Real.sqrt (T.D_band n ω)) ≤ 1 := by
        have := hD_b.2.2.2.2.2.1; nlinarith only [this, hCB_le, Real.exp_pos (-Real.sqrt (T.D_band n ω))]
      linarith only [hle, he00_rc, he00_anc, hcb_exp]
    have hsq : normSq2 (T.mainVec n r c ω 0 - T.mainVec n r₀ c₀ ω 0) ≤ 1 := by
      unfold norm2 at htri
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      rwa [Real.sq_sqrt (normSq2_nonneg _), one_pow] at this
    have he'2 : (T.mainVec n r c ω 0).1 ^ 2 + (T.mainVec n r c ω 0).2 ^ 2 = 1 := by
      have := congrArg (· ^ 2) (hcons'.2 0).2.2.2.2.1; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
    have he2 : (T.mainVec n r₀ c₀ ω 0).1 ^ 2 + (T.mainVec n r₀ c₀ ω 0).2 ^ 2 = 1 := by
      have := congrArg (· ^ 2) (hcons.2 0).2.2.2.2.1; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
    unfold normSq2 at hsq; simp only [Prod.fst_sub, Prod.snd_sub] at hsq; unfold dot2; linarith only [hsq, he'2, he2]
  intro out_out s_a out_in L_aJ L_Jz U_az Y D_0 Z_in B_z T_az hsa_eq hlast_in hreal_w hglob
  have hparam_rad : |(if isP then T.t_move n r c ω else T.s_move n r c ω)| < Real.exp (2 * deg.c_disk * T.x_off n ω) :=
    hparam.trans_lt hrad_n
  have hparam_ball : ((if isP then T.t_move n r c ω else T.s_move n r c ω : ℝ) : ℂ) ∈
      ball (0 : ℂ) (Real.exp (2 * deg.c_disk * T.x_off n ω)) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hparam_rad
  have hEq12_U : ‖(Real.exp (-2 * T.x_off n ω) : ℂ) * U_az ((if isP then T.t_move n r c ω else T.s_move n r c ω : ℝ) : ℂ)‖ ≤
      Real.exp (-(95 / 10000 : ℝ) * T.x_off n ω) := by
    have hU := heq12 out_out s_a out_in L_aJ L_Jz U_az (fun _ => 0) hsa_eq hlast_in fun t ht => by
      have hg := hglob t ht
      refine ⟨hg.1, ?_, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩
      simpa only [zero_smul, add_zero] using hg.2.2.2.1
    exact hU.2 _ (by rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hparam)
  have hBsh1 : 1 ≤ C_B_eff * (2 + (K_sh : ℝ)) ^ C_B_eff := by
    have h1 : (1 : ℝ) ≤ (2 + (K_sh : ℝ)) ^ C_B_eff :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K_sh]) (by linarith only [hCBeff1])
    nlinarith only [hCBeff1, h1]
  have hh'_a_le : T.mainH n r c ω (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω) ≤
      -(99 / 100 : ℝ) * T.x_off n ω + C_B_eff + (K_sh : ℝ) * Real.log (4 * (C_B_eff * (2 + (K_sh : ℝ)) ^ C_B_eff)) := by
    let a0 := if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω
    let a' := if isP then T.extP_X n r c ω else T.extQ_X n r c ω
    have hha'_bd : |T.mainH n r c ω a' + (99 / 100 : ℝ) * T.x_off n ω| ≤ C_B := by
      dsimp only [a']; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
      · exact hhaP_rc
      · exact hhaQ_rc
    have ha_diff : |(a' - a0 : ℤ)| ≤ (K_sh : ℤ) := by
      have h1 : |(a' - a0 : ℤ)| ≤ (⌈C_B⌉₊ : ℤ) := by
        dsimp only [a', a0, r₀, c₀]; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
        · exact haP_diff_rc
        · exact haQ_diff_rc
      exact h1.trans (by exact_mod_cast Nat.ceil_mono hCB_le)
    have hsh_step : ∀ t : ℤ, min a' a0 ≤ t → t < max a' a0 →
        (F.sec (ks (T.sub n))).stepBound (T.mainOrb n r c ω t) ≤ C_B_eff * (2 + (K_sh : ℝ)) ^ C_B_eff := fun t ht1 ht2 => by
      have hdist_t : (t - a').natAbs ≤ K_sh := by have := abs_le.mp ha_diff; omega
      have hmin_le : min ((t - T.extP_X n r c ω).natAbs : ℝ) ((t - T.extQ_X n r c ω).natAbs : ℝ) ≤ (K_sh : ℝ) := by
        have hle' : ((t - a').natAbs : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast hdist_t
        dsimp only [a'] at hle'; rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hle'
        · exact (min_le_left _ _).trans hle'
        · exact (min_le_right _ _).trans hle'
      have hmn : 0 ≤ min ((t - T.extP_X n r c ω).natAbs : ℝ) ((t - T.extQ_X n r c ω).natAbs : ℝ) :=
        le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h1 : (2 + min ((t - T.extP_X n r c ω).natAbs : ℝ) ((t - T.extQ_X n r c ω).natAbs : ℝ)) ^ C_B ≤
          (2 + (K_sh : ℝ)) ^ C_B_eff :=
        (Real.rpow_le_rpow (by linarith only [hmn]) (by linarith only [hmin_le]) (by linarith only [hCB1])).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) K_sh]) hCB_le)
      exact (hsb_rc_raw t).2.trans (mul_le_mul hCB_le h1 (by positivity) (by linarith only [hCBeff1]))
    have hdiff := height_shift_bounded_steps hcons' hBsh1 ha_diff hsh_step
    linarith only [(abs_le.mp hdiff).1, (abs_le.mp hha'_bd).2, hCB_le]
  have hord_out : if goNeg_out then (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω) <
      (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω)
      else (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω) <
      (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω) := by
    rcases Bool.eq_false_or_eq_true isP with hp | hp <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
      simp only [goNeg_out, hp, hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_anc_raw ⊢ <;> omega
  have hord_in : if goNeg_in then 0 < (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω)
      else (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω) < 0 := by
    rcases Bool.eq_false_or_eq_true isP with hp | hp <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
      simp only [goNeg_in, hp, hpo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord_anc_raw ⊢ <;> omega
  have hord_anc : ((if isP then T.extQ_x n r₀ c₀ ω else T.extP_x n r₀ c₀ ω) < 0 ∧
      0 < (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω) ∧
      (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω) < (if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω) ∧
      (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω) ∈ Set.Icc (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω)
        (if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω)) ∨
      ((if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω) < (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω) ∧
      (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω) < 0 ∧
      0 < (if isP then T.extQ_x n r₀ c₀ ω else T.extP_x n r₀ c₀ ω) ∧
      (if isP then T.extP_X n r₀ c₀ ω else T.extQ_X n r₀ c₀ ω) ∈ Set.Icc (if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω)
        (if isP then T.dateP n r₀ c₀ ω else T.dateQ n r₀ c₀ ω)) := by
    rcases Bool.eq_false_or_eq_true isP with hp | hp <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;>
      simp only [hp, hpo, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] at hord_anc_raw ⊢
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hW1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  exact row_col_valley_match_pointwise F (isP := isP) (C_D0 := C_D0) (C_B_eff := C_B_eff)
    (R_mv := R_mv) (W_const := ((M_idx + 1 : ℕ) : ℝ)) (K_sh := K_sh)
    (o_other := if isP then T.extQ_x n r₀ c₀ ω else T.extP_x n r₀ c₀ ω) (oP' := T.extP_x n r c ω) (oQ' := T.extQ_x n r c ω)
    hC hh.1 hh.2.1 hh.2.2 hC₁ T.lam_ge_one T.lam_lt_two hCtr_o hCtr_i hCBeff1 hCD0_le hRmv1 hW1
    hD_b.1 hD_ge_halfx hparam
    hD_b.2.1 hD_b.2.2.1 (hD_b.2.2.2.1.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [hD_b.1]) _) hW1))
    hD_b.2.2.2.2.1 hD_b.2.2.2.2.2.2.1 hD_b.2.2.2.2.2.2.2.1 hD_b.2.2.2.2.2.2.2.2.1 hD_b.2.2.2.2.2.2.2.2.2
    ⟨hx_b.1, hx_b.2.1, hx_b.2.2.2.1, hx_b.2.2.2.2.1, hx_b.2.2.2.2.2.1, hx_b.2.2.2.2.2.2.1, hx_b.2.2.2.2.2.2.2⟩
    (fun z hz => (hgc_emb z hz).1) hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc hfd_zero_rc
    hcons hcons' hdot_pos hord_out hord_in hord_anc
    (by rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact hhaP_anc.trans hCB_le; exact hhaQ_anc.trans hCB_le)
    hh'_a_le
    (fun t => by
      have hm_eq : min ((t - (if isP then T.extP_x n r₀ c₀ ω else T.extQ_x n r₀ c₀ ω)).natAbs : ℝ)
          ((t - (if isP then T.extQ_x n r₀ c₀ ω else T.extP_x n r₀ c₀ ω)).natAbs : ℝ) =
          min ((t - T.extP_x n r₀ c₀ ω).natAbs : ℝ) ((t - T.extQ_x n r₀ c₀ ω).natAbs : ℝ) := by
        rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact min_comm _ _
      rw [hm_eq]
      have hnn : 0 ≤ min ((t - T.extP_x n r₀ c₀ ω).natAbs : ℝ) ((t - T.extQ_x n r₀ c₀ ω).natAbs : ℝ) :=
        le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact (hsb_anc_raw t).1.trans (mul_le_mul hCB_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [hnn]) hCB_le)
        (by positivity) (by linarith only [hCBeff1])))
    (fun t ht1 ht2 => by
      have hdiv : (min ((t - T.extP_x n r₀ c₀ ω).natAbs : ℝ) ((t - T.extQ_x n r₀ c₀ ω).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B_eff ≤
          (min ((t - T.extP_x n r₀ c₀ ω).natAbs : ℝ) ((t - T.extQ_x n r₀ c₀ ω).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (by linarith only [hCB1]) hCB_le
      rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht1 ht2 ⊢
      · linarith only [hend_anc_raw t ht1 ht2, hdiv, hCB_le]
      · rw [min_comm ((t - T.extQ_x n r₀ c₀ ω).natAbs : ℝ)]; rw [min_comm] at ht1; rw [max_comm] at ht2
        linarith only [hend_anc_raw t ht1 ht2, hdiv, hCB_le])
    (fun t ht1 ht2 s hs1 hs2 => by
      rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht1 ht2 hs1 hs2 ⊢
      · linarith only [(hshP_anc t ht1 ht2).2 s hs1 hs2, hCB_le]
      · linarith only [(hshQ_anc t ht1 ht2).2 s hs1 hs2, hCB_le])
    (by
      rcases Bool.eq_false_or_eq_true isP with hp | hp <;> simp only [hp, r₀, c₀, Bool.false_eq_true, ↓reduceIte] at htQ_anc ⊢
      · simpa [hP_mv.1] using hP_mv.2.1.symm
      · rw [htQ_anc, ← htQ_rc]; exact hQ_mv.1.symm)
    (by
      rcases Bool.eq_false_or_eq_true isP with hp | hp
      · simp only [hp, r₀, c₀, ↓reduceIte]
        obtain ⟨m_t, hdt⟩ := hP_mv.2.2
        exact ⟨m_t, by simpa [hP_mv.1] using hdt⟩
      · simp only [hp, r₀, c₀, Bool.false_eq_true, ↓reduceIte] at htQ_anc hshQ_anc hhtQ_anc hord_anc_raw ⊢
        rcases hcol with ⟨htQ_I, haQ_I, _, _, _, h0_I, _, _, _, _, hQ_tr, _, _, _⟩
        have hJ_Q : T.dateQ n 0 c ω = T.dateQ n r c ω := htQ_anc.trans htQ_rc.symm
        have hord_Q : (T.extP_x n r c ω < 0 ∧ 0 < T.dateQ n 0 c ω ∧ T.dateQ n 0 c ω < T.extQ_x n r c ω) ∨
            (T.extQ_x n r c ω < T.dateQ n 0 c ω ∧ T.dateQ n 0 c ω < 0 ∧ 0 < T.extP_x n r c ω) := by
          rw [hJ_Q]; rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_rc
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        refine ⟨hord_Q, hoQ_diff_rc.trans (by exact_mod_cast Nat.ceil_mono hCB_le),
          by rw [hJ_Q]; exact htQ_I, haQ_I, h0_I, hQ_tr, ?_, ?_, ?_, ?_,
          fun m hm a₁ a₂ b₀ ha1 ha2 hd1 hd2 => hdisk_oQ_rc m (hCB_le.trans hm) a₁ a₂ b₀ ha1 ha2 hd1 hd2, ?_⟩
        · intro s hs1 hs2
          have hsh := (hshQ_anc s (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_anc_raw <;> omega)
            (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_anc_raw <;> omega)).1
          have hDinv : (T.D_band n ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hD_b.1])
          linarith only [hsh, (abs_le.mp hhtQ_anc).2, hL.edge_upper, hD_ge_halfx, hDinv, hCB1_le, hD_b.1]
        · intro s hs1 hs2
          have hsh := (hshQ_rc s (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_rc <;> omega)
            (by rcases Bool.eq_false_or_eq_true T.pOnLeft with hpo | hpo <;> simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hord_rc <;> omega)).1
          have hDinv : (T.D_band n ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hD_b.1])
          linarith only [hsh, (abs_le.mp hhtQ_rc).2, hL.edge_upper, hD_ge_halfx, hDinv, hCB1_le, hD_b.1]
        · intro t
          have hnn : 0 ≤ min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ) :=
            le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact (hsb_rc_raw t).1.trans (mul_le_mul hCB_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [hnn]) hCB_le) (by positivity) (by linarith only [hCBeff1]))
        · intro s hs1 hs2
          have hdiv : (min ((s - T.extP_x n r c ω).natAbs : ℝ) ((s - T.extQ_x n r c ω).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B_eff ≤
              (min ((s - T.extP_x n r c ω).natAbs : ℝ) ((s - T.extQ_x n r c ω).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (by linarith only [hCB1]) hCB_le
          linarith only [hend_rc_raw s hs1 hs2, hdiv, hCB_le]
        · obtain ⟨m_t, hdt⟩ := hQ_mv.2
          exact ⟨m_t, by rw [hJ_Q]; exact hdt.trans (mul_le_mul_of_nonneg_right hCB_le (Real.exp_pos _).le)⟩)
    out_out s_a out_in L_aJ L_Jz U_az hsa_eq hlast_in hEq12_U (hreal_w _ hparam_rad) (hglob _ hparam_ball)

/-! ## 3. Full-Sequence All-Entries Valley Position & Direction Comparison (`R21` L148) -/

theorem all_entries_valley_pos_and_dir_comparison {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx) :
    ∀ᶠ n in atTop,
      let k := ks (T.sub n); let x := T.x_off n ω
      ∀ r ≤ M_idx, ∀ c ≤ M_idx,
        (F.sec k).sheet (T.mainOrb n r c ω 0) = (F.sec k).sheet (T.mainOrb n 0 0 ω 0) ∧
        (∃ m_z : ℤ,
          norm2 (F.phaseLift k (T.mainOrb n r c ω 0) + (m_z : ℝ) - F.phaseLift k (T.mainOrb n 0 0 ω 0),
            (F.sec k).energy (T.mainOrb n r c ω 0) - (F.sec k).energy (T.mainOrb n 0 0 ω 0)) ≤
            Real.exp (-(999 / 1000 : ℝ) * x)) ∧
        norm2 (T.mainVec n r c ω 0 - T.mainVec n 0 0 ω 0) ≤ Real.exp (-(92 / 10000 : ℝ) * x) := by
  have hstep : ∀ (r c : ℕ), r ≤ M_idx → c ≤ M_idx → ∀ (isP : Bool),
      let r₀ : ℕ := if isP then r else 0; let c₀ : ℕ := if isP then 0 else c
      ∀ᶠ n in atTop,
        let k := ks (T.sub n); let x := T.x_off n ω
        (F.sec k).sheet (T.mainOrb n r c ω 0) = (F.sec k).sheet (T.mainOrb n r₀ c₀ ω 0) ∧
        (∃ m_z : ℤ,
          norm2 (F.phaseLift k (T.mainOrb n r c ω 0) + (m_z : ℝ) - F.phaseLift k (T.mainOrb n r₀ c₀ ω 0),
            (F.sec k).energy (T.mainOrb n r c ω 0) - (F.sec k).energy (T.mainOrb n r₀ c₀ ω 0)) ≤
            Real.exp (-(9994 / 10000 : ℝ) * x)) ∧
        norm2 (T.mainVec n r c ω 0 - T.mainVec n r₀ c₀ ω 0) ≤ Real.exp (-(93 / 10000 : ℝ) * x) := by
    intro r c hr hc isP r₀ c₀
    have hr₀ : r₀ ≤ M_idx := by dsimp [r₀]; cases isP <;> [exact Nat.zero_le _; exact hr]
    have hc₀ : c₀ ≤ M_idx := by dsimp [c₀]; cases isP <;> [exact hc; exact Nat.zero_le _]
    obtain ⟨C_tr_out, C_adj_out, M_cut_out, C_tr_in, C_adj_in, M_cut_in, _, C_B,
      hCtr_o1, _, _, hCtr_i1, _, _, _, _, hglob_ev⟩ :=
      global_motion_at_a_and_N T hks_pos hks_lim hω deg hr₀ hc₀ isP (fun _ _ => 0)
        (Eventually.of_forall fun _ => differentiableOn_const 0)
        (Eventually.of_forall fun _ _ _ => rfl)
        (Eventually.of_forall fun _ _ _ _ _ _ => by simp; positivity)
    have hmatch_ev := row_col_valley_match_at_anchor hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le hr hc isP
      C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B (by linarith only [hCtr_o1]) (by linarith only [hCtr_i1])
    filter_upwards [hglob_ev, hmatch_ev] with n hglob hmatch
    rcases hglob with ⟨out_out, s_a, out_in, L_aJ, L_Jz, U_az, _, hsa_eq, hlast_in, _, _, _, _, _, _, hreal_w, hprop, _, _, hblk⟩
    have hm := hmatch out_out s_a out_in L_aJ L_Jz U_az hsa_eq hlast_in
      (fun y hy => ⟨(hreal_w y hy).2.2.1, (hreal_w y hy).2.2.2.1, (hreal_w y hy).2.2.2.2.2.2.1⟩)
      (fun t ht => by
        have hp := hprop t ht; have hb := hblk t ht
        exact ⟨hp.1, hp.2.1, hp.2.2.2.2.1, by simpa using hp.2.2.2.2.2.1, hp.2.2.2.2.2.2, hb.1, hb.2⟩)
    exact ⟨hm.1, ⟨hm.2.1.choose, hm.2.1.choose_spec.2⟩, hm.2.2.2⟩
  have hcol_all : ∀ᶠ n in atTop, ∀ r ∈ Finset.range (M_idx + 1),
      let k := ks (T.sub n); let x := T.x_off n ω
      (F.sec k).sheet (T.mainOrb n r 0 ω 0) = (F.sec k).sheet (T.mainOrb n 0 0 ω 0) ∧
      (∃ m_z : ℤ,
        norm2 (F.phaseLift k (T.mainOrb n r 0 ω 0) + (m_z : ℝ) - F.phaseLift k (T.mainOrb n 0 0 ω 0),
          (F.sec k).energy (T.mainOrb n r 0 ω 0) - (F.sec k).energy (T.mainOrb n 0 0 ω 0)) ≤
          Real.exp (-(9994 / 10000 : ℝ) * x)) ∧
      norm2 (T.mainVec n r 0 ω 0 - T.mainVec n 0 0 ω 0) ≤ Real.exp (-(93 / 10000 : ℝ) * x) :=
    (Finset.eventually_all _).mpr fun r hr => hstep r 0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (Nat.zero_le _) false
  have hrow_all : ∀ᶠ n in atTop, ∀ p ∈ (Finset.range (M_idx + 1)) ×ˢ (Finset.range (M_idx + 1)),
      let k := ks (T.sub n); let x := T.x_off n ω
      (F.sec k).sheet (T.mainOrb n p.1 p.2 ω 0) = (F.sec k).sheet (T.mainOrb n p.1 0 ω 0) ∧
      (∃ m_z : ℤ,
        norm2 (F.phaseLift k (T.mainOrb n p.1 p.2 ω 0) + (m_z : ℝ) - F.phaseLift k (T.mainOrb n p.1 0 ω 0),
          (F.sec k).energy (T.mainOrb n p.1 p.2 ω 0) - (F.sec k).energy (T.mainOrb n p.1 0 ω 0)) ≤
          Real.exp (-(9994 / 10000 : ℝ) * x)) ∧
      norm2 (T.mainVec n p.1 p.2 ω 0 - T.mainVec n p.1 0 ω 0) ≤ Real.exp (-(93 / 10000 : ℝ) * x) :=
    (Finset.eventually_all _).mpr fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact hstep p.1 p.2 (Nat.lt_succ_iff.mp hp.1) (Nat.lt_succ_iff.mp hp.2) true
  have hx_big : ∀ᶠ n in atTop, (10000 : ℝ) ≤ T.x_off n ω :=
    (goodOmega_x_off_top hω).1.eventually (eventually_ge_atTop 10000)
  filter_upwards [hcol_all, hrow_all, hx_big] with n hca hra hx
  dsimp only; intro r hr c hc
  have hc_r := hca r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  have hr_rc := hra (r, c) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr),
    Finset.mem_range.mpr (Nat.lt_succ_of_le hc)⟩)
  obtain ⟨m₁, hm₁⟩ := hr_rc.2.1; obtain ⟨m₂, hm₂⟩ := hc_r.2.1
  have h2_ex1 : 2 * Real.exp (-(9994 / 10000 : ℝ) * T.x_off n ω) ≤ Real.exp (-(999 / 1000 : ℝ) * T.x_off n ω) := by
    have h2 : (2 : ℝ) ≤ Real.exp ((4 / 10000 : ℝ) * T.x_off n ω) := by
      have := Real.add_one_le_exp ((4 / 10000 : ℝ) * T.x_off n ω); linarith only [this, hx]
    calc 2 * Real.exp (-(9994 / 10000 : ℝ) * T.x_off n ω)
        ≤ Real.exp ((4 / 10000 : ℝ) * T.x_off n ω) * Real.exp (-(9994 / 10000 : ℝ) * T.x_off n ω) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-(999 / 1000 : ℝ) * T.x_off n ω) := by rw [← Real.exp_add]; congr 1; ring
  have h2_ex2 : 2 * Real.exp (-(93 / 10000 : ℝ) * T.x_off n ω) ≤ Real.exp (-(92 / 10000 : ℝ) * T.x_off n ω) := by
    have h2 : (2 : ℝ) ≤ Real.exp ((1 / 10000 : ℝ) * T.x_off n ω) := by
      have := Real.add_one_le_exp ((1 / 10000 : ℝ) * T.x_off n ω); linarith only [this, hx]
    calc 2 * Real.exp (-(93 / 10000 : ℝ) * T.x_off n ω)
        ≤ Real.exp ((1 / 10000 : ℝ) * T.x_off n ω) * Real.exp (-(93 / 10000 : ℝ) * T.x_off n ω) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-(92 / 10000 : ℝ) * T.x_off n ω) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hr_rc.1.trans hc_r.1, ⟨m₁ + m₂, ?_⟩, ?_⟩
  · have hadd : (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + ((m₁ + m₂ : ℤ) : ℝ) -
        F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0),
        (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) - (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0)) =
        (F.phaseLift (ks (T.sub n)) (T.mainOrb n r c ω 0) + (m₁ : ℝ) - F.phaseLift (ks (T.sub n)) (T.mainOrb n r 0 ω 0),
         (F.sec (ks (T.sub n))).energy (T.mainOrb n r c ω 0) - (F.sec (ks (T.sub n))).energy (T.mainOrb n r 0 ω 0)) +
        (F.phaseLift (ks (T.sub n)) (T.mainOrb n r 0 ω 0) + (m₂ : ℝ) - F.phaseLift (ks (T.sub n)) (T.mainOrb n 0 0 ω 0),
         (F.sec (ks (T.sub n))).energy (T.mainOrb n r 0 ω 0) - (F.sec (ks (T.sub n))).energy (T.mainOrb n 0 0 ω 0)) := by
      ext <;> (simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
    rw [hadd]
    exact ((norm2_add_le _ _).trans (add_le_add hm₁ hm₂)).trans (by linarith only [h2_ex1])
  · have hadd : T.mainVec n r c ω 0 - T.mainVec n 0 0 ω 0 =
        (T.mainVec n r c ω 0 - T.mainVec n r 0 ω 0) + (T.mainVec n r 0 ω 0 - T.mainVec n 0 0 ω 0) := by ext <;> simp
    rw [hadd]
    exact ((norm2_add_le _ _).trans (add_le_add hr_rc.2.2 hc_r.2.2)).trans (by linarith only [h2_ex2])

end

end SmallParameterStandardMap.R22.Step6
