module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c1b1_ValleyMatchHelpers

@[expose] public section

/-!
# R22 Step 6a2c1b2a: Column/Row Valley Branch Matching & Direction Conclusion

Helper lemmas factored out of `Step6a2c1b2b_ValleyPosDir.lean`:
1. `norm2_neg_eq`, `norm2_sub_comm`, `norm2C_eq_norm2_re`: tiny norm utilities.
2. `valley_col_branch_match`: matches a column-anchor (`isP = false`) `u_poly = 0` motion witness
   against entry `(r, c)` on `[min a 0, max a 0]` using `col_peak_perturbation_for_CB` (`e^{-187 D}`
   valley position error, `e^{-150 D}` transfer-matrix error).
3. `valley_row_branch_match`: matches a row-anchor (`isP = true`) `u_poly = 0` motion witness
   against entry `(r, c)` with exact match at `t = 0` and exact transfer matrix.
4. `valley_dir_conclude`: converts the real-valued Eq. (12) identities and transfer-matrix closeness
   into `norm2 (e' 0 - e 0) ≤ exp (-0.0093 * x)`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

lemma norm2_neg_eq (p : ℝ × ℝ) : norm2 (-p) = norm2 p := by
  unfold norm2 normSq2; simp only [Prod.fst_neg, Prod.snd_neg]; congr 1; ring

lemma norm2_sub_comm (a b : ℝ × ℝ) : norm2 (a - b) = norm2 (b - a) := by
  unfold norm2 normSq2; simp only [Prod.fst_sub, Prod.snd_sub]; congr 1; ring

lemma norm2C_eq_norm2_re {z : ℂ × ℂ} (h1 : z.1.im = 0) (h2 : z.2.im = 0) :
    norm2C z = norm2 (z.1.re, z.2.re) := by
  have hn1 : ‖z.1‖ = |z.1.re| := by rw [← Complex.re_add_im z.1, h1]; simp
  have hn2 : ‖z.2‖ = |z.2.re| := by rw [← Complex.re_add_im z.2, h2]; simp
  unfold norm2C norm2 normSq2; rw [hn1, hn2, sq_abs, sq_abs]

lemma valley_col_branch_match {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k x D C_B_eff M₀ C₁ : ℝ} {K_sh : ℕ}
    {orb orb' : ℤ → Torus} {h h' : ℤ → ℝ} {e e' : ℤ → ℝ × ℝ}
    {J a o o_other oP' oQ' : ℤ} {v : ℝ × ℝ} {param : ℝ} {goNeg_out goNeg_in : Bool}
    {u_out u_in : ℤ → ℂ × ℂ} {L_aJ L_Jz : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hC : 0 < C) (hh1 : 0 < h_mult k) (hh2 : h_mult k < 1) (hh3 : (M₀ + 2) * h_mult k < C / 4)
    (hC₁ : 2 ≤ C₁) (hCBeff1 : 1 ≤ C_B_eff) (hD20 : 20 ≤ D) (hD_ge_halfx : x / 2 ≤ D)
    (hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀)
    (hper_cyl : ∀ i : Bool, ∀ x0 w0 : ℝ, |h_mult k * w0| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x0 + 1 : ℝ) : ℂ), (w0 : ℂ)) =
          ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2)))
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
    (hcons : IsConsistentSectionOrbit F k orb h e) (hcons' : IsConsistentSectionOrbit F k orb' h' e')
    (hord_out : if goNeg_out then a < J else J < a) (hord_in : if goNeg_in then 0 < J else J < 0)
    (hord_anc : (o_other < 0 ∧ 0 < o) ∨ (o < 0 ∧ 0 < o_other))
    (hord_Q : (oP' < 0 ∧ 0 < J ∧ J < oQ') ∨ (oQ' < J ∧ J < 0 ∧ 0 < oP'))
    (hoQ_diff : |(oQ' - o : ℤ)| ≤ (K_sh : ℤ))
    (hJ_I : J ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0))
    (ha_I : a ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0))
    (h0_I : (0 : ℤ) ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0))
    (hQ_tr : ∀ i ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0),
      ∀ j ∈ Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0),
        eucOpNorm (transferMat (F.sec k).returnDeriv orb' i j) ≤ Real.exp (8 * D))
    (hH_anc_hi : ∀ s : ℤ, min o 0 ≤ s → s ≤ max o 0 → h s + x ≤ 4 * D + C_B_eff)
    (hH'_hi : ∀ s : ℤ, min oQ' 0 ≤ s → s ≤ max oQ' 0 → h' s + x ≤ 4 * D + C_B_eff)
    (hsb_anc : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤ C_B_eff * (2 + min ((t - o).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ C_B_eff)
    (hsb_rc : ∀ t : ℤ, (F.sec k).stepBound (orb' t) ≤ C_B_eff * (2 + min ((t - oP').natAbs : ℝ) ((t - oQ').natAbs : ℝ)) ^ C_B_eff)
    (hend_anc : ∀ t : ℤ, min o o_other ≤ t → t ≤ max o o_other →
      (min ((t - o).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B_eff - C_B_eff ≤ x + h t)
    (hend'_x : ∀ s : ℤ, min oP' oQ' ≤ s → s ≤ max oP' oQ' →
      (min ((s - oP').natAbs : ℝ) ((s - oQ').natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B_eff - C_B_eff ≤ h' s + x)
    {W_const : ℝ} (hW1 : 1 ≤ W_const) (hdisk_eff : HasScaleTransferDisks F k orb' oQ' W_const C_B_eff)
    (hD_5D : C_B_eff ≤ 5 * D) (hD_910 : (5 * D) ^ (9 / 10 : ℝ) ≤ D / 2)
    (hK_W : 2 * ((C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ) + 2) + (K_sh : ℝ) + 1 ≤ W_const * (5 * D) ^ (4 / 3 : ℝ))
    (hD_4CB : 4 * C_B_eff * Real.exp (-D / 2) ≤ 1)
    (hD_196 : C_B_eff * Real.exp (-196 * D) < Real.exp (-9 * D))
    (hD_inv : 8 * Real.exp (8 * D) * Real.exp (-178 * D) ≤ 1 / 2)
    (hD_150 : (Real.exp (8 * D) + Real.exp (-178 * D)) * (64 * (Real.exp (8 * D)) ^ 2 * Real.exp (-178 * D)) +
      Real.exp (-178 * D) * Real.exp (8 * D) ≤ Real.exp (-150 * D))
    (hD_187 : 4 * (C_B_eff * (2 + (2 * (C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5)) ^ C_B_eff) ^ 2 *
      Real.exp (-187 * D) < 1)
    (hx_Z2 : Real.exp (-(9995 / 10000 : ℝ) * x) + Real.exp (-187 * (x / 2)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x))
    (hZ_norm_le : norm2 ((u_in 0).1.re, (u_in 0).2.re) ≤ Real.exp (-(9995 / 10000 : ℝ) * x))
    (hu_out_real : ∀ i ∈ Set.Icc (min J a) (max J a), (u_out i).1.im = 0 ∧ (u_out i).2.im = 0)
    (hu_in_real : ∀ i ∈ Set.Icc (min J 0) (max J 0), (u_in i).1.im = 0 ∧ (u_in i).2.im = 0)
    (hout_q : ∀ i : ℤ, min J a ≤ i → i < max J a →
      norm2C (u_out i) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      norm2C (u_out (i + 1)) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      u_out (i + 1) = centeredSectionLiftStep F k (orb i) (u_out i))
    (hin_q : ∀ i : ℤ, min J 0 ≤ i → i < max J 0 →
      norm2C (u_in i) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      norm2C (u_in (i + 1)) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      u_in (i + 1) = centeredSectionLiftStep F k (orb i) (u_in i))
    (hu_out_J : u_out J = ofReal2 ((Real.exp (-(h J) - x) * param / det2 (e J) v) • v))
    (hu_in_J : u_in J = ofReal2 ((Real.exp (-(h J) - x) * param / det2 (e J) v) • v))
    (hsh_J : (F.sec k).sheet (orb J) = (F.sec k).sheet (orb' J))
    (hdisp_Q : ∃ m_turn : ℤ,
      norm2 ((F.phaseLift k (orb' J) + (m_turn : ℝ) - F.phaseLift k (orb J),
        (F.sec k).energy (orb' J) - (F.sec k).energy (orb J)) -
        (Real.exp (-(h J) - x) * param / det2 (e J) v) • v) ≤ C_B_eff * Real.exp (-196 * D))
    (hLaJ_blk : if goNeg_out then
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ)))) (u_out (a + (s : ℤ)))) (J - a).toNat = L_aJ
      else
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ)))) (u_out (J + (s : ℤ)))) (a - J).toNat).comp L_aJ =
          ContinuousLinearMap.id ℂ (ℂ × ℂ))
    (hLJz_blk : if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ))) (u_in (s : ℤ))) J.toNat).comp L_Jz =
          ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ)))) (u_in (J + (s : ℤ)))) (-J).toNat) :
    (F.sec k).sheet (orb' 0) = (F.sec k).sheet (orb 0) ∧
    (∃ m_z : ℤ,
      norm2 ((F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
        (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) - ((u_in 0).1.re, (u_in 0).2.re)) ≤ Real.exp (-187 * D) ∧
      norm2 (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
        (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x)) ∧
    ∃ M_T : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ w : ℂ × ℂ, (L_Jz.comp L_aJ) w = matAppComplex M_T w) ∧
      eucOpNorm (M_T - transferMat (F.sec k).returnDeriv orb' a 0) ≤ Real.exp (-150 * D) := by
  let I_Q : Finset ℤ := Finset.Icc (min (min o oQ') 0) (max (max o oQ') 0)
  obtain ⟨hrad_ge, Φ_Q, DΦ_Q, hΦ_tQ, hΦ_reg, hΦ_step, hΦ_196⟩ :=
    col_peak_perturbation_for_CB hCBeff1 hW1 hD20 hD_5D hD_910 hK_W hD_4CB
      hord_Q hoQ_diff hJ_I (fun i hi => hQ_tr J hJ_I i hi) hH'_hi hend'_x hdisk_eff
  obtain ⟨m_turn, hdisp⟩ := hdisp_Q
  let disp_Q : ℝ × ℝ := (Real.exp (-(h J) - x) * param / det2 (e J) v) • v
  let p₀ : ℝ × ℝ := disp_Q - (F.phaseLift k (orb' J) + (m_turn : ℝ) - F.phaseLift k (orb J),
    (F.sec k).energy (orb' J) - (F.sec k).energy (orb J))
  have hp0_norm : norm2 p₀ ≤ C_B_eff * Real.exp (-196 * D) := by
    rw [← norm2_neg_eq p₀]
    have hrew : -p₀ = (F.phaseLift k (orb' J) + (m_turn : ℝ) - F.phaseLift k (orb J),
        (F.sec k).energy (orb' J) - (F.sec k).energy (orb J)) - disp_Q := by ext <;> simp [p₀]
    rw [hrew]; exact hdisp
  let rad_Q := Real.exp (-((5 * D) ^ (9 / 10 : ℝ))) / Real.exp (8 * D)
  let U_Q : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad_Q ^ 2 }
  have hU_Q_open : IsOpen U_Q :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  have hp0_U : ofReal2 p₀ ∈ U_Q := by
    show ‖(p₀.1 : ℂ)‖ ^ 2 + ‖(p₀.2 : ℂ)‖ ^ 2 < rad_Q ^ 2
    have hlt : norm2 p₀ < rad_Q := (hp0_norm.trans_lt hD_196).trans_le hrad_ge
    have hsq : p₀.1 ^ 2 + p₀.2 ^ 2 = (norm2 p₀) ^ 2 := by rw [norm2, Real.sq_sqrt (normSq2_nonneg p₀)]; rfl
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq]
    exact pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num)
  let B_IQ : ℝ := C_B_eff * (2 + (2 * (C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5)) ^ C_B_eff
  have hsb_IQ : ∀ i ∈ I_Q, (F.sec k).stepBound (orb i) ≤ B_IQ ∧ (F.sec k).stepBound (orb' i) ≤ B_IQ := by
    have hK_gen : ∀ (o1 o2 : ℤ) (hf : ℤ → ℝ),
        ((o1 < 0 ∧ 0 < o2) ∨ (o2 < 0 ∧ 0 < o1)) →
        (∀ s : ℤ, min o2 0 ≤ s → s ≤ max o2 0 → hf s + x ≤ 4 * D + C_B_eff) →
        (∀ s : ℤ, min o1 o2 ≤ s → s ≤ max o1 o2 →
          (min ((s - o1).natAbs : ℝ) ((s - o2).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B_eff - C_B_eff ≤ hf s + x) →
        (0 - o2).natAbs ≤ 2 * ⌈(C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ)⌉₊ + 1 := fun o1 o2 hf ho hhi hlo => by
      refine qSide_dist_le_two_K (oP' := o1) (oQ' := o2) (t := 0) (K := ⌈(C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ)⌉₊)
        (by rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1, h2, le_rfl, h2.le⟩; exact Or.inr ⟨h1, h2, h1.le, le_rfl⟩)
        fun s hs1 hs2 => ?_
      set dm : ℕ := min (s - o1).natAbs (s - o2).natAbs
      have hcast : (dm : ℝ) = min ((s - o1).natAbs : ℝ) ((s - o2).natAbs : ℝ) := by exact_mod_cast Nat.cast_min _ _
      have h1 : (dm : ℝ) ^ (4 / 5 : ℝ) / C_B_eff ≤ 4 * D + 2 * C_B_eff := by
        rw [hcast]; linarith only [hlo s (by rcases ho with h1 | h2 <;> omega) (by rcases ho with h1 | h2 <;> omega), hhi s hs1 hs2]
      have hrp : (dm : ℝ) ^ (4 / 5 : ℝ) ≤ C_B_eff * (4 * D + 2 * C_B_eff) :=
        ((div_le_iff₀ (by linarith only [hCBeff1])).mp h1).trans_eq (by ring)
      have hle : (dm : ℝ) ≤ (C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ) := by
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg dm) _) hrp (by norm_num : (0 : ℝ) ≤ 5 / 4)
        rwa [← Real.rpow_mul (Nat.cast_nonneg dm), show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at h2
      exact (Nat.cast_le (α := ℝ)).mp (hle.trans (Nat.le_ceil _))
    have h0_o := hK_gen o_other o h hord_anc hH_anc_hi fun s hs1 hs2 => by
      rw [min_comm ((s - o_other).natAbs : ℝ)]; rw [min_comm] at hs1; rw [max_comm] at hs2
      linarith only [hend_anc s hs1 hs2]
    have h0_o' := hK_gen oP' oQ' h' (by rcases hord_Q with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega)) hH'_hi hend'_x
    have hceil_le : (⌈(C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ)⌉₊ : ℝ) ≤ (C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)).le
    intro i hi; simp only [I_Q, Finset.mem_Icc] at hi
    have ho := abs_le.mp hoQ_diff
    have hd1 : ((i - o).natAbs : ℝ) ≤ 2 * (C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5 := by
      have hn : (i - o).natAbs ≤ 2 * ⌈(C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ)⌉₊ + K_sh + 1 := by omega
      have hc : ((i - o).natAbs : ℝ) ≤ 2 * (⌈(C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ)⌉₊ : ℝ) + (K_sh : ℝ) + 1 := by exact_mod_cast hn
      linarith only [hc, hceil_le]
    have hd2 : ((i - oQ').natAbs : ℝ) ≤ 2 * (C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ) + (K_sh : ℝ) + 5 := by
      have hn : (i - oQ').natAbs ≤ 2 * ⌈(C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ)⌉₊ + K_sh + 1 := by omega
      have hc : ((i - oQ').natAbs : ℝ) ≤ 2 * (⌈(C_B_eff * (4 * D + 2 * C_B_eff)) ^ (5 / 4 : ℝ)⌉₊ : ℝ) + (K_sh : ℝ) + 1 := by exact_mod_cast hn
      linarith only [hc, hceil_le]
    have hmn1 : 0 ≤ min ((i - o).natAbs : ℝ) ((i - o_other).natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmn2 : 0 ≤ min ((i - oP').natAbs : ℝ) ((i - oQ').natAbs : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine ⟨(hsb_anc i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hmn1])
      (by linarith only [min_le_left ((i - o).natAbs : ℝ) ((i - o_other).natAbs : ℝ), hd1]) (by linarith only [hCBeff1])) (by linarith only [hCBeff1])),
      (hsb_rc i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hmn2])
        (by linarith only [min_le_right ((i - oP').natAbs : ℝ) ((i - oQ').natAbs : ℝ), hd2]) (by linarith only [hCBeff1])) (by linarith only [hCBeff1]))⟩
  have hΦ_small : ∀ i ∈ I_Q, ∀ j ∈ I_Q,
      norm2C (Φ_Q j (ofReal2 p₀)) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      norm2C (Φ_Q j (ofReal2 p₀)) < (4 * ((F.sec k).stepBound (orb' i)) ^ 2)⁻¹ := fun i hi j hj => by
    have him := (hΦ_reg j hj).2.2.1 p₀.1 p₀.2 hp0_U
    have hre := norm2C_eq_norm2_re him.1 him.2
    have hle := (hΦ_196 p₀ hp0_norm j hj).1
    have hlt_B : Real.exp (-187 * D) < (4 * B_IQ ^ 2)⁻¹ := by
      rw [lt_inv_comm₀ (Real.exp_pos _) (by dsimp [B_IQ]; positivity), inv_eq_one_div]
      exact (lt_div_iff₀ (Real.exp_pos _)).mpr (by linarith only [hD_187])
    have hB1 : (4 * B_IQ ^ 2)⁻¹ ≤ (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by
      have hBpos : 0 < (F.sec k).stepBound (orb i) := by linarith [(hgerm_gc _ (hcons.2 i).1).2.1]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBpos.le (hsb_IQ i hi).1 2) (by norm_num))
    have hB2 : (4 * B_IQ ^ 2)⁻¹ ≤ (4 * ((F.sec k).stepBound (orb' i)) ^ 2)⁻¹ := by
      have hBpos : 0 < (F.sec k).stepBound (orb' i) := by linarith [(hgerm_gc _ (hcons'.2 i).1).2.1]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBpos.le (hsb_IQ i hi).2 2) (by norm_num))
    rw [show ofReal2 p₀ = ((p₀.1 : ℂ), (p₀.2 : ℂ)) from rfl, hre]
    exact ⟨(hle.trans_lt hlt_B).trans_le hB1, (hle.trans_lt hlt_B).trans_le hB2⟩
  have hpos_J : ∃ m₀ : ℤ,
      F.phaseLift k (orb J) + (ofReal2 disp_Q).1.re = F.phaseLift k (orb' J) + (m₀ : ℝ) + (Φ_Q J (ofReal2 p₀)).1.re ∧
      (F.sec k).energy (orb J) + (ofReal2 disp_Q).2.re = (F.sec k).energy (orb' J) + (Φ_Q J (ofReal2 p₀)).2.re := by
    refine ⟨m_turn, ?_, ?_⟩ <;> [rw [hΦ_tQ _ hp0_U]; rw [hΦ_tQ _ hp0_U]] <;> simp [ofReal2, p₀] <;> ring
  have hsub_out : ∀ i ∈ Set.Icc (min J a) (max J a), i ∈ I_Q := fun i hi => by
    have hJm := Finset.mem_Icc.mp hJ_I; have ham := Finset.mem_Icc.mp ha_I
    simp only [Set.mem_Icc] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub_in : ∀ i ∈ Set.Icc (min J 0) (max J 0), i ∈ I_Q := fun i hi => by
    have hJm := Finset.mem_Icc.mp hJ_I; have h0m := Finset.mem_Icc.mp h0_I
    simp only [Set.mem_Icc] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm_out := shifted_real_orbit_match F (t₁ := min J a) (t₂ := max J a) (t₀ := J)
    (u₂ := fun i => Φ_Q i (ofReal2 p₀)) (min_le_left _ _) (le_max_left _ _) hC hh1 hh2 hh3 hC₁ hgc_emb hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc
    (fun i => ⟨(hcons.2 i).1, (hcons.2 i).2.2.1⟩) (fun i => ⟨(hcons'.2 i).1, (hcons'.2 i).2.2.1⟩)
    hu_out_real (fun i hi => (hΦ_reg i (hsub_out i hi)).2.2.1 p₀.1 p₀.2 hp0_U)
    (fun i hi1 hi2 => (hout_q i hi1 hi2).2.2)
    (fun i hi1 hi2 => (hΦ_step i (Finset.mem_Icc.mp (hsub_out i ⟨hi1, hi2.le⟩)).1 (by have := (Finset.mem_Icc.mp (hsub_out (i + 1) ⟨by omega, hi2⟩)).2; omega) _ hp0_U).2)
    (fun i hi1 hi2 => by
      have hq := hout_q i hi1 hi2
      have hφi := hΦ_small i (hsub_out i ⟨hi1, hi2.le⟩) i (hsub_out i ⟨hi1, hi2.le⟩)
      have hφn := hΦ_small i (hsub_out i ⟨hi1, hi2.le⟩) (i + 1) (hsub_out (i + 1) ⟨by omega, hi2⟩)
      have hB1 : 0 < (F.sec k).stepBound (orb i) := by linarith [(hgerm_gc _ (hcons.2 i).1).2.1]
      have hB2 : 0 < (F.sec k).stepBound (orb' i) := by linarith [(hgerm_gc _ (hcons'.2 i).1).2.1]
      have h24 : (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ + (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ = (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by field_simp; ring
      have h24' : (4 * ((F.sec k).stepBound (orb' i)) ^ 2)⁻¹ < (2 * ((F.sec k).stepBound (orb' i)) ^ 2)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) (by positivity)]; nlinarith only [hB2]
      exact ⟨by linarith only [hq.1, hφi.1, h24], by linarith only [hq.2.1, hφn.1, h24], hφi.2.trans h24', hφn.2.trans h24'⟩)
    hsh_J (by rw [hu_out_J]; exact hpos_J)
  have hm_in := shifted_real_orbit_match F (t₁ := min J 0) (t₂ := max J 0) (t₀ := J)
    (u₂ := fun i => Φ_Q i (ofReal2 p₀)) (min_le_left _ _) (le_max_left _ _) hC hh1 hh2 hh3 hC₁ hgc_emb hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc
    (fun i => ⟨(hcons.2 i).1, (hcons.2 i).2.2.1⟩) (fun i => ⟨(hcons'.2 i).1, (hcons'.2 i).2.2.1⟩)
    hu_in_real (fun i hi => (hΦ_reg i (hsub_in i hi)).2.2.1 p₀.1 p₀.2 hp0_U)
    (fun i hi1 hi2 => (hin_q i hi1 hi2).2.2)
    (fun i hi1 hi2 => (hΦ_step i (Finset.mem_Icc.mp (hsub_in i ⟨hi1, hi2.le⟩)).1 (by have := (Finset.mem_Icc.mp (hsub_in (i + 1) ⟨by omega, hi2⟩)).2; omega) _ hp0_U).2)
    (fun i hi1 hi2 => by
      have hq := hin_q i hi1 hi2
      have hφi := hΦ_small i (hsub_in i ⟨hi1, hi2.le⟩) i (hsub_in i ⟨hi1, hi2.le⟩)
      have hφn := hΦ_small i (hsub_in i ⟨hi1, hi2.le⟩) (i + 1) (hsub_in (i + 1) ⟨by omega, hi2⟩)
      have hB1 : 0 < (F.sec k).stepBound (orb i) := by linarith [(hgerm_gc _ (hcons.2 i).1).2.1]
      have hB2 : 0 < (F.sec k).stepBound (orb' i) := by linarith [(hgerm_gc _ (hcons'.2 i).1).2.1]
      have h24 : (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ + (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ = (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by field_simp; ring
      have h24' : (4 * ((F.sec k).stepBound (orb' i)) ^ 2)⁻¹ < (2 * ((F.sec k).stepBound (orb' i)) ^ 2)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) (by positivity)]; nlinarith only [hB2]
      exact ⟨by linarith only [hq.1, hφi.1, h24], by linarith only [hq.2.1, hφn.1, h24], hφi.2.trans h24', hφn.2.trans h24'⟩)
    hsh_J (by rw [hu_in_J]; exact hpos_J)
  have hm0 := hm_in.1 0 ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨m_z, hx0, hw0⟩ := hm0.2
  have hpos_diff : norm2 ((F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
      (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) - ((u_in 0).1.re, (u_in 0).2.re)) ≤ Real.exp (-187 * D) := by
    have hrew : (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
        (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) - ((u_in 0).1.re, (u_in 0).2.re) =
        -(((Φ_Q 0 (ofReal2 p₀)).1.re, (Φ_Q 0 (ofReal2 p₀)).2.re)) := by
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] <;> [linarith only [hx0]; linarith only [hw0]]
    rw [hrew, norm2_neg_eq]
    exact (hΦ_196 p₀ hp0_norm 0 h0_I).1
  have hpos_tot : norm2 (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
      (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x) := by
    have htri := norm2_add_le
      ((F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0), (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) -
        ((u_in 0).1.re, (u_in 0).2.re)) ((u_in 0).1.re, (u_in 0).2.re)
    rw [sub_add_cancel] at htri
    have hex : Real.exp (-187 * D) ≤ Real.exp (-187 * (x / 2)) := Real.exp_le_exp.mpr (by linarith only [hD_ge_halfx])
    linarith only [htri, hpos_diff, hZ_norm_le, hex, hx_Z2]
  let D_re (i : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun p q => (DΦ_Q i (ofReal2 p₀) p q).re
  have hDJ_eq1 : D_re J = 1 := by
    have hda : HasFDerivAt (Φ_Q J) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (ofReal2 p₀) := by
      have hev : Φ_Q J =ᶠ[𝓝 (ofReal2 p₀)] id :=
        Filter.eventually_of_mem (hU_Q_open.mem_nhds hp0_U) fun ζ hζ => hΦ_tQ ζ hζ
      exact (hasFDerivAt_id (ofReal2 p₀)).congr_of_eventuallyEq hev
    have hfd := hda.fderiv
    ext a' b'
    have hw := (hΦ_reg J hJ_I).2.2.2 (ofReal2 p₀) hp0_U (if b' = 0 then (1, 0) else (0, 1))
    rw [hfd] at hw
    fin_cases a' <;> fin_cases b' <;>
      [simpa [D_re] using (congrArg (fun p : ℂ × ℂ => p.1.re) hw).symm;
       simpa [D_re] using (congrArg (fun p : ℂ × ℂ => p.1.re) hw).symm;
       simpa [D_re] using (congrArg (fun p : ℂ × ℂ => p.2.re) hw).symm;
       simpa [D_re] using (congrArg (fun p : ℂ × ℂ => p.2.re) hw).symm]
  have hdet_inv : ∀ i ∈ I_Q, (D_re i).det ≠ 0 ∧
      eucOpNorm ((D_re i)⁻¹ - (transferMat (F.sec k).returnDeriv orb' J i)⁻¹) ≤
        64 * (Real.exp (8 * D)) ^ 2 * Real.exp (-178 * D) := fun i hi =>
    matrix_inv_sub_bound (Real.one_le_exp (by linarith only [hD20])) (Real.exp_pos _).le
      (transferMat_det (fun t => (hcons'.2 t).2.2.2.1) J i) (hQ_tr J hJ_I i hi) (hΦ_196 p₀ hp0_norm i hi).2 hD_inv
  have hblk_out := blockCompCLM_eq_DΦ_mul_inv (F := F) (k := k) (orb := orb') (Φ := Φ_Q) (DΦ := DΦ_Q)
    hU_Q_open hp0_U (min_le_max : min J a ≤ max J a)
    (fun i hi => ⟨(hΦ_reg i (hsub_out i hi)).2.1, (hΦ_reg i (hsub_out i hi)).2.2.1, (hΦ_reg i (hsub_out i hi)).2.2.2⟩)
    (fun i hi1 hi2 ζ hζ => hΦ_step i (Finset.mem_Icc.mp (hsub_out i ⟨hi1, hi2.le⟩)).1 (by have := (Finset.mem_Icc.mp (hsub_out (i + 1) ⟨by omega, hi2⟩)).2; omega) ζ hζ)
    (fun i _ _ => (hgerm_gc _ (hcons'.2 i).1).2.2.2.2.2) (hdet_inv (min J a) (hsub_out _ ⟨le_rfl, min_le_max⟩)).1
  have hblk_in := blockCompCLM_eq_DΦ_mul_inv (F := F) (k := k) (orb := orb') (Φ := Φ_Q) (DΦ := DΦ_Q)
    hU_Q_open hp0_U (min_le_max : min J 0 ≤ max J 0)
    (fun i hi => ⟨(hΦ_reg i (hsub_in i hi)).2.1, (hΦ_reg i (hsub_in i hi)).2.2.1, (hΦ_reg i (hsub_in i hi)).2.2.2⟩)
    (fun i hi1 hi2 ζ hζ => hΦ_step i (Finset.mem_Icc.mp (hsub_in i ⟨hi1, hi2.le⟩)).1 (by have := (Finset.mem_Icc.mp (hsub_in (i + 1) ⟨by omega, hi2⟩)).2; omega) ζ hζ)
    (fun i _ _ => (hgerm_gc _ (hcons'.2 i).1).2.2.2.2.2) (hdet_inv (min J 0) (hsub_in _ ⟨le_rfl, min_le_max⟩)).1
  have hLaJ : ∀ w : ℂ × ℂ, L_aJ w = matAppComplex (D_re a)⁻¹ w := by
    have heq_m := hm_out.2.2
    cases goNeg_out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_out hLaJ_blk
    · rw [min_eq_left hord_out.le, max_eq_right hord_out.le] at heq_m hblk_out
      have hL : ∀ w, blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ)))) (u_out (J + (s : ℤ))))
          (a - J).toNat w = matAppComplex (D_re a) w := fun w => by
        rw [heq_m, hblk_out w]; change matAppComplex (D_re a * (D_re J)⁻¹) w = _; rw [hDJ_eq1, inv_one, Matrix.mul_one]
      exact clm_eq_matAppComplex_of_comp_inv (hdet_inv a ha_I).1 hL hLaJ_blk
    · rw [min_eq_right hord_out.le, max_eq_left hord_out.le] at heq_m hblk_out
      intro w; rw [← hLaJ_blk, heq_m, hblk_out w]; change matAppComplex (D_re J * (D_re a)⁻¹) w = _; rw [hDJ_eq1, Matrix.one_mul]
  have hLJz : ∀ w : ℂ × ℂ, L_Jz w = matAppComplex (D_re 0) w := by
    have heq_m := hm_in.2.2
    cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in hLJz_blk
    · rw [min_eq_left hord_in.le, max_eq_right hord_in.le] at heq_m hblk_in
      intro w; rw [hLJz_blk, show (-J).toNat = (0 - J).toNat by omega, heq_m, hblk_in w]
      change matAppComplex (D_re 0 * (D_re J)⁻¹) w = _; rw [hDJ_eq1, inv_one, Matrix.mul_one]
    · rw [min_eq_right hord_in.le, max_eq_left hord_in.le] at heq_m hblk_in
      have hL : ∀ w, blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ))) (u_in (s : ℤ))) J.toNat w =
          matAppComplex (D_re 0)⁻¹ w := fun w => by
        have h1 := (congrArg (fun f : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => f w) heq_m).trans (hblk_in w)
        simp only [zero_add, show (J - 0).toNat = J.toNat by omega] at h1
        rw [h1]; change matAppComplex (D_re J * (D_re 0)⁻¹) w = _; rw [hDJ_eq1, Matrix.one_mul]
      have hdet_inv0 : ((D_re 0)⁻¹).det ≠ 0 := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (hdet_inv 0 h0_I).1
      intro w; rw [clm_eq_matAppComplex_of_comp_inv hdet_inv0 hL hLJz_blk w, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet_inv 0 h0_I).1)]
  refine ⟨hm0.1.symm, ⟨m_z, hpos_diff, hpos_tot⟩, D_re 0 * (D_re a)⁻¹, fun w => ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hLaJ, hLJz, ← matAppComplex_mul]
  · have hT_comp : transferMat (F.sec k).returnDeriv orb' a 0 =
        transferMat (F.sec k).returnDeriv orb' J 0 * (transferMat (F.sec k).returnDeriv orb' J a)⁻¹ := by
      rw [transferMat_inv (fun t => (hcons'.2 t).2.2.2.1) J a, ← transferMat_comp (fun t => (hcons'.2 t).2.2.2.1) a J 0]
    rw [hT_comp]
    have hTa_inv : eucOpNorm (transferMat (F.sec k).returnDeriv orb' J a)⁻¹ ≤ Real.exp (8 * D) := by
      rw [transferMat_inv (fun t => (hcons'.2 t).2.2.2.1) J a]; exact hQ_tr a ha_I J hJ_I
    exact (eucOpNorm_mul_sub_mul_le (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le (by positivity)
      (hQ_tr J hJ_I 0 h0_I) hTa_inv (hΦ_196 p₀ hp0_norm 0 h0_I).2 (hdet_inv a ha_I).2).trans hD_150

lemma valley_row_branch_match {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k x M₀ C₁ : ℝ}
    {orb orb' : ℤ → Torus} {h h' : ℤ → ℝ} {e e' : ℤ → ℝ × ℝ}
    {J a : ℤ} {v : ℝ × ℝ} {param : ℝ} {goNeg_out goNeg_in : Bool}
    {u_out u_in : ℤ → ℂ × ℂ} {L_aJ L_Jz : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hC : 0 < C) (hh1 : 0 < h_mult k) (hh2 : h_mult k < 1) (hh3 : (M₀ + 2) * h_mult k < C / 4)
    (hC₁ : 2 ≤ C₁) (hx_pos : 0 < x)
    (hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀)
    (hper_cyl : ∀ i : Bool, ∀ x0 w0 : ℝ, |h_mult k * w0| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x0 + 1 : ℝ) : ℂ), (w0 : ℂ)) =
          ((F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x0 : ℂ), (w0 : ℂ))).2)))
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
    (hord_out : if goNeg_out then a < J else J < a) (hord_in : if goNeg_in then 0 < J else J < 0)
    (hZ_norm_le : norm2 ((u_in 0).1.re, (u_in 0).2.re) ≤ Real.exp (-(9995 / 10000 : ℝ) * x))
    (hu_out_real : ∀ i ∈ Set.Icc (min J a) (max J a), (u_out i).1.im = 0 ∧ (u_out i).2.im = 0)
    (hu_in_real : ∀ i ∈ Set.Icc (min J 0) (max J 0), (u_in i).1.im = 0 ∧ (u_in i).2.im = 0)
    (hout_q : ∀ i : ℤ, min J a ≤ i → i < max J a →
      norm2C (u_out i) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      norm2C (u_out (i + 1)) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      u_out (i + 1) = centeredSectionLiftStep F k (orb i) (u_out i))
    (hin_q : ∀ i : ℤ, min J 0 ≤ i → i < max J 0 →
      norm2C (u_in i) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      norm2C (u_in (i + 1)) < (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ∧
      u_in (i + 1) = centeredSectionLiftStep F k (orb i) (u_in i))
    (hu_out_J : u_out J = ofReal2 ((Real.exp (-(h J) - x) * param / det2 (e J) v) • v))
    (hu_in_J : u_in J = ofReal2 ((Real.exp (-(h J) - x) * param / det2 (e J) v) • v))
    (hsh_J : (F.sec k).sheet (orb J) = (F.sec k).sheet (orb' J))
    (hdisp_P : ∃ m_turn : ℤ,
      (F.phaseLift k (orb' J) + (m_turn : ℝ) - F.phaseLift k (orb J),
        (F.sec k).energy (orb' J) - (F.sec k).energy (orb J)) =
        (Real.exp (-(h J) - x) * param / det2 (e J) v) • v)
    (hLaJ_blk : if goNeg_out then
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ)))) (u_out (a + (s : ℤ)))) (J - a).toNat = L_aJ
      else
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ)))) (u_out (J + (s : ℤ)))) (a - J).toNat).comp L_aJ =
          ContinuousLinearMap.id ℂ (ℂ × ℂ))
    (hLJz_blk : if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ))) (u_in (s : ℤ))) J.toNat).comp L_Jz =
          ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ)))) (u_in (J + (s : ℤ)))) (-J).toNat) :
    (F.sec k).sheet (orb' 0) = (F.sec k).sheet (orb 0) ∧
    (∃ m_z : ℤ,
      norm2 ((F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
        (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) - ((u_in 0).1.re, (u_in 0).2.re)) ≤ 0 ∧
      norm2 (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
        (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) ≤ Real.exp (-(9994 / 10000 : ℝ) * x)) ∧
    ∃ M_T : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ w : ℂ × ℂ, (L_Jz.comp L_aJ) w = matAppComplex M_T w) ∧
      eucOpNorm (M_T - transferMat (F.sec k).returnDeriv orb' a 0) ≤ 0 := by
  obtain ⟨m_turn, hdisp⟩ := hdisp_P
  have hpos_J : ∃ m₀ : ℤ,
      F.phaseLift k (orb J) + (ofReal2 ((Real.exp (-(h J) - x) * param / det2 (e J) v) • v)).1.re =
        F.phaseLift k (orb' J) + (m₀ : ℝ) + ((0 : ℂ), (0 : ℂ)).1.re ∧
      (F.sec k).energy (orb J) + (ofReal2 ((Real.exp (-(h J) - x) * param / det2 (e J) v) • v)).2.re =
        (F.sec k).energy (orb' J) + ((0 : ℂ), (0 : ℂ)).2.re := by
    have h1 := congrArg Prod.fst hdisp; have h2 := congrArg Prod.snd hdisp
    refine ⟨m_turn, ?_, ?_⟩ <;> simp only [ofReal2, Complex.ofReal_re, Complex.zero_re, add_zero] <;> linarith only [h1, h2]
  have hstep0 : ∀ i : ℤ, ((0 : ℂ), (0 : ℂ)) = centeredSectionLiftStep F k (orb' i) (0, 0) := fun i => by
    simp [centeredSectionLiftStep]
  have hm_out := shifted_real_orbit_match F (t₁ := min J a) (t₂ := max J a) (t₀ := J)
    (u₂ := fun _ => (0, 0)) (min_le_left _ _) (le_max_left _ _) hC hh1 hh2 hh3 hC₁ hgc_emb hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc
    (fun i => ⟨(hcons.2 i).1, (hcons.2 i).2.2.1⟩) (fun i => ⟨(hcons'.2 i).1, (hcons'.2 i).2.2.1⟩)
    hu_out_real (fun _ _ => ⟨rfl, rfl⟩) (fun i hi1 hi2 => (hout_q i hi1 hi2).2.2) (fun i _ _ => hstep0 i)
    (fun i hi1 hi2 => by
      have hq := hout_q i hi1 hi2; have h0 : norm2C ((0 : ℂ), (0 : ℂ)) = 0 := by simp [norm2C]
      have hB1 : 0 < (F.sec k).stepBound (orb i) := by linarith [(hgerm_gc _ (hcons.2 i).1).2.1]
      have hB2 : 0 < (F.sec k).stepBound (orb' i) := by linarith [(hgerm_gc _ (hcons'.2 i).1).2.1]
      have h24 : (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) (by positivity)]; nlinarith only [hB1]
      simp only [h0, add_zero]; exact ⟨hq.1.trans h24, hq.2.1.trans h24, by positivity, by positivity⟩)
    hsh_J (by rw [hu_out_J]; exact hpos_J)
  have hm_in := shifted_real_orbit_match F (t₁ := min J 0) (t₂ := max J 0) (t₀ := J)
    (u₂ := fun _ => (0, 0)) (min_le_left _ _) (le_max_left _ _) hC hh1 hh2 hh3 hC₁ hgc_emb hper_cyl hinj_cyl hsb_gc hback_deep hgerm_gc
    (fun i => ⟨(hcons.2 i).1, (hcons.2 i).2.2.1⟩) (fun i => ⟨(hcons'.2 i).1, (hcons'.2 i).2.2.1⟩)
    hu_in_real (fun _ _ => ⟨rfl, rfl⟩) (fun i hi1 hi2 => (hin_q i hi1 hi2).2.2) (fun i _ _ => hstep0 i)
    (fun i hi1 hi2 => by
      have hq := hin_q i hi1 hi2; have h0 : norm2C ((0 : ℂ), (0 : ℂ)) = 0 := by simp [norm2C]
      have hB1 : 0 < (F.sec k).stepBound (orb i) := by linarith [(hgerm_gc _ (hcons.2 i).1).2.1]
      have hB2 : 0 < (F.sec k).stepBound (orb' i) := by linarith [(hgerm_gc _ (hcons'.2 i).1).2.1]
      have h24 : (4 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) (by positivity)]; nlinarith only [hB1]
      simp only [h0, add_zero]; exact ⟨hq.1.trans h24, hq.2.1.trans h24, by positivity, by positivity⟩)
    hsh_J (by rw [hu_in_J]; exact hpos_J)
  have hm0 := hm_in.1 0 ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨m_z, hx0, hw0⟩ := hm0.2
  have hpos_eq : (F.phaseLift k (orb' 0) + (m_z : ℝ) - F.phaseLift k (orb 0),
      (F.sec k).energy (orb' 0) - (F.sec k).energy (orb 0)) = ((u_in 0).1.re, (u_in 0).2.re) := by
    ext <;> simp only [Complex.zero_re, add_zero] at hx0 hw0 <;> [linarith only [hx0]; linarith only [hw0]]
  have hLaJ : ∀ w : ℂ × ℂ, L_aJ w = matAppComplex (transferMat (F.sec k).returnDeriv orb' a J) w := by
    have heq_m := hm_out.2.2
    cases goNeg_out <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_out hLaJ_blk
    · rw [min_eq_left hord_out.le, max_eq_right hord_out.le] at heq_m
      have hL := fun w => (congrArg (fun f : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => f w) heq_m).trans
        (blockCompCLM_eq_transferMat hord_out.le (fun s _ => hfd_zero_rc (J + (s : ℤ))) w)
      intro w
      rw [clm_eq_matAppComplex_of_comp_inv (by rw [transferMat_det (fun t => (hcons'.2 t).2.2.2.1)]; exact one_ne_zero) hL hLaJ_blk w,
        ← transferMat_inv (fun t => (hcons'.2 t).2.2.2.1) J a]
    · rw [min_eq_right hord_out.le, max_eq_left hord_out.le] at heq_m
      intro w; rw [← hLaJ_blk, heq_m]
      exact blockCompCLM_eq_transferMat hord_out.le (fun s _ => hfd_zero_rc (a + (s : ℤ))) w
  have hLJz : ∀ w : ℂ × ℂ, L_Jz w = matAppComplex (transferMat (F.sec k).returnDeriv orb' J 0) w := by
    have heq_m := hm_in.2.2
    cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in hLJz_blk
    · rw [min_eq_left hord_in.le, max_eq_right hord_in.le] at heq_m
      intro w; rw [hLJz_blk, show (-J).toNat = (0 - J).toNat by omega, heq_m]
      exact blockCompCLM_eq_transferMat hord_in.le (fun s _ => hfd_zero_rc (J + (s : ℤ))) w
    · rw [min_eq_right hord_in.le, max_eq_left hord_in.le] at heq_m
      have h0s : (fun s : ℕ => (0 : ℤ) + (s : ℤ)) = (fun s : ℕ => (s : ℤ)) := funext fun _ => zero_add _
      have hL : ∀ w, blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ))) (u_in (s : ℤ))) J.toNat w =
          matAppComplex (transferMat (F.sec k).returnDeriv orb' 0 J) w := fun w => by
        rw [show J.toNat = (J - 0).toNat by omega]
        simpa [h0s] using (congrArg (fun f : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => f w) heq_m).trans
          (blockCompCLM_eq_transferMat hord_in.le (fun s _ => hfd_zero_rc (0 + (s : ℤ))) w)
      intro w
      rw [clm_eq_matAppComplex_of_comp_inv (by rw [transferMat_det (fun t => (hcons'.2 t).2.2.2.1)]; exact one_ne_zero) hL hLJz_blk w,
        ← transferMat_inv (fun t => (hcons'.2 t).2.2.2.1) 0 J]
  refine ⟨hm0.1.symm, ⟨m_z, ?_, ?_⟩, transferMat (F.sec k).returnDeriv orb' a 0, fun w => ?_, ?_⟩
  · rw [hpos_eq, sub_self]; simp [norm2, normSq2]
  · rw [hpos_eq]; exact hZ_norm_le.trans (Real.exp_le_exp.mpr (by linarith only [hx_pos]))
  · rw [ContinuousLinearMap.comp_apply, hLaJ, hLJz, ← matAppComplex_mul,
      ← transferMat_comp (fun t => (hcons'.2 t).2.2.2.1) a J 0]
  · rw [sub_self]; exact eucOpNorm_le_of_norm2_le 0 le_rfl fun w => by simp [matApp, norm2, normSq2]

lemma valley_dir_conclude {e'a e'0 e0 : ℝ × ℝ} {M_T T_true : Matrix (Fin 2) (Fin 2) ℝ}
    {Y_c D0_c Bz_c dZ_c : ℂ × ℂ} {U_c : ℂ} {x h'a C_B_eff C_hsh A_in : ℝ}
    (he'a : norm2 e'a = 1) (he'0 : norm2 e'0 = 1) (he0 : norm2 e0 = 1) (hdot : 0 ≤ dot2 e'0 e0)
    (hTtrue : matApp T_true e'a = Real.exp (-h'a) • e'0)
    (hY_im : Y_c.1.im = 0 ∧ Y_c.2.im = 0) (hD0_im : D0_c.1.im = 0 ∧ D0_c.2.im = 0)
    (hBz_im : Bz_c.1.im = 0 ∧ Bz_c.2.im = 0) (hU_im : U_c.im = 0)
    (hdZ_eq : Bz_c = (Real.exp x : ℂ) • dZ_c)
    (hMT_Y_c : matAppComplex M_T Y_c = dZ_c)
    (hD0Y_c : Step3.det2C D0_c Y_c = 1)
    (hdet_c : Step3.det2C (matAppComplex M_T (1, 0)) (matAppComplex M_T (0, 1)) = 1)
    (hEq12_c : (Real.exp (-x) : ℂ) • matAppComplex M_T D0_c =
      ((Step3.det2C (ofReal2 e0) Bz_c)⁻¹ • ofReal2 e0) + (((Real.exp (-2 * x) : ℂ) * U_c) • Bz_c))
    (hD0_bd_c : norm2C D0_c ≤ 4 * Real.exp (x / 100 + C_B_eff))
    (hU_bd_c : ‖(Real.exp (-2 * x) : ℂ) * U_c‖ ≤ Real.exp (-(95 / 10000 : ℝ) * x))
    (hBz_le : norm2 (Bz_c.1.re, Bz_c.2.re) ≤ A_in * (2 + x / 6) ^ A_in + 2)
    (hha_le : h'a ≤ -(99 / 100 : ℝ) * x + C_B_eff + C_hsh)
    (hδT : eucOpNorm (M_T - T_true) ≤ Real.exp (-150 * (x / 2)))
    (hx_dir : Real.sqrt 2 * (Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2 +
      (4 * Real.exp (x / 100 + C_B_eff)) * Real.exp (-(199 / 100 : ℝ) * x + C_B_eff + C_hsh) * (A_in * (2 + x / 6) ^ A_in + 2) +
      (1 + Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2) *
        Real.exp (-(99 / 100 : ℝ) * x + C_B_eff + C_hsh) * Real.exp (-150 * (x / 2))) ≤
      Real.exp (-(93 / 10000 : ℝ) * x)) :
    norm2 (e'0 - e0) ≤ Real.exp (-(93 / 10000 : ℝ) * x) := by
  let D0_r : ℝ × ℝ := (D0_c.1.re, D0_c.2.re)
  let Y_r : ℝ × ℝ := (Y_c.1.re, Y_c.2.re)
  let Bz_r : ℝ × ℝ := (Bz_c.1.re, Bz_c.2.re)
  have hY_eq : Y_c = ofReal2 Y_r := by
    ext <;> [exact Complex.ext (by simp [ofReal2, Y_r]) (by simp [ofReal2, hY_im.1]);
             exact Complex.ext (by simp [ofReal2, Y_r]) (by simp [ofReal2, hY_im.2])]
  have hD0_eq : D0_c = ofReal2 D0_r := by
    ext <;> [exact Complex.ext (by simp [ofReal2, D0_r]) (by simp [ofReal2, hD0_im.1]);
             exact Complex.ext (by simp [ofReal2, D0_r]) (by simp [ofReal2, hD0_im.2])]
  have hBz_eq : Bz_c = ofReal2 Bz_r := by
    ext <;> [exact Complex.ext (by simp [ofReal2, Bz_r]) (by simp [ofReal2, hBz_im.1]);
             exact Complex.ext (by simp [ofReal2, Bz_r]) (by simp [ofReal2, hBz_im.2])]
  have hU_eq : U_c = (U_c.re : ℂ) := Complex.ext (by simp) (by simp [hU_im])
  have hMT_det : M_T.det = 1 := by
    have h1 := congrArg Complex.re hdet_c
    simp only [Step3.det2C, matAppComplex, mul_one, mul_zero, add_zero, zero_add, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, Complex.one_re] at h1
    rw [Matrix.det_fin_two]; linarith only [h1]
  have hMT_Y : matApp M_T Y_r = Real.exp (-x) • Bz_r := by
    have hdZ : dZ_c = ofReal2 (Real.exp (-x) • Bz_r) := by
      have h1 : dZ_c = (Real.exp (-x) : ℂ) • Bz_c := by
        rw [hdZ_eq]
        have hex : (Real.exp (-x) : ℂ) * (Real.exp x : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; simp
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_assoc, hex, one_mul]
      rw [h1, hBz_eq]; ext <;> simp [ofReal2]
    rw [hY_eq, hdZ] at hMT_Y_c
    ext
    · have h1 := congrArg (fun p : ℂ × ℂ => p.1.re) hMT_Y_c
      simpa only [matApp, matAppComplex, ofReal2, Prod.smul_fst, smul_eq_mul, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] using h1
    · have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hMT_Y_c
      simpa only [matApp, matAppComplex, ofReal2, Prod.smul_snd, smul_eq_mul, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] using h2
  have hD0Y : det2 D0_r Y_r = 1 := by
    rw [hD0_eq, hY_eq] at hD0Y_c; simpa [Step3.det2C, ofReal2, det2] using congrArg Complex.re hD0Y_c
  have hEq12_r : Real.exp (-x) • matApp M_T D0_r =
      ((det2 e0 Bz_r)⁻¹ • e0) + ((Real.exp (-2 * x) * U_c.re) • Bz_r) := by
    rw [hD0_eq, hBz_eq, hU_eq] at hEq12_c
    have hdetC : Step3.det2C (ofReal2 e0) (ofReal2 Bz_r) = ((det2 e0 Bz_r : ℝ) : ℂ) := by
      unfold Step3.det2C ofReal2 det2; push_cast; rfl
    rw [hdetC, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at hEq12_c
    ext
    · have h1 := congrArg (fun p : ℂ × ℂ => p.1.re) hEq12_c
      simpa only [matApp, matAppComplex, ofReal2, Prod.smul_fst, Prod.fst_add, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] using h1
    · have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hEq12_c
      simpa only [matApp, matAppComplex, ofReal2, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] using h2
  have hD0_bd : norm2 D0_r ≤ 4 * Real.exp (x / 100 + C_B_eff) := by
    rwa [← norm2C_eq_norm2_re hD0_im.1 hD0_im.2]
  have hU_abs : |Real.exp (-2 * x) * U_c.re| ≤ Real.exp (-(95 / 10000 : ℝ) * x) := by
    have h1 : ‖(Real.exp (-2 * x) : ℂ) * U_c‖ = |Real.exp (-2 * x) * U_c.re| := by
      conv_lhs => rw [hU_eq, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    rwa [← h1]
  have hvd := valley_dir_diff_from_eq12 he'a he'0 he0 hdot hMT_det hTtrue hMT_Y hD0Y hD0_bd hEq12_r hδT
  refine hvd.trans ((mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)).trans hx_dir)
  have hBz_nn : 0 ≤ norm2 Bz_r := Real.sqrt_nonneg _
  have ht1 : |Real.exp (-2 * x) * U_c.re| * (norm2 Bz_r) ^ 2 ≤
      Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2 :=
    mul_le_mul hU_abs (pow_le_pow_left₀ hBz_nn hBz_le 2) (sq_nonneg _) (Real.exp_pos _).le
  have ht2 : (4 * Real.exp (x / 100 + C_B_eff)) * Real.exp (h'a - x) * norm2 Bz_r ≤
      (4 * Real.exp (x / 100 + C_B_eff)) * Real.exp (-(199 / 100 : ℝ) * x + C_B_eff + C_hsh) *
        (A_in * (2 + x / 6) ^ A_in + 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hha_le])) (by positivity))
      hBz_le hBz_nn (by positivity)
  have ht3 : (1 + |Real.exp (-2 * x) * U_c.re| * (norm2 Bz_r) ^ 2) * Real.exp h'a * Real.exp (-150 * (x / 2)) ≤
      (1 + Real.exp (-(95 / 10000 : ℝ) * x) * (A_in * (2 + x / 6) ^ A_in + 2) ^ 2) *
        Real.exp (-(99 / 100 : ℝ) * x + C_B_eff + C_hsh) * Real.exp (-150 * (x / 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [ht1]) (Real.exp_le_exp.mpr hha_le) (Real.exp_pos _).le (by positivity))
      (Real.exp_pos _).le
  linarith only [ht1, ht2, ht3]

end

end SmallParameterStandardMap.R22.Step6
