module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b1b_ShiftedOutwardConv

@[expose] public section

/-!
# R22 Step 6a2c2b2a1: Anchor Schedule/Frame Bridges & Polydisk Jacobian Limits

First half of `Step6a2c2b2a`:
1. `adj2` (`2 × 2` adjugate = inverse when `det = 1`), `anchor_hK_all`, `anchor_frame_and_cross`.
2. `germMatC_im_zero_of_real`, `germRealMat_comp_holo`, `polydisk_germRealMat_comp_tendsto`:
   entrywise uniform convergence (with 1st derivative) of `s ↦ germRealMat (Ψ n) (u n s).re`.
3. `outLimStep_canon_eval_and_mat` and `tendstoUniformlyOn_mul_with_deriv`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. `2 × 2` Adjugate Helper & Anchor Schedule/Frame Bridges -/

/-- Explicit `2 × 2` adjugate matrix `adj2 M = M⁻¹` whenever `M.det = 1`. -/
def adj2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

lemma adj2_eq_inv_of_det_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    adj2 M = M⁻¹ := by
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  ext a b; fin_cases a <;> fin_cases b <;> simp [adj2]

lemma adj2_det (M : Matrix (Fin 2) (Fin 2) ℝ) : (adj2 M).det = M.det := by
  simp [adj2, Matrix.det_fin_two]; ring

lemma adj2_mul_self_of_det_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    adj2 M * M = 1 := by
  rw [adj2_eq_inv_of_det_one hdet]
  exact Matrix.nonsing_inv_mul M (by rw [hdet]; exact isUnit_one)

lemma self_mul_adj2_of_det_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    M * adj2 M = 1 := by
  rw [adj2_eq_inv_of_det_one hdet]
  exact Matrix.mul_nonsing_inv M (by rw [hdet]; exact isUnit_one)

/-- Verifies the integer-shift kick-amplitude identity `hK_all` for `anc.EA` from
`GoodTwoPeakOmega.anchor_P / anchor_Q` and `labels`. -/
lemma anchor_hK_all {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hDp : 0 < D_plus) {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx : ℕ} {ω : T.Ω}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) {idx : ℕ} (hidx : idx < M_idx) {isP : Bool}
    (anc : AnchorArcData T deg M_idx ω idx isP) :
    ∀ j : ℤ,
      let sh_j : Bool := if 0 < anc.EA.S.s₀ then anc.EA.S.i₀ else if j % 2 = 0 then anc.EA.S.i₀ else !anc.EA.S.i₀
      anc.EA.A * anc.EA.d.entry ((anc.EA.i_sched.val : ℤ) + j).natAbs =
        2 * Real.pi * (sheetD anc.EA.S.D_plus anc.EA.S.D_minus
          (if anc.EA.S.inwardFwd then sh_j else if 0 < anc.EA.S.s₀ then sh_j else !sh_j) / |anc.EA.S.s₀|) := by
  have hD_eq := anc.hEA_D
  have hs_eq : anc.EA.S.s₀ = if isP then T.sP idx ω else T.sQ idx ω := anc.hEA_s₀
  have hfwd_eq : anc.EA.S.inwardFwd = if isP then T.pOnLeft else !T.pOnLeft := anc.hEA_fwd
  have hA_eq : anc.EA.A = (if isP then T.P_mark idx ω else T.Q_mark idx ω).label.scale := anc.hEA_A
  have hd_eq : anc.EA.d = (if isP then T.P_mark idx ω else T.Q_mark idx ω).label.schedule := anc.hEA_d_sched
  have hi_eq : anc.EA.i_sched.val = (if isP then T.P_mark idx ω else T.Q_mark idx ω).point.1.val := anc.hEA_i_sched
  let sh_in : Bool := if anc.EA.S.inwardFwd then anc.EA.S.i₀ else if 0 < anc.EA.S.s₀ then anc.EA.S.i₀ else !anc.EA.S.i₀
  have hA_form : anc.EA.A = 2 * Real.pi * (if 0 < anc.EA.S.s₀ then sheetD D_plus D_minus sh_in else D_plus) / |anc.EA.S.s₀| := by
    cases isP
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs_eq hfwd_eq hA_eq
      obtain ⟨sh₀, hsh₀_ev, hsc, _⟩ := hω.anchor_Q idx hidx
      have hsh_eq : anc.EA.S.i₀ = sh₀ := by
        obtain ⟨n, hn1, hn2⟩ := (anc.EA.S.hsh0.and hsh₀_ev).exists
        rw [anc.hEA_ks, anc.hEA_orb, anc.hEA_o] at hn1
        simp only [Bool.false_eq_true, ↓reduceIte] at hn1
        exact hn1.symm.trans hn2
      have hshin : sh_in = (if T.pOnLeft then (if 0 < T.sQ idx ω then sh₀ else !sh₀) else sh₀) := by
        dsimp only [sh_in]; rw [hfwd_eq, hs_eq, hsh_eq]; cases T.pOnLeft <;> simp
      rw [hshin, hA_eq, hs_eq]; exact hsc
    · simp only [↓reduceIte] at hs_eq hfwd_eq hA_eq
      obtain ⟨sh₀, hsh₀_ev, hsc, _⟩ := hω.anchor_P idx hidx
      have hsh_eq : anc.EA.S.i₀ = sh₀ := by
        obtain ⟨n, hn1, hn2⟩ := (anc.EA.S.hsh0.and hsh₀_ev).exists
        rw [anc.hEA_ks, anc.hEA_orb, anc.hEA_o] at hn1
        simp only [↓reduceIte] at hn1
        exact hn1.symm.trans hn2
      have hshin : sh_in = (if T.pOnLeft then sh₀ else if 0 < T.sP idx ω then sh₀ else !sh₀) := by
        dsimp only [sh_in]; rw [hfwd_eq, hs_eq, hsh_eq]
      rw [hshin, hA_eq, hs_eq]; exact hsc
  have hd_form : anc.EA.d = (if 0 < anc.EA.S.s₀ then .constant else .alternating (D_minus / D_plus)) := by
    cases isP
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs_eq hd_eq
      rw [hd_eq, hs_eq]; exact (hω.labels.2.2.2 idx).2.2.2.1
    · simp only [↓reduceIte] at hs_eq hd_eq
      rw [hd_eq, hs_eq]; exact (hω.labels.2.2.1 idx).2.2.2.1
  have hi_form : anc.EA.i_sched.val = (if 0 < anc.EA.S.s₀ then 0 else if sh_in then 0 else 1) := by
    cases isP
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs_eq hfwd_eq hi_eq
      obtain ⟨sh₀, hsh₀_ev, _, hpt, _⟩ := hω.anchor_Q idx hidx
      have hsh_eq : anc.EA.S.i₀ = sh₀ := by
        obtain ⟨n, hn1, hn2⟩ := (anc.EA.S.hsh0.and hsh₀_ev).exists
        rw [anc.hEA_ks, anc.hEA_orb, anc.hEA_o] at hn1
        simp only [Bool.false_eq_true, ↓reduceIte] at hn1
        exact hn1.symm.trans hn2
      have hshin : sh_in = (if T.pOnLeft then (if 0 < T.sQ idx ω then sh₀ else !sh₀) else sh₀) := by
        dsimp only [sh_in]; rw [hfwd_eq, hs_eq, hsh_eq]; cases T.pOnLeft <;> simp
      rw [hshin, hi_eq, hs_eq]; exact hpt
    · simp only [↓reduceIte] at hs_eq hfwd_eq hi_eq
      obtain ⟨sh₀, hsh₀_ev, _, hpt, _⟩ := hω.anchor_P idx hidx
      have hsh_eq : anc.EA.S.i₀ = sh₀ := by
        obtain ⟨n, hn1, hn2⟩ := (anc.EA.S.hsh0.and hsh₀_ev).exists
        rw [anc.hEA_ks, anc.hEA_orb, anc.hEA_o] at hn1
        simp only [↓reduceIte] at hn1
        exact hn1.symm.trans hn2
      have hshin : sh_in = (if T.pOnLeft then sh₀ else if 0 < T.sP idx ω then sh₀ else !sh₀) := by
        dsimp only [sh_in]; rw [hfwd_eq, hs_eq, hsh_eq]
      rw [hshin, hi_eq, hs_eq]; exact hpt
  intro j
  have hentry : anc.EA.d.entry ((anc.EA.i_sched.val : ℤ) + j).natAbs =
      (if 0 < anc.EA.S.s₀ then SineSchedule.constant else SineSchedule.alternating (D_minus / D_plus)).entry
        (((if 0 < anc.EA.S.s₀ then 0 else if sh_in then 0 else 1 : ℕ) : ℤ) + j).natAbs := by
    rw [hi_form, hd_form]
  dsimp only
  rw [hD_eq.1, hD_eq.2, hA_form, hentry]
  by_cases hpos : 0 < anc.EA.S.s₀
  · simp only [hpos, ↓reduceIte, SineSchedule.entry, mul_one]
    have h1 : sh_in = anc.EA.S.i₀ := by dsimp only [sh_in]; simp [hpos]
    have h2 : (if anc.EA.S.inwardFwd = true then anc.EA.S.i₀ else anc.EA.S.i₀) = anc.EA.S.i₀ := by
      cases anc.EA.S.inwardFwd <;> rfl
    rw [h1, h2]; ring
  · simp only [hpos, ↓reduceIte, SineSchedule.entry]
    have hshin_neg : sh_in = (if anc.EA.S.inwardFwd then anc.EA.S.i₀ else !anc.EA.S.i₀) := by
      dsimp only [sh_in]; simp [hpos]
    have hsh_rhs : (if anc.EA.S.inwardFwd then (if j % 2 = 0 then anc.EA.S.i₀ else !anc.EA.S.i₀)
        else !(if j % 2 = 0 then anc.EA.S.i₀ else !anc.EA.S.i₀)) =
        (if j % 2 = 0 then sh_in else !sh_in) := by
      rw [hshin_neg]
      by_cases hfwd : anc.EA.S.inwardFwd = true <;> by_cases hj : j % 2 = 0 <;> simp [hfwd, hj]
    rw [hsh_rhs]
    have hpar_z : ∀ z : ℤ, z.natAbs % 2 = 0 ↔ z % 2 = 0 := fun z => by omega
    have hpar : (((if sh_in = true then 0 else 1 : ℕ) : ℤ) + j).natAbs % 2 = 0 ↔
        (if j % 2 = 0 then sh_in else !sh_in) = true := by
      rw [hpar_z]
      cases sh_in <;> by_cases hj : j % 2 = 0 <;> simp [hj] <;> omega
    by_cases hev : (((if sh_in = true then 0 else 1 : ℕ) : ℤ) + j).natAbs % 2 = 0
    · simp only [hev, ↓reduceIte, hpar.mp hev, sheetD]; ring
    · have hfb : (if j % 2 = 0 then sh_in else !sh_in) = false :=
        Bool.eq_false_iff.mpr fun ht => hev (hpar.mpr ht)
      simp only [hev, hfb, Bool.false_eq_true, ↓reduceIte, sheetD]
      have hDp_ne : D_plus ≠ 0 := hDp.ne'
      field_simp [hDp_ne]

/-- Connects `inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd` to `r22FrameFamily`, proving
`B.det ≠ 0`, initial regularity `(hbr₀, hreg₀)`, and sample regularity `(E_t, χ_t, hbr_t, hreg_t)`
at every grid sample `t_lim` (`1 ≤ m ≤ M_idx`). -/
lemma anchor_frame_and_cross {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hR23 : RegularProfilesProp) (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx : ℕ} {ω : T.Ω}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) {idx : ℕ} (_hidx : idx < M_idx) {isP : Bool}
    (anc : AnchorArcData T deg M_idx ω idx isP) :
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    let W := if isP then T.P_mark idx ω else T.Q_mark idx ω
    let z_lift := if anc.EA.S.inwardFwd then (anc.EA.S.q₀, anc.EA.S.p₀) else matApp reversalFrame (anc.EA.S.q₀, anc.EA.S.p₀)
    B = r22FrameFamily D_plus D_minus (r22FrameIdx D_plus D_minus (!anc.EA.S.inwardFwd) W.encode) W.label.scale ∧
    B.det ≠ 0 ∧
    B.det * det2 anc.EA.E_ang anc.EA.Y_ang = 1 ∧
    (∃ χ₀ : ℝ, IsScheduleRegular anc.EA.A anc.EA.d (anc.EA.i_sched, radianLiftProj z_lift) anc.EA.E_ang anc.EA.Y_ang χ₀) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ M_idx →
      let t_lim := if isP then T.t_pos (m - 1) ω else T.s_pos (m - 1) ω
      ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
        B.det * det2 E_t (deriv (anc.EA.C_canon.Γ 0) t_lim) = 1 ∧
        IsScheduleRegular anc.EA.A anc.EA.d (anc.EA.i_sched, radianLiftProj (anc.EA.C_canon.Γ 0 t_lim))
          E_t (deriv (anc.EA.C_canon.Γ 0) t_lim) χ_t) := by
  intro B W z_lift
  have hB_eq : B = r22FrameFamily D_plus D_minus
      (r22FrameIdx D_plus D_minus (!anc.EA.S.inwardFwd) W.encode) W.label.scale ∧
      B.det = W.label.multiplier := by
    cases isP
    · have hs := anc.hEA_s₀; have hf := anc.hEA_fwd
      simp only [Bool.false_eq_true, ↓reduceIte] at hs hf
      have hlab := hω.labels.2.2.2 idx
      have hfr := r22FrameFamily_r22FrameIdx_eq hDp hDm T.pOnLeft (T.Q_mark idx ω) hlab.1 hlab.2.2.1 hlab.2.2.2.2
      have hBeq' : B = if T.pOnLeft then actionFrame (T.sQ idx ω) * reversalFrame else actionFrame (T.sQ idx ω) := by
        dsimp only [B, inwardFrame]; rw [hs, hf]; cases T.pOnLeft <;> simp
      have hnot : (!anc.EA.S.inwardFwd) = T.pOnLeft := by rw [hf]; simp
      have hW_eq : W = T.Q_mark idx ω := rfl
      rw [hnot, hW_eq, hfr.1, ← hBeq']; exact ⟨rfl, by rw [hBeq', ← hfr.1]; exact hfr.2⟩
    · have hs := anc.hEA_s₀; have hf := anc.hEA_fwd
      simp only [↓reduceIte] at hs hf
      have hlab := hω.labels.2.2.1 idx
      have hmul : (T.P_mark idx ω).label.multiplier =
          (if !T.pOnLeft then (1 : ℝ) else -1) * T.sP idx ω / (2 * Real.pi) ^ 2 := by
        rw [hlab.2.2.1]; cases T.pOnLeft <;> simp
      have hfr := r22FrameFamily_r22FrameIdx_eq hDp hDm (!T.pOnLeft) (T.P_mark idx ω) hlab.1 hmul hlab.2.2.2.2
      have hBeq' : B = if !T.pOnLeft then actionFrame (T.sP idx ω) * reversalFrame else actionFrame (T.sP idx ω) := by
        dsimp only [B, inwardFrame]; rw [hs, hf]; cases T.pOnLeft <;> simp
      have hnot : (!anc.EA.S.inwardFwd) = !T.pOnLeft := by rw [hf]
      have hW_eq : W = T.P_mark idx ω := rfl
      rw [hnot, hW_eq, hfr.1, ← hBeq']; exact ⟨rfl, by rw [hBeq', ← hfr.1]; exact hfr.2⟩
  have hB_det_ne : B.det ≠ 0 := by rw [hB_eq.2]; exact W.label.multiplier_ne_zero
  have hbr0 : B.det * det2 anc.EA.E_ang anc.EA.Y_ang = 1 := by
    rw [hB_eq.2, anc.hEA_E, anc.hEA_Y]; exact W.bracket_one
  have hreg_W : ∃ χ₀ : ℝ, IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ₀ := by
    cases isP
    · exact (hω.reg_marks.2 idx).2.2
    · exact (hω.reg_marks.1 idx).2.2
  have hcross_W : ∀ m : ℕ, 1 ≤ m → m ≤ M_idx →
      let t_lim := if isP then T.t_pos (m - 1) ω else T.s_pos (m - 1) ω
      let z₀ := canonicalRadianLift W.point.2
      let z_t := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t_lim))
      let y_t := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t_lim
      let e_t := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y t_lim
      B.det * det2 e_t y_t = 1 ∧ ∃ χ_t : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_t e_t y_t χ_t := by
    intro m _ _
    cases isP
    · have hnot : (!anc.EA.S.inwardFwd) = T.pOnLeft := by rw [anc.hEA_fwd]; simp
      have hcr := hω.cross_Q (m - 1) idx
      dsimp only [W] at hB_eq ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hB_eq ⊢
      rw [hnot] at hB_eq; rw [hB_eq.1]; exact hcr
    · have hnot : (!anc.EA.S.inwardFwd) = !T.pOnLeft := by rw [anc.hEA_fwd]; simp
      have hcr := hω.cross_P idx (m - 1)
      dsimp only [W] at hB_eq ⊢; simp only [↓reduceIte] at hB_eq ⊢
      rw [hnot] at hB_eq; rw [hB_eq.1]; exact hcr
  have hA_eq : anc.EA.A = W.label.scale := anc.hEA_A
  have hd_eq : anc.EA.d = W.label.schedule := anc.hEA_d_sched
  have hi_eq : anc.EA.i_sched.val = W.point.1.val := anc.hEA_i_sched
  have hE_eq : anc.EA.E_ang = W.E := anc.hEA_E
  have hY_eq : anc.EA.Y_ang = W.Y := anc.hEA_Y
  have hzl_eq : z_lift = canonicalRadianLift W.point.2 := anc.hEA_lift
  have htr_reg : ∀ (d₁ d₂ : SineSchedule) (hd : d₁ = d₂) (i₁ : Fin d₁.period) (i₂ : Fin d₂.period)
      (hi : i₁.val = i₂.val) (A : ℝ) (z₀ E Y : ℝ × ℝ) (χ : ℝ),
      IsScheduleRegular A d₂ (i₂, radianLiftProj z₀) E Y χ →
      IsScheduleRegular A d₁ (i₁, radianLiftProj z₀) E Y χ := by
    intro d₁ d₂ hd i₁ i₂ hi A z₀ E Y χ hr; subst hd; have := Fin.ext hi; subst this; exact hr
  have hreg_EA : ∃ χ₀ : ℝ, IsScheduleRegular anc.EA.A anc.EA.d (anc.EA.i_sched, radianLiftProj z_lift)
      anc.EA.E_ang anc.EA.Y_ang χ₀ := by
    obtain ⟨χ₀, hχ₀⟩ := hreg_W
    have hpt_eq : (W.point.1, radianLiftProj (canonicalRadianLift W.point.2)) = W.point := by
      ext <;> [rfl; exact congrArg Prod.fst (radianLiftProj_canonicalRadianLift W.point.2);
        exact congrArg Prod.snd (radianLiftProj_canonicalRadianLift W.point.2)]
    refine ⟨χ₀, ?_⟩
    rw [hA_eq, hE_eq, hY_eq, hzl_eq]
    exact htr_reg anc.EA.d W.label.schedule hd_eq anc.EA.i_sched W.point.1 hi_eq
      W.label.scale (canonicalRadianLift W.point.2) W.E W.Y χ₀ (by rwa [hpt_eq])
  refine ⟨hB_eq.1, hB_det_ne, hbr0, hreg_EA, fun m hm1 hmM => ?_⟩
  obtain ⟨χ₀, hχ₀⟩ := hreg_EA
  have hΓ_eq := (borelGamma_eq_of_regular hR23 anc.hA_pos hB_det_ne hbr0 hχ₀).2 anc.EA.C_canon
  have hsh_eq := borelShearSeries_eq_of_regular hR23 anc.hA_pos hB_det_ne hbr0 hχ₀ anc.EA.C_canon
  let t_lim := if isP then T.t_pos (m - 1) ω else T.s_pos (m - 1) ω
  obtain ⟨hbr_w, χ_t, hreg_w⟩ := hcross_W m hm1 hmM
  let E_w := borelCurveE B W.label.scale W.label.schedule W.point.1 (canonicalRadianLift W.point.2) W.Y t_lim
  have hcast_deriv : borelGammaDeriv anc.EA.A anc.EA.d anc.EA.i_sched.val z_lift anc.EA.Y_ang 0 t_lim =
      borelGammaDeriv W.label.scale W.label.schedule W.point.1.val (canonicalRadianLift W.point.2) W.Y 0 t_lim := by
    rw [hA_eq, hzl_eq, hY_eq, hi_eq, hd_eq]
  have hcast_gamma : borelGamma anc.EA.A anc.EA.d anc.EA.i_sched.val z_lift anc.EA.Y_ang 0 t_lim =
      borelGamma W.label.scale W.label.schedule W.point.1.val (canonicalRadianLift W.point.2) W.Y 0 t_lim := by
    rw [hA_eq, hzl_eq, hY_eq, hi_eq, hd_eq]
  refine ⟨E_w, χ_t, ?_, ?_⟩
  · rw [← hsh_eq.1 0 t_lim, hcast_deriv]; exact hbr_w
  · rw [← hΓ_eq 0 t_lim, ← hsh_eq.1 0 t_lim, hcast_gamma, hcast_deriv, hA_eq]
    exact htr_reg anc.EA.d W.label.schedule hd_eq anc.EA.i_sched W.point.1 hi_eq W.label.scale _ E_w _ χ_t hreg_w

/-! ## 2. Uniform Convergence of `germRealMat (Ψ n) (u n s).re` & Its Derivative -/

/-- Real-valuedness of `germMatC g (x, y)` for holomorphic real-preserving `g`. -/
lemma germMatC_im_zero_of_real {g : ℂ × ℂ → ℂ × ℂ} {x y R : ℝ}
    (hgd : DifferentiableOn ℂ g (ball ((0 : ℂ), (0 : ℂ)) R))
    (hxy : ((x : ℂ), (y : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R)
    (hgr : ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R →
      (g (u, v)).1.im = 0 ∧ (g (u, v)).2.im = 0) :
    ∀ a b : Fin 2, (germMatC g ((x : ℂ), (y : ℂ)) a b).im = 0 := by
  intro a b
  have hda := hgd.differentiableAt (isOpen_ball.mem_nhds hxy)
  have hxy_n : max |x| |y| < R := by
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at hxy; exact hxy
  have hδ_pos : 0 < R - max |x| |y| := by linarith
  have hpart1 : HasDerivAt (fun t : ℝ => g ((x + t : ℝ), (y : ℝ))) (fderiv ℂ g (x, y) (1, 0)) 0 := by
    have h1' : HasDerivAt (fun t : ℝ => ((x + t : ℝ) : ℂ)) (1 : ℂ) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add x).ofReal_comp; simpa using this
    have hc : HasDerivAt (fun t : ℝ => (((x + t : ℝ) : ℂ), (y : ℂ))) ((1 : ℂ), (0 : ℂ)) 0 :=
      h1'.prodMk (hasDerivAt_const (0 : ℝ) (y : ℂ))
    have hg0 : HasFDerivAt g ((fderiv ℂ g (x, y)).restrictScalars ℝ) ((((x + (0 : ℝ) : ℝ) : ℂ), (y : ℂ))) := by
      simpa only [add_zero] using hda.hasFDerivAt.restrictScalars ℝ
    exact hg0.comp_hasDerivAt 0 hc
  have hpart2 : HasDerivAt (fun t : ℝ => g ((x : ℝ), (y + t : ℝ))) (fderiv ℂ g (x, y) (0, 1)) 0 := by
    have h2' : HasDerivAt (fun t : ℝ => ((y + t : ℝ) : ℂ)) (1 : ℂ) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add y).ofReal_comp; simpa using this
    have hc : HasDerivAt (fun t : ℝ => ((x : ℂ), ((y + t : ℝ) : ℂ))) ((0 : ℂ), (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (x : ℂ)).prodMk h2'
    have hg0 : HasFDerivAt g ((fderiv ℂ g (x, y)).restrictScalars ℝ) ((x : ℂ), ((y + (0 : ℝ) : ℝ) : ℂ)) := by
      simpa only [add_zero] using hda.hasFDerivAt.restrictScalars ℝ
    exact hg0.comp_hasDerivAt 0 hc
  have him0 : ∀ {f : ℝ → ℂ} {v : ℂ}, HasDerivAt f v 0 → (∀ᶠ t in 𝓝 (0 : ℝ), (f t).im = 0) → v.im = 0 := by
    intro f v hfv hev
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hfv).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), (g ((x + t : ℝ), (y : ℝ))).1.im = 0 ∧ (g ((x + t : ℝ), (y : ℝ))).2.im = 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    refine hgr (x + t) y ?_
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (lt_of_le_of_lt (abs_add_le x t) (by linarith [le_max_left |x| |y|]))
      (lt_of_le_of_lt (le_max_right |x| |y|) hxy_n)
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), (g ((x : ℝ), (y + t : ℝ))).1.im = 0 ∧ (g ((x : ℝ), (y + t : ℝ))).2.im = 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    refine hgr x (y + t) ?_
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (lt_of_le_of_lt (le_max_left |x| |y|) hxy_n)
      (lt_of_le_of_lt (abs_add_le y t) (by linarith [le_max_right |x| |y|]))
  fin_cases a <;> fin_cases b
  · exact him0 ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hpart1) (hev1.mono fun _ h => h.1)
  · exact him0 ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hpart2) (hev2.mono fun _ h => h.1)
  · exact him0 ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hpart1) (hev1.mono fun _ h => h.2)
  · exact him0 ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hpart2) (hev2.mono fun _ h => h.2)

/-- Chain rule for `germRealMat` of two composed holomorphic real-preserving maps `g ∘ f`. -/
lemma germRealMat_comp_holo {g f : ℂ × ℂ → ℂ × ℂ} {p q : ℝ × ℝ}
    (hg : DifferentiableAt ℂ g (ofReal2 q)) (hf : DifferentiableAt ℂ f (ofReal2 p))
    (hfp : f (ofReal2 p) = ofReal2 q)
    (hgr : ∀ a b : Fin 2, (germMatC g (ofReal2 q) a b).im = 0)
    (hfr : ∀ a b : Fin 2, (germMatC f (ofReal2 p) a b).im = 0) :
    germRealMat (g ∘ f) p = germRealMat g q * germRealMat f p := by
  have hfd : fderiv ℂ (g ∘ f) (ofReal2 p) = (fderiv ℂ g (ofReal2 q)).comp (fderiv ℂ f (ofReal2 p)) := by
    have hg' : HasFDerivAt g (fderiv ℂ g (ofReal2 q)) (f (ofReal2 p)) := by rw [hfp]; exact hg.hasFDerivAt
    exact (hg'.comp (ofReal2 p) hf.hasFDerivAt).fderiv
  have hlin : ∀ (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (v : ℂ × ℂ),
      L v = v.1 • L (1, 0) + v.2 • L (0, 1) := fun L v => by
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
  have h10 := hlin (fderiv ℂ g (ofReal2 q)) (fderiv ℂ f (ofReal2 p) (1, 0))
  have h01 := hlin (fderiv ℂ g (ofReal2 q)) (fderiv ℂ f (ofReal2 p) (0, 1))
  have hg00 := hgr 0 0; have hg01 := hgr 0 1; have hg10 := hgr 1 0; have hg11 := hgr 1 1
  have hf00 := hfr 0 0; have hf01 := hfr 0 1; have hf10 := hfr 1 0; have hf11 := hfr 1 1
  simp only [germMatC, ofReal2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hg00 hg01 hg10 hg11 hf00 hf01 hf10 hf11 hfd h10 h01
  ext a b; fin_cases a <;> fin_cases b
  · simp [germRealMat, germMatC, Matrix.mul_apply, Fin.sum_univ_two, hfd, ContinuousLinearMap.comp_apply,
      h10, hg00, hg01, hf00, hf10]; ring
  · simp [germRealMat, germMatC, Matrix.mul_apply, Fin.sum_univ_two, hfd, ContinuousLinearMap.comp_apply,
      h01, hg00, hg01, hf01, hf11]; ring
  · simp [germRealMat, germMatC, Matrix.mul_apply, Fin.sum_univ_two, hfd, ContinuousLinearMap.comp_apply,
      h10, hg10, hg11, hf00, hf10]; ring
  · simp [germRealMat, germMatC, Matrix.mul_apply, Fin.sum_univ_two, hfd, ContinuousLinearMap.comp_apply,
      h01, hg10, hg11, hf01, hf11]; ring

/-- Entrywise holomorphicity of `germMatC g · a b` on any open set `U ⊆ ℂ × ℂ`. -/
lemma differentiableOn_germMatC_isOpen {g : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hgd : DifferentiableOn ℂ g U) (a b : Fin 2) :
    DifferentiableOn ℂ (fun ζ => germMatC g ζ a b) U := by
  have h1 : DifferentiableOn ℂ (fun ζ => (g ζ).1) U := differentiable_fst.comp_differentiableOn hgd
  have h2 : DifferentiableOn ℂ (fun ζ => (g ζ).2) U := differentiable_snd.comp_differentiableOn hgd
  let v : ℂ × ℂ := if b = 0 then (1, 0) else (0, 1)
  have heq : ∀ ζ ∈ U, germMatC g ζ a b =
      if a = 0 then fderiv ℂ (fun w => (g w).1) ζ v else fderiv ℂ (fun w => (g w).2) ζ v := fun ζ hζ => by
    have ha : DifferentiableAt ℂ g ζ := hgd.differentiableAt (hU.mem_nhds hζ)
    have hf1 : fderiv ℂ (fun w => (g w).1) ζ = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ g ζ) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    have hf2 : fderiv ℂ (fun w => (g w).2) ζ = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ g ζ) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    fin_cases a <;> fin_cases b <;> simp [germMatC, v, hf1, hf2, ContinuousLinearMap.comp_apply]
  refine DifferentiableOn.congr ?_ heq
  fin_cases a
  · simpa using SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod hU h1 v
  · simpa using SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod hU h2 v

/-- Entrywise holomorphicity of `germMatC g · a b` on an open polydisk `ball (0, 0) R`. -/
lemma differentiableOn_germMatC_ball {g : ℂ × ℂ → ℂ × ℂ} {R : ℝ}
    (hgd : DifferentiableOn ℂ g (ball ((0 : ℂ), (0 : ℂ)) R)) (a b : Fin 2) :
    DifferentiableOn ℂ (fun ζ => germMatC g ζ a b) (ball ((0 : ℂ), (0 : ℂ)) R) :=
  differentiableOn_germMatC_isOpen isOpen_ball hgd a b

/-- Entrywise entire holomorphicity of `germMatC g · a b` for entire `g : ℂ × ℂ → ℂ × ℂ`. -/
lemma differentiable_germMatC_entire {g : ℂ × ℂ → ℂ × ℂ} (hgd : Differentiable ℂ g) (a b : Fin 2) :
    Differentiable ℂ (fun ζ => germMatC g ζ a b) :=
  differentiableOn_univ.mp (differentiableOn_germMatC_isOpen isOpen_univ hgd.differentiableOn a b)

/-- Entrywise uniform convergence (with 1st derivative on `Icc (-R_in) R_in`) of the real Jacobian
`M n s = germRealMat (Ψ n) (u n s).re` along converging holomorphic curves `u n → u_lim`. -/
lemma polydisk_germRealMat_comp_tendsto
    {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ} {Ψ_lim : ℂ × ℂ → ℂ × ℂ}
    {u : ℕ → ℂ → ℂ × ℂ} {u_lim : ℂ → ℂ × ℂ} {R_Φ R_u : ℝ}
    (hRΦ : 2 < R_Φ) (_hRu : 0 < R_u)
    (hΨlim_diff : Differentiable ℂ Ψ_lim)
    (hΨ_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (Ψ n) (ball ((0 : ℂ), (0 : ℂ)) R_Φ))
    (hΨ_det : ∀ᶠ n in atTop, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_Φ, cJacDet (Ψ n) ζ = 1)
    (hΨ_real : ∀ᶠ n in atTop, ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_Φ →
      (Ψ n (x, y)).1.im = 0 ∧ (Ψ n (x, y)).2.im = 0)
    (hΨ_unif : TendstoUniformlyOn Ψ Ψ_lim atTop (closedBall ((0 : ℂ), (0 : ℂ)) R_Φ))
    (hulim_diff : Differentiable ℂ u_lim)
    (hulim_real : ∀ s : ℝ, (u_lim s).1.im = 0 ∧ (u_lim s).2.im = 0)
    (hulim_bd : ∀ w ∈ closedBall (0 : ℂ) R_u, ‖u_lim w‖ + 2 ≤ R_Φ)
    (hu_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (u n) (ball (0 : ℂ) (R_u + 1 / 2)))
    (hu_real : ∀ᶠ n in atTop, ∀ s : ℝ, |s| < R_u + 1 / 2 → (u n s).1.im = 0 ∧ (u n s).2.im = 0)
    (hu_unif : TendstoUniformlyOn u u_lim atTop (closedBall (0 : ℂ) R_u)) :
    let M : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun n s =>
      germRealMat (Ψ n) ((u n (s : ℂ)).1.re, (u n (s : ℂ)).2.re)
    let M_lim : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
      germRealMat Ψ_lim ((u_lim (s : ℂ)).1.re, (u_lim (s : ℂ)).2.re)
    (∀ᶠ n in atTop, ∀ s ∈ Ioo (-R_u) R_u,
      (M n s).det = 1 ∧
      (∀ a b : Fin 2, DifferentiableAt ℝ (fun t => M n t a b) s) ∧
      matApp (M n s) ((deriv (u n) (s : ℂ)).1.re, (deriv (u n) (s : ℂ)).2.re) =
        ((deriv (fun w => Ψ n (u n w)) (s : ℂ)).1.re, (deriv (fun w => Ψ n (u n w)) (s : ℂ)).2.re)) ∧
    (∀ R_in : ℝ, 0 < R_in → R_in < R_u → ∀ a b : Fin 2,
      TendstoUniformlyOn (fun n s => M n s a b) (fun s => M_lim s a b) atTop (Icc (-R_in) R_in) ∧
      TendstoUniformlyOn (fun n s => deriv (fun t => M n t a b) s)
        (fun s => deriv (fun t => M_lim t a b) s) atTop (Icc (-R_in) R_in)) := by
  intro M M_lim
  have h0_prod : ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) := rfl
  have h1 : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) R_u,
      u n w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R_Φ - 1) := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu_unif) (1 / 2) (by norm_num)] with n hn w hw
    have hdw := hn w hw; rw [dist_comm, dist_eq_norm] at hdw
    rw [mem_closedBall, h0_prod, dist_zero_right]
    have htri : ‖u n w‖ ≤ ‖u_lim w‖ + ‖u n w - u_lim w‖ := by
      have := norm_add_le (u_lim w) (u n w - u_lim w); simpa using this
    linarith [hulim_bd w hw, hdw]
  have h1_ball : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) R_u,
      u n w ∈ ball ((0 : ℂ), (0 : ℂ)) R_Φ :=
    h1.mono fun n hn w hw => closedBall_subset_ball (by linarith) (hn w hw)
  have hgerm_unif : ∀ a b : Fin 2,
      TendstoUniformlyOn (fun n ζ => germMatC (Ψ n) ζ a b) (fun ζ => germMatC Ψ_lim ζ a b)
        atTop (closedBall ((0 : ℂ), (0 : ℂ)) (R_Φ - 1)) := by
    intro a b
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hΨ_diff, (Metric.tendstoUniformlyOn_iff.mp hΨ_unif) (ε / 8) (by positivity)] with n hΨd hΨe ζ hζ
    have hdiff_sub : DifferentiableOn ℂ (fun ξ => Ψ n ξ - Ψ_lim ξ) (ball ((0 : ℂ), (0 : ℂ)) ((R_Φ - 1) + 1)) := by
      rw [sub_add_cancel]; exact hΨd.sub hΨlim_diff.differentiableOn
    have hbd_sub : ∀ ξ ∈ closedBall ((0 : ℂ), (0 : ℂ)) ((R_Φ - 1) + 1), ‖Ψ n ξ - Ψ_lim ξ‖ ≤ ε / 8 := fun ξ hξ => by
      rw [sub_add_cancel] at hξ
      have h := hΨe ξ hξ; rw [dist_comm, dist_eq_norm] at h; exact h.le
    have hfd := polydisk_fderiv_norm_le (R := R_Φ - 1) (ε := ε / 8) (by linarith) (by positivity) hdiff_sub hbd_sub hζ
    have hζ_in : ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_Φ := closedBall_subset_ball (by linarith) hζ
    have hda1 : DifferentiableAt ℂ (Ψ n) ζ := hΨd.differentiableAt (isOpen_ball.mem_nhds hζ_in)
    have hda2 : DifferentiableAt ℂ Ψ_lim ζ := hΨlim_diff.differentiableAt
    have hsub_fd : fderiv ℂ (fun ξ => Ψ n ξ - Ψ_lim ξ) ζ = fderiv ℂ (Ψ n) ζ - fderiv ℂ Ψ_lim ζ :=
      (hda1.hasFDerivAt.sub hda2.hasFDerivAt).fderiv
    rw [hsub_fd] at hfd
    have hdir : ∀ v : ℂ × ℂ, ‖v‖ ≤ 1 → ‖fderiv ℂ (Ψ n) ζ v - fderiv ℂ Ψ_lim ζ v‖ ≤ ε / 2 := fun v hv => by
      have hle := ContinuousLinearMap.le_opNorm (fderiv ℂ (Ψ n) ζ - fderiv ℂ Ψ_lim ζ) v
      have hmul : ‖fderiv ℂ (Ψ n) ζ - fderiv ℂ Ψ_lim ζ‖ * ‖v‖ ≤ (4 * (ε / 8)) * 1 :=
        mul_le_mul hfd hv (norm_nonneg _) (by positivity)
      simpa only [FunLike.coe_sub, Pi.sub_apply] using hle.trans (hmul.trans (by linarith))
    have h10 : ‖((1 : ℂ), (0 : ℂ))‖ ≤ 1 := by simp [Prod.norm_def]
    have h01 : ‖((0 : ℂ), (1 : ℂ))‖ ≤ 1 := by simp [Prod.norm_def]
    rw [dist_comm, dist_eq_norm]
    fin_cases a <;> fin_cases b
    · exact (norm_fst_le _).trans_lt ((hdir _ h10).trans_lt (by linarith))
    · exact (norm_fst_le _).trans_lt ((hdir _ h01).trans_lt (by linarith))
    · exact (norm_snd_le _).trans_lt ((hdir _ h10).trans_lt (by linarith))
    · exact (norm_snd_le _).trans_lt ((hdir _ h01).trans_lt (by linarith))
  have hMC_diff_lim : ∀ a b : Fin 2, Differentiable ℂ (fun w => germMatC Ψ_lim (u_lim w) a b) := fun a b =>
    (differentiable_germMatC_entire hΨlim_diff a b).comp hulim_diff
  have hMC_diff : ∀ᶠ n in atTop, ∀ a b : Fin 2,
      DifferentiableOn ℂ (fun w => germMatC (Ψ n) (u n w) a b) (ball (0 : ℂ) R_u) := by
    filter_upwards [hΨ_diff, hu_diff, h1_ball] with n hΨd hud huin a b
    exact (differentiableOn_germMatC_ball hΨd a b).comp
      (hud.mono (ball_subset_ball (by linarith))) fun w hw => huin w (ball_subset_closedBall hw)
  have hMC_unif : ∀ a b : Fin 2,
      TendstoUniformlyOn (fun n w => germMatC (Ψ n) (u n w) a b)
        (fun w => germMatC Ψ_lim (u_lim w) a b) atTop (closedBall (0 : ℂ) R_u) := by
    intro a b
    have hunifc := (isCompact_closedBall ((0 : ℂ), (0 : ℂ)) (R_Φ - 1)).uniformContinuousOn_of_continuous
      (differentiable_germMatC_entire hΨlim_diff a b).continuous.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hunifc (ε / 2) (by positivity)
    filter_upwards [h1, (Metric.tendstoUniformlyOn_iff.mp (hgerm_unif a b)) (ε / 2) (by positivity),
      (Metric.tendstoUniformlyOn_iff.mp hu_unif) δ hδ] with n hn hge hue w hw
    have hw_lim : u_lim w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R_Φ - 1) := by
      rw [mem_closedBall, h0_prod, dist_zero_right]; linarith [hulim_bd w hw]
    exact (dist_triangle _ (germMatC Ψ_lim (u n w) a b) _).trans_lt
      (by linarith [hge (u n w) (hn w hw), hδ_uc (u_lim w) hw_lim (u n w) (hn w hw) (hue w hw)])
  refine ⟨?_, fun R_in hRin_pos hRin_lt a b => ?_⟩
  · filter_upwards [hΨ_diff, hΨ_det, hΨ_real, hu_diff, hu_real, h1_ball, hMC_diff] with
        n hΨd hΨdet hΨr hud hur huin hMCd s hs
    have hs_abs : |s| < R_u := abs_lt.mpr hs
    have hs_b : (s : ℂ) ∈ ball (0 : ℂ) R_u := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs_abs
    have hur_s := hur s (by linarith)
    have hu_eq : u n (s : ℂ) = (((u n (s : ℂ)).1.re : ℂ), ((u n (s : ℂ)).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hur_s.1) (Complex.ext rfl hur_s.2)
    have hu_in : (((u n (s : ℂ)).1.re : ℂ), ((u n (s : ℂ)).2.re : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R_Φ := by
      rw [← hu_eq]; exact huin (s : ℂ) (ball_subset_closedBall hs_b)
    have him := germMatC_im_zero_of_real hΨd hu_in (fun x y hxy => hΨr x y (ball_subset_closedBall hxy))
    have hdet1 : (M n s).det = 1 := by
      have hcd := hΨdet _ hu_in
      have heq_c : ∀ a b : Fin 2, ((M n s a b : ℝ) : ℂ) = germMatC (Ψ n) (((u n (s : ℂ)).1.re : ℂ), ((u n (s : ℂ)).2.re : ℂ)) a b :=
        fun a b => Complex.ext rfl (by simp [him a b])
      have hdet_c : ((M n s).det : ℂ) = cJacDet (Ψ n) (((u n (s : ℂ)).1.re : ℂ), ((u n (s : ℂ)).2.re : ℂ)) := by
        simp only [Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul, heq_c]
        simp [germMatC, cJacDet]
      have : ((M n s).det : ℂ) = (1 : ℂ) := hdet_c.trans hcd
      exact_mod_cast this
    have hdiff_s : ∀ a b : Fin 2, DifferentiableAt ℝ (fun t => M n t a b) s := fun a b => by
      have hda := (hMCd a b).differentiableAt (isOpen_ball.mem_nhds hs_b)
      have hr_da : DifferentiableAt ℝ (fun t : ℝ => (germMatC (Ψ n) (u n (t : ℂ)) a b).re) s :=
        Complex.reCLM.differentiableAt.comp s ((hda.restrictScalars ℝ).comp s Complex.ofRealCLM.differentiableAt)
      refine hr_da.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => ?_)
      have ht_r := hur t (by linarith [abs_lt.mpr ht])
      have ht_eq : u n (t : ℂ) = (((u n (t : ℂ)).1.re : ℂ), ((u n (t : ℂ)).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl ht_r.1) (Complex.ext rfl ht_r.2)
      simp only [M, germRealMat, Matrix.of_apply, ← ht_eq]
    have htan : matApp (M n s) ((deriv (u n) (s : ℂ)).1.re, (deriv (u n) (s : ℂ)).2.re) =
        ((deriv (fun w => Ψ n (u n w)) (s : ℂ)).1.re, (deriv (fun w => Ψ n (u n w)) (s : ℂ)).2.re) := by
      have hda_u : DifferentiableAt ℂ (u n) (s : ℂ) :=
        hud.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith))
      have hda_Ψ : DifferentiableAt ℂ (Ψ n) (u n (s : ℂ)) :=
        hΨd.differentiableAt (isOpen_ball.mem_nhds (by rwa [hu_eq]))
      have hch : HasDerivAt (fun w => Ψ n (u n w)) (fderiv ℂ (Ψ n) (u n (s : ℂ)) (deriv (u n) (s : ℂ))) (s : ℂ) :=
        hda_Ψ.hasFDerivAt.comp_hasDerivAt (s : ℂ) hda_u.hasDerivAt
      have hu'_im : (deriv (u n) (s : ℂ)).1.im = 0 ∧ (deriv (u n) (s : ℂ)).2.im = 0 := by
        have hdu1 : HasDerivAt (fun t : ℝ => (u n (t : ℂ)).1) (deriv (u n) (s : ℂ)).1 s :=
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (s : ℂ) hda_u.hasDerivAt).comp_ofReal
        have hdu2 : HasDerivAt (fun t : ℝ => (u n (t : ℂ)).2) (deriv (u n) (s : ℂ)).2 s :=
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (s : ℂ) hda_u.hasDerivAt).comp_ofReal
        have h1' : HasDerivAt (fun t : ℝ => (u n (t : ℂ)).1.im) (deriv (u n) (s : ℂ)).1.im s :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdu1
        have h2' : HasDerivAt (fun t : ℝ => (u n (t : ℂ)).2.im) (deriv (u n) (s : ℂ)).2.im s :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdu2
        have hz1 : HasDerivAt (fun t : ℝ => (u n (t : ℂ)).1.im) 0 s :=
          (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => (hur t (by linarith [abs_lt.mpr ht])).1)
        have hz2 : HasDerivAt (fun t : ℝ => (u n (t : ℂ)).2.im) 0 s :=
          (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => (hur t (by linarith [abs_lt.mpr ht])).2)
        exact ⟨h1'.unique hz1, h2'.unique hz2⟩
      have hv_eq : deriv (u n) (s : ℂ) = ((deriv (u n) (s : ℂ)).1.re : ℂ) • ((1 : ℂ), (0 : ℂ)) +
          ((deriv (u n) (s : ℂ)).2.re : ℂ) • ((0 : ℂ), (1 : ℂ)) := by
        ext <;> apply Complex.ext <;> simp [hu'_im.1, hu'_im.2]
      rw [hch.deriv, hu_eq, hv_eq, map_add, map_smul, map_smul]
      ext <;> (simp [matApp, M, germRealMat, germMatC]; ring)
    exact ⟨hdet1, hdiff_s, htan⟩
  · have hsub_Icc : ∀ s ∈ Icc (-R_in) R_in, (s : ℂ) ∈ closedBall (0 : ℂ) R_u := fun s hs => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr hs).trans hRin_lt.le
    have hval_u : TendstoUniformlyOn (fun n s => M n s a b) (fun s => M_lim s a b) atTop (Icc (-R_in) R_in) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hu_real, (Metric.tendstoUniformlyOn_iff.mp (hMC_unif a b)) ε hε] with n hur hmc s hs
      have hsu := hsub_Icc s hs
      have hur_s := hur s (by linarith [abs_le.mpr hs])
      have hul_s := hulim_real s
      have heq1 : u n (s : ℂ) = (((u n (s : ℂ)).1.re : ℂ), ((u n (s : ℂ)).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl hur_s.1) (Complex.ext rfl hur_s.2)
      have heq2 : u_lim (s : ℂ) = (((u_lim (s : ℂ)).1.re : ℂ), ((u_lim (s : ℂ)).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl hul_s.1) (Complex.ext rfl hul_s.2)
      dsimp only [M, M_lim, germRealMat]
      rw [← heq1, ← heq2, Real.dist_eq]
      have hre : |(germMatC Ψ_lim (u_lim (s : ℂ)) a b).re - (germMatC (Ψ n) (u n (s : ℂ)) a b).re| ≤
          ‖germMatC Ψ_lim (u_lim (s : ℂ)) a b - germMatC (Ψ n) (u n (s : ℂ)) a b‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      exact hre.trans_lt (by simpa [dist_eq_norm] using hmc (s : ℂ) hsu)
    have hder_u : TendstoUniformlyOn (fun n s => deriv (fun t => M n t a b) s)
        (fun s => deriv (fun t => M_lim t a b) s) atTop (Icc (-R_in) R_in) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let δ := (R_u - R_in) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      filter_upwards [hMC_diff, hu_real, (Metric.tendstoUniformlyOn_iff.mp (hMC_unif a b)) (ε * δ / 2) (by positivity)] with
          n hMCd hur hmc s hs
      have hs_b : (s : ℂ) ∈ ball (0 : ℂ) R_u := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.mpr hs]
      have hcb_sub : closedBall (s : ℂ) δ ⊆ ball (0 : ℂ) R_u := fun w hw => by
        rw [mem_closedBall, dist_eq_norm] at hw
        rw [mem_ball_zero_iff]
        have htri : ‖w‖ ≤ ‖(s : ℂ)‖ + ‖w - (s : ℂ)‖ := by have := norm_add_le (s : ℂ) (w - (s : ℂ)); simpa using this
        rw [Complex.norm_real, Real.norm_eq_abs] at htri
        dsimp [δ] at hw; linarith [abs_le.mpr hs]
      have hdiff_sub : DiffContOnCl ℂ (fun w => germMatC (Ψ n) (u n w) a b - germMatC Ψ_lim (u_lim w) a b)
          (ball (s : ℂ) δ) :=
        (((hMCd a b).sub (hMC_diff_lim a b).differentiableOn).mono (by rw [closure_ball (s : ℂ) hδ.ne']; exact hcb_sub)).diffContOnCl
      have hbd_sph : ∀ w ∈ sphere (s : ℂ) δ, ‖germMatC (Ψ n) (u n w) a b - germMatC Ψ_lim (u_lim w) a b‖ ≤ ε * δ / 2 :=
        fun w hw => by
          have hw_u : w ∈ closedBall (0 : ℂ) R_u := ball_subset_closedBall (hcb_sub (sphere_subset_closedBall hw))
          have h := hmc w hw_u; rw [dist_comm, dist_eq_norm] at h; exact h.le
      have hcd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiff_sub hbd_sph
      have hda_n : DifferentiableAt ℂ (fun w => germMatC (Ψ n) (u n w) a b) (s : ℂ) :=
        (hMCd a b).differentiableAt (isOpen_ball.mem_nhds hs_b)
      have hda_l : DifferentiableAt ℂ (fun w => germMatC Ψ_lim (u_lim w) a b) (s : ℂ) :=
        (hMC_diff_lim a b).differentiableAt
      have hder_sub : deriv (fun w => germMatC (Ψ n) (u n w) a b - germMatC Ψ_lim (u_lim w) a b) (s : ℂ) =
          deriv (fun w => germMatC (Ψ n) (u n w) a b) (s : ℂ) -
            deriv (fun w => germMatC Ψ_lim (u_lim w) a b) (s : ℂ) :=
        (hda_n.hasDerivAt.sub hda_l.hasDerivAt).deriv
      rw [hder_sub] at hcd
      have hre_n : deriv (fun t : ℝ => M n t a b) s = (deriv (fun w => germMatC (Ψ n) (u n w) a b) (s : ℂ)).re := by
        have h1' : HasDerivAt (fun t : ℝ => (germMatC (Ψ n) (u n (t : ℂ)) a b).re)
            (deriv (fun w => germMatC (Ψ n) (u n w) a b) (s : ℂ)).re s :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hda_n.hasDerivAt.comp_ofReal
        have hev : (fun t : ℝ => M n t a b) =ᶠ[𝓝 s] (fun t : ℝ => (germMatC (Ψ n) (u n (t : ℂ)) a b).re) := by
          refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show s ∈ Ioo (-R_u) R_u by
            constructor <;> linarith [hs.1, hs.2])) fun t ht => ?_
          have ht_r := hur t (by linarith [abs_lt.mpr ht])
          have ht_eq : u n (t : ℂ) = (((u n (t : ℂ)).1.re : ℂ), ((u n (t : ℂ)).2.re : ℂ)) :=
            Prod.ext (Complex.ext rfl ht_r.1) (Complex.ext rfl ht_r.2)
          simp only [M, germRealMat, Matrix.of_apply, ← ht_eq]
        exact (h1'.congr_of_eventuallyEq hev).deriv
      have hre_l : deriv (fun t : ℝ => M_lim t a b) s = (deriv (fun w => germMatC Ψ_lim (u_lim w) a b) (s : ℂ)).re := by
        have h1' : HasDerivAt (fun t : ℝ => (germMatC Ψ_lim (u_lim (t : ℂ)) a b).re)
            (deriv (fun w => germMatC Ψ_lim (u_lim w) a b) (s : ℂ)).re s :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hda_l.hasDerivAt.comp_ofReal
        have hev : (fun t : ℝ => M_lim t a b) = (fun t : ℝ => (germMatC Ψ_lim (u_lim (t : ℂ)) a b).re) := by
          funext t
          have ht_l := hulim_real t
          have ht_eq : u_lim (t : ℂ) = (((u_lim (t : ℂ)).1.re : ℂ), ((u_lim (t : ℂ)).2.re : ℂ)) :=
            Prod.ext (Complex.ext rfl ht_l.1) (Complex.ext rfl ht_l.2)
          simp only [M_lim, germRealMat, Matrix.of_apply, ← ht_eq]
        rw [hev]; exact h1'.deriv
      rw [hre_n, hre_l, Real.dist_eq, abs_sub_comm, ← Complex.sub_re]
      calc |(deriv (fun w => germMatC (Ψ n) (u n w) a b) (s : ℂ) -
              deriv (fun w => germMatC Ψ_lim (u_lim w) a b) (s : ℂ)).re|
          ≤ ‖deriv (fun w => germMatC (Ψ n) (u n w) a b) (s : ℂ) -
              deriv (fun w => germMatC Ψ_lim (u_lim w) a b) (s : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ ε * δ / 2 / δ := hcd
        _ = ε / 2 := by field_simp [hδ.ne']
        _ < ε := by linarith
    exact ⟨hval_u, hder_u⟩

/-! ## 3. Canonical `outLimStep` Evaluation & Product-Rule Helper -/

lemma outLimStep_canon_eval_and_mat
    {D_plus D_minus s₀ A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z₀ E₀ Y₀ : ℝ × ℝ}
    {inwardFwd : Bool} {i_sh : Bool} {q_sh p_sh : ℝ} (hs₀ : s₀ ≠ 0)
    (C : CanonicalStableCurve A d i₀.val z₀ E₀ Y₀ (inwardFrame s₀ inwardFwd).det)
    (k_base : ℤ) (j : ℕ)
    (htr :
      let tr := inwardLimTriple D_plus D_minus s₀ inwardFwd i_sh q_sh p_sh (if inwardFwd then j else j + 1)
      (tr.2.1, tr.2.2) = (if inwardFwd then C.Γ (k_base + (j : ℤ)) 0
        else matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) 0)) ∧
      A * d.entry ((i₀.val : ℤ) + (k_base + (j : ℤ))).natAbs =
        2 * Real.pi * (sheetD D_plus D_minus tr.1 / |s₀|)) :
    let B := inwardFrame s₀ inwardFwd
    let step := outLimStep D_plus D_minus s₀ inwardFwd i_sh q_sh p_sh j
    (∀ s : ℝ,
      step (ofReal2 (matApp B (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0))) =
        ofReal2 (matApp B (C.Γ (k_base + (j : ℤ)) s - C.Γ (k_base + (j : ℤ)) 0))) ∧
    (∀ s : ℝ,
      germRealMat step (matApp B (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0)) =
        (canonPhysStepMat B C (k_base + (j : ℤ)) s)⁻¹) := by
  intro B step
  have hB_det : B.det ≠ 0 := by
    dsimp only [B, inwardFrame]; cases inwardFwd
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.det_mul, Step2b2.reversalFrame_det, mul_neg, mul_one, neg_ne_zero]
      exact actionFrame_det_ne_zero hs₀
    · simp only [↓reduceIte]; exact actionFrame_det_ne_zero hs₀
  have hA_det : (actionFrame s₀).det ≠ 0 := actionFrame_det_ne_zero hs₀
  have hAL : (actionFrame s₀)⁻¹ * actionFrame s₀ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA_det)
  have hBL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_det)
  have hBR : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB_det)
  have hinv_step : ∀ s : ℝ, C.Γ (k_base + (j : ℤ)) s =
      scheduleLiftInv A d ((i₀.val : ℤ) + (k_base + (j : ℤ))) (C.Γ (k_base + (j : ℤ) + 1) s) := fun s => by
    rw [C.transport (k_base + (j : ℤ)) s]; unfold scheduleLiftInv scheduleLift; ext <;> simp
  have hmat_inv : ∀ s : ℝ, (canonPhysStepMat B C (k_base + (j : ℤ)) s)⁻¹ =
      B * invStepDerivMat A d ((i₀.val : ℤ) + (k_base + (j : ℤ))) (C.Γ (k_base + (j : ℤ) + 1) s) * B⁻¹ := fun s => by
    rw [invStepDerivMat_eq_inv_scheduleLiftDeriv, ← hinv_step s]
    unfold canonPhysStepMat
    let M := scheduleLiftDeriv A d ((i₀.val : ℤ) + (k_base + (j : ℤ))) (C.Γ (k_base + (j : ℤ)) s)
    have hdet1 : M.det = 1 := by simp [M, scheduleLiftDeriv, Matrix.det_fin_two]
    have hmul : (B * M * B⁻¹) * (B * M⁻¹ * B⁻¹) = 1 := by
      calc (B * M * B⁻¹) * (B * M⁻¹ * B⁻¹)
          = B * (M * (B⁻¹ * B) * M⁻¹) * B⁻¹ := by simp only [Matrix.mul_assoc]
        _ = B * (M * M⁻¹) * B⁻¹ := by rw [hBL, Matrix.mul_one]
        _ = B * 1 * B⁻¹ := by rw [Matrix.mul_nonsing_inv M (by rw [hdet1]; exact isUnit_one)]
        _ = 1 := by rw [Matrix.mul_one, hBR]
    exact Matrix.inv_eq_right_inv hmul
  cases inwardFwd
  · simp only [Bool.false_eq_true, ↓reduceIte] at htr
    let tr := inwardLimTriple D_plus D_minus s₀ false i_sh q_sh p_sh (j + 1)
    have hB_eq : B = actionFrame s₀ * reversalFrame := rfl
    have hstep_eq : step = limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 := rfl
    have htr_q : tr.2.1 = -(C.Γ (k_base + (j : ℤ) + 1) 0).2 := by
      have := congrArg Prod.fst htr.1; simpa [matApp, reversalFrame] using this
    have htr_p : tr.2.2 = -(C.Γ (k_base + (j : ℤ) + 1) 0).1 := by
      have := congrArg Prod.snd htr.1; simpa [matApp, reversalFrame] using this
    refine ⟨fun s => ?_, fun s => ?_⟩
    · rw [hstep_eq, hB_eq]; dsimp only [limitingCenteredPhysicalStep, limitingComplexStep]
      have harg : matAppComplex (actionFrame s₀)⁻¹
          (ofReal2 (matApp (actionFrame s₀ * reversalFrame)
            (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0))) =
          ofReal2 (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0)) := by
        rw [matAppComplex_ofReal2, ← matApp_mul, ← Matrix.mul_assoc, hAL, Matrix.one_mul]
      rw [harg]
      have hpair :
          let w := matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0)
          ((2 * ((tr.2.1 : ℂ) + (w.1 : ℂ)) - ((tr.2.2 : ℂ) + (w.2 : ℂ)) +
              (2 * Real.pi * (sheetD D_plus D_minus tr.1 / |s₀|) : ℂ) * Complex.sin ((tr.2.1 : ℂ) + (w.1 : ℂ)) -
              (2 * (tr.2.1 : ℂ) - (tr.2.2 : ℂ) +
                (2 * Real.pi * (sheetD D_plus D_minus tr.1 / |s₀|) : ℂ) * Complex.sin (tr.2.1 : ℂ)),
            (tr.2.1 : ℂ) + (w.1 : ℂ) - (tr.2.1 : ℂ))) =
          ofReal2 (matApp reversalFrame (C.Γ (k_base + (j : ℤ)) s - C.Γ (k_base + (j : ℤ)) 0)) := by
        intro w
        have hw1 : w.1 = -((C.Γ (k_base + (j : ℤ) + 1) s).2 - (C.Γ (k_base + (j : ℤ) + 1) 0).2) := by
          dsimp [w, matApp, reversalFrame]; ring
        have hw2 : w.2 = -((C.Γ (k_base + (j : ℤ) + 1) s).1 - (C.Γ (k_base + (j : ℤ) + 1) 0).1) := by
          dsimp [w, matApp, reversalFrame]; ring
        rw [hinv_step s, hinv_step 0]; dsimp only [scheduleLiftInv, ofReal2, matApp, reversalFrame]
        rw [htr_q, htr_p, hw1, hw2]
        have hK : (2 * Real.pi * (sheetD D_plus D_minus tr.1 / |s₀|) : ℂ) =
            ((A * d.entry ((i₀.val : ℤ) + (k_base + (j : ℤ))).natAbs : ℝ) : ℂ) := by
          exact_mod_cast htr.2.symm
        rw [hK]
        ext <;> simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin_neg,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_sub, Prod.snd_sub]
        · have he1 : -((C.Γ (k_base + (j : ℤ) + 1) 0).2 : ℂ) +
              -(((C.Γ (k_base + (j : ℤ) + 1) s).2 : ℂ) - ((C.Γ (k_base + (j : ℤ) + 1) 0).2 : ℂ)) =
              -((C.Γ (k_base + (j : ℤ) + 1) s).2 : ℂ) := by ring
          rw [he1]; simp only [Complex.sin_neg]; ring
        · ring
      change matAppComplex (actionFrame s₀) _ = ofReal2 (matApp (actionFrame s₀ * reversalFrame) _)
      have hpair' :
          let w := matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0)
          ((2 * ((tr.2.1 : ℂ) + (ofReal2 w).1) - ((tr.2.2 : ℂ) + (ofReal2 w).2) +
              (2 * Real.pi * (sheetD D_plus D_minus tr.1 / |s₀|) : ℂ) * Complex.sin ((tr.2.1 : ℂ) + (ofReal2 w).1) -
              (2 * (tr.2.1 : ℂ) - (tr.2.2 : ℂ) +
                (2 * Real.pi * (sheetD D_plus D_minus tr.1 / |s₀|) : ℂ) * Complex.sin (tr.2.1 : ℂ)),
            (tr.2.1 : ℂ) + (ofReal2 w).1 - (tr.2.1 : ℂ))) =
          ofReal2 (matApp reversalFrame (C.Γ (k_base + (j : ℤ)) s - C.Γ (k_base + (j : ℤ)) 0)) := hpair
      rw [hpair', matAppComplex_ofReal2, matApp_mul]
    · rw [hmat_inv s, hstep_eq, hB_eq]
      let ζ₀ : ℂ × ℂ := ofReal2 (matApp (actionFrame s₀ * reversalFrame)
        (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0))
      have harg : matAppComplex (actionFrame s₀)⁻¹ ζ₀ =
          ofReal2 (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0)) := by
        dsimp only [ζ₀]; rw [matAppComplex_ofReal2, ← matApp_mul, ← Matrix.mul_assoc, hAL, Matrix.one_mul]
      have hfd := limitingCenteredPhysicalStep_outward_deriv_D2 (D_plus := D_plus) (D_minus := D_minus)
        (A := A) (d := d) (sh := tr.1) (idx := (i₀.val : ℤ) + (k_base + (j : ℤ))) hs₀ htr.2
        (C.Γ (k_base + (j : ℤ) + 1) s)
      have hshift : ∀ ξ : ℂ × ℂ,
          limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 (ζ₀ + ξ) =
          limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 ζ₀ +
          limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1
            (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).1
            (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).2 ξ := fun ξ => by
        dsimp only [limitingCenteredPhysicalStep, limitingComplexStep]
        have hlin : matAppComplex (actionFrame s₀)⁻¹ (ζ₀ + ξ) =
            matAppComplex (actionFrame s₀)⁻¹ ζ₀ + matAppComplex (actionFrame s₀)⁻¹ ξ := by
          ext <;> simp [matAppComplex] <;> ring
        have hsum1 : (tr.2.1 : ℂ) + (matAppComplex (actionFrame s₀)⁻¹ ζ₀).1 =
            ((matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).1 : ℂ) := by
          rw [harg, htr_q]; simp [ofReal2, matApp, reversalFrame]; ring
        have hsum2 : (tr.2.2 : ℂ) + (matAppComplex (actionFrame s₀)⁻¹ ζ₀).2 =
            ((matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).2 : ℂ) := by
          rw [harg, htr_p]; simp [ofReal2, matApp, reversalFrame]; ring
        rw [hlin]; simp only [Prod.fst_add, Prod.snd_add, ← add_assoc, hsum1, hsum2]
        ext <;> simp [matAppComplex] <;> ring
      have hf_eq : fderiv ℂ (limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2) ζ₀ =
          fderiv ℂ (limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1
            (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).1
            (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).2) (0, 0) := by
        have h1' : HasFDerivAt (limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2)
            (fderiv ℂ (limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2) ζ₀) (ζ₀ + ((0 : ℂ), (0 : ℂ))) := by
          rw [show ζ₀ + ((0 : ℂ), (0 : ℂ)) = ζ₀ from Prod.ext (add_zero _) (add_zero _)]
          exact (differentiable_limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 ζ₀).hasFDerivAt
        have hcomp := h1'.comp ((0 : ℂ), (0 : ℂ)) ((hasFDerivAt_id ((0 : ℂ), (0 : ℂ))).const_add ζ₀)
        have hcomp' : HasFDerivAt (fun ξ => limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 (ζ₀ + ξ))
            (fderiv ℂ (limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2) ζ₀) (0, 0) := by
          have h1'' := hcomp.congr_fderiv (ContinuousLinearMap.comp_id _)
          exact h1''
        have h2' : HasFDerivAt (fun ξ => limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 ζ₀ +
            limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1
              (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).1
              (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).2 ξ)
            (fderiv ℂ (limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1
              (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).1
              (matApp reversalFrame (C.Γ (k_base + (j : ℤ) + 1) s)).2) (0, 0)) (0, 0) :=
          (differentiable_limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 _ _ (0, 0)).hasFDerivAt.const_add _
        rw [show (fun ξ => limitingCenteredPhysicalStep D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 (ζ₀ + ξ)) = _ from
          funext hshift] at hcomp'
        exact hcomp'.unique h2'
      rw [← hfd.1]
      ext a b; fin_cases a <;> fin_cases b <;> simp [germRealMat, germMatC, ← hf_eq, ζ₀, ofReal2]
  · simp only [↓reduceIte] at htr
    let tr := inwardLimTriple D_plus D_minus s₀ true i_sh q_sh p_sh j
    have hB_eq : B = actionFrame s₀ := rfl
    have hstep_eq : step = limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 := rfl
    have htr_q : tr.2.1 = (C.Γ (k_base + (j : ℤ)) 0).1 := congrArg Prod.fst htr.1
    have hΓ1_0_snd : (C.Γ (k_base + (j : ℤ) + 1) 0).2 = (C.Γ (k_base + (j : ℤ)) 0).1 := by
      rw [C.transport _ 0]; rfl
    refine ⟨fun s => ?_, fun s => ?_⟩
    · rw [hstep_eq, hB_eq]; dsimp only [limitingCenteredPhysicalStepInv]
      rw [matAppComplex_ofReal2, ← matApp_mul, hAL, matApp_one]
      have hpair :
          let w := C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0
          ((w.2 : ℂ), 2 * (w.2 : ℂ) - (w.1 : ℂ) +
            ((2 * Real.pi * (sheetD D_plus D_minus tr.1 / |s₀|) : ℝ) : ℂ) *
              (Complex.sin ((tr.2.1 : ℂ) + (w.2 : ℂ)) - Complex.sin (tr.2.1 : ℂ))) =
          ofReal2 (C.Γ (k_base + (j : ℤ)) s - C.Γ (k_base + (j : ℤ)) 0) := by
        intro w; rw [hinv_step s, hinv_step 0]; dsimp only [scheduleLiftInv, ofReal2, w]
        rw [htr_q, ← hΓ1_0_snd]
        have hK : ((2 * Real.pi * (sheetD D_plus D_minus tr.1 / |s₀|) : ℝ) : ℂ) =
            ((A * d.entry ((i₀.val : ℤ) + (k_base + (j : ℤ))).natAbs : ℝ) : ℂ) := by
          exact_mod_cast htr.2.symm
        rw [hK]
        ext <;> simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_sin, Prod.fst_sub, Prod.snd_sub]
        have he1 : ((C.Γ (k_base + (j : ℤ) + 1) 0).2 : ℂ) +
            (((C.Γ (k_base + (j : ℤ) + 1) s).2 : ℂ) - ((C.Γ (k_base + (j : ℤ) + 1) 0).2 : ℂ)) =
            ((C.Γ (k_base + (j : ℤ) + 1) s).2 : ℂ) := by ring
        rw [he1]; ring
      change matAppComplex (actionFrame s₀) _ = ofReal2 (matApp (actionFrame s₀) _)
      have hpair' :
          let w := C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0
          ((ofReal2 w).2, 2 * (ofReal2 w).2 - (ofReal2 w).1 +
            ((2 * Real.pi * (sheetD D_plus D_minus tr.1 / |s₀|) : ℝ) : ℂ) *
              (Complex.sin ((tr.2.1 : ℂ) + (ofReal2 w).2) - Complex.sin (tr.2.1 : ℂ))) =
          ofReal2 (C.Γ (k_base + (j : ℤ)) s - C.Γ (k_base + (j : ℤ)) 0) := hpair
      rw [hpair', matAppComplex_ofReal2]
    · rw [hmat_inv s, hstep_eq, hB_eq]
      let ζ₀ : ℂ × ℂ := ofReal2 (matApp (actionFrame s₀)
        (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0))
      have hfd := limitingCenteredPhysicalStepInv_outward_deriv_D2 (D_plus := D_plus) (D_minus := D_minus)
        (A := A) (d := d) (sh := tr.1) (idx := (i₀.val : ℤ) + (k_base + (j : ℤ))) hs₀ htr.2
        (C.Γ (k_base + (j : ℤ) + 1) s) 0
      have hshift : ∀ ξ : ℂ × ℂ,
          limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 (ζ₀ + ξ) =
          limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 ζ₀ +
          limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 (C.Γ (k_base + (j : ℤ) + 1) s).2 0 ξ := fun ξ => by
        dsimp only [limitingCenteredPhysicalStepInv]
        have hlin : matAppComplex (actionFrame s₀)⁻¹ (ζ₀ + ξ) =
            matAppComplex (actionFrame s₀)⁻¹ ζ₀ + matAppComplex (actionFrame s₀)⁻¹ ξ := by
          ext <;> simp [matAppComplex] <;> ring
        have harg : matAppComplex (actionFrame s₀)⁻¹ ζ₀ =
            ofReal2 (C.Γ (k_base + (j : ℤ) + 1) s - C.Γ (k_base + (j : ℤ) + 1) 0) := by
          dsimp only [ζ₀]; rw [matAppComplex_ofReal2, ← matApp_mul, hAL, matApp_one]
        have hsum2 : (tr.2.1 : ℂ) + (matAppComplex (actionFrame s₀)⁻¹ ζ₀).2 =
            ((C.Γ (k_base + (j : ℤ) + 1) s).2 : ℂ) := by
          rw [harg, htr_q, ← hΓ1_0_snd]; simp [ofReal2]
        rw [hlin]; simp only [Prod.fst_add, Prod.snd_add, ← add_assoc, hsum2]
        ext <;> simp [matAppComplex] <;> ring
      have hf_eq : fderiv ℂ (limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2) ζ₀ =
          fderiv ℂ (limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 (C.Γ (k_base + (j : ℤ) + 1) s).2 0) (0, 0) := by
        have h1' : HasFDerivAt (limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2)
            (fderiv ℂ (limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2) ζ₀) (ζ₀ + ((0 : ℂ), (0 : ℂ))) := by
          rw [show ζ₀ + ((0 : ℂ), (0 : ℂ)) = ζ₀ from Prod.ext (add_zero _) (add_zero _)]
          exact (differentiable_limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 ζ₀).hasFDerivAt
        have hcomp := h1'.comp ((0 : ℂ), (0 : ℂ)) ((hasFDerivAt_id ((0 : ℂ), (0 : ℂ))).const_add ζ₀)
        have hcomp' : HasFDerivAt (fun ξ => limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 (ζ₀ + ξ))
            (fderiv ℂ (limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2) ζ₀) (0, 0) := by
          have h1'' := hcomp.congr_fderiv (ContinuousLinearMap.comp_id _)
          exact h1''
        have h2' : HasFDerivAt (fun ξ => limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 ζ₀ +
            limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 (C.Γ (k_base + (j : ℤ) + 1) s).2 0 ξ)
            (fderiv ℂ (limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 (C.Γ (k_base + (j : ℤ) + 1) s).2 0) (0, 0)) (0, 0) :=
          (differentiable_limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 _ _ (0, 0)).hasFDerivAt.const_add _
        rw [show (fun ξ => limitingCenteredPhysicalStepInv D_plus D_minus s₀ tr.1 tr.2.1 tr.2.2 (ζ₀ + ξ)) = _ from
          funext hshift] at hcomp'
        exact hcomp'.unique h2'
      rw [← hfd.1]
      ext a b; fin_cases a <;> fin_cases b <;> simp [germRealMat, germMatC, ← hf_eq, ζ₀, ofReal2]

/-- Product-rule helper for uniform convergence of `f n * g n` and its derivative on `Icc (-R) R`. -/
lemma tendstoUniformlyOn_mul_with_deriv {f g : ℕ → ℝ → ℝ} {f_lim g_lim : ℝ → ℝ} {R : ℝ}
    (hf_diff : ∀ᶠ n in atTop, ∀ s ∈ Icc (-R) R, DifferentiableAt ℝ (f n) s)
    (hg_diff : ∀ᶠ n in atTop, ∀ s ∈ Icc (-R) R, DifferentiableAt ℝ (g n) s)
    (hfl_diff : ∀ s ∈ Icc (-R) R, DifferentiableAt ℝ f_lim s)
    (hgl_diff : ∀ s ∈ Icc (-R) R, DifferentiableAt ℝ g_lim s)
    (hfl_cont : ContinuousOn f_lim (Icc (-R) R)) (hgl_cont : ContinuousOn g_lim (Icc (-R) R))
    (hfl'_cont : ContinuousOn (deriv f_lim) (Icc (-R) R)) (hgl'_cont : ContinuousOn (deriv g_lim) (Icc (-R) R))
    (hf : TendstoUniformlyOn f f_lim atTop (Icc (-R) R))
    (hg : TendstoUniformlyOn g g_lim atTop (Icc (-R) R))
    (hf' : TendstoUniformlyOn (fun n s => deriv (f n) s) (deriv f_lim) atTop (Icc (-R) R))
    (hg' : TendstoUniformlyOn (fun n s => deriv (g n) s) (deriv g_lim) atTop (Icc (-R) R)) :
    TendstoUniformlyOn (fun n s => f n s * g n s) (fun s => f_lim s * g_lim s) atTop (Icc (-R) R) ∧
    TendstoUniformlyOn (fun n s => deriv (fun t => f n t * g n t) s)
      (fun s => deriv (fun t => f_lim t * g_lim t) s) atTop (Icc (-R) R) := by
  have hmul : ∀ {a b : ℕ → ℝ → ℝ} {al bl : ℝ → ℝ},
      ContinuousOn al (Icc (-R) R) → ContinuousOn bl (Icc (-R) R) →
      TendstoUniformlyOn a al atTop (Icc (-R) R) → TendstoUniformlyOn b bl atTop (Icc (-R) R) →
      TendstoUniformlyOn (fun n s => a n s * b n s) (fun s => al s * bl s) atTop (Icc (-R) R) := by
    intro a b al bl hal hbl ha hb
    obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn hal
    obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hbl
    let M : ℝ := max (max Ma Mb) 1
    have hM : 1 ≤ M := le_max_right _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ := min 1 (ε / (3 * M))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp ha) δ hδ,
      (Metric.tendstoUniformlyOn_iff.mp hb) δ hδ] with n hna hnb s hs
    have ha_d : |a n s - al s| < δ := by rw [← Real.dist_eq, dist_comm]; exact hna s hs
    have hb_d : |b n s - bl s| < δ := by rw [← Real.dist_eq, dist_comm]; exact hnb s hs
    have hal_b : |al s| ≤ M := (hMa s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hbl_b : |bl s| ≤ M := (hMb s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
    have han_b : |a n s| ≤ M + 1 := by
      have := abs_sub_abs_le_abs_sub (a n s) (al s)
      linarith [ha_d.trans_le (min_le_left _ _)]
    rw [Real.dist_eq, abs_sub_comm, show a n s * b n s - al s * bl s =
      a n s * (b n s - bl s) + (a n s - al s) * bl s by ring]
    have htri := abs_add_le (a n s * (b n s - bl s)) ((a n s - al s) * bl s)
    rw [abs_mul, abs_mul] at htri
    have h1 : |a n s| * |b n s - bl s| < (M + 1) * (ε / (3 * M)) := by
      have hle : |b n s - bl s| < ε / (3 * M) := hb_d.trans_le (min_le_right _ _)
      nlinarith [abs_nonneg (a n s), abs_nonneg (b n s - bl s)]
    have h2 : |a n s - al s| * |bl s| ≤ (ε / (3 * M)) * M := by
      have hle : |a n s - al s| ≤ ε / (3 * M) := (ha_d.trans_le (min_le_right _ _)).le
      exact mul_le_mul hle hbl_b (abs_nonneg _) (by positivity)
    have h3 : (M + 1) * (ε / (3 * M)) + (ε / (3 * M)) * M ≤ ε := by
      have hM_pos : 0 < M := by linarith
      rw [show (M + 1) * (ε / (3 * M)) + (ε / (3 * M)) * M = ((2 * M + 1) / (3 * M)) * ε by field_simp; ring]
      have : (2 * M + 1) / (3 * M) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith
    linarith
  have hadd : ∀ {a b : ℕ → ℝ → ℝ} {al bl : ℝ → ℝ},
      TendstoUniformlyOn a al atTop (Icc (-R) R) → TendstoUniformlyOn b bl atTop (Icc (-R) R) →
      TendstoUniformlyOn (fun n s => a n s + b n s) (fun s => al s + bl s) atTop (Icc (-R) R) := by
    intro a b al bl ha hb
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp ha) (ε / 2) (by positivity),
      (Metric.tendstoUniformlyOn_iff.mp hb) (ε / 2) (by positivity)] with n hna hnb s hs
    have h1 := hna s hs; have h2 := hnb s hs
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [show al s + bl s - (a n s + b n s) = (al s - a n s) + (bl s - b n s) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith)
  refine ⟨hmul hfl_cont hgl_cont hf hg, ?_⟩
  have hsum := hadd (hmul hfl'_cont hgl_cont hf' hg) (hmul hfl_cont hgl'_cont hf hg')
  refine (hsum.congr ?_).congr_right fun s hs => ?_
  · filter_upwards [hf_diff, hg_diff] with n hfd hgd s hs
    exact ((hfd s hs).hasDerivAt.mul (hgd s hs).hasDerivAt).deriv.symm
  · exact ((hfl_diff s hs).hasDerivAt.mul (hgl_diff s hs).hasDerivAt).deriv.symm

end

end SmallParameterStandardMap.R22.Step6
