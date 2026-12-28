module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2a1_AnchorHelpersAndLim

@[expose] public section

/-!
# R22 Step 6a2c2b2a2: Unified Integer-Shift Exterior Curve `u_ext_Z` & Transfer Matrix `M_tr_Z`

Second half of `Step6a2c2b2a`: exports `AnchorExtZData` and `build_anchor_u_ext_Z_and_M_tr` via
a single `exists_terminal_outward_maps` call of depth `2 * K_shift` from
`outwardDate anc.EA.S.o_ext anc.EA.S.inwardFwd K_shift`, yielding:
- `u_ext_Z n k w = Ψ_all n (k + K_shift).toNat (anc.u_ext n K_shift w)` agreeing with
  `anc.u_ext n j` for `0 ≤ j ≤ K_shift`,
- `M_tr_Z n k s = J_all n 0 s * adj2 (J_all n k s)` with `det = 1`, `M_tr_Z n 0 s = 1`,
  exact curve tangent transport, exact 1-step `centeredSectionLiftStep` chain identity, and
  uniform convergence (with 1st derivative on `Icc (-3.5) 3.5`) to `canonPhysTransferToZero`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-- Extended integer-shift anchor curve `u_ext_Z n k` and transfer matrix `M_tr_Z n k s`
for `|k| ≤ K_shift`. -/
structure AnchorExtZData {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (M_idx : ℕ) (ω : T.Ω) (idx : ℕ) (isP : Bool)
    (anc : AnchorArcData T deg M_idx ω idx isP) (K_shift : ℕ) where
  u_ext_Z : ℕ → ℤ → ℂ → ℂ × ℂ
  M_tr_Z : ℕ → ℤ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  hu_nonneg : ∀ j : ℕ, j ≤ K_shift → ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) (9 / 2 : ℝ),
    u_ext_Z n (j : ℤ) w = anc.u_ext n j w
  hu_ev : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → ∀ᶠ n in atTop,
    DifferentiableOn ℂ (u_ext_Z n k) (ball (0 : ℂ) (9 / 2 : ℝ)) ∧
    u_ext_Z n k 0 = (0, 0) ∧
    (∀ s : ℝ, |s| < 9 / 2 → (u_ext_Z n k (s : ℂ)).1.im = 0 ∧ (u_ext_Z n k (s : ℂ)).2.im = 0)
  hstep_ev : ∀ k : ℤ, -(K_shift : ℤ) ≤ k → k < (K_shift : ℤ) → ∀ᶠ n in atTop,
    ∀ w ∈ ball (0 : ℂ) (9 / 2 : ℝ),
      let o_k := if anc.EA.S.inwardFwd then anc.EA.S.o_ext n + k else anc.EA.S.o_ext n - k
      let o_k1 := if anc.EA.S.inwardFwd then anc.EA.S.o_ext n + (k + 1) else anc.EA.S.o_ext n - (k + 1)
      if anc.EA.S.inwardFwd then
        centeredSectionLiftStep F (anc.EA.S.ks n) (anc.EA.S.orb n o_k) (u_ext_Z n k w) = u_ext_Z n (k + 1) w
      else
        u_ext_Z n k w = centeredSectionLiftStep F (anc.EA.S.ks n) (anc.EA.S.orb n o_k1) (u_ext_Z n (k + 1) w)
  hu_deriv_unif : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) →
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    TendstoUniformlyOn (fun n (s : ℝ) => ((deriv (u_ext_Z n k) (s : ℂ)).1.re, (deriv (u_ext_Z n k) (s : ℂ)).2.re))
      (fun s => matApp B (deriv (anc.EA.C_canon.Γ k) s)) atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ))
  hu_eval_unif : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) →
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    TendstoUniformlyOn (fun n (s : ℝ) => ((u_ext_Z n k (s : ℂ)).1.re, (u_ext_Z n k (s : ℂ)).2.re))
      (fun s => matApp B (anc.EA.C_canon.Γ k s - anc.EA.C_canon.Γ k 0)) atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ))
  hM_ev : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → ∀ᶠ n in atTop, ∀ s ∈ Ioo (-4 : ℝ) 4,
    (M_tr_Z n k s).det = 1 ∧
    (∀ a b : Fin 2, DifferentiableAt ℝ (fun t => M_tr_Z n k t a b) s) ∧
    matApp (M_tr_Z n k s) ((deriv (u_ext_Z n k) (s : ℂ)).1.re, (deriv (u_ext_Z n k) (s : ℂ)).2.re) =
      ((deriv (anc.u_ext n 0) (s : ℂ)).1.re, (deriv (anc.u_ext n 0) (s : ℂ)).2.re)
  hM_zero : ∀ᶠ n in atTop, ∀ s ∈ Ioo (-4 : ℝ) 4, M_tr_Z n 0 s = 1
  hM_step : ∀ k : ℤ, -(K_shift : ℤ) ≤ k → k < (K_shift : ℤ) → ∀ᶠ n in atTop, ∀ s ∈ Ioo (-4 : ℝ) 4,
    let o_k := if anc.EA.S.inwardFwd then anc.EA.S.o_ext n + k else anc.EA.S.o_ext n - k
    let o_k1 := if anc.EA.S.inwardFwd then anc.EA.S.o_ext n + (k + 1) else anc.EA.S.o_ext n - (k + 1)
    if anc.EA.S.inwardFwd then
      M_tr_Z n (k + 1) s *
        germRealMat (centeredSectionLiftStep F (anc.EA.S.ks n) (anc.EA.S.orb n o_k))
          ((u_ext_Z n k (s : ℂ)).1.re, (u_ext_Z n k (s : ℂ)).2.re) = M_tr_Z n k s
    else
      M_tr_Z n (k + 1) s =
        M_tr_Z n k s *
          germRealMat (centeredSectionLiftStep F (anc.EA.S.ks n) (anc.EA.S.orb n o_k1))
            ((u_ext_Z n (k + 1) (s : ℂ)).1.re, (u_ext_Z n (k + 1) (s : ℂ)).2.re)
  hM_unif : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → ∀ a b : Fin 2,
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    TendstoUniformlyOn (fun n s => M_tr_Z n k s a b)
      (fun s => canonPhysTransferToZero B anc.EA.C_canon k s a b) atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) ∧
    TendstoUniformlyOn (fun n s => deriv (fun t => M_tr_Z n k t a b) s)
      (fun s => deriv (fun t => canonPhysTransferToZero B anc.EA.C_canon k t a b) s)
      atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ))

/-- Builds `AnchorExtZData` for `anc` up to integer shift `K_shift` using a single
`exists_terminal_outward_maps` call of depth `2 * K_shift` from `outwardDate o_ext inwardFwd K_shift`. -/
theorem build_anchor_u_ext_Z_and_M_tr {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    (hC : 0 < C) {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hDp : 0 < D_plus) {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx : ℕ} {ω : T.Ω}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) {idx : ℕ} (hidx : idx < M_idx) {isP : Bool}
    (anc : AnchorArcData T deg M_idx ω idx isP) (K_shift : ℕ) :
    Nonempty (AnchorExtZData T deg M_idx ω idx isP anc K_shift) := by
  have h0_prod : ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) := rfl
  let S := anc.EA.S
  let B := inwardFrame S.s₀ S.inwardFwd
  have hB_det : B.det ≠ 0 := by
    dsimp only [B, inwardFrame]; cases S.inwardFwd
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.det_mul, Step2b2.reversalFrame_det, mul_neg, mul_one, neg_ne_zero]
      exact actionFrame_det_ne_zero S.hs₀
    · simp only [↓reduceIte]; exact actionFrame_det_ne_zero S.hs₀
  let sh_Z : ℤ → Bool := fun j =>
    if 0 < S.s₀ then S.i₀ else if j % 2 = 0 then S.i₀ else !S.i₀
  have hK_all : ∀ j : ℤ,
      anc.EA.A * anc.EA.d.entry ((anc.EA.i_sched.val : ℤ) + j).natAbs =
        2 * π * (sheetD S.D_plus S.D_minus
          (if S.inwardFwd then sh_Z j else if 0 < S.s₀ then sh_Z j else !(sh_Z j)) / |S.s₀|) :=
    fun j => anchor_hK_all T hDp hω hidx anc j
  let qp_Z : ℤ → ℝ × ℝ := fun j =>
    if S.inwardFwd then anc.EA.C_canon.Γ j 0 else matApp reversalFrame (anc.EA.C_canon.Γ j 0)
  have hΓ_0 : anc.EA.C_canon.Γ 0 0 = if S.inwardFwd then (S.q₀, S.p₀) else matApp reversalFrame (S.q₀, S.p₀) :=
    anc.EA.C_canon.base
  have hΓ_step : ∀ j : ℤ, anc.EA.C_canon.Γ (j + 1) 0 =
      scheduleLift anc.EA.A anc.EA.d ((anc.EA.i_sched.val : ℤ) + j) (anc.EA.C_canon.Γ j 0) :=
    fun j => anc.EA.C_canon.transport j 0
  have hΓ_prev : ∀ j : ℤ, anc.EA.C_canon.Γ (j - 1) 0 =
      scheduleLiftInv anc.EA.A anc.EA.d ((anc.EA.i_sched.val : ℤ) + (j - 1)) (anc.EA.C_canon.Γ j 0) := fun j => by
    have h1 := hΓ_step (j - 1); rw [sub_add_cancel] at h1; rw [h1]; unfold scheduleLiftInv scheduleLift; ext <;> simp
  have hsh_Z_step : ∀ j : ℤ,
      (if 0 < S.s₀ then sh_Z j else !(sh_Z j)) = sh_Z (j + 1) ∧
      (if 0 < S.s₀ then sh_Z j else !(sh_Z j)) = sh_Z (j - 1) := fun j => by
    dsimp only [sh_Z]; by_cases hpos : 0 < S.s₀
    · simp [hpos]
    · simp only [hpos, ↓reduceIte]
      by_cases hj : j % 2 = 0
      · have h1 : ¬ ((j + 1) % 2 = 0) := by omega
        have h2 : ¬ ((j - 1) % 2 = 0) := by omega
        simp [hj, h1, h2]
      · have h1 : (j + 1) % 2 = 0 := by omega
        have h2 : (j - 1) % 2 = 0 := by omega
        simp [hj, h1, h2]
  let S_rev : ConvergingExteriorSeq F :=
    { D_plus := S.D_plus, D_minus := S.D_minus, ks := S.ks, hks_pos := S.hks_pos,
      hks_lim := S.hks_lim, hh_lim := S.hh_lim, hDp := S.hDp, hDm := S.hDm,
      orb := S.orb, o_ext := S.o_ext, inwardFwd := !S.inwardFwd,
      s₀ := S.s₀, q₀ := S.q₀, p₀ := S.p₀, i₀ := S.i₀, hs₀ := S.hs₀, hs₀_le := S.hs₀_le,
      horb_good := S.horb_good, horb_step := S.horb_step, hsh0 := S.hsh0,
      hs0 := S.hs0, hq0 := S.hq0, hp0 := S.hp0 }
  have htr_neg : ∀ m : ℕ, inwardLimTriple S.D_plus S.D_minus S.s₀ (!S.inwardFwd) S.i₀ S.q₀ S.p₀ m =
      (sh_Z (-(m : ℤ)), (qp_Z (-(m : ℤ))).1, (qp_Z (-(m : ℤ))).2) := by
    intro m; induction m with
    | zero =>
      dsimp only [inwardLimTriple, sh_Z, qp_Z]; simp only [Nat.cast_zero, neg_zero]; rw [hΓ_0]
      by_cases hfwd : S.inwardFwd = true
      · simp [hfwd]
      · have hf' : S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
        have hr : matApp reversalFrame (matApp reversalFrame (S.q₀, S.p₀)) = (S.q₀, S.p₀) := by
          rw [← matApp_mul, reversalFrame_mul_self, matApp_one]
        simp [hf', hr]
    | succ m ih =>
      dsimp only [inwardLimTriple]; rw [ih]
      have hKm := hK_all (-((m + 1 : ℕ) : ℤ))
      have hsh1 : (if 0 < S.s₀ then sh_Z (-(m : ℤ)) else !(sh_Z (-(m : ℤ)))) = sh_Z (-((m + 1 : ℕ) : ℤ)) := by
        have := (hsh_Z_step (-(m : ℤ))).2
        rwa [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at this
      have hprev : anc.EA.C_canon.Γ (-((m + 1 : ℕ) : ℤ)) 0 =
          scheduleLiftInv anc.EA.A anc.EA.d ((anc.EA.i_sched.val : ℤ) + (-((m + 1 : ℕ) : ℤ)))
            (anc.EA.C_canon.Γ (-(m : ℤ)) 0) := by
        have := hΓ_prev (-(m : ℤ))
        rwa [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at this
      by_cases hfwd : S.inwardFwd = true
      · simp only [hfwd, ↓reduceIte] at hKm
        simp only [hfwd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        dsimp only [qp_Z]; simp only [hfwd, ↓reduceIte, hsh1]
        rw [hprev]; dsimp only [scheduleLiftInv]; rw [← hKm]
        exact Prod.ext rfl (Prod.ext rfl (by ring))
      · have hf' : S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
        simp only [hf', Bool.false_eq_true, ↓reduceIte] at hKm
        simp only [hf', Bool.not_false, ↓reduceIte]
        have hsh_eq_m : (if 0 < S.s₀ then sh_Z (-((m + 1 : ℕ) : ℤ)) else !(sh_Z (-((m + 1 : ℕ) : ℤ)))) = sh_Z (-(m : ℤ)) := by
          have := (hsh_Z_step (-((m + 1 : ℕ) : ℤ))).1
          rwa [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at this
        rw [hsh_eq_m] at hKm
        dsimp only [qp_Z]; simp only [hf', Bool.false_eq_true, ↓reduceIte, hsh1]
        rw [hprev]; dsimp only [scheduleLiftInv, matApp, reversalFrame]; rw [← hKm]
        refine Prod.ext rfl (Prod.ext ?_ (by simp))
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hsin : Real.sin (-(anc.EA.C_canon.Γ (-(m : ℤ)) 0).2) = -Real.sin (anc.EA.C_canon.Γ (-(m : ℤ)) 0).2 := Real.sin_neg _
        rw [show (0 : ℝ) * (anc.EA.C_canon.Γ (-(m : ℤ)) 0).1 + (-1) * (anc.EA.C_canon.Γ (-(m : ℤ)) 0).2 =
          -(anc.EA.C_canon.Γ (-(m : ℤ)) 0).2 by ring,
          show (-1 : ℝ) * (anc.EA.C_canon.Γ (-(m : ℤ)) 0).1 + 0 * (anc.EA.C_canon.Γ (-(m : ℤ)) 0).2 =
          -(anc.EA.C_canon.Γ (-(m : ℤ)) 0).1 by ring, hsin]; ring
  have hfast_back := inward_fast_state_converges S_rev K_shift
  rw [htr_neg K_shift] at hfast_back
  let S_back : ConvergingExteriorSeq F :=
    { D_plus := S.D_plus, D_minus := S.D_minus, ks := S.ks, hks_pos := S.hks_pos,
      hks_lim := S.hks_lim, hh_lim := S.hh_lim, hDp := S.hDp, hDm := S.hDm,
      orb := S.orb, o_ext := fun n => inwardDate (S.o_ext n) (!S.inwardFwd) K_shift,
      inwardFwd := S.inwardFwd,
      s₀ := S.s₀, q₀ := (qp_Z (-(K_shift : ℤ))).1, p₀ := (qp_Z (-(K_shift : ℤ))).2,
      i₀ := sh_Z (-(K_shift : ℤ)), hs₀ := S.hs₀, hs₀_le := S.hs₀_le,
      horb_good := S.horb_good, horb_step := S.horb_step,
      hsh0 := hfast_back.1, hs0 := hfast_back.2.1, hq0 := hfast_back.2.2.1, hp0 := hfast_back.2.2.2 }
  have htr_back : ∀ j : ℕ, inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd
      (sh_Z (-(K_shift : ℤ))) (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 j =
      (sh_Z (-(K_shift : ℤ) + (j : ℤ)), (qp_Z (-(K_shift : ℤ) + (j : ℤ))).1, (qp_Z (-(K_shift : ℤ) + (j : ℤ))).2) := by
    intro j; induction j with
    | zero => simp [inwardLimTriple]
    | succ m ih =>
      dsimp only [inwardLimTriple]; rw [ih]
      have hKm := hK_all (-(K_shift : ℤ) + (m : ℤ))
      have hsh1 := (hsh_Z_step (-(K_shift : ℤ) + (m : ℤ))).1
      have hidx_eq : -(K_shift : ℤ) + ((m + 1 : ℕ) : ℤ) = (-(K_shift : ℤ) + (m : ℤ)) + 1 := by push_cast; ring
      by_cases hfwd : S.inwardFwd = true
      · simp only [hfwd, ↓reduceIte] at hKm ⊢
        dsimp only [qp_Z]; simp only [hfwd, ↓reduceIte, hsh1, hidx_eq]
        rw [hΓ_step _]; dsimp only [scheduleLift]; rw [← hKm]
        exact Prod.ext rfl (Prod.ext (by ring) rfl)
      · have hf' : S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
        simp only [hf', Bool.false_eq_true, ↓reduceIte] at hKm ⊢
        dsimp only [qp_Z]; simp only [hf', Bool.false_eq_true, ↓reduceIte, hsh1, hidx_eq]
        rw [hΓ_step _]; dsimp only [scheduleLift, matApp, reversalFrame]; rw [hsh1] at hKm; rw [← hKm]
        refine Prod.ext rfl (Prod.ext (by simp) ?_)
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hsin : Real.sin (-(anc.EA.C_canon.Γ (-(K_shift : ℤ) + (m : ℤ)) 0).1) =
            -Real.sin (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (m : ℤ)) 0).1 := Real.sin_neg _
        rw [show (0 : ℝ) * (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (m : ℤ)) 0).1 +
            (-1) * (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (m : ℤ)) 0).2 =
            -(anc.EA.C_canon.Γ (-(K_shift : ℤ) + (m : ℤ)) 0).2 by ring,
          show (-1 : ℝ) * (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (m : ℤ)) 0).1 +
            0 * (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (m : ℤ)) 0).2 =
            -(anc.EA.C_canon.Γ (-(K_shift : ℤ) + (m : ℤ)) 0).1 by ring, hsin]; ring
  -- Single call to `exists_terminal_outward_maps` of depth `2 * K_shift` on `S_back`
  obtain ⟨B_top, hB_top⟩ := (isCompact_closedBall (0 : ℂ) 5).exists_bound_of_continuousOn
    (anc.hcanon_diff K_shift).continuous.continuousOn
  let R_top : ℝ := max B_top 1 + 3
  have hRtop_gt : 3 < R_top := by dsimp [R_top]; linarith [le_max_right B_top 1]
  have hRtop_bd : ∀ w ∈ closedBall (0 : ℂ) 5, ‖anc.u_canon K_shift w‖ + 3 ≤ R_top := fun w hw => by
    dsimp [R_top]; linarith [hB_top w hw, le_max_left B_top 1]
  obtain ⟨Ψ_all, R_out, hRout_pos, hΨ_self, hΨ_diff, hΨ_unif, hΨ_zero, hΨ_bd, hΨ_real, hΨ_det, hΨ_step, _⟩ :=
    exists_terminal_outward_maps hC S_back (2 * K_shift) R_top (by linarith)
  let idxOf (k : ℤ) : ℕ := (k + (K_shift : ℤ)).toNat
  have hidxOf_le : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → idxOf k ≤ 2 * K_shift := fun k hk => by
    have := abs_le.mp hk; dsimp [idxOf]; omega
  have hidxOf_int : ∀ k : ℤ, -(K_shift : ℤ) ≤ k → -(K_shift : ℤ) + (idxOf k : ℤ) = k := fun k hk => by
    dsimp [idxOf]; omega
  have ho_eq : ∀ n (k : ℤ), -(K_shift : ℤ) ≤ k →
      inwardDate (S_back.o_ext n) S.inwardFwd (idxOf k) =
        if S.inwardFwd then S.o_ext n + k else S.o_ext n - k := fun n k hk => by
    dsimp only [S_back, inwardDate, idxOf]
    by_cases hfwd : S.inwardFwd = true
    · simp only [hfwd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
    · have hf' : S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
      simp only [hf', Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega
  let u_ext_Z : ℕ → ℤ → ℂ → ℂ × ℂ := fun n k w => Ψ_all n (idxOf k) (anc.u_ext n K_shift w)
  let u_canon_Z : ℤ → ℂ → ℂ × ℂ := fun k w =>
    outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
      (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (idxOf k) (anc.u_canon K_shift w)
  let J_all : ℕ → ℤ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun n k s =>
    germRealMat (Ψ_all n (idxOf k)) ((anc.u_ext n K_shift (s : ℂ)).1.re, (anc.u_ext n K_shift (s : ℂ)).2.re)
  let M_tr_Z : ℕ → ℤ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun n k s => J_all n 0 s * adj2 (J_all n k s)
  have hu_canon_eq : ∀ (j : ℕ) (s : ℝ),
      anc.u_canon j (s : ℂ) = ofReal2 (matApp B (anc.EA.C_canon.Γ (j : ℤ) s - anc.EA.C_canon.Γ (j : ℤ) 0)) := fun j s => by
    have h2 : ∀ k : ℕ, scheduleLiftIter anc.EA.A anc.EA.d (anc.EA.i_sched.val : ℤ) k
        (if S.inwardFwd then (S.q₀, S.p₀) else matApp reversalFrame (S.q₀, S.p₀)) = anc.EA.C_canon.Γ (k : ℤ) 0 := by
      intro k; induction k with
      | zero => simpa [scheduleLiftIter] using hΓ_0.symm
      | succ m ih =>
        rw [scheduleLiftIter, ih, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
        exact (hΓ_step (m : ℤ)).symm
    have h1 := anc.hcanon_real j s
    dsimp only at h1; rw [h2 j] at h1; exact h1
  have hstep_b : ∀ r : ℕ,
      (∀ s : ℝ, outLimStep S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
          (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 r
        (ofReal2 (matApp B (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ) + 1) s -
          anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ) + 1) 0))) =
        ofReal2 (matApp B (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ)) s -
          anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ)) 0))) ∧
      (∀ s : ℝ, germRealMat (outLimStep S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
          (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 r)
        (matApp B (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ) + 1) s -
          anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ) + 1) 0)) =
        (canonPhysStepMat B anc.EA.C_canon (-(K_shift : ℤ) + (r : ℤ)) s)⁻¹) := fun r =>
    outLimStep_canon_eval_and_mat S.hs₀ anc.EA.C_canon (-(K_shift : ℤ)) r (by
      have hidx_eq : -(K_shift : ℤ) + ((r + 1 : ℕ) : ℤ) = -(K_shift : ℤ) + (r : ℤ) + 1 := by push_cast; ring
      have hfwd_S : anc.EA.S.inwardFwd = S.inwardFwd := rfl
      by_cases hfwd : S.inwardFwd = true
      · simp only [hfwd_S, hfwd, ↓reduceIte]
        have htr_r := htr_back r; simp only [hfwd] at htr_r; rw [htr_r]
        dsimp only [qp_Z]; simp only [hfwd, ↓reduceIte]
        have hKr := hK_all (-(K_shift : ℤ) + (r : ℤ)); simp only [hfwd, ↓reduceIte] at hKr
        exact ⟨trivial, hKr⟩
      · have hf' : S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
        simp only [hfwd_S, hf', Bool.false_eq_true, ↓reduceIte]
        have htr_r := htr_back (r + 1); simp only [hf'] at htr_r; rw [htr_r]
        dsimp only [qp_Z]; simp only [hf', Bool.false_eq_true, ↓reduceIte, hidx_eq]
        have hKr := hK_all (-(K_shift : ℤ) + (r : ℤ)); simp only [hf', Bool.false_eq_true, ↓reduceIte] at hKr
        have hsh_eq : sh_Z (-(K_shift : ℤ) + (r : ℤ) + 1) =
            if 0 < S.s₀ then sh_Z (-(K_shift : ℤ) + (r : ℤ)) else !(sh_Z (-(K_shift : ℤ) + (r : ℤ))) :=
          (hsh_Z_step (-(K_shift : ℤ) + (r : ℤ))).1.symm
        rw [hsh_eq]; exact ⟨trivial, hKr⟩)
  have hout_real_b : ∀ r ≤ 2 * K_shift, ∀ x y : ℝ,
      (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) r (x, y)).1.im = 0 ∧
      (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) r (x, y)).2.im = 0 := by
    intro r hr; induction d_len : 2 * K_shift - r generalizing r with
    | zero =>
      have hr_eq : r = 2 * K_shift := by omega
      subst hr_eq; intro x y; simp [outLimComp_self]
    | succ d ihd =>
      intro x y; rw [outLimComp_step _ _ _ _ _ _ _ (by omega)]
      have hp := ihd (r + 1) (by omega) (by omega) x y
      set z := outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (r + 1) (x, y)
      have hzeq : z = ((z.1.re : ℂ), (z.2.re : ℂ)) := Prod.ext (Complex.ext rfl hp.1) (Complex.ext rfl hp.2)
      rw [hzeq]; unfold outLimStep; split_ifs
      · exact limitingCenteredPhysicalStepInv_real _ _ _ _ _ _ _ _
      · exact limitingCenteredPhysicalStep_real _ _ _ _ _ _ _ _
  have hout_eval : ∀ r ≤ 2 * K_shift, ∀ s : ℝ,
      outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) r
        (ofReal2 (matApp B (anc.EA.C_canon.Γ (K_shift : ℤ) s - anc.EA.C_canon.Γ (K_shift : ℤ) 0))) =
        ofReal2 (matApp B (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ)) s -
          anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ)) 0)) := by
    intro r hr s; induction d_len : 2 * K_shift - r generalizing r with
    | zero =>
      have hr_eq : r = 2 * K_shift := by omega
      subst hr_eq
      simp only [outLimComp_self, id_eq]
      rw [show -(K_shift : ℤ) + ((2 * K_shift : ℕ) : ℤ) = (K_shift : ℤ) by push_cast; ring]
    | succ d ihd =>
      rw [outLimComp_step _ _ _ _ _ _ _ (by omega), ihd (r + 1) (by omega) (by omega)]
      rw [show -(K_shift : ℤ) + ((r + 1 : ℕ) : ℤ) = -(K_shift : ℤ) + (r : ℤ) + 1 by push_cast; ring]
      exact (hstep_b r).1 s
  have hstep_det1 : ∀ j s, (canonPhysStepMat B anc.EA.C_canon j s).det = 1 := fun j s => by
    unfold canonPhysStepMat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      show (scheduleLiftDeriv anc.EA.A anc.EA.d ((anc.EA.i_sched.val : ℤ) + j) (anc.EA.C_canon.Γ j s)).det = 1 by
        simp [scheduleLiftDeriv, Matrix.det_fin_two],
      mul_one, mul_comm, Ring.inverse_eq_inv', inv_mul_cancel₀ hB_det]
  have hout_mat_step : ∀ r < 2 * K_shift, ∀ s : ℝ,
      germRealMat (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
          (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) r)
        (matApp B (anc.EA.C_canon.Γ (K_shift : ℤ) s - anc.EA.C_canon.Γ (K_shift : ℤ) 0)) =
      (canonPhysStepMat B anc.EA.C_canon (-(K_shift : ℤ) + (r : ℤ)) s)⁻¹ *
        germRealMat (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
            (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (r + 1))
          (matApp B (anc.EA.C_canon.Γ (K_shift : ℤ) s - anc.EA.C_canon.Γ (K_shift : ℤ) 0)) := fun r hr s => by
    have hcomp : outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) r =
        outLimStep S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
          (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 r ∘
        outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
          (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (r + 1) :=
      funext fun ζ => outLimComp_step _ _ _ _ _ _ _ hr ζ
    rw [hcomp]
    let v_top : ℝ × ℝ := matApp B (anc.EA.C_canon.Γ (K_shift : ℤ) s - anc.EA.C_canon.Γ (K_shift : ℤ) 0)
    let v_mid : ℝ × ℝ := matApp B (anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ) + 1) s -
      anc.EA.C_canon.Γ (-(K_shift : ℤ) + (r : ℤ) + 1) 0)
    have hev : outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (r + 1) (ofReal2 v_top) = ofReal2 v_mid := by
      have h := hout_eval (r + 1) (by omega) s
      rwa [show -(K_shift : ℤ) + ((r + 1 : ℕ) : ℤ) = -(K_shift : ℤ) + (r : ℤ) + 1 by push_cast; ring] at h
    have hR1 : ∀ (v : ℝ × ℝ), ∃ R_v : ℝ, ofReal2 v ∈ ball ((0 : ℂ), (0 : ℂ)) R_v := fun v =>
      ⟨max |v.1| |v.2| + 1, by
        dsimp only [ofReal2]
        rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]; linarith⟩
    have hgr1 : ∀ a b, (germMatC (outLimStep S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 r) (ofReal2 v_mid) a b).im = 0 := by
      obtain ⟨Rv, hRv⟩ := hR1 v_mid
      exact germMatC_im_zero_of_real (differentiable_outLimStep _ _ _ _ _ _ _ r).differentiableOn hRv fun x y _ => by
        unfold outLimStep; split_ifs
        · exact limitingCenteredPhysicalStepInv_real _ _ _ _ _ _ x y
        · exact limitingCenteredPhysicalStep_real _ _ _ _ _ _ x y
    have hgr2 : ∀ a b, (germMatC (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (r + 1)) (ofReal2 v_top) a b).im = 0 := by
      obtain ⟨Rv, hRv⟩ := hR1 v_top
      exact germMatC_im_zero_of_real (differentiable_outLimComp _ _ _ _ _ _ _ _ _).differentiableOn hRv
        fun x y _ => hout_real_b (r + 1) (by omega) x y
    rw [germRealMat_comp_holo (differentiable_outLimStep _ _ _ _ _ _ _ r (ofReal2 v_mid))
      (differentiable_outLimComp _ _ _ _ _ _ _ _ _ (ofReal2 v_top)) hev hgr1 hgr2, (hstep_b r).2 s]
  let J_lim (k : ℤ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    germRealMat (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (idxOf k))
      (matApp B (anc.EA.C_canon.Γ (K_shift : ℤ) s - anc.EA.C_canon.Γ (K_shift : ℤ) 0))
  have hJlim_det : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → ∀ s : ℝ, (J_lim k s).det = 1 := by
    have hgen : ∀ r ≤ 2 * K_shift, ∀ s : ℝ,
        (germRealMat (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
            (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) r)
          (matApp B (anc.EA.C_canon.Γ (K_shift : ℤ) s - anc.EA.C_canon.Γ (K_shift : ℤ) 0))).det = 1 := by
      intro r hr s; induction d_len : 2 * K_shift - r generalizing r with
      | zero =>
        have hr_eq : r = 2 * K_shift := by omega
        subst hr_eq
        rw [outLimComp_self]
        have hid : germRealMat id (matApp B (anc.EA.C_canon.Γ (K_shift : ℤ) s - anc.EA.C_canon.Γ (K_shift : ℤ) 0)) = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [germRealMat, germMatC]
        rw [hid, Matrix.det_one]
      | succ d ihd =>
        rw [hout_mat_step r (by omega) s, Matrix.det_mul, Matrix.det_nonsing_inv, hstep_det1, Ring.inverse_one,
          one_mul, ihd (r + 1) (by omega) (by omega)]
    exact fun k hk s => hgen (idxOf k) (hidxOf_le k hk) s
  have hinv_inv : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = 1 → (M⁻¹)⁻¹ = M := fun M hM => by
    have hdet_inv : M⁻¹.det = 1 := by rw [Matrix.det_nonsing_inv, hM, Ring.inverse_one]
    rw [← adj2_eq_inv_of_det_one hdet_inv, ← adj2_eq_inv_of_det_one hM]
    ext a b; fin_cases a <;> fin_cases b <;> simp [adj2]
  have hMlim_eq : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → ∀ s : ℝ,
      J_lim 0 s * adj2 (J_lim k s) = canonPhysTransferToZero B anc.EA.C_canon k s := by
    intro k hk s
    have hstep_k : ∀ j : ℤ, -(K_shift : ℤ) ≤ j → j < (K_shift : ℤ) →
        J_lim j s = (canonPhysStepMat B anc.EA.C_canon j s)⁻¹ * J_lim (j + 1) s := fun j hj1 hj2 => by
      have hidx_s : idxOf (j + 1) = idxOf j + 1 := by dsimp [idxOf]; omega
      have h1 := hout_mat_step (idxOf j) (by dsimp [idxOf]; omega) s
      rw [hidxOf_int j hj1, ← hidx_s] at h1; exact h1
    cases k with
    | ofNat m =>
      change |(m : ℤ)| ≤ (K_shift : ℤ) at hk
      change J_lim 0 s * adj2 (J_lim (m : ℤ) s) = canonPhysTransferToZero B anc.EA.C_canon (m : ℤ) s
      have hm : m ≤ K_shift := by have := abs_le.mp hk; omega
      induction m with
      | zero =>
        simp only [canonPhysTransferToZero]
        exact self_mul_adj2_of_det_one (hJlim_det 0 (by simp) s)
      | succ m ih =>
        have h1 := hstep_k (m : ℤ) (by omega) (by omega)
        have hdetm1 := hJlim_det ((m + 1 : ℕ) : ℤ) (by rw [abs_le]; omega) s
        have hdetm := hJlim_det (m : ℤ) (by rw [abs_le]; omega) s
        have hstep_inv : adj2 (J_lim ((m + 1 : ℕ) : ℤ) s) =
            adj2 (J_lim (m : ℤ) s) * (canonPhysStepMat B anc.EA.C_canon (m : ℤ) s)⁻¹ := by
          rw [adj2_eq_inv_of_det_one hdetm1, adj2_eq_inv_of_det_one hdetm]
          have h1' : J_lim (m : ℤ) s = (canonPhysStepMat B anc.EA.C_canon (m : ℤ) s)⁻¹ * J_lim ((m + 1 : ℕ) : ℤ) s := by
            push_cast; exact h1
          have hmul : J_lim ((m + 1 : ℕ) : ℤ) s *
              ((J_lim (m : ℤ) s)⁻¹ * (canonPhysStepMat B anc.EA.C_canon (m : ℤ) s)⁻¹) = 1 := by
            have hinv_s : canonPhysStepMat B anc.EA.C_canon (m : ℤ) s * J_lim (m : ℤ) s = J_lim ((m + 1 : ℕ) : ℤ) s := by
              rw [h1', ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [hstep_det1]; exact isUnit_one), Matrix.one_mul]
            rw [← hinv_s, Matrix.mul_assoc, ← Matrix.mul_assoc (J_lim (m : ℤ) s),
              Matrix.mul_nonsing_inv _ (by rw [hdetm]; exact isUnit_one), Matrix.one_mul,
              Matrix.mul_nonsing_inv _ (by rw [hstep_det1]; exact isUnit_one)]
          exact Matrix.inv_eq_right_inv hmul
        rw [hstep_inv, ← Matrix.mul_assoc, ih (by rw [abs_le]; omega) (by omega)]; rfl
    | negSucc m =>
      have hm : m < K_shift := by have := abs_le.mp hk; omega
      induction m with
      | zero =>
        have hneg1 : Int.negSucc 0 = (-1 : ℤ) := rfl
        have h1 := hstep_k (-1) (by omega) (by omega)
        rw [show (-1 : ℤ) + 1 = 0 by omega] at h1
        have hdetm := hJlim_det (-1) (by rw [abs_le]; omega) s
        have hdet0 := hJlim_det 0 (by simp) s
        rw [hneg1, adj2_eq_inv_of_det_one hdetm, h1, Matrix.mul_inv_rev, hinv_inv _ (hstep_det1 _ _),
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [hdet0]; exact isUnit_one), Matrix.one_mul]; rfl
      | succ m ih =>
        have h1 := hstep_k (Int.negSucc (m + 1)) (by omega) (by omega)
        rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega] at h1
        have hdet1 := hJlim_det (Int.negSucc (m + 1)) (by rw [abs_le]; omega) s
        have hdet2 := hJlim_det (Int.negSucc m) (by rw [abs_le]; omega) s
        rw [adj2_eq_inv_of_det_one hdet1, h1, Matrix.mul_inv_rev, hinv_inv _ (hstep_det1 _ _),
          ← Matrix.mul_assoc, ← adj2_eq_inv_of_det_one hdet2, ih (by rw [abs_le]; omega) (by omega)]; rfl
  have hJ_pd : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) →
      (∀ᶠ n in atTop, ∀ s ∈ Ioo (-4 : ℝ) 4,
        (J_all n k s).det = 1 ∧
        (∀ a b : Fin 2, DifferentiableAt ℝ (fun t => J_all n k t a b) s) ∧
        matApp (J_all n k s) ((deriv (anc.u_ext n K_shift) (s : ℂ)).1.re, (deriv (anc.u_ext n K_shift) (s : ℂ)).2.re) =
          ((deriv (u_ext_Z n k) (s : ℂ)).1.re, (deriv (u_ext_Z n k) (s : ℂ)).2.re)) ∧
      (∀ a b : Fin 2,
        TendstoUniformlyOn (fun n s => J_all n k s a b) (fun s => J_lim k s a b) atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) ∧
        TendstoUniformlyOn (fun n s => deriv (fun t => J_all n k t a b) s)
          (fun s => deriv (fun t => J_lim k t a b) s) atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ))) := fun k hk => by
    have hle := hidxOf_le k hk
    have hpd := polydisk_germRealMat_comp_tendsto (R_Φ := R_top) (R_u := 4)
      (by linarith) (by norm_num)
      (differentiable_outLimComp _ _ _ _ _ _ _ (2 * K_shift) (idxOf k))
      (hΨ_diff (idxOf k) hle) (hΨ_det (idxOf k) hle) (hΨ_real (idxOf k) hle) (hΨ_unif (idxOf k) hle)
      (anc.hcanon_diff K_shift) (fun s => by rw [hu_canon_eq K_shift s]; simp [ofReal2])
      (fun w hw => by linarith [hRtop_bd w (closedBall_subset_closedBall (by norm_num) hw)])
      (by
        filter_upwards [anc.harm_full 5 (by norm_num), anc.EA.harmLen_top.eventually (eventually_ge_atTop K_shift)] with n hn hlen
        exact ((hn.2.1 K_shift hlen).1).mono (ball_subset_ball (by norm_num)))
      (by
        filter_upwards [anc.harm_full 5 (by norm_num), anc.EA.harmLen_top.eventually (eventually_ge_atTop K_shift)] with n hn hlen s hs
        exact (hn.2.1 K_shift hlen).2.2 s (by linarith))
      ((anc.hunif K_shift 4 (by norm_num)).1)
    have hJl_eq : ∀ s : ℝ,
        germRealMat (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
            (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (idxOf k))
          ((anc.u_canon K_shift (s : ℂ)).1.re, (anc.u_canon K_shift (s : ℂ)).2.re) = J_lim k s := fun s => by
      dsimp only [J_lim]; rw [hu_canon_eq K_shift s]; simp [ofReal2]
    refine ⟨hpd.1, fun a b => ?_⟩
    have h2 := hpd.2 (7 / 2 : ℝ) (by norm_num) (by norm_num) a b
    have hfun : (fun s : ℝ => germRealMat (outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (idxOf k))
        ((anc.u_canon K_shift (s : ℂ)).1.re, (anc.u_canon K_shift (s : ℂ)).2.re) a b) =
        (fun s : ℝ => J_lim k s a b) := funext fun s => by rw [hJl_eq s]
    rw [hfun] at h2; exact h2
  have hJlim_smooth : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → ∀ a b : Fin 2,
      (∀ s : ℝ, DifferentiableAt ℝ (fun t => J_lim k t a b) s) ∧
      Continuous (fun s => J_lim k s a b) ∧ Continuous (deriv (fun s => J_lim k s a b)) := fun k _ a b => by
    let Φ_l := outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
      (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (idxOf k)
    have hcomp_diff : Differentiable ℂ (fun w : ℂ => germMatC Φ_l (anc.u_canon K_shift w) a b) :=
      (differentiable_germMatC_entire (differentiable_outLimComp _ _ _ _ _ _ _ _ _) a b).comp (anc.hcanon_diff K_shift)
    have hre_c : ContDiff ℝ ⊤ (fun s : ℝ => (germMatC Φ_l (anc.u_canon K_shift (s : ℂ)) a b).re) :=
      Complex.reCLM.contDiff.comp (((hcomp_diff.contDiff (n := ⊤)).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
    have heq : (fun s : ℝ => J_lim k s a b) = fun s : ℝ => (germMatC Φ_l (anc.u_canon K_shift (s : ℂ)) a b).re :=
      funext fun s => by dsimp only [J_lim, germRealMat]; rw [hu_canon_eq K_shift s]; rfl
    rw [heq]
    exact ⟨fun s => (hre_c.differentiable (by simp)) s, hre_c.continuous, hre_c.continuous_deriv (by simp)⟩
  have hks_nhds : Tendsto S.ks atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ S.hks_lim (Eventually.of_forall S.hks_pos)
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  have hu_in_Rtop : ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) (9 / 2 : ℝ),
      anc.u_ext n K_shift w ∈ ball ((0 : ℂ), (0 : ℂ)) R_top := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (anc.hunif K_shift 5 (by norm_num)).1) 1 zero_lt_one] with n hu1 w hw
    have hw5 : w ∈ closedBall (0 : ℂ) 5 := closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw)
    rw [mem_ball, h0_prod, dist_zero_right]
    have hd := hu1 w hw5; rw [dist_comm, dist_eq_norm] at hd
    have htri : ‖anc.u_ext n K_shift w‖ ≤ ‖anc.u_canon K_shift w‖ + ‖anc.u_ext n K_shift w - anc.u_canon K_shift w‖ := by
      have := norm_add_le (anc.u_canon K_shift w) (anc.u_ext n K_shift w - anc.u_canon K_shift w); simpa using this
    linarith [hRtop_bd w hw5]
  have hu_nonneg : ∀ j : ℕ, j ≤ K_shift → ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) (9 / 2 : ℝ),
      u_ext_Z n (j : ℤ) w = anc.u_ext n j w := by
    have hfwd_back : S_back.inwardFwd = S.inwardFwd := rfl
    have hfwd_S : anc.EA.S.inwardFwd = S.inwardFwd := rfl
    intro j hj; induction d_len : K_shift - j generalizing j with
    | zero =>
      have hj_eq : j = K_shift := by omega
      rw [hj_eq]
      exact Eventually.of_forall fun n w _ => by
        dsimp only [u_ext_Z, idxOf]; rw [show ((K_shift : ℤ) + (K_shift : ℤ)).toNat = 2 * K_shift by omega, hΨ_self]; rfl
    | succ d ih =>
      have hidx_j : idxOf (j : ℤ) < 2 * K_shift := by dsimp [idxOf]; omega
      have hidx_j1 : idxOf ((j + 1 : ℕ) : ℤ) = idxOf (j : ℤ) + 1 := by dsimp [idxOf]; omega
      filter_upwards [ih (j + 1) (by omega) (by omega), hΨ_step (idxOf (j : ℤ)) hidx_j,
        anc.harm_full 5 (by norm_num), anc.EA.harmLen_top.eventually (eventually_ge_atTop K_shift),
        hΨ_diff (idxOf (j : ℤ)) hidx_j.le, hΨ_zero (idxOf (j : ℤ)) hidx_j.le,
        S.horb_good, hks_nhds.eventually hgerms, hu_in_Rtop] with
          n hnext hst harm hlen hΨd hΨ0 hgd hge huin
      have ho_j : inwardDate (S_back.o_ext n) S.inwardFwd (idxOf (j : ℤ)) = inwardDate (S.o_ext n) S.inwardFwd j :=
        ho_eq n (j : ℤ) (by omega)
      have ho_j1 : inwardDate (S_back.o_ext n) S.inwardFwd (idxOf (j : ℤ) + 1) = inwardDate (S.o_ext n) S.inwardFwd (j + 1) := by
        rw [← hidx_j1]; exact ho_eq n ((j + 1 : ℕ) : ℤ) (by omega)
      by_cases hfwd : S.inwardFwd = true
      · simp only [hfwd_back, hfwd, ↓reduceIte] at hst
        simp only [hfwd] at ho_j
        have h1 : DifferentiableOn ℂ (u_ext_Z n (j : ℤ)) (ball (0 : ℂ) (9 / 2 : ℝ)) :=
          hΨd.comp ((harm.2.1 K_shift hlen).1.mono (ball_subset_ball (by norm_num))) huin
        have h2 : DifferentiableOn ℂ (anc.u_ext n j) (ball (0 : ℂ) (9 / 2 : ℝ)) :=
          (harm.2.1 j (by omega)).1.mono (ball_subset_ball (by norm_num))
        rcases hge.2.2.2.2.2 (S.orb n (inwardDate (S.o_ext n) true j)) (hgd _) with
          ⟨_, _, _, _, _, _, hBz2, _, _, _, gF, gI, _, _, hg_eq, _, _, hg_inv, _⟩
        obtain ⟨r₂, hr₂, hinj⟩ := centeredSectionLiftStep_local_inj hBz2
          ⟨gF, gI, fun ζ hζ => hg_eq ζ hζ, fun ζ hζ => (hg_inv ζ hζ).2.1⟩
        have hc1 : ContinuousAt (u_ext_Z n (j : ℤ)) 0 :=
          (h1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).continuousAt
        have hc2 : ContinuousAt (anc.u_ext n j) 0 :=
          (h2.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).continuousAt
        have hv1 : u_ext_Z n (j : ℤ) 0 = (0, 0) := by dsimp [u_ext_Z]; rw [(harm.2.1 K_shift hlen).2.1, hΨ0]
        have hv2 : anc.u_ext n j 0 = (0, 0) := (harm.2.1 j (by omega)).2.1
        have hev_nhds : u_ext_Z n (j : ℤ) =ᶠ[𝓝 (0 : ℂ)] anc.u_ext n j := by
          have hU := isOpen_eucBallC r₂
          have h0U : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r₂ ^ 2 } := by simp [sq_pos_of_pos hr₂]
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show (0 : ℝ) < 9 / 2 by norm_num)),
            hc1.eventually (by rw [hv1]; exact hU.mem_nhds h0U),
            hc2.eventually (by rw [hv2]; exact hU.mem_nhds h0U)] with w hw h1m h2m
          have hst1 := hst (anc.u_ext n K_shift w) (ball_subset_closedBall (huin w hw))
          rw [ho_j, ← hidx_j1] at hst1
          have hst2 := harm.2.2 j (by omega) w (ball_subset_ball (by norm_num) hw)
          simp only [hfwd_S, hfwd, ↓reduceIte] at hst2
          exact hinj _ _ h1m h2m (by dsimp only [u_ext_Z] at hnext ⊢; rw [hst1, hnext w hw, hst2])
        have hana1 := h1.analyticOnNhd isOpen_ball
        have hana2 := h2.analyticOnNhd isOpen_ball
        exact fun w hw => hana1.eqOn_of_preconnected_of_eventuallyEq hana2
          (convex_ball (0 : ℂ) (9 / 2 : ℝ)).isPreconnected (mem_ball_self (by norm_num)) hev_nhds hw
      · have hf' : S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
        simp only [hfwd_back, hf', Bool.false_eq_true, ↓reduceIte] at hst
        simp only [hf'] at ho_j1
        intro w hw
        have hst1 := hst (anc.u_ext n K_shift w) (ball_subset_closedBall (huin w hw))
        rw [ho_j1, ← hidx_j1] at hst1
        have hst2 := harm.2.2 j (by omega) w (ball_subset_ball (by norm_num) hw)
        simp only [hfwd_S, hf', Bool.false_eq_true, ↓reduceIte] at hst2
        dsimp only [u_ext_Z] at hnext ⊢; rw [hst1, hnext w hw, ← hst2]
  have hu_unif_all : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) →
      TendstoUniformlyOn (fun n => u_ext_Z n k) (u_canon_Z k) atTop (closedBall (0 : ℂ) (9 / 2 : ℝ)) ∧
      TendstoUniformlyOn (fun n => deriv (u_ext_Z n k)) (deriv (u_canon_Z k)) atTop (closedBall (0 : ℂ) 4) := fun k hk => by
    have hle := hidxOf_le k hk
    have hval : TendstoUniformlyOn (fun n => u_ext_Z n k) (u_canon_Z k) atTop (closedBall (0 : ℂ) (9 / 2 : ℝ)) := by
      have hcont := (differentiable_outLimComp S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
        (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (2 * K_shift) (idxOf k)).continuous.continuousOn
          (s := closedBall ((0 : ℂ), (0 : ℂ)) R_top)
      have hunifc := (isCompact_closedBall ((0 : ℂ), (0 : ℂ)) R_top).uniformContinuousOn_of_continuous hcont
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hunifc (ε / 2) (by positivity)
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hΨ_unif (idxOf k) hle)) (ε / 2) (by positivity),
        (Metric.tendstoUniformlyOn_iff.mp (anc.hunif K_shift 5 (by norm_num)).1) (min δ 1) (lt_min hδ zero_lt_one)] with
          n hΨe hue w hw
      have hw5 : w ∈ closedBall (0 : ℂ) 5 := closedBall_subset_closedBall (by norm_num) hw
      have hd := hue w hw5
      have hm_lim : anc.u_canon K_shift w ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_top := by
        rw [mem_closedBall, h0_prod, dist_zero_right]; linarith [hRtop_bd w hw5]
      have hm_n : anc.u_ext n K_shift w ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_top := by
        rw [mem_closedBall, h0_prod, dist_zero_right]
        have hd1 : ‖anc.u_ext n K_shift w - anc.u_canon K_shift w‖ < 1 := by
          rw [← dist_eq_norm, dist_comm]; exact hd.trans_le (min_le_right _ _)
        have htri : ‖anc.u_ext n K_shift w‖ ≤ ‖anc.u_canon K_shift w‖ + ‖anc.u_ext n K_shift w - anc.u_canon K_shift w‖ := by
          have := norm_add_le (anc.u_canon K_shift w) (anc.u_ext n K_shift w - anc.u_canon K_shift w); simpa using this
        linarith [hRtop_bd w hw5]
      exact (dist_triangle _ _ _).trans_lt
        (by linarith [hΨe (anc.u_ext n K_shift w) hm_n, hδ_uc _ hm_lim _ hm_n (hd.trans_le (min_le_left _ _))])
    have hder : TendstoUniformlyOn (fun n => deriv (u_ext_Z n k)) (deriv (u_canon_Z k)) atTop (closedBall (0 : ℂ) 4) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [hΨ_diff (idxOf k) hle, anc.harm_full 5 (by norm_num),
        anc.EA.harmLen_top.eventually (eventually_ge_atTop K_shift), hu_in_Rtop,
        (Metric.tendstoUniformlyOn_iff.mp hval) (ε / 8) (by positivity)] with n hΨd harm hlen huin hve w hw
      have hdiff_n : DifferentiableOn ℂ (u_ext_Z n k) (ball (0 : ℂ) (9 / 2 : ℝ)) :=
        hΨd.comp ((harm.2.1 K_shift hlen).1.mono (ball_subset_ball (by norm_num))) huin
      have hdiff_c : Differentiable ℂ (u_canon_Z k) :=
        (differentiable_outLimComp _ _ _ _ _ _ _ _ _).comp (anc.hcanon_diff K_shift)
      have hcb_sub : closedBall w (1 / 4 : ℝ) ⊆ ball (0 : ℂ) (9 / 2 : ℝ) := fun z hz => by
        rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
        have hwn : ‖w‖ ≤ 4 := by simpa [mem_closedBall, dist_zero_right] using hw
        have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by have := norm_add_le w (z - w); simpa using this
        linarith
      have hda_n := hdiff_n.differentiableAt (isOpen_ball.mem_nhds (hcb_sub (mem_closedBall_self (by norm_num))))
      have hda_c := hdiff_c.differentiableAt (x := w)
      have hc1 : ‖(deriv (u_ext_Z n k) w - deriv (u_canon_Z k) w).1‖ ≤ ε / 2 := by
        have hsub1 : (deriv (u_ext_Z n k) w - deriv (u_canon_Z k) w).1 =
            deriv (fun z => (ContinuousLinearMap.fst ℂ ℂ ℂ) (u_ext_Z n k z - u_canon_Z k z)) w :=
          (((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w (hda_n.hasDerivAt.sub hda_c.hasDerivAt)).deriv).symm
        rw [hsub1]
        have hdc : DiffContOnCl ℂ (fun z => (ContinuousLinearMap.fst ℂ ℂ ℂ) (u_ext_Z n k z - u_canon_Z k z)) (ball w (1 / 4 : ℝ)) :=
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn ((hdiff_n.sub hdiff_c.differentiableOn).mono
            (by rw [closure_ball w (by norm_num)]; exact hcb_sub))).diffContOnCl
        have hbd : ∀ z ∈ sphere w (1 / 4 : ℝ), ‖(ContinuousLinearMap.fst ℂ ℂ ℂ) (u_ext_Z n k z - u_canon_Z k z)‖ ≤ ε / 8 := fun z hz => by
          have h1 := hve z (ball_subset_closedBall (hcb_sub (sphere_subset_closedBall hz)))
          rw [dist_comm, dist_eq_norm] at h1; exact (norm_fst_le _).trans h1.le
        exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4) hdc hbd).trans (by linarith)
      have hc2 : ‖(deriv (u_ext_Z n k) w - deriv (u_canon_Z k) w).2‖ ≤ ε / 2 := by
        have hsub2 : (deriv (u_ext_Z n k) w - deriv (u_canon_Z k) w).2 =
            deriv (fun z => (ContinuousLinearMap.snd ℂ ℂ ℂ) (u_ext_Z n k z - u_canon_Z k z)) w :=
          (((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt w (hda_n.hasDerivAt.sub hda_c.hasDerivAt)).deriv).symm
        rw [hsub2]
        have hdc : DiffContOnCl ℂ (fun z => (ContinuousLinearMap.snd ℂ ℂ ℂ) (u_ext_Z n k z - u_canon_Z k z)) (ball w (1 / 4 : ℝ)) :=
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn ((hdiff_n.sub hdiff_c.differentiableOn).mono
            (by rw [closure_ball w (by norm_num)]; exact hcb_sub))).diffContOnCl
        have hbd : ∀ z ∈ sphere w (1 / 4 : ℝ), ‖(ContinuousLinearMap.snd ℂ ℂ ℂ) (u_ext_Z n k z - u_canon_Z k z)‖ ≤ ε / 8 := fun z hz => by
          have h1 := hve z (ball_subset_closedBall (hcb_sub (sphere_subset_closedBall hz)))
          rw [dist_comm, dist_eq_norm] at h1; exact (norm_snd_le _).trans h1.le
        exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4) hdc hbd).trans (by linarith)
      rw [dist_comm, dist_eq_norm, Prod.norm_def]; exact max_lt (by linarith) (by linarith)
    exact ⟨hval, hder⟩
  have hcanonZ_real : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → ∀ s : ℝ,
      u_canon_Z k (s : ℂ) = ofReal2 (matApp B (anc.EA.C_canon.Γ k s - anc.EA.C_canon.Γ k 0)) := fun k hk s => by
    dsimp only [u_canon_Z]; rw [hu_canon_eq K_shift s, hout_eval (idxOf k) (hidxOf_le k hk) s,
      hidxOf_int k (abs_le.mp hk).1]
  have hcanonZ_deriv : ∀ k : ℤ, |k| ≤ (K_shift : ℤ) → ∀ s : ℝ,
      ((deriv (u_canon_Z k) (s : ℂ)).1.re, (deriv (u_canon_Z k) (s : ℂ)).2.re) =
        matApp B (deriv (anc.EA.C_canon.Γ k) s) := fun k hk s => by
    have hdiff : Differentiable ℂ (u_canon_Z k) :=
      (differentiable_outLimComp _ _ _ _ _ _ _ _ _).comp (anc.hcanon_diff K_shift)
    have h1a : HasDerivAt (fun t : ℝ => (u_canon_Z k (t : ℂ)).1) (deriv (u_canon_Z k) (s : ℂ)).1 s :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (s : ℂ) (hdiff (s : ℂ)).hasDerivAt).comp_ofReal
    have h1b : HasDerivAt (fun t : ℝ => (u_canon_Z k (t : ℂ)).2) (deriv (u_canon_Z k) (s : ℂ)).2 s :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (s : ℂ) (hdiff (s : ℂ)).hasDerivAt).comp_ofReal
    have hΓd := (anc.EA.C_canon.analytic k s trivial).differentiableAt.hasDerivAt
    have hsub := hΓd.sub_const (anc.EA.C_canon.Γ k 0)
    have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hsub
    have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hsub
    have h2a : HasDerivAt (fun t : ℝ => ((matApp B (anc.EA.C_canon.Γ k t - anc.EA.C_canon.Γ k 0)).1 : ℂ))
        ((matApp B (deriv (anc.EA.C_canon.Γ k) s)).1 : ℂ) s :=
      ((hf1.const_mul (B 0 0)).add (hf2.const_mul (B 0 1))).ofReal_comp
    have h2b : HasDerivAt (fun t : ℝ => ((matApp B (anc.EA.C_canon.Γ k t - anc.EA.C_canon.Γ k 0)).2 : ℂ))
        ((matApp B (deriv (anc.EA.C_canon.Γ k) s)).2 : ℂ) s :=
      ((hf1.const_mul (B 1 0)).add (hf2.const_mul (B 1 1))).ofReal_comp
    have heq1 : (fun t : ℝ => (u_canon_Z k (t : ℂ)).1) = fun t : ℝ => ((matApp B (anc.EA.C_canon.Γ k t - anc.EA.C_canon.Γ k 0)).1 : ℂ) :=
      funext fun t => by rw [hcanonZ_real k hk t]; rfl
    have heq2 : (fun t : ℝ => (u_canon_Z k (t : ℂ)).2) = fun t : ℝ => ((matApp B (anc.EA.C_canon.Γ k t - anc.EA.C_canon.Γ k 0)).2 : ℂ) :=
      funext fun t => by rw [hcanonZ_real k hk t]; rfl
    rw [heq1] at h1a; rw [heq2] at h1b
    ext <;> [rw [h1a.unique h2a, Complex.ofReal_re]; rw [h1b.unique h2b, Complex.ofReal_re]]
  refine ⟨⟨u_ext_Z, M_tr_Z, hu_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `hu_ev`
    intro k hk; have hle := hidxOf_le k hk
    filter_upwards [hΨ_diff (idxOf k) hle, hΨ_zero (idxOf k) hle, hΨ_real (idxOf k) hle,
      anc.harm_full 5 (by norm_num), anc.EA.harmLen_top.eventually (eventually_ge_atTop K_shift), hu_in_Rtop] with
        n hΨd hΨ0 hΨr harm hlen huin
    refine ⟨hΨd.comp ((harm.2.1 K_shift hlen).1.mono (ball_subset_ball (by norm_num))) huin,
      by dsimp [u_ext_Z]; rw [(harm.2.1 K_shift hlen).2.1, hΨ0], fun s hs => ?_⟩
    have hs_b : (s : ℂ) ∈ ball (0 : ℂ) (9 / 2 : ℝ) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs
    have hsr := (harm.2.1 K_shift hlen).2.2 s (by linarith)
    have hseq : anc.u_ext n K_shift (s : ℂ) = (((anc.u_ext n K_shift (s : ℂ)).1.re : ℂ), ((anc.u_ext n K_shift (s : ℂ)).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hsr.1) (Complex.ext rfl hsr.2)
    dsimp only [u_ext_Z]; rw [hseq]
    exact hΨr _ _ (by rw [← hseq]; exact ball_subset_closedBall (huin _ hs_b))
  · -- `hstep_ev`
    intro k hk1 hk2
    have hlt : idxOf k < 2 * K_shift := by dsimp [idxOf]; omega
    have hidx1 : idxOf (k + 1) = idxOf k + 1 := by dsimp [idxOf]; omega
    have hfwd_back : S_back.inwardFwd = S.inwardFwd := rfl
    have hfwd_S : anc.EA.S.inwardFwd = S.inwardFwd := rfl
    filter_upwards [hΨ_step (idxOf k) hlt, hu_in_Rtop] with n hst huin w hw
    have h1 := hst (anc.u_ext n K_shift w) (ball_subset_closedBall (huin w hw))
    have ho1 := ho_eq n k hk1; have ho2 := ho_eq n (k + 1) (by omega); rw [hidx1] at ho2
    by_cases hfwd : S.inwardFwd = true
    · simp only [hfwd_back, hfwd_S, hfwd, ↓reduceIte] at h1 ho1 ⊢; dsimp only [u_ext_Z]; rw [← ho1, hidx1]; exact h1
    · have hf' : S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
      simp only [hfwd_back, hfwd_S, hf', Bool.false_eq_true, ↓reduceIte] at h1 ho2 ⊢; dsimp only [u_ext_Z]; rw [← ho2, hidx1]; exact h1
  · -- `hu_deriv_unif`
    intro k hk; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hu_unif_all k hk).2) ε hε] with n hn s hs
    have hsc : (s : ℂ) ∈ closedBall (0 : ℂ) 4 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.mpr hs]
    have hd := hn (s : ℂ) hsc
    rw [← hcanonZ_deriv k hk s, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd
    rw [← Complex.sub_re, ← Complex.sub_re]
    exact max_lt ((Complex.abs_re_le_norm _).trans_lt (lt_of_le_of_lt (le_max_left _ _) hd))
      ((Complex.abs_re_le_norm _).trans_lt (lt_of_le_of_lt (le_max_right _ _) hd))
  · -- `hu_eval_unif`
    intro k hk; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hu_unif_all k hk).1) ε hε] with n hn s hs
    have hsc : (s : ℂ) ∈ closedBall (0 : ℂ) (9 / 2 : ℝ) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.mpr hs]
    have hd := hn (s : ℂ) hsc
    have hre_c : ((u_canon_Z k (s : ℂ)).1.re, (u_canon_Z k (s : ℂ)).2.re) =
        matApp B (anc.EA.C_canon.Γ k s - anc.EA.C_canon.Γ k 0) := by
      rw [hcanonZ_real k hk s]; simp [ofReal2]
    rw [← hre_c, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd
    rw [← Complex.sub_re, ← Complex.sub_re]
    exact max_lt ((Complex.abs_re_le_norm _).trans_lt (lt_of_le_of_lt (le_max_left _ _) hd))
      ((Complex.abs_re_le_norm _).trans_lt (lt_of_le_of_lt (le_max_right _ _) hd))
  · -- `hM_ev`
    intro k hk
    filter_upwards [(hJ_pd 0 (by simp)).1, (hJ_pd k hk).1, hu_nonneg 0 (Nat.zero_le K_shift)] with n h0 hkd hu0 s hs
    obtain ⟨hd0, hdiff0, htan0⟩ := h0 s hs; obtain ⟨hdk, hdiffk, htank⟩ := hkd s hs
    have hder0 : deriv (u_ext_Z n 0) (s : ℂ) = deriv (anc.u_ext n 0) (s : ℂ) := by
      have hs_b : (s : ℂ) ∈ ball (0 : ℂ) (9 / 2 : ℝ) := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_lt.mpr hs]
      exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hs_b) hu0)
    refine ⟨by dsimp [M_tr_Z]; rw [Matrix.det_mul, hd0, adj2_det, hdk, mul_one], fun a b => ?_, ?_⟩
    · have hda : ∀ c d : Fin 2, DifferentiableAt ℝ (fun t => adj2 (J_all n k t) c d) s := fun c d => by
        fin_cases c <;> fin_cases d
        · exact hdiffk 1 1
        · exact (hdiffk 0 1).neg
        · exact (hdiffk 1 0).neg
        · exact hdiffk 0 0
      have hfn : (fun t => M_tr_Z n k t a b) = fun t => J_all n 0 t a 0 * adj2 (J_all n k t) 0 b +
          J_all n 0 t a 1 * adj2 (J_all n k t) 1 b := funext fun t => by simp [M_tr_Z, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hfn]; exact ((hdiff0 a 0).mul (hda 0 b)).add ((hdiff0 a 1).mul (hda 1 b))
    · dsimp only [M_tr_Z]
      rw [← htank, matApp_mul, ← matApp_mul (adj2 (J_all n k s)) (J_all n k s),
        adj2_mul_self_of_det_one hdk, matApp_one, htan0, hder0]
  · -- `hM_zero`
    exact (hJ_pd 0 (by simp)).1.mono fun n hn s hs => self_mul_adj2_of_det_one (hn s hs).1
  · -- `hM_step`
    intro k hk1 hk2
    have hlt : idxOf k < 2 * K_shift := by dsimp [idxOf]; omega
    have hidx1 : idxOf (k + 1) = idxOf k + 1 := by dsimp [idxOf]; omega
    have hk_bd : |k| ≤ (K_shift : ℤ) := abs_le.mpr ⟨hk1, hk2.le⟩
    have hk1_bd : |k + 1| ≤ (K_shift : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hfast_j := inward_fast_state_converges S_back (if S.inwardFwd then idxOf k else idxOf k + 1)
    obtain ⟨_, _, hstep_holo⟩ := centered_germ_limit_eventually F S.hks_pos S.hks_lim S.hDp S.hDm S.hs₀ S.hs₀_le
      (S.horb_good.mono fun n hn => hn _) hfast_j.1 hfast_j.2.1 hfast_j.2.2.1 hfast_j.2.2.2
    let R_st : ℝ := max (R_out (idxOf k)) (R_out (idxOf k + 1)) + 2
    have hRst_pos : 0 < R_st := by dsimp [R_st]; linarith [hRout_pos (idxOf k) hlt.le, le_max_left (R_out (idxOf k)) (R_out (idxOf k + 1))]
    have hstep_real : ∀ᶠ n in atTop, ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_st →
        (centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S_back.o_ext n) S.inwardFwd
          (if S.inwardFwd then idxOf k else idxOf k + 1))) (x, y)).1.im = 0 ∧
        (centeredSectionLiftStep F (S.ks n) (S.orb n (inwardDate (S_back.o_ext n) S.inwardFwd
          (if S.inwardFwd then idxOf k else idxOf k + 1))) (x, y)).2.im = 0 := by
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (S.horb_good.and hfast_j.1)
      let ks' := fun n => S.ks (n + N₀)
      let zs' := fun n => S.orb (n + N₀) (inwardDate (S_back.o_ext (n + N₀)) S.inwardFwd
        (if S.inwardFwd then idxOf k else idxOf k + 1))
      have hshift := tendsto_add_atTop_nat N₀
      have hsh' : ∀ n, (F.sec (ks' n)).sheet (zs' n) =
          (inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
            (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2 (if S.inwardFwd then idxOf k else idxOf k + 1)).1 :=
        fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).2
      have hre := centeredSectionLiftStep_real_eventually hC (F := F) (fun n => S.hks_pos _)
        (S.hks_lim.comp hshift) (S.hh_lim.comp hshift) (S.hDp.comp hshift) (S.hDm.comp hshift)
        S.hs₀ S.hs₀_le (fun n => (hN₀ (n + N₀) (Nat.le_add_left _ _)).1 _) hsh'
        (hfast_j.2.1.comp hshift) (hfast_j.2.2.1.comp hshift)
        ((hfast_j.2.2.2.comp hshift).congr fun n => by dsimp only [Function.comp_apply, ks', zs']; rw [hsh' n])
        R_st hRst_pos
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hre
      exact Filter.eventually_atTop.mpr ⟨M + N₀, fun n hn x y hxy => by
        have h := hM (n - N₀) (by omega) x y hxy
        generalize hm : n - N₀ = m at h
        have hmn : m + N₀ = n := by omega
        subst hmn
        have hshn : (F.sec (S.ks (m + N₀))).sheet
            (S.orb (m + N₀) (inwardDate (S_back.o_ext (m + N₀)) S.inwardFwd
              (if S.inwardFwd then idxOf k else idxOf k + 1))) =
            (inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd (sh_Z (-(K_shift : ℤ)))
              (qp_Z (-(K_shift : ℤ))).1 (qp_Z (-(K_shift : ℤ))).2
              (if S.inwardFwd then idxOf k else idxOf k + 1)).1 :=
          (hN₀ (m + N₀) (Nat.le_add_left _ _)).2
        dsimp only [centeredSectionLiftStep]; rw [hshn]; exact h⟩
    have hg_congr : ∀ {f g : ℂ × ℂ → ℂ × ℂ} {p : ℝ × ℝ},
        fderiv ℂ f (ofReal2 p) = fderiv ℂ g (ofReal2 p) → germRealMat f p = germRealMat g p :=
      fun {f g p} h => by
        have h' : fderiv ℂ f (p.1, p.2) = fderiv ℂ g (p.1, p.2) := h
        ext a b; dsimp only [germRealMat, germMatC, Matrix.of_apply]
        fin_cases a <;> fin_cases b <;> simp [h']
    have hfwd_back : S_back.inwardFwd = S.inwardFwd := rfl
    have hfwd_S : anc.EA.S.inwardFwd = S.inwardFwd := rfl
    filter_upwards [(hJ_pd 0 (by simp)).1, (hJ_pd k hk_bd).1, (hJ_pd (k + 1) hk1_bd).1,
      hΨ_step (idxOf k) hlt, hΨ_diff (idxOf k) hlt.le, hΨ_diff (idxOf k + 1) hlt,
      hΨ_real (idxOf k) hlt.le, hΨ_real (idxOf k + 1) hlt,
      hΨ_bd (idxOf k) hlt.le, hΨ_bd (idxOf k + 1) hlt,
      hstep_holo R_st hRst_pos, hstep_real,
      anc.harm_full 5 (by norm_num), anc.EA.harmLen_top.eventually (eventually_ge_atTop K_shift), hu_in_Rtop] with
        n _ hk_ev hk1_ev hst hΨd0 hΨd1 hΨr0 hΨr1 hΨb0 hΨb1 hst_h hst_r harm hlen huin s hs
    have hs_b : (s : ℂ) ∈ ball (0 : ℂ) (9 / 2 : ℝ) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_lt.mpr hs]
    have hsr := (harm.2.1 K_shift hlen).2.2 s (by linarith [abs_lt.mpr hs])
    have hu_eq : anc.u_ext n K_shift (s : ℂ) = (((anc.u_ext n K_shift (s : ℂ)).1.re : ℂ), ((anc.u_ext n K_shift (s : ℂ)).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hsr.1) (Complex.ext rfl hsr.2)
    let p_top : ℝ × ℝ := ((anc.u_ext n K_shift (s : ℂ)).1.re, (anc.u_ext n K_shift (s : ℂ)).2.re)
    have hp_in : ofReal2 p_top ∈ ball ((0 : ℂ), (0 : ℂ)) R_top := by
      have : ofReal2 p_top = anc.u_ext n K_shift (s : ℂ) := hu_eq.symm
      rw [this]; exact huin _ hs_b
    have hdetk := (hk_ev s hs).1; have hdetk1 := (hk1_ev s hs).1
    have ho1 := ho_eq n k hk1; have ho2 := ho_eq n (k + 1) (by omega); rw [hidx1] at ho2
    by_cases hfwd : S.inwardFwd = true
    · simp only [hfwd_back, hfwd_S, hfwd, ↓reduceIte] at hst ho1 hst_h hst_r ⊢
      let q_k : ℝ × ℝ := ((u_ext_Z n k (s : ℂ)).1.re, (u_ext_Z n k (s : ℂ)).2.re)
      have hqk_eq : Ψ_all n (idxOf k) (ofReal2 p_top) = ofReal2 q_k := by
        have h1 : Ψ_all n (idxOf k) (ofReal2 p_top) = u_ext_Z n k (s : ℂ) := by dsimp [u_ext_Z, p_top, ofReal2]; rw [← hu_eq]
        have hr := hΨr0 p_top.1 p_top.2 (ball_subset_closedBall hp_in)
        rw [h1]; ext <;> apply Complex.ext <;> simp [q_k, ofReal2, ← h1, hr.1, hr.2]
      have hqk_in : ofReal2 q_k ∈ ball ((0 : ℂ), (0 : ℂ)) R_st := by
        rw [← hqk_eq, mem_ball, h0_prod, dist_zero_right]
        have hb := hΨb0 (ofReal2 p_top) (ball_subset_closedBall hp_in)
        dsimp [R_st]; linarith [le_max_left (R_out (idxOf k)) (R_out (idxOf k + 1))]
      have hst_h1 : DifferentiableOn ℂ (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k))) (ball (0, 0) R_st) := by
        rw [← ho1]; exact hst_h.1
      have hst_r1 : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R_st →
          (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k)) (x, y)).1.im = 0 ∧
          (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k)) (x, y)).2.im = 0 := fun x y hxy => by
        rw [← ho1]; exact hst_r x y (ball_subset_closedBall hxy)
      have hev_comp : Ψ_all n (idxOf k + 1) =ᶠ[𝓝 (ofReal2 p_top)]
          (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k)) ∘ Ψ_all n (idxOf k)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hp_in) fun ζ hζ => by
          dsimp only [Function.comp_apply]; rw [← ho1]; exact (hst ζ (ball_subset_closedBall hζ)).symm
      have hJ_eq : J_all n (k + 1) s =
          germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k))) q_k * J_all n k s := by
        have hfd : fderiv ℂ (Ψ_all n (idxOf k + 1)) (ofReal2 p_top) =
            fderiv ℂ (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k)) ∘ Ψ_all n (idxOf k)) (ofReal2 p_top) :=
          hev_comp.fderiv_eq
        have hg1 : J_all n (k + 1) s = germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k)) ∘
            Ψ_all n (idxOf k)) p_top := by
          dsimp only [J_all]; rw [hidx1]; exact hg_congr hfd
        rw [hg1]
        have hgr_f := germMatC_im_zero_of_real hst_h1 hqk_in hst_r1
        have hgr_Ψ := germMatC_im_zero_of_real hΨd0 hp_in (fun x y hxy => hΨr0 x y (ball_subset_closedBall hxy))
        exact germRealMat_comp_holo (hst_h1.differentiableAt (isOpen_ball.mem_nhds hqk_in))
          (hΨd0.differentiableAt (isOpen_ball.mem_nhds hp_in)) hqk_eq hgr_f hgr_Ψ
      have hdet_f : (germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k))) q_k).det = 1 := by
        have := congrArg Matrix.det hJ_eq; rw [Matrix.det_mul, hdetk1, hdetk, mul_one] at this; exact this.symm
      dsimp only [M_tr_Z]
      calc J_all n 0 s * adj2 (J_all n (k + 1) s) *
              germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k))) q_k
          = J_all n 0 s * ((J_all n k s)⁻¹ *
              ((germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k))) q_k)⁻¹ *
                germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n + k))) q_k)) := by
            rw [adj2_eq_inv_of_det_one hdetk1, hJ_eq, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = J_all n 0 s * adj2 (J_all n k s) := by
            rw [Matrix.nonsing_inv_mul _ (by rw [hdet_f]; exact isUnit_one), Matrix.mul_one, ← adj2_eq_inv_of_det_one hdetk]
    · have hf' : S.inwardFwd = false := Bool.eq_false_iff.mpr hfwd
      simp only [hfwd_back, hfwd_S, hf', Bool.false_eq_true, ↓reduceIte] at hst ho2 hst_h hst_r ⊢
      let q_k1 : ℝ × ℝ := ((u_ext_Z n (k + 1) (s : ℂ)).1.re, (u_ext_Z n (k + 1) (s : ℂ)).2.re)
      have hqk1_eq : Ψ_all n (idxOf k + 1) (ofReal2 p_top) = ofReal2 q_k1 := by
        have h1 : Ψ_all n (idxOf k + 1) (ofReal2 p_top) = u_ext_Z n (k + 1) (s : ℂ) := by
          dsimp [u_ext_Z, p_top, ofReal2]; rw [hidx1, ← hu_eq]
        have hr := hΨr1 p_top.1 p_top.2 (ball_subset_closedBall hp_in)
        rw [h1]; ext <;> apply Complex.ext <;> simp [q_k1, ofReal2, ← h1, hr.1, hr.2]
      have hqk1_in : ofReal2 q_k1 ∈ ball ((0 : ℂ), (0 : ℂ)) R_st := by
        rw [← hqk1_eq, mem_ball, h0_prod, dist_zero_right]
        have hb := hΨb1 (ofReal2 p_top) (ball_subset_closedBall hp_in)
        dsimp [R_st]; linarith [le_max_right (R_out (idxOf k)) (R_out (idxOf k + 1))]
      have hst_h1 : DifferentiableOn ℂ (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1)))) (ball (0, 0) R_st) := by
        rw [← ho2]; exact hst_h.1
      have hst_r1 : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R_st →
          (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1))) (x, y)).1.im = 0 ∧
          (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1))) (x, y)).2.im = 0 := fun x y hxy => by
        rw [← ho2]; exact hst_r x y (ball_subset_closedBall hxy)
      have hev_comp : Ψ_all n (idxOf k) =ᶠ[𝓝 (ofReal2 p_top)]
          (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1))) ∘ Ψ_all n (idxOf k + 1)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hp_in) fun ζ hζ => by
          dsimp only [Function.comp_apply]; rw [← ho2]; exact hst ζ (ball_subset_closedBall hζ)
      have hJ_eq : J_all n k s =
          germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1)))) q_k1 * J_all n (k + 1) s := by
        have hfd : fderiv ℂ (Ψ_all n (idxOf k)) (ofReal2 p_top) =
            fderiv ℂ (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1))) ∘ Ψ_all n (idxOf k + 1)) (ofReal2 p_top) :=
          hev_comp.fderiv_eq
        have hg1 : J_all n k s = germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1))) ∘
            Ψ_all n (idxOf k + 1)) p_top := hg_congr hfd
        rw [hg1]
        have hgr_f := germMatC_im_zero_of_real hst_h1 hqk1_in hst_r1
        have hgr_Ψ := germMatC_im_zero_of_real hΨd1 hp_in (fun x y hxy => hΨr1 x y (ball_subset_closedBall hxy))
        have h2 := germRealMat_comp_holo (hst_h1.differentiableAt (isOpen_ball.mem_nhds hqk1_in))
          (hΨd1.differentiableAt (isOpen_ball.mem_nhds hp_in)) hqk1_eq hgr_f hgr_Ψ
        dsimp only [J_all]; rwa [hidx1]
      have hdet_f : (germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1)))) q_k1).det = 1 := by
        have := congrArg Matrix.det hJ_eq; rw [Matrix.det_mul, hdetk, hdetk1, mul_one] at this; exact this.symm
      dsimp only [M_tr_Z]
      symm
      calc J_all n 0 s * adj2 (J_all n k s) *
              germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1)))) q_k1
          = J_all n 0 s * ((J_all n (k + 1) s)⁻¹ *
              ((germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1)))) q_k1)⁻¹ *
                germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n - (k + 1)))) q_k1)) := by
            rw [adj2_eq_inv_of_det_one hdetk, hJ_eq, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = J_all n 0 s * adj2 (J_all n (k + 1) s) := by
            rw [Matrix.nonsing_inv_mul _ (by rw [hdet_f]; exact isUnit_one), Matrix.mul_one, ← adj2_eq_inv_of_det_one hdetk1]
  · -- `hM_unif`
    intro k hk a b
    have h0_ev := (hJ_pd 0 (by simp)).1; have hk_ev := (hJ_pd k hk).1
    have h0_u := (hJ_pd 0 (by simp)).2; have hk_u := (hJ_pd k hk).2
    have hsub_u : ∀ {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ},
        TendstoUniformlyOn f g atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) →
        TendstoUniformlyOn (fun n s => -f n s) (fun s => -g s) atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) := by
      intro f g hf; rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
      intro ε hε; exact (hf ε hε).mono fun n hn s hs => by simpa [Real.dist_eq, abs_neg] using hn s hs
    have hIcc_Ioo : ∀ s ∈ Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ), s ∈ Ioo (-4 : ℝ) 4 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hadj_u : ∀ c d : Fin 2,
        TendstoUniformlyOn (fun n s => adj2 (J_all n k s) c d) (fun s => adj2 (J_lim k s) c d)
          atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) ∧
        TendstoUniformlyOn (fun n s => deriv (fun t => adj2 (J_all n k t) c d) s)
          (fun s => deriv (fun t => adj2 (J_lim k t) c d) s) atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) ∧
        (∀ᶠ n in atTop, ∀ s ∈ Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ), DifferentiableAt ℝ (fun t => adj2 (J_all n k t) c d) s) ∧
        (∀ s ∈ Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ), DifferentiableAt ℝ (fun t => adj2 (J_lim k t) c d) s) ∧
        ContinuousOn (fun s => adj2 (J_lim k s) c d) (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) ∧
        ContinuousOn (deriv (fun s => adj2 (J_lim k s) c d)) (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) := fun c d => by
      have hsm := hJlim_smooth k hk
      fin_cases c <;> fin_cases d
      · exact ⟨(hk_u 1 1).1, (hk_u 1 1).2, hk_ev.mono fun n hn s hs => (hn s (hIcc_Ioo s hs)).2.1 1 1,
          fun s _ => (hsm 1 1).1 s, (hsm 1 1).2.1.continuousOn, (hsm 1 1).2.2.continuousOn⟩
      · have hneg_lim : (fun s => adj2 (J_lim k s) ⟨0, by decide⟩ ⟨1, by decide⟩) = fun s => -J_lim k s 0 1 := funext fun _ => rfl
        have hneg_all : ∀ n, (fun s => adj2 (J_all n k s) ⟨0, by decide⟩ ⟨1, by decide⟩) = fun s => -J_all n k s 0 1 := fun _ => funext fun _ => rfl
        have heq_d : deriv (fun s => -J_lim k s 0 1) = fun s => -deriv (fun t => J_lim k t 0 1) s := funext fun _ => deriv.neg
        refine ⟨hsub_u (hk_u 0 1).1,
          ((hsub_u (hk_u 0 1).2).congr (Eventually.of_forall fun n s _ => by rw [hneg_all n]; exact (deriv.neg).symm)).congr_right
            fun s _ => by rw [hneg_lim]; exact (deriv.neg).symm,
          hk_ev.mono fun n hn s hs => by rw [hneg_all n]; exact ((hn s (hIcc_Ioo s hs)).2.1 0 1).neg,
          fun s _ => by rw [hneg_lim]; exact ((hsm 0 1).1 s).neg,
          by rw [hneg_lim]; exact (hsm 0 1).2.1.neg.continuousOn,
          by rw [hneg_lim, heq_d]; exact (hsm 0 1).2.2.neg.continuousOn⟩
      · have hneg_lim : (fun s => adj2 (J_lim k s) ⟨1, by decide⟩ ⟨0, by decide⟩) = fun s => -J_lim k s 1 0 := funext fun _ => rfl
        have hneg_all : ∀ n, (fun s => adj2 (J_all n k s) ⟨1, by decide⟩ ⟨0, by decide⟩) = fun s => -J_all n k s 1 0 := fun _ => funext fun _ => rfl
        have heq_d : deriv (fun s => -J_lim k s 1 0) = fun s => -deriv (fun t => J_lim k t 1 0) s := funext fun _ => deriv.neg
        refine ⟨hsub_u (hk_u 1 0).1,
          ((hsub_u (hk_u 1 0).2).congr (Eventually.of_forall fun n s _ => by rw [hneg_all n]; exact (deriv.neg).symm)).congr_right
            fun s _ => by rw [hneg_lim]; exact (deriv.neg).symm,
          hk_ev.mono fun n hn s hs => by rw [hneg_all n]; exact ((hn s (hIcc_Ioo s hs)).2.1 1 0).neg,
          fun s _ => by rw [hneg_lim]; exact ((hsm 1 0).1 s).neg,
          by rw [hneg_lim]; exact (hsm 1 0).2.1.neg.continuousOn,
          by rw [hneg_lim, heq_d]; exact (hsm 1 0).2.2.neg.continuousOn⟩
      · exact ⟨(hk_u 0 0).1, (hk_u 0 0).2, hk_ev.mono fun n hn s hs => (hn s (hIcc_Ioo s hs)).2.1 0 0,
          fun s _ => (hsm 0 0).1 s, (hsm 0 0).2.1.continuousOn, (hsm 0 0).2.2.continuousOn⟩
    have hsm0 := hJlim_smooth 0 (by simp)
    have hp0 := tendstoUniformlyOn_mul_with_deriv (R := 7 / 2)
      (h0_ev.mono fun n hn s hs => (hn s (hIcc_Ioo s hs)).2.1 a 0) (hadj_u 0 b).2.2.1
      (fun s _ => (hsm0 a 0).1 s) (hadj_u 0 b).2.2.2.1
      (hsm0 a 0).2.1.continuousOn (hadj_u 0 b).2.2.2.2.1 (hsm0 a 0).2.2.continuousOn (hadj_u 0 b).2.2.2.2.2
      (h0_u a 0).1 (hadj_u 0 b).1 (h0_u a 0).2 (hadj_u 0 b).2.1
    have hp1 := tendstoUniformlyOn_mul_with_deriv (R := 7 / 2)
      (h0_ev.mono fun n hn s hs => (hn s (hIcc_Ioo s hs)).2.1 a 1) (hadj_u 1 b).2.2.1
      (fun s _ => (hsm0 a 1).1 s) (hadj_u 1 b).2.2.2.1
      (hsm0 a 1).2.1.continuousOn (hadj_u 1 b).2.2.2.2.1 (hsm0 a 1).2.2.continuousOn (hadj_u 1 b).2.2.2.2.2
      (h0_u a 1).1 (hadj_u 1 b).1 (h0_u a 1).2 (hadj_u 1 b).2.1
    have hadd_u : ∀ {f1 f2 : ℕ → ℝ → ℝ} {g1 g2 : ℝ → ℝ},
        TendstoUniformlyOn f1 g1 atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) →
        TendstoUniformlyOn f2 g2 atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) →
        TendstoUniformlyOn (fun n s => f1 n s + f2 n s) (fun s => g1 s + g2 s) atTop (Icc (-(7 / 2 : ℝ)) (7 / 2 : ℝ)) := by
      intro f1 f2 g1 g2 h1 h2; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h1) (ε / 2) (by positivity),
        (Metric.tendstoUniformlyOn_iff.mp h2) (ε / 2) (by positivity)] with n hn1 hn2 s hs
      have d1 := hn1 s hs; have d2 := hn2 s hs; rw [Real.dist_eq] at d1 d2 ⊢
      rw [show g1 s + g2 s - (f1 n s + f2 n s) = (g1 s - f1 n s) + (g2 s - f2 n s) by ring]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hfun_eq : ∀ n s, M_tr_Z n k s a b = J_all n 0 s a 0 * adj2 (J_all n k s) 0 b +
        J_all n 0 s a 1 * adj2 (J_all n k s) 1 b := fun n s => by simp [M_tr_Z, Matrix.mul_apply, Fin.sum_univ_two]
    have hlim_eq : ∀ s, canonPhysTransferToZero B anc.EA.C_canon k s a b =
        J_lim 0 s a 0 * adj2 (J_lim k s) 0 b + J_lim 0 s a 1 * adj2 (J_lim k s) 1 b := fun s => by
      rw [← hMlim_eq k hk s]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨((hadd_u hp0.1 hp1.1).congr (Eventually.of_forall fun n s _ => (hfun_eq n s).symm)).congr_right
      fun s _ => (hlim_eq s).symm, ?_⟩
    refine ((hadd_u hp0.2 hp1.2).congr ?_).congr_right fun s hs => ?_
    · filter_upwards [h0_ev, (hadj_u 0 b).2.2.1, (hadj_u 1 b).2.2.1] with n hn0 ha0 ha1 s hs
      have hd1 : DifferentiableAt ℝ (fun t => J_all n 0 t a 0 * adj2 (J_all n k t) 0 b) s :=
        ((hn0 s (hIcc_Ioo s hs)).2.1 a 0).mul (ha0 s hs)
      have hd2 : DifferentiableAt ℝ (fun t => J_all n 0 t a 1 * adj2 (J_all n k t) 1 b) s :=
        ((hn0 s (hIcc_Ioo s hs)).2.1 a 1).mul (ha1 s hs)
      rw [show (fun t => M_tr_Z n k t a b) = fun t => J_all n 0 t a 0 * adj2 (J_all n k t) 0 b +
        J_all n 0 t a 1 * adj2 (J_all n k t) 1 b from funext (hfun_eq n)]
      exact (hd1.hasDerivAt.add hd2.hasDerivAt).deriv.symm
    · have hd1 : DifferentiableAt ℝ (fun t => J_lim 0 t a 0 * adj2 (J_lim k t) 0 b) s :=
        ((hsm0 a 0).1 s).mul ((hadj_u 0 b).2.2.2.1 s hs)
      have hd2 : DifferentiableAt ℝ (fun t => J_lim 0 t a 1 * adj2 (J_lim k t) 1 b) s :=
        ((hsm0 a 1).1 s).mul ((hadj_u 1 b).2.2.2.1 s hs)
      rw [show (fun t => canonPhysTransferToZero B anc.EA.C_canon k t a b) = fun t =>
        J_lim 0 t a 0 * adj2 (J_lim k t) 0 b + J_lim 0 t a 1 * adj2 (J_lim k t) 1 b from funext hlim_eq]
      exact (hd1.hasDerivAt.add hd2.hasDerivAt).deriv.symm

end

end SmallParameterStandardMap.R22.Step6
