module

public import SmallParameterStandardMap.Convergence.R22.Step2b2b2b1a_ArmUniqAndDerivLim

@[expose] public section

/-!
# R22 Step 2b2b2b1b: Canonical Stable Curve Identification (`R22` L103–107)

Proves `exterior_limit_is_canonical`: any entire real-valued subsequential limit `u_lim` solving
the limiting exterior recurrence with exponential decay, asymptotic bracket `det2 E_j (u_j t) → t`,
and unit initial bracket `det2 E_0 (u_0'(0)) = 1` matches `C_canon.Γ` on `ℝ` via `R23` uniqueness.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

private lemma det2_matApp_local (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  unfold det2 matApp; simp [Matrix.det_fin_two]; ring

/-- Elementary 2D uniqueness: if `det2 Y v = 0` and `det2 E v = det2 E Y ≠ 0`, then `v = Y`. -/
private lemma eq_of_det2_zero_and_det2_eq {E Y v : ℝ × ℝ}
    (hEY : det2 E Y ≠ 0) (hYv : det2 Y v = 0) (hEv : det2 E v = det2 E Y) : v = Y := by
  unfold det2 at hEY hYv hEv
  have h1 : (E.1 * Y.2 - E.2 * Y.1) * (v.1 - Y.1) = 0 := by
    linear_combination Y.1 * hEv - E.1 * hYv
  have h2 : (E.1 * Y.2 - E.2 * Y.1) * (v.2 - Y.2) = 0 := by
    linear_combination Y.2 * hEv - E.2 * hYv
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hEY))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hEY))

/-- **Canonical curve identification (`R22` L103–107):**
any entire real-valued subsequential limit `u_lim : ℕ → ℂ → ℂ × ℂ` solving the limiting recurrence
with exponential decay, asymptotic linear bracket `det2 (E_phys_lim j) (u_lim_real j t) → t`,
and unit initial bracket `det2 (E_phys_lim 0) (deriv_real (u_lim 0) 0) = 1` must equal the
canonical physical displacement curve `matApp B_in (C_canon.Γ j t - z_ang j)` on all of `ℝ`
(and hence uniquely determines `u_lim` on all of `ℂ`). -/
theorem exterior_limit_is_canonical {D_plus D_minus s₀ A χ : ℝ} {d : SineSchedule}
    {inwardFwd i₀ : Bool} {q₀ p₀ : ℝ} {i_sched : Fin d.period}
    {E_ang Y_ang : ℝ × ℝ} (hs₀ : s₀ ≠ 0)
    (hK : ∀ j : ℕ, A * d.entry ((i_sched.val : ℤ) + j).natAbs =
      2 * Real.pi * (sheetD D_plus D_minus
        (inwardLimTriple D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ (if inwardFwd then j else j + 1)).1 / |s₀|))
    (hreg : let z_lift := if inwardFwd then (q₀, p₀) else matApp reversalFrame (q₀, p₀)
      IsScheduleRegular A d (i_sched, radianLiftProj z_lift) E_ang Y_ang χ)
    (hbr : (inwardFrame s₀ inwardFwd).det * det2 E_ang Y_ang = 1)
    (C_canon : CanonicalStableCurve A d (i_sched.val : ℤ)
      (if inwardFwd then (q₀, p₀) else matApp reversalFrame (q₀, p₀))
      E_ang Y_ang (inwardFrame s₀ inwardFwd).det)
    (huniq_canon : ∀ C' : CanonicalStableCurve A d (i_sched.val : ℤ)
      (if inwardFwd then (q₀, p₀) else matApp reversalFrame (q₀, p₀))
      E_ang Y_ang (inwardFrame s₀ inwardFwd).det,
      ∀ (i : ℤ) (t : ℝ), C'.Γ i t = C_canon.Γ i t)
    {u_lim : ℕ → ℂ → ℂ × ℂ}
    (hu_diff : ∀ j, Differentiable ℂ (u_lim j))
    (hu_real : ∀ j (t : ℝ), (u_lim j (t : ℂ)).1.im = 0 ∧ (u_lim j (t : ℂ)).2.im = 0)
    (hu_zero : u_lim 0 0 = (0, 0))
    (hu_rec : ∀ j (t : ℝ),
      u_lim j (t : ℂ) = outLimStep D_plus D_minus s₀ inwardFwd i₀ q₀ p₀ j (u_lim (j + 1) (t : ℂ)))
    (hu_decay : ∃ c₁ > 0, ∀ R : ℝ, 0 < R → ∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ j : ℕ,
      ∀ w ∈ closedBall (0 : ℂ) R, norm2C (u_lim j w) ≤ C_R * Real.exp (-c₁ * (j : ℝ)))
    (hu_norm : ∀ t : ℝ,
      let B_in := inwardFrame s₀ inwardFwd
      let z_lift := if inwardFwd then (q₀, p₀) else matApp reversalFrame (q₀, p₀)
      Tendsto (fun j : ℕ =>
        det2 (matApp B_in (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) E_ang))
          ((u_lim j (t : ℂ)).1.re, (u_lim j (t : ℂ)).2.re)) atTop (𝓝 t))
    (hu_vel0 :
      let B_in := inwardFrame s₀ inwardFwd
      det2 (matApp B_in E_ang) ((deriv (u_lim 0) 0).1.re, (deriv (u_lim 0) 0).2.re) = 1) :
    let B_in := inwardFrame s₀ inwardFwd
    let z_lift := if inwardFwd then (q₀, p₀) else matApp reversalFrame (q₀, p₀)
    ∀ j : ℕ, ∀ t : ℝ,
      u_lim j (t : ℂ) =
        ofReal2 (matApp B_in (C_canon.Γ j t - scheduleLiftIter A d (i_sched.val : ℤ) j z_lift)) := by
  intro B_in z_lift
  have hdetB := inwardFrame_det_ne_zero hs₀ inwardFwd
  have hBL : B_in⁻¹ * B_in = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetB)
  have hBR : B_in * B_in⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetB)
  let u_re : ℕ → ℝ → ℝ × ℝ := fun j t => ((u_lim j (t : ℂ)).1.re, (u_lim j (t : ℂ)).2.re)
  have hu_ofReal : ∀ j (t : ℝ), u_lim j (t : ℂ) = ofReal2 (u_re j t) := fun j t =>
    Prod.ext (Complex.ext rfl (hu_real j t).1) (Complex.ext rfl (hu_real j t).2)
  let Γ_nat : ℕ → ℝ → ℝ × ℝ := fun j t =>
    scheduleLiftIter A d (i_sched.val : ℤ) j z_lift + matApp B_in⁻¹ (u_re j t)
  have hu_re_an : ∀ j, AnalyticOnNhd ℝ (u_re j) univ := fun j => by
    have h1 : AnalyticOnNhd ℂ (fun w => (u_lim j w).1) univ :=
      (differentiable_fst.comp (hu_diff j)).differentiableOn.analyticOnNhd isOpen_univ
    have h2 : AnalyticOnNhd ℂ (fun w => (u_lim j w).2) univ :=
      (differentiable_snd.comp (hu_diff j)).differentiableOn.analyticOnNhd isOpen_univ
    have hr1 : AnalyticOnNhd ℝ (fun t : ℝ => (u_lim j (t : ℂ)).1.re) univ := fun t _ =>
      Complex.reCLM.analyticAt _ |>.comp ((h1 (t : ℂ) (mem_univ _)).restrictScalars.comp
        (Complex.ofRealCLM.analyticAt t))
    have hr2 : AnalyticOnNhd ℝ (fun t : ℝ => (u_lim j (t : ℂ)).2.re) univ := fun t _ =>
      Complex.reCLM.analyticAt _ |>.comp ((h2 (t : ℂ) (mem_univ _)).restrictScalars.comp
        (Complex.ofRealCLM.analyticAt t))
    intro t _; exact (hr1 t (mem_univ _)).prod (hr2 t (mem_univ _))
  have hΓ_an : ∀ j, AnalyticOnNhd ℝ (Γ_nat j) univ := fun j => by
    have hmat : AnalyticOnNhd ℝ (fun t => matApp B_in⁻¹ (u_re j t)) univ := fun t _ => by
      have ha1 := (analyticOnNhd_fst.comp (hu_re_an j) (mapsTo_univ _ _)) t (mem_univ _)
      have ha2 := (analyticOnNhd_snd.comp (hu_re_an j) (mapsTo_univ _ _)) t (mem_univ _)
      unfold matApp
      exact ((analyticAt_const.mul ha1).add (analyticAt_const.mul ha2)).prod
        ((analyticAt_const.mul ha1).add (analyticAt_const.mul ha2))
    exact analyticOnNhd_const.add hmat
  have htrip := inwardLimTriple_eq_scheduleLiftIter (D_plus := D_plus) (D_minus := D_minus)
    (s₀ := s₀) (A := A) (d := d) (inwardFwd := inwardFwd) (i₀ := i₀) (q₀ := q₀) (p₀ := p₀)
    (i_sched := (i_sched.val : ℤ)) hK
  have htr : ∀ j : ℕ, ∀ t : ℝ,
      Γ_nat (j + 1) t = scheduleLift A d ((i_sched.val : ℤ) + j) (Γ_nat j t) := by
    intro j t
    have hrec := hu_rec j t
    have hsub_j : matApp B_in (Γ_nat j t - scheduleLiftIter A d (i_sched.val : ℤ) j z_lift) = u_re j t := by
      dsimp only [Γ_nat]; rw [add_sub_cancel_left, ← matApp_mul, hBR, matApp_one]
    have hsub_j1 : matApp B_in (Γ_nat (j + 1) t - scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift) =
        u_re (j + 1) t := by
      dsimp only [Γ_nat]; rw [add_sub_cancel_left, ← matApp_mul, hBR, matApp_one]
    have hmat_eq : matApp B_in (scheduleLift A d ((i_sched.val : ℤ) + j) (Γ_nat j t) -
          scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift) = u_re (j + 1) t := by
      cases inwardFwd
      · have hKj := hK j; simp only [Bool.false_eq_true, ↓reduceIte] at hKj
        have htr1 := htrip (j + 1); simp only [Bool.false_eq_true, ↓reduceIte] at htr1
        have hconj := limitingCenteredPhysicalStep_conj_bwd (D_plus := D_plus) (D_minus := D_minus)
          (A := A) (d := d) (sh₁ := (inwardLimTriple D_plus D_minus s₀ false i₀ q₀ p₀ (j + 1)).1)
          (idx := (i_sched.val : ℤ) + j) hs₀ hKj (scheduleLiftIter A d (i_sched.val : ℤ) j z_lift) (Γ_nat j t)
        dsimp only at hconj
        have hq1 : (inwardLimTriple D_plus D_minus s₀ false i₀ q₀ p₀ (j + 1)).2.1 =
            (matApp reversalFrame (scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift)).1 :=
          congrArg Prod.fst htr1
        have hp1 : (inwardLimTriple D_plus D_minus s₀ false i₀ q₀ p₀ (j + 1)).2.2 =
            (matApp reversalFrame (scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift)).2 :=
          congrArg Prod.snd htr1
        simp only [outLimStep, Bool.false_eq_true, ↓reduceIte, hq1, hp1] at hrec
        rw [hu_ofReal j t, hu_ofReal (j + 1) t] at hrec
        have hBin_eq : actionFrame s₀ * reversalFrame = B_in := by simp [B_in, inwardFrame]
        rw [hBin_eq, hsub_j] at hconj
        have hEq_step : limitingCenteredPhysicalStep D_plus D_minus s₀
              (inwardLimTriple D_plus D_minus s₀ false i₀ q₀ p₀ (j + 1)).1
              (matApp reversalFrame (scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift)).1
              (matApp reversalFrame (scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift)).2
              (ofReal2 (matApp B_in (scheduleLift A d ((i_sched.val : ℤ) + j) (Γ_nat j t) -
                scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift))) =
            limitingCenteredPhysicalStep D_plus D_minus s₀
              (inwardLimTriple D_plus D_minus s₀ false i₀ q₀ p₀ (j + 1)).1
              (matApp reversalFrame (scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift)).1
              (matApp reversalFrame (scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift)).2
              (ofReal2 (u_re (j + 1) t)) := by
          rw [← hrec]; exact hconj
        have hinj := congrArg (limitingCenteredPhysicalStepInv D_plus D_minus s₀
          (inwardLimTriple D_plus D_minus s₀ false i₀ q₀ p₀ (j + 1)).1
          (matApp reversalFrame (scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift)).1
          (matApp reversalFrame (scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift)).2) hEq_step
        rw [limitingCenteredPhysicalStep_left_inv _ _ hs₀,
          limitingCenteredPhysicalStep_left_inv _ _ hs₀] at hinj
        exact Prod.ext (Complex.ofReal_injective (congrArg Prod.fst hinj))
          (Complex.ofReal_injective (congrArg Prod.snd hinj))
      · have hKj := hK j; simp only [↓reduceIte] at hKj
        have htr0 := htrip j; simp only [↓reduceIte] at htr0
        have hconj := limitingCenteredPhysicalStep_conj_fwd (D_plus := D_plus) (D_minus := D_minus)
          (A := A) (d := d) (sh := (inwardLimTriple D_plus D_minus s₀ true i₀ q₀ p₀ j).1)
          (idx := (i_sched.val : ℤ) + j) hs₀ hKj (scheduleLiftIter A d (i_sched.val : ℤ) j z_lift) (Γ_nat j t)
        dsimp only at hconj
        have hq0 : (inwardLimTriple D_plus D_minus s₀ true i₀ q₀ p₀ j).2.1 =
            (scheduleLiftIter A d (i_sched.val : ℤ) j z_lift).1 := congrArg Prod.fst htr0
        have hp0 : (inwardLimTriple D_plus D_minus s₀ true i₀ q₀ p₀ j).2.2 =
            (scheduleLiftIter A d (i_sched.val : ℤ) j z_lift).2 := congrArg Prod.snd htr0
        simp only [outLimStep, ↓reduceIte, hq0, hp0] at hrec
        have hfwd_rec := congrArg (limitingCenteredPhysicalStep D_plus D_minus s₀
          (inwardLimTriple D_plus D_minus s₀ true i₀ q₀ p₀ j).1
          (scheduleLiftIter A d (i_sched.val : ℤ) j z_lift).1
          (scheduleLiftIter A d (i_sched.val : ℤ) j z_lift).2) hrec
        rw [limitingCenteredPhysicalStep_right_inv _ _ hs₀, hu_ofReal j t, hu_ofReal (j + 1) t] at hfwd_rec
        have hBin_eq : actionFrame s₀ = B_in := by simp [B_in, inwardFrame]
        rw [hBin_eq, hsub_j] at hconj
        have hinj : ofReal2 (matApp B_in (scheduleLift A d ((i_sched.val : ℤ) + j) (Γ_nat j t) -
            scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift)) = ofReal2 (u_re (j + 1) t) := by
          rw [← hfwd_rec]; exact hconj.symm
        exact Prod.ext (Complex.ofReal_injective (congrArg Prod.fst hinj))
          (Complex.ofReal_injective (congrArg Prod.snd hinj))
    have hdiff_eq : scheduleLift A d ((i_sched.val : ℤ) + j) (Γ_nat j t) -
        scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift =
        Γ_nat (j + 1) t - scheduleLiftIter A d (i_sched.val : ℤ) (j + 1) z_lift := by
      have h1 := congrArg (matApp B_in⁻¹) (hmat_eq.trans hsub_j1.symm)
      simpa only [← matApp_mul, hBL, matApp_one] using h1
    exact eq_of_sub_eq_zero (by linear_combination -hdiff_eq)
  obtain ⟨c₁, hc₁, hdec_ball⟩ := hu_decay
  have hΓ_decay : ∀ t : ℝ, ∃ c > 0, ∃ C : ℝ, ∀ j : ℕ,
      norm2 (Γ_nat j t - scheduleLiftIter A d (i_sched.val : ℤ) j z_lift) ≤ C * Real.exp (-c * j) := by
    intro t
    obtain ⟨C_R, hCR, hbd⟩ := hdec_ball (|t| + 1) (by positivity)
    refine ⟨c₁, hc₁, eucOpNorm B_in⁻¹ * C_R, fun j => ?_⟩
    have hmem : (t : ℂ) ∈ closedBall (0 : ℂ) (|t| + 1) := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h2 : norm2 (u_re j t) = norm2C (u_lim j (t : ℂ)) := by
      rw [hu_ofReal j t]; unfold norm2 normSq2 norm2C ofReal2
      simp [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [Γ_nat]; rw [add_sub_cancel_left]
    calc norm2 (matApp B_in⁻¹ (u_re j t))
        ≤ eucOpNorm B_in⁻¹ * norm2 (u_re j t) := norm2_matApp_le_eucOpNorm _ _
      _ = eucOpNorm B_in⁻¹ * norm2C (u_lim j (t : ℂ)) := by rw [h2]
      _ ≤ eucOpNorm B_in⁻¹ * (C_R * Real.exp (-c₁ * j)) :=
          mul_le_mul_of_nonneg_left (hbd j (t : ℂ) hmem) (eucOpNorm_nonneg _)
      _ = eucOpNorm B_in⁻¹ * C_R * Real.exp (-c₁ * j) := by ring
  have hderiv_re : ∀ j : ℕ, deriv (u_re j) 0 =
      ((deriv (u_lim j) 0).1.re, (deriv (u_lim j) 0).2.re) := fun j => by
    have hdC : HasDerivAt (u_lim j) (deriv (u_lim j) 0) 0 := (hu_diff j 0).hasDerivAt
    have hdR : HasDerivAt (fun s : ℝ => u_lim j (s : ℂ)) (deriv (u_lim j) 0) 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
      have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
        Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
      have hcomp := hdC.comp_tendsto hlim
      refine hcomp.congr' (Eventually.of_forall fun h => by simp [Complex.coe_smul])
        (Eventually.of_forall fun h => by rfl) |>.trans_isBigO ?_
      rw [Asymptotics.isBigO_iff]
      exact ⟨1, Eventually.of_forall fun h => by simp [Complex.norm_real]⟩
    have h1 : HasDerivAt (fun s : ℝ => (u_lim j (s : ℂ)).1.re) (deriv (u_lim j) 0).1.re 0 := by
      simpa [Function.comp_def] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hdR)
    have h2 : HasDerivAt (fun s : ℝ => (u_lim j (s : ℂ)).2.re) (deriv (u_lim j) 0).2.re 0 := by
      simpa [Function.comp_def] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
          ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hdR)
    exact (h1.prodMk h2).deriv
  have hbase_all : ∀ j : ℕ, Γ_nat j 0 = scheduleLiftIter A d (i_sched.val : ℤ) j z_lift := by
    intro j; induction j with
    | zero =>
      dsimp only [Γ_nat, u_re]; rw [Complex.ofReal_zero, hu_zero]; simp [scheduleLiftIter, matApp]
    | succ m ihm => rw [htr m 0, ihm, scheduleLiftIter]
  have hΓ_d0 : ∀ j : ℕ, deriv (Γ_nat j) 0 =
      matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) (deriv (Γ_nat 0) 0) := by
    intro j; induction j with
    | zero => simp [scheduleLiftDerivIter, matApp_one]
    | succ j ih =>
      have hbase_j := hbase_all j
      have hd_j : HasDerivAt (Γ_nat j) (deriv (Γ_nat j) 0) 0 :=
        ((hΓ_an j 0 (mem_univ _)).differentiableAt).hasDerivAt
      have hfd_step : HasFDerivAt (scheduleLift A d ((i_sched.val : ℤ) + j))
          (let M := scheduleLiftDeriv A d ((i_sched.val : ℤ) + j) (Γ_nat j 0)
           (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
           (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (Γ_nat j 0) := by
        have hsin : HasFDerivAt (fun w : ℝ × ℝ => Real.sin w.1)
            ((Real.cos (Γ_nat j 0).1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (Γ_nat j 0) :=
          (Real.hasDerivAt_sin (Γ_nat j 0).1).comp_hasFDerivAt (Γ_nat j 0)
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        have h1 : HasFDerivAt (fun w : ℝ × ℝ => (scheduleLift A d ((i_sched.val : ℤ) + j) w).1)
            ((2 + A * d.entry ((i_sched.val : ℤ) + j).natAbs * Real.cos (Γ_nat j 0).1) •
              ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (Γ_nat j 0) := by
          have hd := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul 2).add
            (hsin.const_mul (A * d.entry ((i_sched.val : ℤ) + j).natAbs))).sub
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
          convert hd using 1
          · funext w; simp [scheduleLift]
          · exact ContinuousLinearMap.ext fun v => by simp; ring
        have h2 : HasFDerivAt (fun w : ℝ × ℝ => (scheduleLift A d ((i_sched.val : ℤ) + j) w).2)
            ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (Γ_nat j 0) := by
          convert (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt using 1
          · funext w; simp [scheduleLift]
          · exact ContinuousLinearMap.ext fun v => by simp
        convert h1.prodMk h2 using 1
        exact ContinuousLinearMap.ext fun v => Prod.ext (by simp [scheduleLiftDeriv])
          (by simp [scheduleLiftDeriv])
      have hcomp := hfd_step.comp_hasDerivAt 0 hd_j
      have hfn : Γ_nat (j + 1) = scheduleLift A d ((i_sched.val : ℤ) + j) ∘ Γ_nat j := funext (htr j)
      rw [hfn, hcomp.deriv, hbase_j, ih, scheduleLiftDerivIter, matApp_mul]
      ext <;> simp [matApp]
  have hvel0 : deriv (Γ_nat 0) 0 = Y_ang := by
    have hd_u_to_0 : Tendsto (fun j : ℕ => norm2 (deriv (u_re j) 0)) atTop (𝓝 0) := by
      obtain ⟨C₂, hC₂, hbd₂⟩ := hdec_ball 2 (by norm_num)
      have hle : ∀ j : ℕ, norm2 (deriv (u_re j) 0) ≤ Real.sqrt 2 * (C₂ * Real.exp (-c₁ * j)) := by
        intro j
        have hb1 := norm_deriv_le_of_closedBall (Ω := ball 0 2) isOpen_ball (R₁ := 0) (R₂ := 1)
          (B := C₂ * Real.exp (-c₁ * j)) le_rfl zero_lt_one (by positivity)
          (closedBall_subset_ball (by norm_num))
          (differentiable_fst.comp (hu_diff j)).differentiableOn
          (fun w hw => (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖(u_lim j w).2‖]) :
            ‖(u_lim j w).1‖ ≤ norm2C (u_lim j w)).trans
            (hbd₂ j w (closedBall_subset_closedBall (by norm_num) hw))) (0 : ℂ) (mem_closedBall_self le_rfl)
        have hb2 := norm_deriv_le_of_closedBall (Ω := ball 0 2) isOpen_ball (R₁ := 0) (R₂ := 1)
          (B := C₂ * Real.exp (-c₁ * j)) le_rfl zero_lt_one (by positivity)
          (closedBall_subset_ball (by norm_num))
          (differentiable_snd.comp (hu_diff j)).differentiableOn
          (fun w hw => (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖(u_lim j w).1‖]) :
            ‖(u_lim j w).2‖ ≤ norm2C (u_lim j w)).trans
            (hbd₂ j w (closedBall_subset_closedBall (by norm_num) hw))) (0 : ℂ) (mem_closedBall_self le_rfl)
        have hd1 : deriv (Prod.fst ∘ u_lim j) 0 = (deriv (u_lim j) 0).1 :=
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 (hu_diff j 0).hasDerivAt).deriv
        have hd2 : deriv (Prod.snd ∘ u_lim j) 0 = (deriv (u_lim j) 0).2 :=
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 (hu_diff j 0).hasDerivAt).deriv
        rw [hd1, sub_zero, div_one] at hb1; rw [hd2, sub_zero, div_one] at hb2
        rw [hderiv_re j]; unfold norm2 normSq2
        have hr1 : |(deriv (u_lim j) 0).1.re| ≤ C₂ * Real.exp (-c₁ * j) := (Complex.abs_re_le_norm _).trans hb1
        have hr2 : |(deriv (u_lim j) 0).2.re| ≤ C₂ * Real.exp (-c₁ * j) := (Complex.abs_re_le_norm _).trans hb2
        calc Real.sqrt (((deriv (u_lim j) 0).1.re) ^ 2 + ((deriv (u_lim j) 0).2.re) ^ 2)
            = Real.sqrt (|(deriv (u_lim j) 0).1.re| ^ 2 + |(deriv (u_lim j) 0).2.re| ^ 2) := by rw [sq_abs, sq_abs]
          _ ≤ Real.sqrt ((C₂ * Real.exp (-c₁ * j)) ^ 2 + (C₂ * Real.exp (-c₁ * j)) ^ 2) :=
              Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hr1 2)
                (pow_le_pow_left₀ (abs_nonneg _) hr2 2))
          _ = Real.sqrt (2 * (C₂ * Real.exp (-c₁ * j)) ^ 2) := by ring_nf
          _ = Real.sqrt 2 * (C₂ * Real.exp (-c₁ * j)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have htop : Tendsto (fun j : ℕ => Real.sqrt 2 * (C₂ * Real.exp (-c₁ * (j : ℝ)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j : ℕ => -c₁ * (j : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₁) tendsto_natCast_atTop_atTop
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₂ |>.const_mul (Real.sqrt 2)
      exact squeeze_zero (fun j => Real.sqrt_nonneg _) hle htop
    have hΓd_to_0 : Tendsto (fun j : ℕ => norm2 (deriv (Γ_nat j) 0)) atTop (𝓝 0) := by
      have hle : ∀ j : ℕ, norm2 (deriv (Γ_nat j) 0) ≤ eucOpNorm B_in⁻¹ * norm2 (deriv (u_re j) 0) := by
        intro j
        have hd_eq : deriv (Γ_nat j) 0 = matApp B_in⁻¹ (deriv (u_re j) 0) := by
          have hd_u := ((hu_re_an j 0 (mem_univ _)).differentiableAt).hasDerivAt
          let L_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
            (B_in⁻¹ 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + B_in⁻¹ 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            (B_in⁻¹ 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + B_in⁻¹ 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
          have h1 : HasDerivAt (Γ_nat j) (L_inv (deriv (u_re j) 0)) 0 :=
            (L_inv.hasFDerivAt.comp_hasDerivAt 0 hd_u).const_add _
          rw [h1.deriv]; ext <;> simp [L_inv, matApp]
        rw [hd_eq]; exact norm2_matApp_le_eucOpNorm _ _
      exact squeeze_zero (fun j => Real.sqrt_nonneg _) hle
        (by simpa using hd_u_to_0.const_mul (eucOpNorm B_in⁻¹))
    have hY_to_0 : Tendsto (fun j : ℕ =>
        norm2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang)) atTop (𝓝 0) := by
      have hregY := hreg.2.2.2.1; have hχ_pos := hreg.1
      have hev : ∀ᶠ j : ℕ in atTop,
          Real.log (norm2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang)) / (j : ℝ) <
            -(χ / 2) := by
        refine (hregY.eventually (Iio_mem_nhds (show -χ < -(χ / 2) by linarith))).mono fun j hj => ?_
        rwa [(scheduleLiftDerivIter_eq_cocycleProdGen A d i_sched z_lift j).2]
      have hle : ∀ᶠ j : ℕ in atTop,
          norm2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang) ≤
            Real.exp (-(χ / 2) * (j : ℝ)) := by
        filter_upwards [hev, eventually_ge_atTop 1] with j hj hj1
        have hj_pos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        have hlog_lt : Real.log (norm2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang)) <
            -(χ / 2) * (j : ℝ) := (div_lt_iff₀ hj_pos).mp hj
        by_cases h0 : norm2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang) = 0
        · rw [h0]; exact (Real.exp_pos _).le
        · have hpos : 0 < norm2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang) :=
            lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          exact (Real.exp_log hpos).symm ▸ (Real.exp_le_exp.mpr hlog_lt.le)
      exact squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hle
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop))
    have hdetY : det2 Y_ang (deriv (Γ_nat 0) 0) = 0 := by
      have hconst : ∀ j : ℕ, |det2 Y_ang (deriv (Γ_nat 0) 0)| ≤
          norm2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang) *
            norm2 (deriv (Γ_nat j) 0) := fun j => by
        have h1 : det2 Y_ang (deriv (Γ_nat 0) 0) =
            det2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang) (deriv (Γ_nat j) 0) := by
          rw [hΓ_d0 j, det2_matApp_local, scheduleLiftDerivIter_det, one_mul]
        rw [h1]
        have hsq : (det2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang) (deriv (Γ_nat j) 0)) ^ 2 ≤
            normSq2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang) *
              normSq2 (deriv (Γ_nat j) 0) := by
          unfold det2 normSq2; nlinarith [sq_nonneg
            ((matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang).1 * (deriv (Γ_nat j) 0).1 +
             (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang).2 * (deriv (Γ_nat j) 0).2)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at hrt
      have hlim0 : Tendsto (fun j : ℕ =>
          norm2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) Y_ang) *
            norm2 (deriv (Γ_nat j) 0)) atTop (𝓝 0) := by simpa using hY_to_0.mul hΓd_to_0
      exact abs_nonpos_iff.mp (ge_of_tendsto' hlim0 hconst)
    have hdetE : det2 E_ang (deriv (Γ_nat 0) 0) = det2 E_ang Y_ang := by
      have hdg0 : deriv (Γ_nat 0) 0 = matApp B_in⁻¹ (deriv (u_re 0) 0) := by
        have hd_u := ((hu_re_an 0 0 (mem_univ _)).differentiableAt).hasDerivAt
        let L_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
          (B_in⁻¹ 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + B_in⁻¹ 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (B_in⁻¹ 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + B_in⁻¹ 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        have h1 : HasDerivAt (Γ_nat 0) (L_inv (deriv (u_re 0) 0)) 0 :=
          (L_inv.hasFDerivAt.comp_hasDerivAt 0 hd_u).const_add _
        rw [h1.deriv]; ext <;> simp [L_inv, matApp]
      have hbr' : B_in.det * det2 E_ang (deriv (Γ_nat 0) 0) = 1 := by
        rw [← det2_matApp_local, hdg0, ← matApp_mul, hBR, matApp_one, hderiv_re 0]; exact hu_vel0
      exact mul_left_cancel₀ hdetB (hbr'.trans hbr.symm)
    exact eq_of_det2_zero_and_det2_eq hreg.2.1 hdetY hdetE
  let C_lim : CanonicalStableCurve A d (i_sched.val : ℤ) z_lift E_ang Y_ang B_in.det :=
    { Γ := extendCurvePast A d (i_sched.val : ℤ) Γ_nat
      analytic := analyticOnNhd_extendCurvePast A d (i_sched.val : ℤ) hΓ_an
      base := by
        change Γ_nat 0 0 = z_lift
        dsimp only [Γ_nat, u_re]; rw [Complex.ofReal_zero, hu_zero]; simp [scheduleLiftIter, matApp]
      vel0 := hvel0
      transport := transport_extendCurvePast A d (i_sched.val : ℤ) htr
      decay := hΓ_decay
      normalization := fun t => by
        refine (hu_norm t).congr fun j => ?_
        change det2 (matApp B_in (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) E_ang)) (u_re j t) =
          B_in.det * det2 (matApp (scheduleLiftDerivIter A d (i_sched.val : ℤ) j z_lift) E_ang)
            (Γ_nat j t - scheduleLiftIter A d (i_sched.val : ℤ) j z_lift)
        dsimp only [Γ_nat]
        rw [add_sub_cancel_left, ← det2_matApp_local, ← matApp_mul B_in B_in⁻¹, hBR, matApp_one] }
  intro j t
  have hEq := huniq_canon C_lim j t
  change Γ_nat j t = C_canon.Γ j t at hEq
  rw [hu_ofReal j t]; congr 1
  dsimp only [Γ_nat] at hEq
  rw [← hEq, add_sub_cancel_left, ← matApp_mul, hBR, matApp_one]

end

end SmallParameterStandardMap.R22.Step2b2
