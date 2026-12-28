module

public import SmallParameterStandardMap.Convergence.R22.Step3a2a1_BoxCompAndFderiv

@[expose] public section

/-!
# R22 Step 3a2a2: Limiting One-Step Shear Identity & Taylor Remainder Convergence (`R22` L115)
-/

namespace SmallParameterStandardMap.R22.Step3

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step5 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 3. Exact Identification of Limiting One-Step Shear with `curveShearStep` -/

lemma deriv_u_canon_ne_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {u_canon : ℕ → ℂ → ℂ × ℂ} (hdiff : ∀ j, Differentiable ℂ (u_canon j))
    (hreal : ∀ j (t : ℝ),
      let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
      let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
      u_canon j (t : ℂ) =
        ofReal2 (matApp B_in (EA.C_canon.Γ j t - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift))) :
    ∀ (j : ℕ) (t : ℝ),
      deriv (u_canon j) (t : ℂ) =
        ofReal2 (matApp (inwardFrame EA.S.s₀ EA.S.inwardFwd) (deriv (EA.C_canon.Γ j) t)) ∧
      deriv (u_canon j) (t : ℂ) ≠ (0, 0) := by
  set B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
  set z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
  have hdetB := inwardFrame_det_ne_zero EA.S.hs₀ EA.S.inwardFwd
  have hBL : B_in⁻¹ * B_in = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetB)
  have hder_eq : ∀ (j : ℕ) (t : ℝ),
      deriv (u_canon j) (t : ℂ) = ofReal2 (matApp B_in (deriv (EA.C_canon.Γ j) t)) := by
    intro j t
    have hdC : HasDerivAt (u_canon j) (deriv (u_canon j) (t : ℂ)) (t : ℂ) := (hdiff j (t : ℂ)).hasDerivAt
    have hdR : HasDerivAt (fun s : ℝ => u_canon j (s : ℂ)) (deriv (u_canon j) (t : ℂ)) t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
      have hcomp := hdC.comp_tendsto (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp))
      refine hcomp.congr' (Eventually.of_forall fun h => by simp [Complex.coe_smul])
        (Eventually.of_forall fun _ => rfl) |>.trans_isBigO ?_
      rw [Asymptotics.isBigO_iff]; exact ⟨1, Eventually.of_forall fun h => by simp [Complex.norm_real]⟩
    have hΓ_da : HasDerivAt (EA.C_canon.Γ j) (deriv (EA.C_canon.Γ j) t) t :=
      (EA.C_canon.analytic j t (mem_univ _)).differentiableAt.hasDerivAt
    have hsub := hΓ_da.sub_const (scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift)
    have hsub1 : HasDerivAt (fun s => (EA.C_canon.Γ j s - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift).1)
        (deriv (EA.C_canon.Γ j) t).1 t := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hsub
    have hsub2 : HasDerivAt (fun s => (EA.C_canon.Γ j s - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift).2)
        (deriv (EA.C_canon.Γ j) t).2 t := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hsub
    have hmat1 := (hsub1.const_mul (B_in 0 0)).add (hsub2.const_mul (B_in 0 1))
    have hmat2 := (hsub1.const_mul (B_in 1 0)).add (hsub2.const_mul (B_in 1 1))
    have hc1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hmat1
    have hc2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hmat2
    have hfun : (fun s : ℝ => u_canon j (s : ℂ)) = fun s : ℝ =>
        ofReal2 (matApp B_in (EA.C_canon.Γ j s - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift)) :=
      funext (hreal j)
    have hda_of : HasDerivAt (fun s : ℝ => u_canon j (s : ℂ))
        (ofReal2 (matApp B_in (deriv (EA.C_canon.Γ j) t))) t := by
      rw [hfun]; exact hc1.prodMk hc2
    exact hdR.unique hda_of
  have hΓ_ne : ∀ (j : ℕ) (t : ℝ), deriv (EA.C_canon.Γ j) t ≠ (0, 0) := by
    intro j; induction j with
    | zero => exact fun t => EA.himm t
    | succ j ih =>
      intro t h0
      have hd_j : HasDerivAt (EA.C_canon.Γ j) (deriv (EA.C_canon.Γ j) t) t :=
        (EA.C_canon.analytic j t (mem_univ _)).differentiableAt.hasDerivAt
      have hsin : HasFDerivAt (fun w : ℝ × ℝ => Real.sin w.1)
          ((Real.cos (EA.C_canon.Γ j t).1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (EA.C_canon.Γ j t) :=
        (Real.hasDerivAt_sin (EA.C_canon.Γ j t).1).comp_hasFDerivAt _ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have h1 : HasFDerivAt (fun w : ℝ × ℝ => (scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) w).1)
          ((2 + EA.A * EA.d.entry ((EA.i_sched.val : ℤ) + j).natAbs * Real.cos (EA.C_canon.Γ j t).1) •
            ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (EA.C_canon.Γ j t) := by
        have hd := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul 2).add
          (hsin.const_mul (EA.A * EA.d.entry ((EA.i_sched.val : ℤ) + j).natAbs))).sub
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        convert hd using 1
        · funext w; simp [scheduleLift]
        · exact ContinuousLinearMap.ext fun v => by simp; ring
      have h2 : HasFDerivAt (fun w : ℝ × ℝ => (scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) w).2)
          ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (EA.C_canon.Γ j t) := by
        convert (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt using 1
        · funext w; simp [scheduleLift]
        · exact ContinuousLinearMap.ext fun v => by simp
      have hcomp := (h1.prodMk h2).comp_hasDerivAt t hd_j
      have hfun : ((fun x => ((scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) x).1,
          (scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) x).2)) ∘ EA.C_canon.Γ j) =
          EA.C_canon.Γ ((j + 1 : ℕ) : ℤ) := funext fun s => by
        simpa [Nat.cast_add, Nat.cast_one] using (EA.C_canon.transport j s).symm
      rw [hfun] at hcomp
      have hmeq : matApp (scheduleLiftDeriv EA.A EA.d ((EA.i_sched.val : ℤ) + j) (EA.C_canon.Γ j t))
          (deriv (EA.C_canon.Γ j) t) = (0, 0) := by
        rw [← h0, hcomp.deriv]; simp [matApp, scheduleLiftDeriv]
      set M := scheduleLiftDeriv EA.A EA.d ((EA.i_sched.val : ℤ) + j) (EA.C_canon.Γ j t)
      have hdetM : M.det = 1 := by
        simp [M, scheduleLiftDeriv, Matrix.det_fin_two]
      have hML : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (by rw [hdetM]; exact isUnit_one)
      have hzero : deriv (EA.C_canon.Γ j) t = (0, 0) := by
        calc deriv (EA.C_canon.Γ j) t = matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) _ := (matApp_one _).symm
          _ = matApp (M⁻¹ * M) _ := by rw [hML]
          _ = matApp M⁻¹ (matApp M _) := matApp_mul _ _ _
          _ = (0, 0) := by rw [hmeq]; simp [matApp]
      exact ih t hzero
  intro j t
  refine ⟨hder_eq j t, fun h0 => ?_⟩
  rw [hder_eq j t] at h0
  have hreal0 : matApp B_in (deriv (EA.C_canon.Γ j) t) = (0, 0) :=
    Prod.ext (Complex.ofReal_eq_zero.mp (congrArg Prod.fst h0))
      (Complex.ofReal_eq_zero.mp (congrArg Prod.snd h0))
  have hΓ0 : deriv (EA.C_canon.Γ j) t = (0, 0) := by
    calc deriv (EA.C_canon.Γ j) t = matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) _ := (matApp_one _).symm
      _ = matApp (B_in⁻¹ * B_in) _ := by rw [hBL]
      _ = matApp B_in⁻¹ (matApp B_in _) := matApp_mul _ _ _
      _ = (0, 0) := by rw [hreal0]; simp [matApp]
  exact hΓ_ne j t hΓ0

/-- **Exact limiting one-step shear identity (`R22` L115):**
on `ℝ`, the negated outward moving-frame shear of `outLimStep j` along `u_canon` equals
`curveShearStep (inwardFrame s₀ inwardFwd) C_canon j t` for both `inwardFwd = true` and `false`. -/
lemma curveShearStep_eq_neg_outLimStep_shear {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {u_canon : ℕ → ℂ → ℂ × ℂ} (hdiff : ∀ j, Differentiable ℂ (u_canon j))
    (hreal : ∀ j (t : ℝ),
      let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
      let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
      u_canon j (t : ℂ) =
        ofReal2 (matApp B_in (EA.C_canon.Γ j t - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift)))
    (j : ℕ) (t : ℝ) :
    (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j t : ℂ) =
      -det2C (eucCompC (deriv (u_canon j) (t : ℂ)))
        (fderiv ℂ (outLimStep EA.S.D_plus EA.S.D_minus EA.S.s₀ EA.S.inwardFwd EA.S.i₀ EA.S.q₀ EA.S.p₀ j)
          (u_canon (j + 1) (t : ℂ)) (eucCompC (deriv (u_canon (j + 1)) (t : ℂ)))) := by
  set B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
  set z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
  have hdetB := inwardFrame_det_ne_zero EA.S.hs₀ EA.S.inwardFwd
  have hBL : B_in⁻¹ * B_in = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetB)
  have hBR : B_in * B_in⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetB)
  set M_j := scheduleLiftDeriv EA.A EA.d ((EA.i_sched.val : ℤ) + j) (EA.C_canon.Γ j t)
  have hdetM : M_j.det = 1 := by simp [M_j, scheduleLiftDeriv, Matrix.det_fin_two]
  have hML : M_j⁻¹ * M_j = 1 := Matrix.nonsing_inv_mul M_j (by rw [hdetM]; exact isUnit_one)
  have hMR : M_j * M_j⁻¹ = 1 := Matrix.mul_nonsing_inv M_j (by rw [hdetM]; exact isUnit_one)
  -- Express `fderiv ℂ (outLimStep j) (u_canon (j + 1) t)` as `matAppComplex (B_in * M_j⁻¹ * B_in⁻¹)`
  have htrip := inwardLimTriple_eq_scheduleLiftIter (D_plus := EA.S.D_plus) (D_minus := EA.S.D_minus)
    (s₀ := EA.S.s₀) (A := EA.A) (d := EA.d) (inwardFwd := EA.S.inwardFwd) (i₀ := EA.S.i₀)
    (q₀ := EA.S.q₀) (p₀ := EA.S.p₀) (i_sched := (EA.i_sched.val : ℤ)) EA.hK
  have hconj_real : ∀ w : ℝ × ℝ,
      outLimStep EA.S.D_plus EA.S.D_minus EA.S.s₀ EA.S.inwardFwd EA.S.i₀ EA.S.q₀ EA.S.p₀ j
        (ofReal2 (matApp B_in (scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) w -
          scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) (j + 1) z_lift))) =
      ofReal2 (matApp B_in (w - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift)) := by
    intro w
    cases hf : EA.S.inwardFwd
    · have hKj := EA.hK j; simp only [hf, Bool.false_eq_true, ↓reduceIte] at hKj
      have htr1 := htrip (j + 1); simp only [hf, Bool.false_eq_true, ↓reduceIte] at htr1
      have hBin_eq : B_in = actionFrame EA.S.s₀ * reversalFrame := by simp [B_in, inwardFrame, hf]
      have hz_eq : z_lift = matApp reversalFrame (EA.S.q₀, EA.S.p₀) := by simp [z_lift, hf]
      have hconj := limitingCenteredPhysicalStep_conj_bwd (D_plus := EA.S.D_plus) (D_minus := EA.S.D_minus)
        (A := EA.A) (d := EA.d) (sh₁ := (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ (j + 1)).1)
        (idx := (EA.i_sched.val : ℤ) + j) EA.S.hs₀ hKj (scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift) w
      have hq1 : (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ (j + 1)).2.1 =
          (matApp reversalFrame (scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) (j + 1) z_lift)).1 := by
        rw [hz_eq]; exact congrArg Prod.fst htr1
      have hp1 : (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ false EA.S.i₀ EA.S.q₀ EA.S.p₀ (j + 1)).2.2 =
          (matApp reversalFrame (scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) (j + 1) z_lift)).2 := by
        rw [hz_eq]; exact congrArg Prod.snd htr1
      simp only [outLimStep, Bool.false_eq_true, ↓reduceIte, hq1, hp1, hBin_eq]
      exact hconj
    · have hKj := EA.hK j; simp only [hf, ↓reduceIte] at hKj
      have htr0 := htrip j; simp only [hf, ↓reduceIte] at htr0
      have hBin_eq : B_in = actionFrame EA.S.s₀ := by simp [B_in, inwardFrame, hf]
      have hz_eq : z_lift = (EA.S.q₀, EA.S.p₀) := by simp [z_lift, hf]
      have hconj := limitingCenteredPhysicalStep_conj_fwd (D_plus := EA.S.D_plus) (D_minus := EA.S.D_minus)
        (A := EA.A) (d := EA.d) (sh := (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ true EA.S.i₀ EA.S.q₀ EA.S.p₀ j).1)
        (idx := (EA.i_sched.val : ℤ) + j) EA.S.hs₀ hKj (scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift) w
      have hq0 : (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ true EA.S.i₀ EA.S.q₀ EA.S.p₀ j).2.1 =
          (scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift).1 := by
        rw [hz_eq]; exact congrArg Prod.fst htr0
      have hp0 : (inwardLimTriple EA.S.D_plus EA.S.D_minus EA.S.s₀ true EA.S.i₀ EA.S.q₀ EA.S.p₀ j).2.2 =
          (scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift).2 := by
        rw [hz_eq]; exact congrArg Prod.snd htr0
      simp only [outLimStep, ↓reduceIte, hq0, hp0, hBin_eq]
      rw [scheduleLiftIter]
      change limitingCenteredPhysicalStepInv _ _ _ _ _ _
        ((matApp (actionFrame EA.S.s₀) _).1, (matApp (actionFrame EA.S.s₀) _).2) = _
      rw [← hconj]
      exact limitingCenteredPhysicalStep_left_inv _ _ EA.S.hs₀ _ _ _ _
  -- Differentiate `hconj_real` along `s ↦ EA.C_canon.Γ j t + s • v` at `s = 0` for any `v : ℝ × ℝ`
  set outMap := outLimStep EA.S.D_plus EA.S.D_minus EA.S.s₀ EA.S.inwardFwd EA.S.i₀ EA.S.q₀ EA.S.p₀ j
  have hout_diff : Differentiable ℂ outMap :=
    differentiable_outLimStep EA.S.D_plus EA.S.D_minus EA.S.s₀ EA.S.inwardFwd EA.S.i₀ EA.S.q₀ EA.S.p₀ j
  have hfd_out : ∀ v : ℝ × ℝ,
      fderiv ℂ outMap (u_canon (j + 1) (t : ℂ)) (ofReal2 (matApp B_in (matApp M_j v))) =
        ofReal2 (matApp B_in v) := by
    intro v
    let γ : ℝ → ℝ × ℝ := fun s => EA.C_canon.Γ j t + s • v
    have hγ_da : HasDerivAt γ v 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (EA.C_canon.Γ j t).1 + s * v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add (EA.C_canon.Γ j t).1
      have h2 : HasDerivAt (fun s : ℝ => (EA.C_canon.Γ j t).2 + s * v.2) v.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add (EA.C_canon.Γ j t).2
      exact h1.prodMk h2
    have hγ0 : γ 0 = EA.C_canon.Γ j t := by simp [γ]
    have hsin : HasFDerivAt (fun w : ℝ × ℝ => Real.sin w.1)
        ((Real.cos (EA.C_canon.Γ j t).1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (EA.C_canon.Γ j t) :=
      (Real.hasDerivAt_sin (EA.C_canon.Γ j t).1).comp_hasFDerivAt _ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h1 : HasFDerivAt (fun w : ℝ × ℝ => (scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) w).1)
        ((2 + EA.A * EA.d.entry ((EA.i_sched.val : ℤ) + j).natAbs * Real.cos (EA.C_canon.Γ j t).1) •
          ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (EA.C_canon.Γ j t) := by
      have hd := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul 2).add
        (hsin.const_mul (EA.A * EA.d.entry ((EA.i_sched.val : ℤ) + j).natAbs))).sub
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      convert hd using 1
      · funext w; simp [scheduleLift]
      · exact ContinuousLinearMap.ext fun u => by simp; ring
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => (scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) w).2)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (EA.C_canon.Γ j t) := by
      convert (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt using 1
      · funext w; simp [scheduleLift]
      · exact ContinuousLinearMap.ext fun u => by simp
    have hlift_da : HasDerivAt (fun s => scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) (γ s)) (matApp M_j v) 0 := by
      have hc := (hγ0 ▸ (h1.prodMk h2)).comp_hasDerivAt 0 hγ_da
      convert hc using 1
      · funext s; rfl
      · rw [hγ0]; simp [M_j, matApp, scheduleLiftDeriv]
    have hof_lin : ∀ (f : ℝ → ℝ × ℝ) (df : ℝ × ℝ) (c : ℝ × ℝ), HasDerivAt f df 0 →
        HasDerivAt (fun s => ofReal2 (matApp B_in (f s - c))) (ofReal2 (matApp B_in df)) 0 := fun f df c hf => by
      have hs := hf.sub_const c
      have hs1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hs
      have hs2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hs
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ((hs1.const_mul (B_in 0 0)).add (hs2.const_mul (B_in 0 1)))).prodMk
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ((hs1.const_mul (B_in 1 0)).add (hs2.const_mul (B_in 1 1))))
    have hin_da := hof_lin _ _ (scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) (j + 1) z_lift) hlift_da
    have hrhs_da := hof_lin γ v (scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift) hγ_da
    have hpt : ofReal2 (matApp B_in (scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) (γ 0) -
        scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) (j + 1) z_lift)) = u_canon (j + 1) (t : ℂ) := by
      rw [hγ0, ← EA.C_canon.transport j t]
      simpa only [Nat.cast_add, Nat.cast_one] using (hreal (j + 1) t).symm
    have hout_fd := ((hout_diff (u_canon (j + 1) (t : ℂ))).hasFDerivAt.restrictScalars ℝ)
    have hlhs_da := (hpt ▸ hout_fd).comp_hasDerivAt 0 hin_da
    have hfun_eq : (outMap ∘ fun s => ofReal2 (matApp B_in (scheduleLift EA.A EA.d ((EA.i_sched.val : ℤ) + j) (γ s) -
        scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) (j + 1) z_lift))) =
        fun s => ofReal2 (matApp B_in (γ s - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift)) :=
      funext fun s => hconj_real (γ s)
    rw [hfun_eq] at hlhs_da
    simpa [hpt] using hlhs_da.unique hrhs_da
  -- Now compute both sides algebraically
  obtain ⟨hder_j, _⟩ := deriv_u_canon_ne_zero EA hdiff hreal j t
  obtain ⟨hder_j1, _⟩ := deriv_u_canon_ne_zero EA hdiff hreal (j + 1) t
  have hΓ1 : EA.C_canon.Γ ((j + 1 : ℕ) : ℤ) = EA.C_canon.Γ ((j : ℤ) + 1) := by push_cast; rfl
  rw [hΓ1] at hder_j1
  set vj := matApp B_in (deriv (EA.C_canon.Γ j) t)
  set vj1 := matApp B_in (deriv (EA.C_canon.Γ ((j : ℤ) + 1)) t)
  have hMj_inv : ∀ u : ℝ × ℝ,
      fderiv ℂ outMap (u_canon (j + 1) (t : ℂ)) (ofReal2 u) =
        ofReal2 (matApp B_in (matApp M_j⁻¹ (matApp B_in⁻¹ u))) := fun u => by
    have h := hfd_out (matApp M_j⁻¹ (matApp B_in⁻¹ u))
    have h1 : matApp M_j (matApp M_j⁻¹ (matApp B_in⁻¹ u)) = matApp B_in⁻¹ u := by
      rw [← matApp_mul, hMR, matApp_one]
    have h2 : matApp B_in (matApp B_in⁻¹ u) = u := by
      rw [← matApp_mul, hBR, matApp_one]
    rw [h1, h2] at h; exact h
  rw [hder_j, hder_j1, eucCompC_ofReal2, eucCompC_ofReal2, hMj_inv, det2C_ofReal2]
  rw [← Complex.ofReal_neg]
  congr 1
  -- Pure real `2×2` matrix identity: `B.det * det2 (B⁻¹ D₁) (M B⁻¹ D₀) = - det2 D₀ (B M⁻¹ B⁻¹ D₁)`
  have hdet_mat : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ × ℝ), det2 (matApp A a) (matApp A b) = A.det * det2 a b := by
    intro A a b; unfold det2 matApp; simp [Matrix.det_fin_two]; ring
  have hdet_Minv : M_j⁻¹.det = 1 := by rw [Matrix.det_nonsing_inv, hdetM, Ring.inverse_one]
  set D₀ := eucComp vj; set D₁ := eucComp vj1
  have hcur : curveShearStep B_in EA.C_canon j t =
      B_in.det * det2 (matApp B_in⁻¹ D₁) (matApp M_j (matApp B_in⁻¹ D₀)) := by
    unfold curveShearStep curveCompSeq frameComp; rfl
  rw [hcur]
  have h1 : det2 (matApp B_in⁻¹ D₁) (matApp M_j (matApp B_in⁻¹ D₀)) =
      det2 (matApp M_j⁻¹ (matApp B_in⁻¹ D₁)) (matApp B_in⁻¹ D₀) := by
    have hM_cancel : matApp M_j⁻¹ (matApp M_j (matApp B_in⁻¹ D₀)) = matApp B_in⁻¹ D₀ := by
      rw [← matApp_mul, hML, matApp_one]
    calc det2 (matApp B_in⁻¹ D₁) (matApp M_j (matApp B_in⁻¹ D₀))
        = M_j⁻¹.det * det2 (matApp B_in⁻¹ D₁) (matApp M_j (matApp B_in⁻¹ D₀)) := by rw [hdet_Minv, one_mul]
      _ = det2 (matApp M_j⁻¹ (matApp B_in⁻¹ D₁)) (matApp M_j⁻¹ (matApp M_j (matApp B_in⁻¹ D₀))) :=
          (hdet_mat M_j⁻¹ _ _).symm
      _ = det2 (matApp M_j⁻¹ (matApp B_in⁻¹ D₁)) (matApp B_in⁻¹ D₀) := by rw [hM_cancel]
  have h2 : det2 D₀ (matApp B_in (matApp M_j⁻¹ (matApp B_in⁻¹ D₁))) =
      B_in.det * det2 (matApp B_in⁻¹ D₀) (matApp M_j⁻¹ (matApp B_in⁻¹ D₁)) := by
    have hB_cancel : matApp B_in (matApp B_in⁻¹ D₀) = D₀ := by rw [← matApp_mul, hBR, matApp_one]
    have h := hdet_mat B_in (matApp B_in⁻¹ D₀) (matApp M_j⁻¹ (matApp B_in⁻¹ D₁))
    rwa [hB_cancel] at h
  rw [h1, h2]
  unfold det2; ring


/-! ## 5. Linking `iteratedDslope` / `taylorPolyZero` to `iteratedDeriv` & `tay4` -/

/-- For a holomorphic function `U : ℂ → ℂ` on an open neighborhood of `0`,
`iteratedDslope U k 0 = iteratedDeriv k U 0 / k!`. -/
lemma iteratedDslope_zero_eq_iteratedDeriv {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U Ω) (k : ℕ) :
    iteratedDslope U k 0 = iteratedDeriv k U 0 / (Nat.factorial k : ℂ) := by
  have hpow_der : ∀ (n m : ℕ), iteratedDeriv n (fun z : ℂ => z ^ m) 0 =
      if m = n then (Nat.factorial n : ℂ) else 0 := by
    intro n; induction n with
    | zero => intro m; cases m <;> simp
    | succ n ih =>
      intro m
      rw [iteratedDeriv_succ']
      cases m with
      | zero => simp
      | succ m =>
        have hd : deriv (fun z : ℂ => z ^ (m + 1)) = fun z : ℂ => ((m + 1 : ℕ) : ℂ) * z ^ m :=
          funext fun z => by simp [(hasDerivAt_pow (m + 1) z).deriv]
        rw [hd, iteratedDeriv_const_mul_field, ih m]
        by_cases hmn : m = n
        · subst hmn; simp [Nat.factorial_succ]
        · simp [hmn]
  have hrem_an : AnalyticAt ℂ (iteratedDslope U (k + 1)) 0 :=
    (differentiableOn_iteratedDslope hΩ h0 hU (k + 1)).analyticAt (hΩ.mem_nhds h0)
  have hpoly_der : ∀ (m : ℕ) (c : ℂ), iteratedDeriv k (fun z : ℂ => c * z ^ m) 0 =
      if m = k then c * (Nat.factorial k : ℂ) else 0 := fun m c => by
    rw [iteratedDeriv_const_mul_field, hpow_der k m]
    split_ifs <;> ring
  have hrem_der : iteratedDeriv k (fun z : ℂ => z ^ (k + 1) * iteratedDslope U (k + 1) z) 0 = 0 := by
    have hsm1 : ContDiffAt ℂ k (fun z : ℂ => z ^ (k + 1)) 0 := (contDiff_id.pow (k + 1)).contDiffAt
    have hsm2 : ContDiffAt ℂ k (iteratedDslope U (k + 1)) 0 := hrem_an.contDiffAt.of_le le_top
    have hmul := iteratedDeriv_fun_mul (x := (0 : ℂ)) hsm1 hsm2
    rw [hmul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ k := Finset.mem_range_succ_iff.mp hj
    have hne : k + 1 ≠ j := by omega
    rw [hpow_der j (k + 1)]; simp [hne]
  have hdecomp : U = fun z => taylorPolyZero U k z + z ^ (k + 1) * iteratedDslope U (k + 1) z :=
    funext fun z => by rw [← taylorRemZero_eq_pow_mul U k z, taylorRemZero]; ring
  have hder_eq : iteratedDeriv k U 0 = iteratedDeriv k (taylorPolyZero U k) 0 := by
    have hsmP : ContDiffAt ℂ k (taylorPolyZero U k) 0 :=
      (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_id.pow j)).contDiffAt
    have hsmR : ContDiffAt ℂ k (fun z : ℂ => z ^ (k + 1) * iteratedDslope U (k + 1) z) 0 :=
      ((contDiff_id.pow (k + 1)).contDiffAt).mul (hrem_an.contDiffAt.of_le le_top)
    conv_lhs => rw [hdecomp]
    rw [iteratedDeriv_fun_add hsmP hsmR, hrem_der, add_zero]
  rw [hder_eq]
  have hsum : iteratedDeriv k (taylorPolyZero U k) 0 =
      ∑ j ∈ Finset.range (k + 1), iteratedDeriv k (fun z : ℂ => iteratedDslope U j 0 * z ^ j) 0 := by
    unfold taylorPolyZero
    exact iteratedDeriv_fun_sum (I := Finset.range (k + 1))
      (f := fun j (z : ℂ) => iteratedDslope U j 0 * z ^ j)
      (fun j _ => ((contDiff_const.mul (contDiff_id.pow j)).contDiffAt :
        ContDiffAt ℂ k (fun z : ℂ => iteratedDslope U j 0 * z ^ j) 0))
  rw [hsum]
  simp_rw [hpoly_der]
  rw [Finset.sum_ite_eq' (Finset.range (k + 1)) k]
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
  have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac_ne]

/-- For a real-valued holomorphic function `U : ℂ → ℂ` on an open neighborhood of `0`,
`iteratedDeriv k (fun t : ℝ => (U t).re) 0 = (iteratedDeriv k U 0).re` and `taylorPolyZero U 4 t = tay4 u t`. -/
lemma taylorPolyZero_four_eq_tay4 {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U Ω)
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, (U (t : ℂ)).im = 0) (t : ℝ) :
    taylorPolyZero U 4 (t : ℂ) = (tay4 (fun s : ℝ => (U (s : ℂ)).re) t : ℂ) := by
  have hdiff_iter : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k U) Ω := fun k => by
    induction k with
    | zero => simpa using hU
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hΩ
  have hder_re : ∀ k : ℕ, ((iteratedDeriv k (fun s : ℝ => (U (s : ℂ)).re) 0 : ℝ) : ℂ) = iteratedDeriv k U 0 := by
    have hind : ∀ k : ℕ, ∀ᶠ s : ℝ in 𝓝 0,
        ((iteratedDeriv k (fun r : ℝ => (U (r : ℂ)).re) s : ℝ) : ℂ) = iteratedDeriv k U (s : ℂ) := by
      intro k; induction k with
      | zero =>
        filter_upwards [hreal] with s hs
        simp only [iteratedDeriv_zero]
        exact Complex.ext rfl (by simp [hs])
      | succ k ih =>
        have hopen_ev : ∀ᶠ s : ℝ in 𝓝 0, (s : ℂ) ∈ Ω :=
          Complex.ofRealCLM.continuous.continuousAt.eventually (hΩ.mem_nhds h0)
        filter_upwards [ih.eventually_nhds, hopen_ev] with s hs_ev hsΩ
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hdiff_k : DifferentiableAt ℂ (iteratedDeriv k U) (s : ℂ) :=
          (hdiff_iter k).differentiableAt (hΩ.mem_nhds hsΩ)
        have hdC := hdiff_k.hasDerivAt
        have hdR : HasDerivAt (fun r : ℝ => iteratedDeriv k U (r : ℂ)) (deriv (iteratedDeriv k U) (s : ℂ)) s := by
          rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
          have hcomp := hdC.comp_tendsto (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp))
          refine hcomp.congr' (Eventually.of_forall fun h => by simp)
            (Eventually.of_forall fun _ => rfl) |>.trans_isBigO ?_
          rw [Asymptotics.isBigO_iff]; exact ⟨1, Eventually.of_forall fun h => by simp [Complex.norm_real]⟩
        have hdR' := hdR.congr_of_eventuallyEq hs_ev
        have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdR'
        have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdR'
        have hre_eq : (Complex.reCLM ∘ fun r : ℝ => ((iteratedDeriv k (fun u : ℝ => (U (u : ℂ)).re) r : ℝ) : ℂ)) =
            iteratedDeriv k (fun u : ℝ => (U (u : ℂ)).re) :=
          funext fun r => Complex.ofReal_re (iteratedDeriv k (fun u : ℝ => (U (u : ℂ)).re) r)
        have him_eq : (Complex.imCLM ∘ fun r : ℝ => ((iteratedDeriv k (fun u : ℝ => (U (u : ℂ)).re) r : ℝ) : ℂ)) =
            fun _ => (0 : ℝ) :=
          funext fun r => Complex.ofReal_im (iteratedDeriv k (fun u : ℝ => (U (u : ℂ)).re) r)
        rw [hre_eq] at hre; rw [him_eq] at him
        have hre_val := hre.deriv
        have him_val := him.unique (hasDerivAt_const s (0 : ℝ))
        exact Complex.ext (by simpa using hre_val) (by simpa using him_val.symm)
    intro k; simpa using (hind k).self_of_nhds
  unfold taylorPolyZero tay4
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDslope_zero_eq_iteratedDeriv hΩ h0 hU k, hder_re k]

/-- Degree-`q` Taylor remainder converges uniformly with its derivative on `complexBox R (r_K / 4)`
whenever `U_n → U_lim` uniformly on `complexBox R (r_K / 2)` and holomorphic on `openBox R r_K`. -/
lemma tendstoUniformlyOn_taylorRemZero_of_openBox {U : ℕ → ℂ → ℂ} {U_lim : ℂ → ℂ}
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hdiff_lim : DifferentiableOn ℂ U_lim (openBox R r))
    (hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (U n) (openBox R r))
    (hunif : TendstoUniformlyOn U U_lim atTop (complexBox R (r / 2))) (q : ℕ) :
    TendstoUniformlyOn (fun n => taylorRemZero (U n) q) (taylorRemZero U_lim q)
      atTop (complexBox R (r / 2)) ∧
    TendstoUniformlyOn (fun n => deriv (taylorRemZero (U n) q)) (deriv (taylorRemZero U_lim q))
      atTop (complexBox R (r / 4)) := by
  have hlin_dslope : ∀ {f g : ℂ → ℂ}, DifferentiableOn ℂ f (openBox R r) →
      DifferentiableOn ℂ g (openBox R r) → ∀ (m : ℕ) (z : ℂ),
        iteratedDslope (fun w => f w - g w) m z = iteratedDslope f m z - iteratedDslope g m z := by
    intro f g hf hg m; induction m with
    | zero => intro z; rfl
    | succ m ihm =>
      intro z
      have heq : iteratedDslope (fun w => f w - g w) m = fun w => iteratedDslope f m w - iteratedDslope g m w :=
        funext ihm
      change dslope (iteratedDslope (fun w => f w - g w) m) 0 z =
        dslope (iteratedDslope f m) 0 z - dslope (iteratedDslope g m) 0 z
      rw [heq]
      by_cases hz : z = 0
      · subst hz
        have h0m : (0 : ℂ) ∈ openBox R r := zero_mem_openBox hR hr
        have hfm := (differentiableOn_iteratedDslope (isOpen_openBox R r) h0m hf m).differentiableAt
          ((isOpen_openBox R r).mem_nhds h0m)
        have hgm := (differentiableOn_iteratedDslope (isOpen_openBox R r) h0m hg m).differentiableAt
          ((isOpen_openBox R r).mem_nhds h0m)
        simp only [dslope_same]
        exact deriv_sub hfm hgm
      · simp only [dslope_of_ne _ hz, slope_def_field]; ring
  have hcoeff : ∀ k : ℕ, Tendsto (fun n => iteratedDslope (U n) k 0) atTop (𝓝 (iteratedDslope U_lim k 0)) := by
    intro k
    have hball_sub : closedBall (0 : ℂ) (r / 2) ⊆ complexBox R (r / 2) := fun w hw => by
      have hle : ‖w‖ ≤ r / 2 := by simpa [mem_closedBall, dist_zero_right] using hw
      exact ⟨(Complex.abs_re_le_norm w).trans (by linarith), (Complex.abs_im_le_norm w).trans hle⟩
    have hball_open : closedBall (0 : ℂ) (r / 2) ⊆ openBox R r :=
      hball_sub.trans (complexBox_subset_openBox (by linarith))
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpos : 0 < (2 / (r / 2)) ^ k := by positivity
    have hev : ∀ᶠ n in atTop, dist (iteratedDslope (U n) k 0) (iteratedDslope U_lim k 0) < ε := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (2 * (2 / (r / 2)) ^ k)) (by positivity), hdiff] with n hn hd
      rw [dist_eq_norm, ← hlin_dslope hd hdiff_lim k 0]
      have hM : ∀ w ∈ closedBall (0 : ℂ) (r / 2), ‖U n w - U_lim w‖ ≤ ε / (2 * (2 / (r / 2)) ^ k) := fun w hw => by
        have h := hn w (hball_sub hw); rw [dist_comm, dist_eq_norm] at h; exact h.le
      have hbd := norm_iteratedDslope_le_of_closedBall (isOpen_openBox R r) (half_pos hr) hball_open
        (hd.sub hdiff_lim) hM k 0 (mem_closedBall_self (half_pos hr).le)
      calc ‖iteratedDslope (fun w => U n w - U_lim w) k 0‖
          ≤ (2 / (r / 2)) ^ k * (ε / (2 * (2 / (r / 2)) ^ k)) := hbd
        _ = ε / 2 := by field_simp [hpos.ne']
        _ < ε := half_lt_self hε
    exact Filter.eventually_atTop.mp hev
  have hpoly_u : TendstoUniformlyOn (fun n => taylorPolyZero (U n) q) (taylorPolyZero U_lim q)
      atTop (complexBox R (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set M_pow : ℝ := (R + r + 1) ^ q + 1
    have hMp : 0 < M_pow := by positivity
    have hfin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (q + 1),
        dist (iteratedDslope U_lim k 0) (iteratedDslope (U n) k 0) < ε / ((q + 1 : ℝ) * M_pow) :=
      (Filter.eventually_all_finset (Finset.range (q + 1))).mpr fun k _ =>
        ((hcoeff k).eventually (Metric.ball_mem_nhds (iteratedDslope U_lim k 0) (show 0 < ε / ((q + 1 : ℝ) * M_pow) by positivity))).mono
          fun _ h => by simpa [Metric.mem_ball, dist_comm] using h
    refine hfin.mono fun n hn w hw => ?_
    have hw_le : ‖w‖ ≤ R + r + 1 := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ (R + r / 2) + r / 2 := add_le_add hw.1 hw.2
        _ ≤ R + r + 1 := by linarith
    have hw_pow : ∀ k ∈ Finset.range (q + 1), ‖w‖ ^ k ≤ M_pow := fun k hk => by
      have hkle : k ≤ q := Finset.mem_range_succ_iff.mp hk
      have h1 : 1 ≤ R + r + 1 := by linarith
      calc ‖w‖ ^ k ≤ (R + r + 1) ^ k := pow_le_pow_left₀ (norm_nonneg w) hw_le k
        _ ≤ (R + r + 1) ^ q := pow_le_pow_right₀ h1 hkle
        _ ≤ M_pow := by dsimp [M_pow]; linarith
    rw [dist_eq_norm]; unfold taylorPolyZero
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range (q + 1), (iteratedDslope U_lim k 0 * w ^ k - iteratedDslope (U n) k 0 * w ^ k)‖
        ≤ ∑ k ∈ Finset.range (q + 1), ‖iteratedDslope U_lim k 0 * w ^ k - iteratedDslope (U n) k 0 * w ^ k‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (q + 1), dist (iteratedDslope U_lim k 0) (iteratedDslope (U n) k 0) * ‖w‖ ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sub_mul, norm_mul, norm_pow, dist_eq_norm]
      _ < ∑ k ∈ Finset.range (q + 1), (ε / ((q + 1 : ℝ) * M_pow)) * M_pow := by
          refine Finset.sum_lt_sum_of_nonempty (⟨0, Finset.mem_range.mpr (Nat.succ_pos q)⟩) fun k hk => ?_
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hw_pow k hk) dist_nonneg)
            (mul_lt_mul_of_pos_right (hn k hk) hMp)
      _ = ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
          field_simp [hq1.ne', hMp.ne']
  have hrem_u : TendstoUniformlyOn (fun n => taylorRemZero (U n) q) (taylorRemZero U_lim q)
      atTop (complexBox R (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif hpoly_u ⊢
    intro ε hε
    filter_upwards [hunif (ε / 2) (half_pos hε), hpoly_u (ε / 2) (half_pos hε)] with n h1 h2 w hw
    rw [dist_eq_norm]; unfold taylorRemZero
    have hsub : U_lim w - taylorPolyZero U_lim q w - (U n w - taylorPolyZero (U n) q w) =
        (U_lim w - U n w) - (taylorPolyZero U_lim q w - taylorPolyZero (U n) q w) := by ring
    rw [hsub]
    calc ‖(U_lim w - U n w) - (taylorPolyZero U_lim q w - taylorPolyZero (U n) q w)‖
        ≤ ‖U_lim w - U n w‖ + ‖taylorPolyZero U_lim q w - taylorPolyZero (U n) q w‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using h1 w hw) (by simpa [dist_eq_norm] using h2 w hw)
      _ = ε := by ring
  refine ⟨hrem_u, tendstoUniformlyOn_deriv_of_openBox (r₁ := r / 4) (r₂ := 3 * r / 4) (by linarith)
    (differentiableOn_taylorRemZero (isOpen_openBox R (3 * r / 4)) (zero_mem_openBox hR (by linarith))
      (hdiff_lim.mono fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩) q)
    (hdiff.mono fun n hd => differentiableOn_taylorRemZero (isOpen_openBox R (3 * r / 4))
      (zero_mem_openBox hR (by linarith)) (hd.mono fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩) q)
    (by have heq : complexBox R ((r / 4 + 3 * r / 4) / 2) = complexBox R (r / 2) := by congr 1; ring
        rw [heq]; exact hrem_u)⟩


end

end SmallParameterStandardMap.R22.Step3
