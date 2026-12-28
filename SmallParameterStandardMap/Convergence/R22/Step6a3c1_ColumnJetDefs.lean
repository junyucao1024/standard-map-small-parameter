module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b2_MixedOrbitMatch

@[expose] public section

/-!
# R22 Step 6a3c1. The column frame and its spatial second derivative

The corrected and anchor peaks differ by a translation. The two derivatives
in the sample identities are taken in *peak* coordinates. In these coordinates
the second derivative of the transfer from date `a` to the valley is the
difference of two Hessians, with the one at `a` pushed to the valley.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}


/-- The constant velocity in the peak coordinates of a column. -/
def colPeakVel (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (idx n : ℕ) : ℝ × ℝ :=
  let J := T.dateQ n 0 (idx + 1) ω
  centralVel (F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n 0 (idx + 1) ω)
    (fun t => T.mainH n 0 (idx + 1) ω t + T.x_off n ω) J (T.axisQ n ω)
      (det2 (T.mainVec n 0 (idx + 1) ω J) (T.axisQ n ω)) J

/-- Agreement of the corrected peak and the point on the anchor axis. -/
def colPeakMatch {K m : ℕ} {extZ : AnchorExtZData T deg M_idx ω idx false anc K}
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) : Prop :=
  ∀ᶠ n in atTop,
    let c := idx + 1
    let J := T.dateQ n 0 c ω
    LiftMatch F (ks (T.sub n)) (T.mainOrb n 0 c ω J) (T.mainOrb n m c ω J)
      ((T.s_move n m c ω : ℂ) • ofReal2 (colPeakVel T ω idx n)) (ofReal2 (em.p₀_Q n))

/-- Analytic column frame and two spatial Hessian identities at each corrected point. -/
structure ColumnJet (anc : AnchorArcData T deg M_idx ω idx false) where
  J : ℕ → ℂ → ℂ × ℂ
  hmain : ∀ᶠ n in atTop,
    let x := T.x_off n ω
    let Ω := ball (0 : ℂ) (Real.exp (deg.c_col * x))
    DifferentiableOn ℂ (J n) Ω ∧
    (∀ t ∈ Ω, norm2C (J n t) ≤ Real.exp (704 * x)) ∧
    (∀ t : ℝ, (t : ℂ) ∈ Ω → realPair (J n t))
  hframe : ∀ᶠ n in atTop,
    let Ω := ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω))
    DifferentiableOn ℂ (anc.u_a n) Ω ∧ DifferentiableOn ℂ (anc.Z_in n) Ω ∧
    DifferentiableOn ℂ (anc.D_1 n) Ω ∧ DifferentiableOn ℂ (anc.N_vec n) Ω ∧
    DifferentiableOn ℂ (anc.T_az n) Ω ∧
    (∀ t : ℝ, (t : ℂ) ∈ Ω →
      realPair (anc.u_a n t) ∧ realPair (anc.Z_in n t) ∧
      realPair (anc.D_1 n t) ∧ realPair (anc.N_vec n t) ∧
      ∀ w, realPair w → realPair (anc.T_az n t w)) ∧
    (∀ t ∈ Ω, Step3.det2C (anc.D_1 n t) (deriv (anc.u_a n) t) = 1 ∧
      anc.N_vec n t = anc.T_az n t (anc.D_1 n t))
  hmatch : ∀ {K : ℕ} {extZ : AnchorExtZData T deg M_idx ω idx false anc K} {m : ℕ}
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m), 1 ≤ m → m ≤ M_idx →
    colPeakMatch em → ∀ᶠ n in atTop,
      let s : ℂ := T.s_move n m (idx + 1) ω
      let p := ofReal2 (em.p₀_Q n)
      let v := ofReal2 (colPeakVel T ω idx n)
      let A := em.Φ_Q n (T.extQ_X n 0 (idx + 1) ω)
      let Z := em.Φ_Q n 0
      let L := anc.T_az n s
      fderiv ℂ A p v = deriv (anc.u_a n) s ∧ fderiv ℂ Z p v = deriv (anc.Z_in n) s ∧
      L = (fderiv ℂ Z p).comp (clm2C_adj (fderiv ℂ A p)) ∧
      ∀ q, fderiv ℂ A p q = anc.D_1 n s →
        J n s = fderiv ℂ (fderiv ℂ Z) p q q - L (fderiv ℂ (fderiv ℂ A) p q q) ∧
        deriv (anc.N_vec n) s - L (deriv (anc.D_1 n) s) =
          fderiv ℂ (fderiv ℂ Z) p v q - L (fderiv ℂ (fderiv ℂ A) p v q)

end

end SmallParameterStandardMap.R22.Step6
