module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b1a_SparsePDefs
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2c1_SampleMotion

@[expose] public section

/-!
# R22 Step 6a3b1a2. The sparse P-side interface

The unnormalized vector is evaluated on a parameter disk centered at the entry.
For real parameters, its description in the anchor frame identifies the jet.
At tiny parameters its description on the comparison orbit identifies the line.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}

variable {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx c K : ℕ} {ω : T.Ω}

variable {anc : AnchorArcData T deg M_idx ω idx true}
  {extZ : AnchorExtZData T deg M_idx ω idx true anc K}

/-- Relative motion from the current entry, based at its own exterior and
evaluated on the exact row arc. -/
structure SparsePAt (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c)
    (n : ℕ) (R M : ℝ) (Z L : ℂ → ℂ × ℂ) : Prop where
  valley : SparseValleyAt T ω n (idx+1) c R Z
  diff : DifferentiableOn ℂ L (ball (0 : ℂ) R)
  real : ∀ s : ℝ, |s| < R → realPair (L s)
  bound : ∀ t ∈ ball (0 : ℂ) R, norm2C (L t) ≤ M
  zero : L 0 = (Real.exp (-(jetHeight em n)) : ℂ) • ofReal2 (T.mainVec n (idx+1) c ω 0)
  match_real : ∀ s : ℝ, |s| < R →
    let t := jetParam em n + (valleyAlpha T ω n (idx+1) c)⁻¹ * s
    L s = (Real.exp (-T.x_off n ω) : ℂ) •
      anc.T_az n t (clm2C_adj (anc.L_ao n t) (ofReal2 (jetLine hω em n t)))
  tiny_exterior : ∀ l : Fin 216,
    let k := ks (T.sub n)
    let x := T.x_off n ω
    let r := idx + 1
    let o := T.extP_x n r c ω
    let τ := T.tinyParam n r c l ω
    let orb := T.tinyOrbP n r c l ω
    ∃ ζ : ℝ × ℝ,
      LiftMatch F k (T.mainOrb n r c ω o) (orb o) (ofReal2 ζ) 0 ∧
      norm2 ζ ≤ Real.exp (0.01 * (T.b_edge n ω - x)) * |τ| ∧
      L τ = (Real.exp (-x) : ℂ) • ofReal2
        (matApp (transferMat (F.sec k).returnDeriv orb o 0) (mainLine hω true r c n ζ))
  tiny : ∀ l : Fin 216,
    let x := T.x_off n ω
    let r := idx + 1
    let τ := T.tinyParam n r c l ω
    ‖Step3.det2C (L τ) (ofReal2 (T.tinyVecP n r c l ω 0))‖ ≤
      Real.exp (-2 * x - 0.005 * (T.b_edge n ω - x)) * |τ|

lemma SparsePAt.real_deriv {hω : GoodTwoPeakOmega T D_exc M_idx ω}
    {em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c}
    {n : ℕ} {R M : ℝ} {Z L : ℂ → ℂ × ℂ} (h : SparsePAt hω em n R M Z L)
    {s : ℝ} (hs : |s| < R) :
    HasDerivAt (fun t : ℝ => rePair (L t)) (rePair (deriv L s)) s :=
  hasDerivAt_jetRePair (h.diff.differentiableAt (isOpen_ball.mem_nhds
    (by rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs])))

end

end SmallParameterStandardMap.R22.Step6
