module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b2_MixedOrbitMatch

@[expose] public section

/-!
# R22 Step 6b1. Inputs for the finite profile grid

The row and column arcs already contain the analytic estimates on the large disks.
Here we specify the remaining data, keeping the transverse functions common to
a column and allowing a different covector and local jet at every sample.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {deg : R22Degrees T.lam} {M_idx : ℕ} {ω : T.Ω} {i j : ℕ}

/-- The two components of the mark used for the measurable profile and its derivative. -/
def gridMark (D_plus D_minus : ℝ) (rev : Bool) (W : LabeledCrossing (D_minus / D_plus)) : ℕ × CrossingCode :=
  (r22FrameIdx D_plus D_minus rev W.encode, W.encode)

/-- Shear series whose Taylor polynomial is removed from the limiting jet on this arc. -/
def gridShear {side : Bool} (A : AnchorArcData T deg M_idx ω i side) : ℝ → ℝ :=
  curveShearSeries (inwardFrame A.EA.S.s₀ A.EA.S.inwardFwd) A.EA.C_canon

/-- Analytic transverse vector and scalar for one column, with their joint bound. -/
structure GridColumnData (Q : AnchorArcData T deg M_idx ω j false) where
  V_col : ℕ → ℂ → ℂ × ℂ
  K_col : ℕ → ℂ → ℂ
  B_tr : ℕ → ℝ
  hBtr_nn : ∀ n, 0 ≤ B_tr n
  hBtr_zero : Tendsto (fun n =>
    B_tr n / (Real.exp (deg.c_col * T.x_off n ω) / 2) ^ (deg.m_col + 1)) atTop (𝓝 0)
  hmain : ∀ᶠ n in atTop,
    let x := T.x_off n ω
    let Ω₁ := ball (0 : ℂ) (Real.exp (deg.c_col * x))
    let R₁ := Real.exp (deg.c_col * x) / 2
    DifferentiableOn ℂ (V_col n) Ω₁ ∧
    DifferentiableOn ℂ (K_col n) Ω₁ ∧
    (∀ s : ℝ, |s| ≤ R₁ → realPair (V_col n s)) ∧
    (∀ s : ℝ, |s| ≤ R₁ → (K_col n s).im = 0) ∧
    (∀ s ∈ closedBall (0 : ℂ) R₁,
      ‖K_col n s‖ + (max 1 (Real.exp (2 * x)) + (Real.exp (deg.c_disk * x) / 2) ^ deg.n_deg) *
        norm2C (V_col n s) ≤ B_tr n)

/-- Scalar and covector comparisons at one entry, evaluated on its two anchor arcs. -/
structure GridEntryData (P : AnchorArcData T deg M_idx ω i true)
    (Q : AnchorArcData T deg M_idx ω j false) (U : GridColumnData Q) where
  f_val : ℕ → ℝ
  Q_bar : ℕ → ℝ
  H_P : ℕ → ℝ
  H_Q : ℕ → ℝ
  H_P' : ℕ → ℝ
  H_Q' : ℕ → ℝ
  dP : ℕ → ℝ × ℝ
  dQ : ℕ → ℝ × ℝ
  dQ_bar : ℕ → ℝ × ℝ
  hHP : Tendsto H_P atTop (𝓝 (r22MarkProfile D_plus D_minus
    (gridMark D_plus D_minus (!T.pOnLeft) (T.P_mark i ω)) (T.t_pos j ω) -
    tayQ (gridShear P) deg.q (T.t_pos j ω)))
  hHQ : Tendsto H_Q atTop (𝓝 (r22MarkProfile D_plus D_minus
    (gridMark D_plus D_minus T.pOnLeft (T.Q_mark j ω)) (T.s_pos i ω) -
    tayQ (gridShear Q) deg.q (T.s_pos i ω)))
  hHP' : Tendsto H_P' atTop (𝓝 (r22MarkProfileDeriv D_plus D_minus
    (gridMark D_plus D_minus (!T.pOnLeft) (T.P_mark i ω)) (T.t_pos j ω) -
    deriv (tayQ (gridShear P) deg.q) (T.t_pos j ω)))
  hHQ' : Tendsto H_Q' atTop (𝓝 (r22MarkProfileDeriv D_plus D_minus
    (gridMark D_plus D_minus T.pOnLeft (T.Q_mark j ω)) (T.s_pos i ω) -
    deriv (tayQ (gridShear Q) deg.q) (T.s_pos i ω)))
  hf_jet : Tendsto (fun n =>
    let t := T.t_move n (i+1) (j+1) ω
    f_val n - ((P.A_fn n t).re + H_P n)) atTop (𝓝 0)
  hQ_jet : Tendsto (fun n =>
    let s := T.s_move n (i+1) (j+1) ω
    Q_bar n - ((Q.A_fn n s).re + H_Q n)) atTop (𝓝 0)
  hdP_arc : Tendsto (fun n =>
    let t := T.t_move n (i+1) (j+1) ω
    dot2 (dP n) (rePair (deriv (P.Y_arc n) t)) -
      ((deriv (P.A_fn n) t).re + H_P' n)) atTop (𝓝 0)
  hdQ_arc : Tendsto (fun n =>
    let s := T.s_move n (i+1) (j+1) ω
    dot2 (dQ_bar n) (rePair (deriv (Q.Y_arc n) s)) -
      ((deriv (Q.A_fn n) s).re + H_Q' n)) atTop (𝓝 0)
  hpos_shift : Tendsto (fun n =>
    let s := T.s_move n (i+1) (j+1) ω
    Real.exp (2 * T.x_off n ω) *
      norm2 (rePair (Q.Y_arc n s) - valleyCoord T ω n (i+1) (j+1))) atTop (𝓝 0)
  hQ_shift : Tendsto (fun n => Q_bar n - f_val n) atTop (𝓝 0)
  hdQ_shift : Tendsto (fun n => dQ_bar n - dQ n) atTop (𝓝 (0, 0))
  hsparse_v : Tendsto (fun n => dot2 (dP n - dQ n) (valleyV T ω n (i+1) (j+1))) atTop (𝓝 0)
  hV_sample : Tendsto (fun n =>
    let s := T.s_move n (i+1) (j+1) ω
    rePair (U.V_col n s) - (valleyV T ω n (i+1) (j+1) - valleyW T ω n (i+1) (j+1)))
      atTop (𝓝 (0, 0))
  hdQ_trans : Tendsto (fun n =>
    let s := T.s_move n (i+1) (j+1) ω
    dot2 (dQ_bar n) (rePair (U.V_col n s)) - (U.K_col n s).re) atTop (𝓝 0)

/-- Data on the finite square required by `MarkedProfileGrid`. -/
def GridInputs (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam) (ω : T.Ω) : Prop :=
  let M := deg.m_grid + 2
  ∃ (P : ∀ i : Fin M, AnchorArcData T deg M ω i.val true)
    (Q : ∀ j : Fin M, AnchorArcData T deg M ω j.val false)
    (U : ∀ j, GridColumnData (Q j)), ∀ i j, Nonempty (GridEntryData (P i) (Q j) (U j))

end

end SmallParameterStandardMap.R22.Step6
