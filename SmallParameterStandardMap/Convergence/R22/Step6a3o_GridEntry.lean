module

public import SmallParameterStandardMap.Convergence.R22.Step6a3n_TransverseLimit
public import SmallParameterStandardMap.Convergence.R22.Step6a3k_CovectorBound
public import SmallParameterStandardMap.Convergence.R22.Step6a3o1_SparseRow
public import SmallParameterStandardMap.Convergence.R22.Step6a3c_ColumnJet
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b_EntryMatch
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b7_RowEntry

@[expose] public section

/-!
# R22. Profile jets at one entry of the finite grid

The common scalar is the value on the actual orbit. The P arc tests it
directly. The Q arc first tests at the corrected peak, then the position,
scalar and covector shift limits relate this test to the same orbit.
The sparse comparison on the first direction bounds the Q covector, so
the column formula applies to the second direction.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}

/-- Combine a matched row and column using the same transverse functions
at every sample of the column. -/
theorem build_grid_entry
    (hR23 : RegularProfilesProp)
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hDp_pos : 0 < D_plus) (hDm_gt : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {i j K : ℕ} (hi : i < M_idx) (hj : j < M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    {P : AnchorArcData T deg M_idx ω i true} {Q : AnchorArcData T deg M_idx ω j false}
    {extP : AnchorExtZData T deg M_idx ω i true P K}
    {extQ : AnchorExtZData T deg M_idx ω j false Q K}
    (emP : EntryExteriorMatch T deg M_idx ω i true P K extP (j+1))
    (emQ : EntryExteriorMatch T deg M_idx ω j false Q K extQ (i+1))
    (jet : ColumnJet Q) (hpeak : colPeakMatch emQ) {U : GridColumnData Q}
    (hV : ∀ n s, U.V_col n s = ((Real.exp (-T.x_off n ω) * valleySigma T ω n : ℝ) : ℂ) •
      matAppComplex (valleyU T ω n)⁻¹ (Q.N_vec n s))
    (hKformula : ∀ n s, U.K_col n s = (valleySigma T ω n : ℂ) *
      Step3.det2C (Q.N_vec n s) (jet.J n s) /
        (Step5.dot2C (ofReal2 (valleyE0 T ω n)) (Q.N_vec n s)) ^ 2)
    (hV_sample : Tendsto (fun n =>
      let s := T.s_move n (i+1) (j+1) ω
      rePair (U.V_col n s) - (valleyV T ω n (i+1) (j+1) - valleyW T ω n (i+1) (j+1)))
      atTop (𝓝 (0, 0))) :
    Nonempty (GridEntryData P Q U) := by
  have hi1 : 1 ≤ i + 1 := Nat.succ_pos _
  have hj1 : 1 ≤ j + 1 := Nat.succ_pos _
  obtain ⟨dP, hf, hdP, hsparse⟩ := grid_row_data hR23 hSplit hC hDp_pos hDm_gt hks_pos
    hks_lim hDp hDm hω deg hq_le hi hj hK emP emQ
  obtain ⟨hP, hP'⟩ := sampledJetH_convergence hC hR23 hDp_pos hDm_gt hω hi hj1 hj hK emP
  obtain ⟨hQ, hQ'⟩ := sampledJetH_convergence hC hR23 hDp_pos hDm_gt hω hj hi1 hi hK emQ
  obtain ⟨bp, hbp⟩ := sampledJetH_bounded hC hR23 hDp_pos hDm_gt hω hi hj1 hj hK emP
  obtain ⟨bq, hbq⟩ := sampledJetH_bounded hC hR23 hDp_pos hDm_gt hω hj hi1 hi hK emQ
  obtain ⟨hQjet, hdQ⟩ := qJet_tangential hSplit hC T hks_pos hks_lim hDp hDm hR23
    hDp_pos hDm_gt hω deg hq_le hj hi1 hi hK emQ
  obtain ⟨hpos, hshift, hdshift⟩ := qPeak_shift hSplit hC T hks_pos hks_lim hDp hDm
    hω deg hq_le hj hi emQ
  let dQ := fun n => qCovector hω emQ n 0
  let dQ_bar := fun n => qCovector hω emQ n (emQ.p₀_Q n)
  let HP' := fun n => deriv (sampledJetH hω emP n) (jetParam emP n)
  let HQ' := fun n => deriv (sampledJetH hω emQ n) (jetParam emQ n)
  have hdQ_bound := corrected_covector_bound hSplit hC hks_pos hks_lim hDp hDm hω
    deg hq_le hi hj P Q dP dQ dQ_bar HP' HQ'
    ⟨bp, hbp.mono fun _ h => h.2⟩ ⟨bq, hbq.mono fun _ h => h.2⟩
    hdP hdQ hdshift hsparse
  have ht := column_transverse_limit hSplit hC hks_pos hks_lim hDp hDm hω deg hq_le
    hj hi1 hi hK emQ jet hpeak (U := U) hV hKformula hV_sample
    ⟨bq, hbq.mono fun _ h => h.1⟩ hdQ_bound
  exact ⟨{
    f_val := fun n => Real.exp (2 * T.x_off n ω) *
      (det2 (valleyE0 T ω n) (T.mainVec n (i+1) (j+1) ω 0) /
       dot2 (valleyE0 T ω n) (T.mainVec n (i+1) (j+1) ω 0))
    Q_bar := fun n => (qPeakScalar hω emQ n (ofReal2 (emQ.p₀_Q n))).re
    H_P := fun n => sampledJetH hω emP n (jetParam emP n)
    H_Q := fun n => sampledJetH hω emQ n (jetParam emQ n)
    H_P' := HP'
    H_Q' := HQ'
    dP := dP
    dQ := dQ
    dQ_bar := dQ_bar
    hHP := hP
    hHQ := hQ
    hHP' := hP'
    hHQ' := hQ'
    hf_jet := hf
    hQ_jet := hQjet
    hdP_arc := hdP
    hdQ_arc := hdQ
    hpos_shift := hpos
    hQ_shift := hshift
    hdQ_shift := hdshift
    hsparse_v := hsparse
    hV_sample := hV_sample
    hdQ_trans := ht
  }⟩

/-- Choose the anchor arcs and analytic jets before the entry data, so
every row and column of the finite grid uses its own fixed functions. -/
theorem build_grid_inputs
    (hR23 : RegularProfilesProp)
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hDp_pos : 0 < D_plus) (hDm_gt : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (deg : R22Degrees T.lam)
    {D_exc : Set ℝ} (ω : T.Ω) (hω : GoodTwoPeakOmega T D_exc (deg.m_grid + 2) ω) :
    GridInputs T deg ω := by
  let M := deg.m_grid + 2
  let K := ⌈hω.array_laws.choose⌉₊
  have hK : ⌈hω.array_laws.choose⌉₊ ≤ K := le_rfl
  have hq : deg.q ≤ M := deg.hq_le_mgrid.trans (Nat.le_add_right _ _)
  have hanc {k : ℕ} (hk : k < M) (side : Bool) :=
    build_anchor_arc_data hSplit hC T hR23 hDp_pos (hDp_pos.trans hDm_gt)
      hks_pos hks_lim hDp hDm hω deg hq hk side
  let P (i : Fin M) := Classical.choice (hanc i.isLt true)
  let Q (j : Fin M) := Classical.choice (hanc j.isLt false)
  let jet (j : Fin M) := Classical.choice
    (build_column_jet hSplit hC T hks_pos hks_lim hDp hDm hω deg j.isLt (Q j))
  have hcol := fun j : Fin M => build_grid_column hSplit hC hks_pos hks_lim hDp hDm hω deg hq
    j.isLt (Q j) (jet j)
  choose U hspec using hcol
  refine ⟨P, Q, U, ?_⟩
  intro i j
  obtain ⟨hV, hKformula, hs⟩ := hspec j
  obtain ⟨extP⟩ := build_anchor_u_ext_Z_and_M_tr hC T hDp_pos hω i.isLt (P i) K
  obtain ⟨extQ⟩ := build_anchor_u_ext_Z_and_M_tr hC T hDp_pos hω j.isLt (Q j) K
  obtain ⟨emP⟩ := build_row_entry hSplit hC hks_pos hks_lim hDp hDm hω i.isLt
    (Nat.succ_pos _) j.isLt hK (P i) extP
  obtain ⟨emQ, hpeak⟩ := build_column_entry hSplit hC hks_pos hks_lim hDp hDm hω j.isLt
    (Nat.succ_pos _) i.isLt hK (Q j) extQ
  exact build_grid_entry hR23 hSplit hC hDp_pos hDm_gt hks_pos hks_lim hDp hDm hω deg hq
    i.isLt j.isLt hK emP emQ (jet j) hpeak (U := U j) hV hKformula
    (hs _ (Nat.succ_pos _) i.isLt)

end

end SmallParameterStandardMap.R22.Step6
