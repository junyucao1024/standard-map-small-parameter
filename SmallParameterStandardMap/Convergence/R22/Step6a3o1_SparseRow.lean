module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b_EntryMatch
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2c_SampledJet
public import SmallParameterStandardMap.Convergence.R22.Step6a3b1_SparsePMotion
public import SmallParameterStandardMap.Convergence.R22.Step6a3b2c_SparseQDerivative
public import SmallParameterStandardMap.Convergence.R22.Step6a3e_SparseTest
public import SmallParameterStandardMap.Convergence.R22.Step6a3h_RowScalar

@[expose] public section

/-!
# R22 Step 6a3o1. Row covector at the sparse tests
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}


variable {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx : ℕ} {ω : T.Ω} {isP : Bool}
 {K i j : ℕ}

/-- Use the same valley deformation on both sides of each tiny test. -/
theorem simultaneous_motions
    (hR23 : RegularProfilesProp)
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hq_le : deg.q ≤ M_idx)
    (hi : i < M_idx) (hj : j < M_idx) (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    {P : AnchorArcData T deg M_idx ω i true}
    {extP : AnchorExtZData T deg M_idx ω i true P K}
    (emP : EntryExteriorMatch T deg M_idx ω i true P K extP (j+1)) :
    ∃ (R M N : ℝ) (Z LP : ℕ → ℂ → ℂ × ℂ) (Φ : ℕ → ℤ → ℂ × ℂ → ℂ × ℂ), 0 < R ∧
      (∀ᶠ n in atTop, SparsePAt hω emP n R M (Z n) (LP n)) ∧
      (∀ᶠ n in atTop, SparseQMotionAt hω n (i+1) (j+1) (Z n) N (Φ n)) := by
  obtain ⟨M₀,C₁,hR'⟩ := eventually_liftRules F hSplit hC hks_pos hks_lim hDp hDm
  obtain ⟨R,M,hR,_,hP⟩ := build_sparse_P hSplit hC hR23 hks_pos hks_lim hDp hDm
    hω hq_le hi (Nat.succ_pos j) hj hK emP
  obtain ⟨N,_,hQ⟩ := eventually_sparseQMotion hω hi hj hR
  obtain ⟨g,hg⟩ := choose_eventual (p := fun n (p : (ℂ → ℂ × ℂ) × (ℂ → ℂ × ℂ)) =>
    SparsePAt hω emP n R M p.1 p.2) (by
      filter_upwards [hP] with n hn
      obtain ⟨Z,L,h⟩ := hn
      exact ⟨(Z,L),h⟩)
  obtain ⟨Φ,hΦ⟩ := choose_eventual (p := fun n => SparseQMotionAt hω n (i+1) (j+1) (g n).1 N)
    (by
      filter_upwards [hg,hQ,T.strictMono_sub.tendsto_atTop.eventually hR'] with n hn hq hr
      exact hq hr _ hn.valley)
  exact ⟨R,M,N,fun n => (g n).1,fun n => (g n).2,Φ,hR,hg,hΦ⟩

lemma scaled_difference_deriv {f g : ℂ → ℂ} (c : ℂ)
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0) :
    (deriv (fun z => c * (f z - g z)) 0).re =
      (deriv (fun z => c*f z) 0).re - (deriv (fun z => c*g z) 0).re := by
  have hd := ((hf.hasDerivAt.sub hg.hasDerivAt).const_mul c).deriv
  simp only [Pi.sub_apply] at hd
  rw [hd, (hf.hasDerivAt.const_mul c).deriv, (hg.hasDerivAt.const_mul c).deriv, mul_sub,
    Complex.sub_re]

/-- A common sparse determinant test evaluates the difference of the two
scalar derivatives along the actual row tangent. -/
lemma sparse_covector_limit
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : i < M_idx) (hj : j < M_idx)
    {P : AnchorArcData T deg M_idx ω i true}
    {Q : AnchorArcData T deg M_idx ω j false}
    {extP : AnchorExtZData T deg M_idx ω i true P K}
    {extQ : AnchorExtZData T deg M_idx ω j false Q K}
    {emP : EntryExteriorMatch T deg M_idx ω i true P K extP (j+1)}
    (emQ : EntryExteriorMatch T deg M_idx ω j false Q K extQ (i+1))
    {R M N : ℝ} {Z LP : ℕ → ℂ → ℂ × ℂ} {Φ : ℕ → ℤ → ℂ × ℂ → ℂ × ℂ} (hR : 0 < R)
    (hP : ∀ᶠ n in atTop, SparsePAt hω emP n R M (Z n) (LP n))
    (hQ : ∀ᶠ n in atTop, SparseQMotionAt hω n (i+1) (j+1) (Z n) N (Φ n))
    {dP : ℕ → ℝ × ℝ}
    (hd : ∀ᶠ n in atTop, dot2 (dP n) (valleyV T ω n (i+1) (j+1)) =
      (deriv (fun z : ℂ => (Real.exp (2*T.x_off n ω):ℂ) *
        F_C_ratio (valleyE0 T ω n) (LP n z)) 0).re) :
    Tendsto (fun n => dot2 (dP n - qCovector hω emQ n 0)
      (valleyV T ω n (i+1) (j+1))) atTop (𝓝 0) := by
  obtain ⟨htest,hdiff⟩ := sparse_test_of_motions hω hi hj hR hP hQ
  have hre := (Complex.continuous_re.tendsto (0:ℂ)).comp htest
  refine hre.congr' ?_
  filter_upwards [hP,hQ,hdiff,hd,eventually_sparseLQ_deriv hks_pos hks_lim hω hj hi emQ]
    with n hp hq hh he hf
  have h₁ := scaled_difference_deriv (Real.exp (2*T.x_off n ω):ℂ) hh.2.2.1 hh.2.2.2
  have h₂ := hf hR hp.valley hq
  rw [← he,h₂] at h₁
  refine h₁.trans ?_
  simp only [dot2,Prod.fst_sub,Prod.snd_sub]
  ring

/-- The three row limits used when assembling one marked grid entry. -/
theorem grid_row_data
    (hR23 : RegularProfilesProp)
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hDp_pos : 0 < D_plus) (hDm_gt : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    (hi : i < M_idx) (hj : j < M_idx) (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    {P : AnchorArcData T deg M_idx ω i true}
    {Q : AnchorArcData T deg M_idx ω j false}
    {extP : AnchorExtZData T deg M_idx ω i true P K}
    {extQ : AnchorExtZData T deg M_idx ω j false Q K}
    (emP : EntryExteriorMatch T deg M_idx ω i true P K extP (j+1))
    (emQ : EntryExteriorMatch T deg M_idx ω j false Q K extQ (i+1)) :
    ∃ dP : ℕ → ℝ × ℝ,
      Tendsto (fun n =>
        let t := jetParam emP n
        Real.exp (2*T.x_off n ω) * (det2 (valleyE0 T ω n) (T.mainVec n (i+1) (j+1) ω 0) /
          dot2 (valleyE0 T ω n) (T.mainVec n (i+1) (j+1) ω 0)) -
          ((P.A_fn n t).re + sampledJetH hω emP n t)) atTop (𝓝 0) ∧
      Tendsto (fun n =>
        let t := jetParam emP n
        dot2 (dP n) (rePair (deriv (P.Y_arc n) t)) -
          ((deriv (P.A_fn n) t).re + deriv (sampledJetH hω emP n) t)) atTop (𝓝 0) ∧
      Tendsto (fun n => dot2 (dP n - qCovector hω emQ n 0)
        (valleyV T ω n (i+1) (j+1))) atTop (𝓝 0) := by
  obtain ⟨R,M,N,Z,LP,Φ,hR,hP,hQ⟩ := simultaneous_motions hR23 hSplit hC hks_pos hks_lim
    hDp hDm hω hq_le hi hj hK emP
  have hdiff := (sparse_test_of_motions hω hi hj hR hP hQ).2.mono fun _ h => h.2.2.1
  have hb := sampledJetH_bounded hC hR23 hDp_pos hDm_gt hω hi (Nat.succ_pos j) hj hK emP
  obtain ⟨dP,hf,hd,hv⟩ := row_scalar hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
    hi (Nat.succ_pos j) hj hK emP hP hdiff hb
  exact ⟨dP,hf,hd,sparse_covector_limit hks_pos hks_lim hω hi hj emQ hR hP hQ hv⟩

end

end SmallParameterStandardMap.R22.Step6
