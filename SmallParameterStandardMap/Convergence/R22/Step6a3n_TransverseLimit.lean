module

public import SmallParameterStandardMap.Convergence.R22.Step6a3m_TransverseFormula
public import SmallParameterStandardMap.Convergence.R22.Step6a3j_TransverseRates

@[expose] public section

/-!
# R22. Transverse convergence at the corrected samples

The transfer on a sampled column is the complexification of a real matrix.
Taking real parts of the two frame equations and of the mixed Hessian
identity gives the algebraic hypotheses of the quotient-slope estimate.
The two rate tests then identify its limit with the analytic column scalar.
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

namespace TransverseLimit

local notation "V" => (ℂ × ℂ)
local notation "Lin" => (V →L[ℂ] V)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Use the images of the two real coordinate vectors, so the sequence is
defined even before the real matrix witness is available. -/
def realMatrix (L : Lin) : Mat := colMat (rePair (L (1, 0))) (rePair (L (0, 1)))

lemma real_matrix_apply {L : Lin} {A : Mat} (h : ∀ w, L w = matAppComplex A w)
    (hdet : Step3.det2C (L (1, 0)) (L (0, 1)) = 1) :
    (realMatrix L).det = 1 ∧ ∀ w, rePair (L w) = matApp (realMatrix L) (rePair w) := by
  have hA : realMatrix L = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realMatrix, h, matAppComplex, colMat, rePair]
  rw [hA]
  constructor
  · have hd := congrArg Complex.re hdet
    simp [h, Step3.det2C, matAppComplex, Complex.mul_re] at hd
    rw [Matrix.det_fin_two]
    linarith only [hd]
  · intro w
    ext <;> simp [h, matAppComplex, matApp, rePair]

/-- The first argument of the determinant on the right is real, and the
second argument on the left is real. No condition on the two other
arguments is needed. -/
lemma mixed_re {X J N M : V} (hN : realPair N) (hJ : realPair J)
    (h : Step3.det2C X J = Step3.det2C N M) :
    det2 (rePair X) (rePair J) = det2 (rePair N) (rePair M) := by
  have h' := congrArg Complex.re h
  simpa [Step3.det2C, det2, rePair, Complex.mul_re, hN.1, hN.2, hJ.1, hJ.2] using h'

lemma scalar_re {N J : V} (hN : realPair N) (hJ : realPair J) (σ : ℝ) (e : ℝ × ℝ) :
    ((σ : ℂ) * Step3.det2C N J / (dot2C (ofReal2 e) N) ^ 2).re =
      σ * det2 (rePair N) (rePair J) / (dot2 e (rePair N)) ^ 2 := by
  conv_lhs => rw [← hN.coe, ← hJ.coe, Step3.det2C_ofReal2, dot2C_ofReal2,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

lemma sample_bounded {v w u : ℕ → ℝ × ℝ}
    (hv : Tendsto v atTop (𝓝 (1, 0))) (hw : Tendsto w atTop (𝓝 (0, 1)))
    (hu : Tendsto (fun n => u n - (v n - w n)) atTop (𝓝 (0, 0))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, norm2 (u n) ≤ B := by
  let b : ℝ × ℝ := (0, 0) + ((1, 0) - (0, 1))
  have ht : Tendsto u atTop (𝓝 b) :=
    (hu.add (hv.sub hw)).congr fun n => sub_add_cancel _ _
  have hc : Continuous norm2 := by unfold norm2 normSq2; fun_prop
  have hp : 0 ≤ norm2 b := Real.sqrt_nonneg _
  exact ⟨norm2 b + 1, by positivity,
    ((hc.continuousAt.tendsto.comp ht).eventually
      (gt_mem_nhds (lt_add_one (norm2 b)))).mono fun _ h => le_of_lt h⟩

variable {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx K m : ℕ} {ω : T.Ω}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

/-- The real transport identities and the mixed determinant at the moving
sample, together with the exact scalar used in the limit. -/
lemma sampled_frame
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx)
    (hm1 : 1 ≤ m) (hm : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m)
    (jet : ColumnJet anc) (hpeak : colPeakMatch em) :
    ∀ᶠ n in atTop,
      let s := jetParam em n
      let L := anc.T_az n s
      let A := realMatrix L
      let D := rePair (anc.D_1 n s)
      let D' := rePair (deriv (anc.D_1 n) s)
      let Y := rePair (deriv (anc.u_a n) s)
      let N := rePair (anc.N_vec n s)
      let N' := rePair (deriv (anc.N_vec n) s)
      let X := rePair (deriv (anc.Z_in n) s)
      let J := rePair (jet.J n s)
      let M₁ := rePair (deriv (anc.N_vec n) s - L (deriv (anc.D_1 n) s))
      A.det = 1 ∧ N = matApp A D ∧ X = matApp A Y ∧
      det2 X J = det2 N M₁ ∧ M₁ = N' - matApp A D' ∧
      realPair (anc.N_vec n s) ∧ realPair (jet.J n s) := by
  filter_upwards [column_hessian_identity hks_pos hks_lim hω hidx hm1 hm em jet hpeak,
    anc.hmain_ev, jet.hframe] with n hess hanc hf
  intro s L A D D' Y N N' X J M₁
  have hR := hanc.radius
  have ht := hanc.transfer
  have hgrid := hanc.sample
  obtain ⟨hs, _, _, B, hB, _⟩ := hgrid m hm1 hm
  have hs' : (s : ℂ) ∈ ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω)) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith only [hR, (show |s| ≤ 4 from hs)]
  obtain ⟨hn, hx, _, hd, _⟩ := ht s hs'
  have hmat : ∀ w, L w = matAppComplex B w := hB
  obtain ⟨hdet, happ⟩ := real_matrix_apply hmat hd
  obtain ⟨_, _, _, hJ, _, _, hXJ⟩ := hess
  have hN : realPair (anc.N_vec n s) := (hf.2.2.2.2.2.1 s hs').2.2.2.1
  refine ⟨hdet, (congrArg rePair hn).trans (happ _), (congrArg rePair hx.symm).trans (happ _),
    mixed_re hN hJ hXJ, ?_, hN, hJ⟩
  change M₁ = N' - matApp (realMatrix L) (rePair (deriv (anc.D_1 n) s))
  rw [← happ]
  ext <;> simp [M₁, N', rePair]

end TransverseLimit

open TransverseLimit

/-- The corrected column covector evaluated on the analytic transverse
velocity differs from the analytic scalar by a quantity tending to zero. -/
theorem column_transverse_limit
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {idx K m : ℕ} (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hm : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    {anc : AnchorArcData T deg M_idx ω idx false}
    {extZ : AnchorExtZData T deg M_idx ω idx false anc K}
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m)
    (jet : ColumnJet anc) (hpeak : colPeakMatch em) {U : GridColumnData anc}
    (hV : ∀ n s, U.V_col n s = ((Real.exp (-T.x_off n ω) * valleySigma T ω n : ℝ) : ℂ) •
      matAppComplex (valleyU T ω n)⁻¹ (anc.N_vec n s))
    (hKformula : ∀ n s, U.K_col n s = (valleySigma T ω n : ℂ) *
      Step3.det2C (anc.N_vec n s) (jet.J n s) /
        (Step5.dot2C (ofReal2 (valleyE0 T ω n)) (anc.N_vec n s)) ^ 2)
    (hV_sample : Tendsto (fun n =>
      let s := T.s_move n m (idx+1) ω
      rePair (U.V_col n s) - (valleyV T ω n m (idx+1) - valleyW T ω n m (idx+1)))
      atTop (𝓝 (0, 0)))
    (hHbound : ∃ B : ℝ, ∀ᶠ n in atTop, |sampledJetH hω em n (jetParam em n)| ≤ B)
    (hdQ_bound : ∃ C_dQ : ℝ, 0 ≤ C_dQ ∧ ∀ᶠ n in atTop,
      norm2 (qCovector hω em n (em.p₀_Q n)) ≤ C_dQ *
        (1 + Real.exp (2 * T.x_off n ω) / (Real.exp (deg.c_disk * T.x_off n ω) / 2))) :
    Tendsto (fun n =>
      let s := T.s_move n m (idx+1) ω
      dot2 (qCovector hω em n (em.p₀_Q n)) (rePair (U.V_col n s)) - (U.K_col n s).re)
      atTop (𝓝 0) := by
  obtain ⟨B_a, dB, hform⟩ := transverse_formula hSplit hC hks_pos hks_lim hDp hDm hω
    deg hq_le hidx hm1 hm hK em jet hpeak (U := U) hV
  let s := jetParam em
  let H := fun n => sampledJetH hω em n (s n)
  let G := fun n => Real.exp (2 * T.x_off n ω)
  let R := fun n => Real.exp (deg.c_disk * T.x_off n ω) / 2
  let v := fun n => rePair (U.V_col n (s n))
  let d := fun n => qCovector hω em n (em.p₀_Q n)
  let L := fun n => anc.T_az n (s n)
  let N := fun n => rePair (anc.N_vec n (s n))
  let J := fun n => rePair (jet.J n (s n))
  let M₁ := fun n => rePair (deriv (anc.N_vec n) (s n) - L n (deriv (anc.D_1 n) (s n)))
  have hs : ∀ᶠ n in atTop, |s n| ≤ 7 / 2 :=
    (jetParam_mem hω hidx hm1 hm em).mono fun _ hn => hn.le
  have hB : ∀ᶠ n in atTop, |det2 (B_a n) (dB n)| ≤ Real.exp (T.x_off n ω) :=
    hform.mono fun _ h => h.1
  obtain ⟨hAN, hAU, h₅, h₆⟩ := transverse_rates hks_pos hks_lim hω hidx jet (H := H)
    hs hHbound hB
  obtain ⟨hv, hw, _⟩ := (valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim
    hDp hDm hω deg hq_le).2 m hm (idx+1) hidx
  have hvb := sample_bounded (u := v) hv hw hV_sample
  have hf := sampled_frame hks_pos hks_lim hω hidx hm1 hm em jet hpeak
  obtain ⟨C_dQ, hC_dQ, hd⟩ := hdQ_bound
  have hGR : ∀ n, 0 ≤ G n / R n := fun n => by unfold G R; positivity
  have hlim := transverse_quotSlope_limit
    (dQ_bar := d) (e := valleyE0 T ω) (σ := valleySigma T ω) (h_sc := H)
    (T := fun n => realMatrix (L n)) (N_v := N) (J := J) (M₁ := M₁)
    (X := fun n => rePair (deriv (anc.Z_in n) (s n)))
    (Y := fun n => rePair (deriv (anc.u_a n) (s n)))
    (D_v := fun n => rePair (anc.D_1 n (s n)))
    (D' := fun n => rePair (deriv (anc.D_1 n) (s n)))
    (N' := fun n => rePair (deriv (anc.N_vec n) (s n)))
    (B_a := B_a) (dB := dB) hGR hC_dQ hd hvb
    (hf.mono fun _ h => h.1) (hf.mono fun _ h => h.2.1)
    (hf.mono fun _ h => h.2.2.1) (hf.mono fun _ h => h.2.2.2.1)
    (hf.mono fun _ h => h.2.2.2.2.1) hAN hAU (hform.mono fun _ h => h.2) h₅ h₆
  apply hlim.congr'
  filter_upwards [hf] with n hn
  obtain ⟨_, _, _, _, _, hN, hJ⟩ := hn
  exact congrArg (fun t => dot2 (d n) (v n) - t)
    (((congrArg Complex.re (hKformula n (s n))).trans (scalar_re hN hJ _ _)).symm)

end

end SmallParameterStandardMap.R22.Step6
