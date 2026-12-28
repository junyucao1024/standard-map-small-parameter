module

public import SmallParameterStandardMap.Convergence.R22.Step6a3d1_QPeakTools
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2d_RecordChoice

@[expose] public section

/-!
# R22 Step 6a3d2. The scalar germ on the Q peak disk

Push the marked affine germ from the actual exterior to the valley via the peak.
The adjugate gives the inverse on the entire determinant-one disk. Thus it also
gives a holomorphic representation of each component of the valley covector.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}

variable {D_plus D_minus ℓ : ℝ} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx K m : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

variable (hω : GoodTwoPeakOmega T D_exc M_idx ω)
  (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m)

/-- Unnormalized vector in physical valley coordinates. -/
def qPeakVec (n : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  let o := T.extQ_x n m (idx+1) ω
  fderiv ℂ (em.Φ_Q n 0) p (clm2C_adj (fderiv ℂ (em.Φ_Q n o) p)
    (mainLineC hω false m (idx+1) n (em.Φ_Q n o p)))

/-- The pullback of the Q scalar to peak displacements. -/
def qPeakScalar (n : ℕ) (p : ℂ × ℂ) : ℂ :=
  (Real.exp (2 * T.x_off n ω) : ℂ) * F_C_ratio (valleyE0 T ω n) (qPeakVec hω em n p)

/-- Apply the valley differential to a fixed real direction using its inverse peak tangent. -/
def qPeakDir (n : ℕ) (v : ℝ × ℝ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ (qPeakScalar hω em n) p (clm2C_adj (fderiv ℂ (em.Φ_Q n 0) p)
    (ofReal2 (Real.exp (-T.x_off n ω) • matApp (valleyU T ω n) v)))

/-- Real covector in the common scaled valley coordinates, based at the peak displacement p. -/
def qCovector (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((qPeakDir hω em n (1,0) (ofReal2 p)).re, (qPeakDir hω em n (0,1) (ofReal2 p)).re)

lemma dot2_qCovector (n : ℕ) (p v : ℝ × ℝ) :
    dot2 (qCovector hω em n p) v = (qPeakDir hω em n v (ofReal2 p)).re := by
  let Y (w : ℝ × ℝ) := ofReal2 (Real.exp (-T.x_off n ω) • matApp (valleyU T ω n) w)
  have hy : Y v = (v.1 : ℂ) • Y (1,0) + (v.2 : ℂ) • Y (0,1) := by
    ext <;> simp [Y, ofReal2, matApp] <;> ring
  dsimp only [Y] at hy
  unfold dot2 qCovector qPeakDir
  conv_rhs => rw [hy, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

lemma qPeak_zero_mem (D : ℝ) : ofReal2 0 ∈ qBall D 10 := by
  rw [show ofReal2 0 = 0 by ext <;> simp [ofReal2]]
  exact qBall_zero D 10

section Linear

local notation "V" => (ℂ × ℂ)

private lemma qLinear_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : V →L[ℂ] E) (v : V) : L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]

lemma qAdj_comp (A B : V →L[ℂ] V) (v : V) :
    clm2C_adj (A.comp B) v = clm2C_adj B (clm2C_adj A v) := by
  simp only [clm2C_adj_apply, ContinuousLinearMap.comp_apply]
  rw [qLinear_split A (B (0,1)), qLinear_split A (B (1,0))]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma qAdj_mat {A : V →L[ℂ] V} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ w, A w = matAppComplex M w) (v : V) :
    clm2C_adj A v = matAppComplex (adj2 M) v := by
  rw [clm2C_adj_apply, hA, hA]
  simp [adj2, matAppComplex, sub_eq_add_neg]

lemma qAdj_bound (L : V →L[ℂ] V) (v : V) : ‖clm2C_adj L v‖ ≤ 2 * ‖L‖ * ‖v‖ := by
  have hm (w : V) (hw : ‖w‖ = 1) : ‖L w‖ ≤ ‖L‖ := by
    simpa only [hw, mul_one] using L.le_opNorm w
  have h₁ := hm (1,0) (by simp [Prod.norm_def])
  have h₂ := hm (0,1) (by simp [Prod.norm_def])
  rw [clm2C_adj_apply, Prod.norm_mk, max_le_iff, mul_assoc, two_mul]
  constructor
  · apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul ((norm_snd_le _).trans h₂) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul ((norm_fst_le _).trans h₂) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
  · apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_neg]
    exact add_le_add (mul_le_mul ((norm_snd_le _).trans h₁) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul ((norm_fst_le _).trans h₁) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))

lemma qDiff_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : V → V →L[ℂ] E} {u : V → V} {U : Set V}
    (hL : ∀ v, DifferentiableOn ℂ (fun p => L p v) U) (hu : DifferentiableOn ℂ u U) :
    DifferentiableOn ℂ (fun p => L p (u p)) U :=
  ((hu.fst.smul (hL (1,0))).add (hu.snd.smul (hL (0,1)))).congr fun _ _ => qLinear_split _ _

lemma qDiff_adj {Φ u : V → V} {U : Set V} (hU : IsOpen U)
    (hΦ : DifferentiableOn ℂ Φ U) (hu : DifferentiableOn ℂ u U) :
    DifferentiableOn ℂ (fun p => clm2C_adj (fderiv ℂ Φ p) (u p)) U := by
  have h₁ := differentiableOn_fderiv_apply_pair hU hΦ (1,0)
  have h₂ := differentiableOn_fderiv_apply_pair hU hΦ (0,1)
  simp only [clm2C_adj_apply]
  exact ((h₂.snd.mul hu.fst).sub (h₂.fst.mul hu.snd)).prodMk
    ((h₁.snd.neg.mul hu.fst).add (h₁.fst.mul hu.snd))

end Linear


namespace QEntryDisk

variable {em} {n : ℕ} (h : QEntryDisk em n)
include h

lemma p_mem : ofReal2 (em.p₀_Q n) ∈ qBall (T.D_band n ω) 10 :=
  qBall_exp (by linarith [h.disk.large]) (by norm_num) h.p_small

lemma vec_zero (hω : GoodTwoPeakOmega T D_exc M_idx ω) :
    qPeakVec hω em n 0 =
      (Real.exp (-T.mainH n m (idx+1) ω (T.extQ_x n m (idx+1) ω)) : ℂ) •
        ofReal2 (T.mainVec n m (idx+1) ω 0) := by
  have hd : ∀ i, ((F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n m (idx+1) ω i)).det = 1 :=
    fun i => (h.cons.2 i).2.2.2.1
  dsimp only [qPeakVec]
  rw [h.disk.zero _ h.ho, mainLineC_zero, h.disk.fd_zero h.cons h.hz,
    qAdj_mat (h.disk.fd_zero h.cons h.ho), adj2_eq_inv_of_det_one (transferMat_det hd _ _),
    transferMat_inv hd, ← matAppComplex_mul, transferMat_comp hd]
  simp only [mainExterior, Bool.false_eq_true, ↓reduceIte]
  rw [matAppComplex_ofReal2, transferMat_e_eq h.cons, h.cons.1, zero_sub]
  ext <;> simp [ofReal2]

lemma scalar_zero (hω : GoodTwoPeakOmega T D_exc M_idx ω) :
    qPeakScalar hω em n 0 =
      ((Real.exp (2 * T.x_off n ω) *
        (det2 (valleyE0 T ω n) (T.mainVec n m (idx+1) ω 0) /
          dot2 (valleyE0 T ω n) (T.mainVec n m (idx+1) ω 0)) : ℝ) : ℂ) := by
  rw [qPeakScalar, h.vec_zero, F_C_ratio_smul (Complex.ofReal_ne_zero.mpr (exp_pos _).ne'),
    F_C_ratio_ofReal2, Complex.ofReal_mul]

lemma vec_diff (hω : GoodTwoPeakOmega T D_exc M_idx ω) :
    DifferentiableOn ℂ (qPeakVec hω em n) (qBall (T.D_band n ω) 10) := by
  have hd := h.disk.diff _ h.ho
  exact qDiff_apply (differentiableOn_fderiv_apply_pair isOpen_ball (h.disk.diff _ h.hz))
    (qDiff_adj isOpen_ball hd ((differentiable_mainLineC hω false m (idx+1) n).comp_differentiableOn hd))

lemma fd_real {i : ℤ} (hi : i ∈ Finset.Icc (qFirst em n) (qLast em n))
    {p : ℝ × ℝ} (hp : ofReal2 p ∈ qBall (T.D_band n ω) 10) (v : ℝ × ℝ) :
    realPair (fderiv ℂ (em.Φ_Q n i) (ofReal2 p) (ofReal2 v)) := by
  rw [h.fd_mat i hi p hp, matAppComplex_ofReal2]
  exact realPair.ofReal _

lemma vec_real (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {p : ℝ × ℝ} (hp : ofReal2 p ∈ qBall (T.D_band n ω) 10) :
    realPair (qPeakVec hω em n (ofReal2 p)) := by
  dsimp only [qPeakVec]
  rw [← (h.disk.real _ h.ho p hp).coe, mainLineC_ofReal,
    qAdj_mat (h.fd_mat _ h.ho p hp), matAppComplex_ofReal2]
  exact h.fd_real h.hz hp _

lemma scalar_real (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {p : ℝ × ℝ} (hp : ofReal2 p ∈ qBall (T.D_band n ω) 10) :
    (qPeakScalar hω em n (ofReal2 p)).im = 0 := by
  rw [qPeakScalar, ← (h.vec_real hω hp).coe, F_C_ratio_ofReal2, ← Complex.ofReal_mul]
  rfl

/-- In any peak direction, evaluation on the transported tangent recovers
the derivative in peak coordinates. -/
lemma chain (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hSigma : valleySigma T ω n ≠ 0) {p : ℝ × ℝ} (hp : ofReal2 p ∈ qBall (T.D_band n ω) 10)
    (q : ℝ × ℝ) :
    dot2 (qCovector hω em n p) (Real.exp (T.x_off n ω) • matApp (valleyU T ω n)⁻¹
        (rePair (fderiv ℂ (em.Φ_Q n 0) (ofReal2 p) (ofReal2 q)))) =
      (fderiv ℂ (qPeakScalar hω em n) (ofReal2 p) (ofReal2 q)).re := by
  have hdet : IsUnit (valleyU T ω n).det := by
    rw [valleyU, colMat_det]
    exact isUnit_iff_ne_zero.mpr hSigma
  rw [dot2_qCovector, qPeakDir, matApp_smul, ← matApp_mul, Matrix.mul_nonsing_inv _ hdet,
    matApp_one, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
    (h.fd_real h.hz hp q).coe, ← ContinuousLinearMap.comp_apply _ _ (ofReal2 q),
    clm2C_adj_comp (h.disk.det h.cons h.hz hp), ContinuousLinearMap.id_apply]

/-- A change of base to a valley-to-exterior displacement germ preserves the
entire local vector field, including its first spatial derivative. -/
lemma vec_germ (hω : GoodTwoPeakOmega T D_exc M_idx ω) {G : ℂ × ℂ → ℂ × ℂ}
    (hG : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ G y)
    (he : em.Φ_Q n (T.extQ_x n m (idx+1) ω) =ᶠ[𝓝 0] G ∘ em.Φ_Q n 0) :
    qPeakVec hω em n =ᶠ[𝓝 0] (fun p =>
      let y := em.Φ_Q n 0 p
      clm2C_adj (fderiv ℂ G y) (mainLineC hω false m (idx+1) n (G y))) := by
  have hd := h.disk.diff _ h.hz
  have ht : Tendsto (em.Φ_Q n 0) (𝓝 0) (𝓝 0) := by
    simpa only [h.disk.zero _ h.hz] using
      (hd.differentiableAt (isOpen_ball.mem_nhds (qBall_zero _ _))).continuousAt.tendsto
  filter_upwards [he, he.fderiv (𝕜 := ℂ), ht.eventually hG,
    isOpen_ball.mem_nhds (qBall_zero (T.D_band n ω) 10)] with p hp hfd hgp hmem
  dsimp only [qPeakVec]
  rw [hp, hfd, fderiv_comp p hgp (hd.differentiableAt (isOpen_ball.mem_nhds hmem)),
    qAdj_comp, ← ContinuousLinearMap.comp_apply,
    clm2C_comp_adj (h.disk.det h.cons h.hz hmem), ContinuousLinearMap.id_apply]
  rfl

end QEntryDisk


namespace QEntryDisk

variable {em} {n : ℕ} (h : QEntryDisk em n)
include h

lemma chain_curve (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hSigma : valleySigma T ω n ≠ 0) {p : ℝ × ℝ} (hp : ofReal2 p ∈ qBall (T.D_band n ω) 10)
    (hd : DifferentiableAt ℂ (qPeakScalar hω em n) (ofReal2 p))
    {s : ℝ} {γ : ℝ → ℂ × ℂ} {q : ℝ × ℝ} (hγ : γ s = ofReal2 p)
    (hγ' : HasDerivAt γ (ofReal2 q) s) :
    HasDerivAt (fun t => (qPeakScalar hω em n (γ t)).re)
      (dot2 (qCovector hω em n p) (Real.exp (T.x_off n ω) • matApp (valleyU T ω n)⁻¹
        (rePair (fderiv ℂ (em.Φ_Q n 0) (ofReal2 p) (ofReal2 q))))) s := by
  rw [h.chain hω hSigma hp q]
  have hd' := hd.hasFDerivAt.restrictScalars ℝ
  rw [← hγ] at hd' ⊢
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hd'.comp_hasDerivAt s hγ')

lemma dir_diff (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hsub : U ⊆ qBall (T.D_band n ω) 10)
    (hd : DifferentiableOn ℂ (qPeakScalar hω em n) U) (v : ℝ × ℝ) :
    DifferentiableOn ℂ (qPeakDir hω em n v) U :=
  qDiff_apply (SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod hU hd)
    (qDiff_adj hU ((h.disk.diff _ h.hz).mono hsub) (differentiableOn_const _))

end QEntryDisk

end

end SmallParameterStandardMap.R22.Step6
