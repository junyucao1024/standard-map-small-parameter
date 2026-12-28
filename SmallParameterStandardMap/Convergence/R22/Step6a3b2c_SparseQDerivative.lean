module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b2b_SparseQMotion
public import SmallParameterStandardMap.Convergence.R22.Step5b_CurvedArrayTransverse

@[expose] public section

/-!
# R22 Step 6a3b2c. The projected derivative of the sparse Q motion

The exterior germ from a valley displacement agrees with the germ from a
peak displacement after composition with the peak-to-valley map. Its inverse
tangent is the adjugate. Evaluating the differential on that tangent identifies
the projected derivative without choosing a holomorphic inverse branch.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx r K : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

/-- Projecting the sparse Q motion and differentiating at zero gives the
actual-entry column covector applied to the local row tangent. -/
theorem sparseLQ_deriv (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ r)
    {n : ℕ} {R M : ℝ} {Z : ℂ → ℂ × ℂ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ}
    (hQ : QEntryDisk em n) (hSigma : valleySigma T ω n ≠ 0)
    (hden : dot2C (ofReal2 (valleyE0 T ω n)) (qPeakVec hω em n 0) ≠ 0)
    (hR : 0 < R) (hZ : SparseValleyAt T ω n r (idx+1) R Z)
    (hS : SparseQMotionAt hω n r (idx+1) Z M Φ) :
    (deriv (fun t : ℂ => (Real.exp (2*T.x_off n ω) : ℂ) *
      F_C_ratio (valleyE0 T ω n) (sparseLQ hω n r (idx+1) Φ Z t)) 0).re =
      dot2 (qCovector hω em n 0) (valleyV T ω n r (idx+1)) := by
  let x := T.x_off n ω
  let ell := T.b_edge n ω - x
  let o := T.extQ_x n r (idx+1) ω
  let V := fun y => clm2C_adj (fderiv ℂ (Φ o) y) (mainLineC hω false r (idx+1) n (Φ o y))
  let f := fun y => (Real.exp (2*x) : ℂ) * F_C_ratio (valleyE0 T ω n) (V y)
  have hΦ := hS.disk.diff o ⟨min_le_right _ _,le_max_right _ _⟩
  have hU := isOpen_sparseQU x ell
  have h0 := hU.mem_nhds (zero_mem_sparseQU x ell)
  have hV : DifferentiableOn ℂ V (sparseQU x ell) :=
    qDiff_adj hU hΦ ((differentiable_mainLineC hω false r (idx+1) n).comp_differentiableOn hΦ)
  have hpeak := hQ.disk.zero 0 hQ.hz
  have hv : qPeakVec hω em n =ᶠ[𝓝 0] V ∘ em.Φ_Q n 0 := by
    have hcomp := hQ.disk.comp_zero hQ.cons hQ.hz hQ.ho Φ
      hS.disk.zero hS.disk.id hS.disk.step hS.disk.diff_zero
    exact hQ.vec_germ hω (eventually_of_mem h0 fun _ hp => hΦ.differentiableAt (hU.mem_nhds hp)) hcomp
  have hf : DifferentiableAt ℂ f 0 := by
    rw [hv.eq_of_nhds,Function.comp_apply,hpeak] at hden
    have hd := hV.differentiableAt h0
    let E := ofReal2 (valleyE0 T ω n)
    have hnum := (hd.snd.const_mul E.1).sub (hd.fst.const_mul E.2)
    have hdn := (hd.fst.const_mul E.1).add (hd.snd.const_mul E.2)
    simp only [f, F_C_ratio, div_eq_mul_inv]
    exact (hnum.mul (hdn.inv (by exact hden))).const_mul (Real.exp (2*x) : ℂ)
  have hp : qPeakScalar hω em n =ᶠ[𝓝 0] f ∘ em.Φ_Q n 0 := by
    filter_upwards [hv] with p hvp
    rw [qPeakScalar,hvp]
    rfl
  have hfd : fderiv ℂ (qPeakScalar hω em n) 0 =
      (fderiv ℂ f 0).comp (fderiv ℂ (em.Φ_Q n 0) 0) := by
    rw [hp.fderiv_eq, fderiv_comp _ (by rw [hpeak]; exact hf)
      ((hQ.disk.diff 0 hQ.hz).differentiableAt (isOpen_ball.mem_nhds (qBall_zero _ _))), hpeak]
  have hcurve : (fun t : ℂ => (Real.exp (2*T.x_off n ω) : ℂ) *
      F_C_ratio (valleyE0 T ω n) (sparseLQ hω n r (idx+1) Φ Z t)) = f ∘ Z := by
    funext t
    dsimp only [sparseLQ]
    rw [F_C_ratio_smul (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
    rfl
  have hZ' := (hZ.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
  have hfZ : DifferentiableAt ℂ f (Z 0) := by rw [hZ.zero]; exact hf
  have hdet : IsUnit (valleyU T ω n).det := by
    rw [valleyU,colMat_det]
    exact isUnit_iff_ne_zero.mpr hSigma
  rw [hcurve,(hfZ.hasFDerivAt.comp_hasDerivAt 0 hZ').deriv,hZ.zero,hZ.deriv_zero,
    dot2_qCovector,qPeakDir,show ofReal2 0 = 0 by simp [ofReal2],hfd,
    ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply (fderiv ℂ (em.Φ_Q n 0) 0),
    clm2C_comp_adj (hQ.disk.det hQ.cons hQ.hz (qBall_zero _ _)),ContinuousLinearMap.id_apply,
    valleyV,← matApp_mul,Matrix.mul_nonsing_inv _ hdet,matApp_one]
  have hreal (a : ℝ) (v : ℝ × ℝ) : ofReal2 (a • v) = (a : ℂ) • ofReal2 v := by
    ext <;> simp [ofReal2]
  rw [hreal]

private lemma sparseQ_dot_ne {u v : ℝ × ℝ} (hu : norm2 u = 1) (hv : norm2 v = 1)
    (h : norm2 (u-v) ≤ 1) : dot2 v u ≠ 0 := by
  have hs (w : ℝ × ℝ) : norm2 w ^ 2 = normSq2 w := Real.sq_sqrt (normSq2_nonneg w)
  have he : norm2 (u-v)^2 = norm2 u^2 + norm2 v^2 - 2*dot2 v u := by
    rw [hs,hs,hs]
    simp only [normSq2,dot2,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hu,hv] at he
  have h2 : norm2 (u-v)^2 ≤ 1^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  intro hz
  linarith only [he,h2,hz]

/-- Uniform version at a fixed entry. The coarse direction tags suffice to
keep the central projection nonzero. -/
theorem eventually_sparseLQ_deriv (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hr : r ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ r) :
    ∀ᶠ n in atTop, ∀ {R M : ℝ} {Z : ℂ → ℂ × ℂ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ},
      0 < R → SparseValleyAt T ω n r (idx+1) R Z → SparseQMotionAt hω n r (idx+1) Z M Φ →
      (deriv (fun t : ℂ => (Real.exp (2*T.x_off n ω) : ℂ) *
        F_C_ratio (valleyE0 T ω n) (sparseLQ hω n r (idx+1) Φ Z t)) 0).re =
        dot2 (qCovector hω em n 0) (valleyV T ω n r (idx+1)) := by
  obtain ⟨B,_,n₀,_,_,hlaw⟩ := hω.array_laws
  have ht : Tendsto (fun n => B * Real.exp (-Real.sqrt (T.D_band n ω))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp hω.D_top))).const_mul B
  filter_upwards [qPeak_disks hks_pos hks_lim hω hidx hr em,eventually_ge_atTop n₀,
    ht.eventually (gt_mem_nhds zero_lt_one)] with n hQ hn hB
  have hmain := (hlaw n hn).2.2.2.2.2.2.2.2.2
  have h00 := hmain 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  have hrc := hmain r hr (idx+1) hidx
  have hSigma : valleySigma T ω n ≠ 0 := h00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he : dot2 (valleyE0 T ω n) (T.mainVec n r (idx+1) ω 0) ≠ 0 :=
    sparseQ_dot_ne (hQ.cons.2 0).2.2.2.2.1 (h00.1.2 0).2.2.2.2.1
      (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hB.le)
  have hd : dot2C (ofReal2 (valleyE0 T ω n)) (qPeakVec hω em n 0) ≠ 0 := by
    have hmul (u v : ℂ × ℂ) (c : ℂ) : dot2C u (c • v) = c * dot2C u v := by
      simp only [dot2C,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [hQ.vec_zero,hmul,dot2C_ofReal2]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Complex.ofReal_ne_zero.mpr he)
  intro R M Z Φ
  exact sparseLQ_deriv hω em hQ hSigma hd

end

end SmallParameterStandardMap.R22.Step6
