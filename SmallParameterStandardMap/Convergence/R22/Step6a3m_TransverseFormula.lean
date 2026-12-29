module

public import SmallParameterStandardMap.Convergence.R22.Step6a3d3_QPeakShift
public import SmallParameterStandardMap.Convergence.R22.Step6a3d5_QOuterBound
public import SmallParameterStandardMap.Convergence.R22.Step6a3g_GridColumn
public import SmallParameterStandardMap.Convergence.R22.Step6a3i_QJet
public import SmallParameterStandardMap.Convergence.R22.Step6a3l_HessianIdentity

@[expose] public section

/-!
# R22. The transverse derivative at a corrected column sample

Differentiate the projective coordinate on the peak disk in the direction
whose image at the intermediate date is the first column vector. The
derivative of the transfer contributes the two column jets. The derivative
of the moving exterior vector contributes a single determinant because the
transfer preserves area. Its subcritical exponential growth survives the
normalization by the exterior scale.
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

namespace TransverseFormula

local notation "V" => (ℂ × ℂ)
local notation "Lin" => (V →L[ℂ] V)

private lemma num_identity {e : ℝ × ℝ} (he : norm2 e = 1) (w dw : V) :
    Step3.det2C (ofReal2 e) dw * dot2C (ofReal2 e) w -
      Step3.det2C (ofReal2 e) w * dot2C (ofReal2 e) dw = Step3.det2C w dw := by
  have h := congrArg (fun t => t ^ 2) he
  rw [norm2, Real.sq_sqrt (normSq2_nonneg _), one_pow] at h
  have h' : (ofReal2 e).1 ^ 2 + (ofReal2 e).2 ^ 2 = 1 := by
    dsimp [ofReal2]
    exact_mod_cast (show e.1 ^ 2 + e.2 ^ 2 = 1 from h)
  calc
    _ = ((ofReal2 e).1 ^ 2 + (ofReal2 e).2 ^ 2) * Step3.det2C w dw := by
      unfold Step3.det2C dot2C
      ring
    _ = _ := by rw [h', one_mul]

/-- Differentiate on a line through the point, with the same normalization
as the scalar on the peak disk. -/
lemma ratio_deriv {e : ℝ × ℝ} {f : V → V} {p : V} (he : norm2 e = 1)
    (hd : DifferentiableAt ℂ f p) (hne : dot2C (ofReal2 e) (f p) ≠ 0)
    (q : V) (x : ℝ) :
    fderiv ℂ (fun z => (Real.exp (2*x) : ℂ) * F_C_ratio e (f z)) p q =
      (Real.exp (2*x) : ℂ) * (Step3.det2C (f p) (fderiv ℂ f p q) /
        (dot2C (ofReal2 e) (f p)) ^ 2) := by
  let g : ℂ → V := fun t => p + t • q
  have hg : HasDerivAt g q 0 := by
    simpa [g] using ((hasDerivAt_id' (0 : ℂ)).smul_const q).const_add p
  have hg0 : g 0 = p := by simp [g]
  have hff : HasFDerivAt f (fderiv ℂ f p) (g 0) := hg0.symm ▸ hd.hasFDerivAt
  have h1 : HasDerivAt (fun t => (f (g t)).1) (fderiv ℂ f p q).1 0 :=
    hff.fst.comp_hasDerivAt 0 hg
  have h2 : HasDerivAt (fun t => (f (g t)).2) (fderiv ℂ f p q).2 0 :=
    hff.snd.comp_hasDerivAt 0 hg
  have hn : HasDerivAt (fun t => Step3.det2C (ofReal2 e) (f (g t)))
      (Step3.det2C (ofReal2 e) (fderiv ℂ f p q)) 0 :=
    (h2.const_mul _).sub (h1.const_mul _)
  have hb : HasDerivAt (fun t => dot2C (ofReal2 e) (f (g t)))
      (dot2C (ofReal2 e) (fderiv ℂ f p q)) 0 :=
    (h1.const_mul _).add (h2.const_mul _)
  have hq := (hn.div hb (by rw [hg0]; exact hne)).const_mul (Real.exp (2*x) : ℂ)
  rw [hg0, num_identity he] at hq
  let φ := fun z => (Real.exp (2*x) : ℂ) * F_C_ratio e (f z)
  have hnum := (hd.snd.const_mul (ofReal2 e).1).sub (hd.fst.const_mul (ofReal2 e).2)
  have hden := (hd.fst.const_mul (ofReal2 e).1).add (hd.snd.const_mul (ofReal2 e).2)
  have hφ : DifferentiableAt ℂ φ p := by
    simp only [φ, F_C_ratio, div_eq_mul_inv]
    exact (hnum.mul (hden.inv (by exact hne))).const_mul (Real.exp (2*x) : ℂ)
  have hφ' : HasFDerivAt φ (fderiv ℂ φ p) (g 0) := by rw [hg0]; exact hφ.hasFDerivAt
  exact (hφ'.comp_hasDerivAt 0 hg).unique hq

/-- Differentiate a moving vector after applying a determinant-one transfer.
The second summand records all dependence on the exterior vector. -/
lemma det_split {f w : V → V} {G : V → Lin} {p q D Y N X J M : V} {a H : ℂ}
    (hg : DifferentiableAt ℂ G p) (hw : DifferentiableAt ℂ w p)
    (he : f =ᶠ[𝓝 p] fun t => G t (w t))
    (hdet : ∀ u v, Step3.det2C (G p u) (G p v) = Step3.det2C u v)
    (hw0 : w p = a • (D + H • Y)) (hf0 : f p = a • (N + H • X))
    (hJ : fderiv ℂ G p q D = J) (hM : fderiv ℂ G p q Y = M) :
    Step3.det2C (f p) (fderiv ℂ f p q) =
      a ^ 2 * Step3.det2C (N + H • X) (J + H • M) +
        Step3.det2C (w p) (fderiv ℂ w p q) := by
  have hd : fderiv ℂ f p q = G p (fderiv ℂ w p q) + fderiv ℂ G p q (w p) := by
    rw [((hg.hasFDerivAt.clm_apply hw.hasFDerivAt).congr_of_eventuallyEq he).fderiv]
    rfl
  have hfirst : Step3.det2C (f p) (G p (fderiv ℂ w p q)) =
      Step3.det2C (w p) (fderiv ℂ w p q) := by
    rw [he.eq_of_nhds, hdet]
  rw [hd, Step3.det2C_add_right, hfirst, hw0, hf0, map_smul, map_add, map_smul, hJ, hM,
    Step3.det2C_smul_left a (N + H • X), Step3.det2C_smul_right]
  ring

private lemma real_sum {N X : V} (hN : realPair N) (hX : realPair X) (H : ℝ) :
    N + (H : ℂ) • X = ofReal2 (rePair N + H • rePair X) := by
  have h : ofReal2 (rePair N + H • rePair X) =
      ofReal2 (rePair N) + (H : ℂ) • ofReal2 (rePair X) := by
    ext <;> simp [ofReal2]
  rw [h, hN.coe, hX.coe]

private lemma re_det (v : ℝ × ℝ) (J M : V) (H : ℝ) :
    (Step3.det2C (ofReal2 v) (J + (H : ℂ) • M)).re =
      det2 v (rePair J + H • rePair M) := by
  simp [Step3.det2C, ofReal2, det2, rePair, Complex.mul_re]

/-- In the projective derivative the common scale cancels except for the
exterior error, whose normalization is quadratic. -/
lemma normalized_re {e : ℝ × ℝ} {v dv N X J M : V} {a H : ℝ} {r : ℂ}
    (ha : a ≠ 0) (hN : realPair N) (hX : realPair X)
    (hv : v = (a : ℂ) • (N + (H : ℂ) • X))
    (hd : Step3.det2C v dv = (a : ℂ) ^ 2 *
      Step3.det2C (N + (H : ℂ) • X) (J + (H : ℂ) • M) + r) :
    (Step3.det2C v dv / dot2C (ofReal2 e) v ^ 2).re =
      (det2 (rePair N + H • rePair X) (rePair J + H • rePair M) + (r / (a : ℂ) ^ 2).re) /
        (dot2 e (rePair N + H • rePair X)) ^ 2 := by
  have ha' : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha)
  have hdot : dot2C (ofReal2 e) v =
      (a : ℂ) * (dot2 e (rePair N + H • rePair X) : ℂ) := by
    rw [hv, real_sum hN hX, ← dot2C_ofReal2]
    simp only [dot2C, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hd, hdot, mul_pow, div_mul_eq_div_div, add_div, mul_div_cancel_left₀ _ ha',
    ← Complex.ofReal_pow (dot2 e _), Complex.div_ofReal_re, Complex.add_re, real_sum hN hX, re_det]

private lemma re_mat (A : Matrix (Fin 2) (Fin 2) ℝ) (N : V) (c : ℝ) :
    rePair ((c : ℂ) • matAppComplex A N) = c • matApp A (rePair N) := by
  ext <;> simp [rePair, matAppComplex, matApp, Complex.mul_re]

private lemma dot_scale (u v : ℝ × ℝ) (c : ℝ) : dot2 u (c • v) = c * dot2 u v := by
  simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Convert the derivative on an exponentially stretched test vector to the
pairing with the normalized column. -/
lemma scale_pair {x σ : ℝ} {u : ℝ × ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ} {N : V} {r : ℂ}
    (h : dot2 u (Real.exp x • matApp A (rePair N)) =
      ((Real.exp (2*x) : ℂ) * r).re) :
    dot2 u (rePair (((Real.exp (-x)*σ : ℝ) : ℂ) • matAppComplex A N)) = σ * r.re := by
  rw [dot_scale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    two_mul, Real.exp_add, mul_assoc] at h
  rw [re_mat, dot_scale, mul_left_cancel₀ (Real.exp_pos x).ne' h, Real.exp_neg]
  field_simp

/-- A fixed positive lower bound for the exterior scale absorbs the
loss due to normalization as the peak height diverges. -/
lemma error_bound {x a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hx : Tendsto x atTop atTop)
    (ha : ∀ᶠ n in atTop, c ≤ a n) :
    ∀ᶠ n in atTop, ∀ r : ℂ, ‖r‖ ≤ Real.exp (0.95 * x n) →
      |(r / (a n : ℂ) ^ 2).re| ≤ Real.exp (x n) := by
  have ht : Tendsto (fun n => Real.exp (-(1/20 * x n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hx.const_mul_atTop (by norm_num : (0 : ℝ) < 1/20))
  filter_upwards [ha, ht.eventually (gt_mem_nhds (pow_pos hc 2))] with n hn ht'
  intro r hr
  have hpos := hc.trans_le hn
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_pow, Complex.norm_of_nonneg hpos.le, div_le_iff₀ (pow_pos hpos 2),
    mul_comm]
  apply hr.trans
  rw [← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub, show 0.95 * x n - x n =
    -(1 / 20 * x n) by ring]
  exact ht'.le.trans (pow_le_pow_left₀ hc.le hn _)

variable {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx K m n : ℕ} {ω : T.Ω}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}
  {em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m}
  {hω : GoodTwoPeakOmega T D_exc M_idx ω}

/-- The two moving vectors use the same peak input. Their transfer
identity holds on a neighborhood, so it can be differentiated. -/
lemma transfer_germ (hω : GoodTwoPeakOmega T D_exc M_idx ω) (d : QEntryDisk em n)
    (ha : T.extQ_X n 0 (idx+1) ω ∈ Finset.Icc (qFirst em n) (qLast em n)) :
    let A := em.Φ_Q n (T.extQ_X n 0 (idx+1) ω)
    let Z := em.Φ_Q n 0
    qPeakVec hω em n =ᶠ[𝓝 (ofReal2 (em.p₀_Q n))]
      fun t => ColumnHessian.transfer A Z t (qOuterVec hω em n t) := by
  intro A Z
  filter_upwards [isOpen_ball.mem_nhds d.p_mem] with t ht
  have h := ColumnHessian.transfer_comp (A := A) (Z := Z) (d.disk.det d.cons ha ht)
  let o := T.extQ_x n m (idx+1) ω
  let v := clm2C_adj (fderiv ℂ (em.Φ_Q n o) t)
    (mainLineC hω false m (idx+1) n (em.Φ_Q n o t))
  exact congrArg (fun B : Lin => B v) h.symm

/-- Recover the actual Q covector from the complex projective derivative. -/
lemma pair_deriv (hr : QPeakRegular hω em n) (he : norm2 (valleyE0 T ω n) = 1)
    {q N : V} (hq : realPair q)
    (hZq : fderiv ℂ (em.Φ_Q n 0) (ofReal2 (em.p₀_Q n)) q = N) :
    let x := T.x_off n ω
    let σ := valleySigma T ω n
    let e := valleyE0 T ω n
    let p := ofReal2 (em.p₀_Q n)
    let f := qPeakVec hω em n
    dot2 (qCovector hω em n (em.p₀_Q n))
        (rePair (((Real.exp (-x)*σ : ℝ) : ℂ) • matAppComplex (valleyU T ω n)⁻¹ N)) =
      σ * (Step3.det2C (f p) (fderiv ℂ f p q) / dot2C (ofReal2 e) (f p) ^ 2).re := by
  intro x σ e p f
  have hd : DifferentiableAt ℂ f p :=
    (hr.entry.vec_diff hω).differentiableAt (isOpen_ball.mem_nhds hr.entry.p_mem)
  have h := hr.entry.chain hω hr.sigma hr.entry.p_mem (rePair q)
  unfold qPeakScalar at h
  rw [hq.coe, hZq, ratio_deriv he hd hr.den_bar] at h
  exact scale_pair h

end TransverseFormula

open TransverseFormula

/-- Exact transverse identity in the real frame required for the
quotient-slope estimate. Only the exterior determinant needs an error bound. -/
theorem transverse_formula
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
      matAppComplex (valleyU T ω n)⁻¹ (anc.N_vec n s)) :
    ∃ B_a dB : ℕ → ℝ × ℝ, ∀ᶠ n in atTop,
      let s := T.s_move n m (idx+1) ω
      let H := sampledJetH hω em n s
      let e := valleyE0 T ω n
      let N := rePair (anc.N_vec n s)
      let X := rePair (deriv (anc.Z_in n) s)
      let D' := deriv (anc.D_1 n) s
      let M₁ := rePair (deriv (anc.N_vec n) s - anc.T_az n s D')
      let J := rePair (jet.J n s)
      let σ := valleySigma T ω n
      |det2 (B_a n) (dB n)| ≤ Real.exp (T.x_off n ω) ∧
      dot2 (qCovector hω em n (em.p₀_Q n)) (rePair (U.V_col n s)) =
        σ / (dot2 e (N + H • X)) ^ 2 *
          (det2 (N + H • X) (J + H • M₁) + det2 (B_a n) (dB n)) := by
  let p := fun n => ofReal2 (em.p₀_Q n)
  let A := fun n => em.Φ_Q n (T.extQ_X n 0 (idx+1) ω)
  let q := fun n => clm2C_adj (fderiv ℂ (A n) (p n)) (anc.D_1 n (jetParam em n))
  let a := fun n => jetDen hω em n (jetParam em n)
  let w := qOuterVec hω em
  let r := fun n => Step3.det2C (w n (p n)) (fderiv ℂ (w n) (p n) (q n))
  let err := fun n => (r n / (a n : ℂ) ^ 2).re
  refine ⟨fun _ => (1, 0), fun n => (0, err n), ?_⟩
  have hden := jetDen_lower hω hidx hm1 hm hK em
  have hb := error_bound (by positivity) (goodOmega_x_off_top hω).1 hden
  filter_upwards [qPeak_regular hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le hidx hm em,
    column_hessian_identity hks_pos hks_lim hω hidx hm1 hm em jet hpeak,
    qJet_vectors hks_pos hks_lim hω hidx hm1 hm hK em,
    qOuter_bound hks_pos hks_lim hω hidx hm1 hm em,
    ColumnBounds.frame_identity hω, hb, hden, jet.hmatch em hm1 hm hpeak, jet.hframe,
    em.hQ_exact rfl, anc.hmain_ev] with n hr hess hv hout he hb' ha hmatch hf hex hmain
  intro s H e N X D' M₁ J σ
  have herr : det2 (1, 0) (0, err n) = err n := by simp [det2]
  rw [herr]
  refine ⟨hb' (r n) hout.2, ?_⟩
  obtain ⟨_, hi, _, _, _, _, _, _, _, _, _, _, hδ, hsm⟩ := hex
  have hs : (s : ℂ) ∈ ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω)) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (hsm s ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩).1.trans_le
      (by linarith only [hmain.radius])
  obtain ⟨_, _, _, _, _, hreal, htransport⟩ := hf
  obtain ⟨hdG, hL, hq, _, hj, hM, _⟩ := hess
  obtain ⟨hw, hpeakVec⟩ := hv
  have hN : realPair (anc.N_vec n s) := (hreal s hs).2.2.2.1
  have hX : realPair (deriv (anc.Z_in n) s) := by
    rw [← hmatch.2.1]
    exact hr.entry.fd_real hr.entry.hz hr.entry.p_mem _
  have hZq : fderiv ℂ (em.Φ_Q n 0) (p n) (q n) = anc.N_vec n s := by
    rw [(htransport _ hs).2, ← hL]
    rfl
  have hdet := ColumnHessian.transfer_det (hr.entry.disk.det hr.entry.cons hi hr.entry.p_mem)
    (hr.entry.disk.det hr.entry.cons hr.entry.hz hr.entry.p_mem)
  have hd := det_split hdG hout.1 (transfer_germ hω hr.entry hi) hdet hw hpeakVec hj hM
  have ha' : a n ≠ 0 := (lt_of_lt_of_le (by positivity) ha).ne'
  have hnorm := normalized_re (e := e) ha' hN hX hpeakVec hd
  rw [hV, pair_deriv hr he.1 hq hZq]
  exact (congrArg (fun t => σ * t) hnorm).trans (by
    change σ * ((det2 (N + H • X) (J + H • M₁) + err n) / dot2 e (N + H • X) ^ 2) = _
    ring)

end

end SmallParameterStandardMap.R22.Step6
