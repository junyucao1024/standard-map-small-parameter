module

public import SmallParameterStandardMap.Convergence.R22.Step6a3d2_QPeakScalar
public import SmallParameterStandardMap.Convergence.R22.Step5b_CurvedArrayTransverse

@[expose] public section

/-!
# R22 Step 6a3d3. Shift of the scalar and its valley covector

Use the peak criterion of R20 with the stronger correction from the entry match.
On the polydisk of radius exp(-40 D) the scaled vector stays within 1/2 of the
reference unit vector. Apply Schwarz to the scalar there and to the holomorphic
pullbacks of the two valley covector components on radius exp(-41 D).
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

variable {em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m} {n : ℕ}

private lemma qProjection {e : ℝ × ℝ} {u : ℂ × ℂ} {c : ℂ} (he : norm2 e = 1)
    (hc : c ≠ 0) (hu : norm2C (c • u - ofReal2 e) ≤ 1/2) :
    dot2C (ofReal2 e) u ≠ 0 ∧ ‖F_C_ratio e u‖ ≤ 1 := by
  let E := ofReal2 e
  have hE : norm2C E = 1 := (norm2C_ofReal2 _).trans he
  have hd : dot2C E E = 1 := by
    rw [dot2C_ofReal2]
    have he' := congrArg (· ^ 2) he
    rw [norm2, Real.sq_sqrt (normSq2_nonneg _), one_pow] at he'
    simpa [dot2, normSq2, sq] using congrArg Complex.ofReal he'
  have hδ := norm_dot2C_le E (c • u - E)
  have heq : dot2C E (c • u - E) = dot2C E (c • u) - dot2C E E := by
    simp only [dot2C, Prod.fst_sub, Prod.snd_sub]; ring
  rw [heq, hd, hE, one_mul] at hδ
  have hdn : 1/2 ≤ ‖dot2C E (c • u)‖ := by
    have ht := norm_sub_norm_le (1 : ℂ) (dot2C E (c • u))
    rw [norm_one, norm_sub_rev] at ht
    linarith only [ht, hδ.trans hu]
  constructor
  · intro hz
    have hmul : dot2C E (c • u) = c * dot2C E u := by
      simp only [dot2C, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    change dot2C E u = 0 at hz
    rw [hmul, hz, mul_zero, norm_zero] at hdn
    norm_num at hdn
  rw [← F_C_ratio_smul hc u]
  change ‖Step3.det2C E (c • u) / dot2C E (c • u)‖ ≤ 1
  rw [norm_div, div_le_one (by linarith only [hdn])]
  have hn := Step3.norm_det2C_le E (c • u - E)
  rw [hE, one_mul] at hn
  have heq' : Step3.det2C E (c • u - E) = Step3.det2C E (c • u) := by
    simp only [Step3.det2C, Prod.fst_sub, Prod.snd_sub]; ring
  rw [heq'] at hn
  exact hn.trans (hu.trans hdn)

private lemma qScaledVec_close (hω : GoodTwoPeakOmega T D_exc M_idx ω) (h : QEntryDisk em n)
    {A : ℝ} (hA : 1 ≤ A) (hAD : 2*A ≤ T.D_band n ω)
    (hL : ∀ v, ‖mainFormC hω false m (idx+1) n v‖ ≤ A * norm2C v)
    (ho : T.mainH n m (idx+1) ω (T.extQ_x n m (idx+1) ω) ≤ 0)
    (he : norm2 (T.mainVec n m (idx+1) ω 0 - valleyE0 T ω n) ≤ 1/4)
    {p : ℂ × ℂ} (hp : p ∈ qBall (T.D_band n ω) 40) :
    norm2C ((Real.exp (T.mainH n m (idx+1) ω (T.extQ_x n m (idx+1) ω)) : ℂ) •
      qPeakVec hω em n p - ofReal2 (valleyE0 T ω n)) ≤ 1/2 := by
  let D := T.D_band n ω
  let o := T.extQ_x n m (idx+1) ω
  let H := T.mainH n m (idx+1) ω o
  let v := T.mainVec n m (idx+1) ω o
  have hD : 4 ≤ D := h.disk.large
  have hD0 : 0 ≤ D := by linarith
  have hsub : qBall D 11 ⊆ qBall D 10 := qBall_mono hD0 (by norm_num)
  have hline : ∀ z ∈ qBall D 11,
      ‖mainLineC hω false m (idx+1) n (em.Φ_Q n o z)‖ ≤ Real.exp D := by
    intro z hz
    have hv : norm2 v = 1 := (h.cons.2 o).2.2.2.2.1
    have hr : norm2 (rot90 v) = 1 := by simpa [norm2,normSq2,rot90,add_comm] using hv
    have hΦ := (qBall_norm2C _).trans (mul_le_mul_of_nonneg_left
      (h.disk.bound h.cons h.ho z (hsub hz)) zero_le_two)
    change ‖ofReal2 v + mainFormC hω false m (idx+1) n (em.Φ_Q n o z) • ofReal2 (rot90 v)‖ ≤ _
    refine (Step2.norm_le_norm2C _).trans ((norm2C_add_le _ _).trans ?_)
    rw [norm2C_smul, norm2C_ofReal2, norm2C_ofReal2, hv, hr, mul_one]
    have hf := (hL _).trans (mul_le_mul_of_nonneg_left hΦ (by linarith only [hA]))
    linarith only [hf, hAD, Real.add_one_le_exp D]
  have hb : ∀ z ∈ qBall D 11, ‖qPeakVec hω em n z‖ ≤ Real.exp (26 * D) := by
    intro z hz
    dsimp only [qPeakVec]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul (h.disk.deriv_bound h.cons h.hz hz)
      ((qAdj_bound _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (h.disk.deriv_bound h.cons h.ho hz) zero_le_two)
        (hline z hz) (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans ?_
    calc _ ≤ Real.exp (12*D) * (Real.exp D * Real.exp (12*D) * Real.exp D) := by
            gcongr
            linarith [Real.add_one_le_exp D]
         _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hv := qBall_variation hD ((h.vec_diff hω).mono hsub) hb
    (qBall_mono hD0 (by norm_num : (11 : ℝ) ≤ 40) hp)
  have hsmall : ‖qPeakVec hω em n p - qPeakVec hω em n 0‖ ≤ Real.exp (-(2*D)) := by
    refine hv.trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hp).le (exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  let c := (Real.exp H : ℂ)
  have hc : ‖c‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    exact Real.exp_le_one_iff.mpr ho
  have hc0 : c • qPeakVec hω em n 0 = ofReal2 (T.mainVec n m (idx+1) ω 0) := by
    rw [h.vec_zero, smul_smul, show c * (Real.exp (-H) : ℂ) = 1 by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one], one_smul]
  have hs : 2 * Real.exp (-(2*D)) ≤ 1/4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (2*D)]
  have he' : norm2C (c • qPeakVec hω em n 0 - ofReal2 (valleyE0 T ω n)) ≤ 1/4 := by
    rw [hc0, ← show ofReal2 (T.mainVec n m (idx+1) ω 0 - valleyE0 T ω n) =
        ofReal2 (T.mainVec n m (idx+1) ω 0) - ofReal2 (valleyE0 T ω n) by ext <;> simp [ofReal2],
      norm2C_ofReal2]
    exact he
  have hv' := (norm2C_smul c (qPeakVec hω em n p - qPeakVec hω em n 0)).le.trans
    ((mul_le_of_le_one_left (norm2C_nonneg _) hc).trans ((qBall_norm2C _).trans
      ((mul_le_mul_of_nonneg_left hsmall zero_le_two).trans hs)))
  rw [smul_sub] at hv'
  change norm2C (c • _ - _) ≤ _
  rw [← sub_add_sub_cancel _ (c • qPeakVec hω em n 0)]
  exact (norm2C_add_le _ _).trans (by linarith only [hv',he'])


/-- A common domain for the two Q germs, with bounds in the scales used in R20. -/
structure QPeakRegular (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) (n : ℕ) : Prop where
  entry : QEntryDisk em n
  sigma : valleySigma T ω n ≠ 0
  hx : 0 ≤ T.x_off n ω
  hxD : T.x_off n ω ≤ 2 * T.D_band n ω
  hU : eucOpNorm (valleyU T ω n) ≤ Real.exp (T.D_band n ω)
  hUi : eucOpNorm (valleyU T ω n)⁻¹ ≤ Real.exp (T.D_band n ω)
  den : ∀ p ∈ qBall (T.D_band n ω) 40,
    dot2C (ofReal2 (valleyE0 T ω n)) (qPeakVec hω em n p) ≠ 0
  diff : DifferentiableOn ℂ (qPeakScalar hω em n) (qBall (T.D_band n ω) 40)
  bound : ∀ p ∈ qBall (T.D_band n ω) 40, ‖qPeakScalar hω em n p‖ ≤ Real.exp (2*T.x_off n ω)

theorem qPeak_regular
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {idx K m : ℕ} (hidx : idx < M_idx) (hm : m ≤ M_idx)
    {anc : AnchorArcData T deg M_idx ω idx false}
    {extZ : AnchorExtZData T deg M_idx ω idx false anc K}
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop, QPeakRegular hω em n := by
  obtain ⟨B,_,n₀,_,_,hlaw⟩ := hω.array_laws
  obtain ⟨A,hA,hL⟩ := mainForm_bounds hω false hm (show idx+1 ≤ M_idx from hidx)
  have ht := (goodOmega_x_off_top hω).1
  have hev := all_entries_valley_comparison hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
  have hu := (valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le).1
  filter_upwards [qPeak_disks hks_pos hks_lim hω hidx hm em, eventually_ge_atTop n₀, hL, hev, hu,
    hω.D_top.eventually (eventually_ge_atTop (2*A)), ht.eventually (eventually_ge_atTop 1000),
    ht.eventually (eventually_ge_atTop B)] with n h hn hform he hu hAD hx hxB
  have hD := h.disk.large
  have htop := hlaw n hn
  have hrc := htop.2.2.2.2.2.2.2.2.2 m hm (idx+1) hidx
  have h00 := htop.2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  have hxD : T.x_off n ω ≤ 2 * T.D_band n ω := by
    linarith only [htop.2.2.2.1, htop.2.2.2.2.1.trans (min_le_right _ _), hD]
  have ho : T.mainH n m (idx+1) ω (T.extQ_x n m (idx+1) ω) ≤ 0 := by
    have hh := hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith only [(abs_le.mp hh).2,hxB]
  have he₀ : norm2 (valleyE0 T ω n) = 1 := (h00.1.2 0).2.2.2.2.1
  have he' : norm2 (T.mainVec n m (idx+1) ω 0 - valleyE0 T ω n) ≤ 1/4 := by
    refine (he m hm (idx+1) hidx).2.2.1.trans ?_
    rw [neg_mul, Real.exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num)]
    linarith only [hx,Real.add_one_le_exp ((92/10000)*T.x_off n ω)]
  have hproj := fun p (hp : p ∈ qBall (T.D_band n ω) 40) =>
    qProjection he₀ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')
      (qScaledVec_close hω h hA hAD hform.2 ho he' hp)
  refine ⟨h,hu.1,by linarith only [hx],hxD,
    hu.2.2.2.1.trans (exp_le_exp.mpr (by linarith only [hxD,hD])),
    hu.2.2.2.2.1.trans (exp_le_exp.mpr (by linarith only [hxD,hD])),
    fun p hp => (hproj p hp).1,?_,?_⟩
  · have hv := (h.vec_diff hω).mono (qBall_mono (by linarith only [hD] : 0 ≤ T.D_band n ω)
      (by norm_num : (10 : ℝ) ≤ 40))
    unfold qPeakScalar F_C_ratio Step3.det2C
    simp only [div_eq_mul_inv]
    exact (((hv.snd.const_mul _).sub (hv.fst.const_mul _)).mul
      (((hv.fst.const_mul _).add (hv.snd.const_mul _)).fun_inv fun p hp => (hproj p hp).1)).const_mul _
  · intro p hp
    rw [qPeakScalar, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (exp_pos _).le (hproj p hp).2

namespace QPeakRegular

variable {hω : GoodTwoPeakOmega T D_exc M_idx ω} (g : QPeakRegular hω em n)
include g

lemma p_mem : ofReal2 (em.p₀_Q n) ∈ qBall (T.D_band n ω) 40 :=
  qBall_exp (by linarith [g.entry.disk.large]) (by norm_num) g.entry.p_small

lemma den_zero : dot2C (ofReal2 (valleyE0 T ω n)) (qPeakVec hω em n 0) ≠ 0 :=
  g.den _ (qBall_zero _ _)

lemma den_bar : dot2C (ofReal2 (valleyE0 T ω n)) (qPeakVec hω em n (ofReal2 (em.p₀_Q n))) ≠ 0 :=
  g.den _ g.p_mem

lemma diff_zero : DifferentiableAt ℂ (qPeakScalar hω em n) 0 :=
  g.diff.differentiableAt (isOpen_ball.mem_nhds (qBall_zero _ _))

lemma diff_bar : DifferentiableAt ℂ (qPeakScalar hω em n) (ofReal2 (em.p₀_Q n)) :=
  g.diff.differentiableAt (isOpen_ball.mem_nhds g.p_mem)


private lemma scalar_bound (p : ℂ × ℂ) (hp : p ∈ qBall (T.D_band n ω) 40) :
    ‖qPeakScalar hω em n p‖ ≤ Real.exp (4 * T.D_band n ω) :=
  (g.bound p hp).trans (exp_le_exp.mpr (by linarith only [g.hxD]))

private lemma dir_bound {v : ℝ × ℝ} (hv : norm2 v = 1) (p : ℂ × ℂ)
    (hp : p ∈ qBall (T.D_band n ω) 41) :
    ‖qPeakDir hω em n v p‖ ≤ Real.exp (60 * T.D_band n ω) := by
  let D := T.D_band n ω
  have hD : 4 ≤ D := g.entry.disk.large
  have h₂ : 2 ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hu : ‖ofReal2 (Real.exp (-T.x_off n ω) • matApp (valleyU T ω n) v)‖ ≤ Real.exp D := by
    refine (Step2.norm_le_norm2C _).trans ?_
    rw [norm2C_ofReal2, norm2_smul, abs_of_pos (exp_pos _)]
    have hm := norm2_matApp_le_eucOpNorm (valleyU T ω n) v
    rw [hv, mul_one] at hm
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr g.hx))).trans
      (hm.trans g.hU)
  have hq : ‖fderiv ℂ (qPeakScalar hω em n) p‖ ≤ Real.exp (46 * D) := by
    have hs := qBall_deriv hD g.diff g.scalar_bound (p := p) (by norm_num; exact hp)
    norm_num at hs
    exact hs
  have ht := g.entry.disk.deriv_bound g.entry.cons g.entry.hz
    (qBall_mono (by linarith only [hD] : 0 ≤ D) (by norm_num : (11 : ℝ) ≤ 41) hp)
  rw [qPeakDir]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul hq ((qAdj_bound _ _).trans
    (mul_le_mul (mul_le_mul h₂ ht (norm_nonneg _) (exp_pos _).le) hu (norm_nonneg _) (by positivity)))
    (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

omit g in
private lemma small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D a b : ℝ} {f : ℂ × ℂ → E} (hD : 4 ≤ D) (ha : a < 190) (hab : a+b ≤ 101)
    (hf : DifferentiableOn ℂ f (qBall D a)) (hb : ∀ p ∈ qBall D a, ‖f p‖ ≤ Real.exp (b*D))
    {p : ℂ × ℂ} (hp : ‖p‖ ≤ Real.exp (-190*D)) : ‖f p - f 0‖ ≤ Real.exp (-88*D) := by
  refine (qBall_variation hD hf hb (qBall_exp (by linarith) ha hp)).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

lemma scalar_shift :
    |(qPeakScalar hω em n (ofReal2 (em.p₀_Q n))).re -
      Real.exp (2*T.x_off n ω) * (det2 (valleyE0 T ω n) (T.mainVec n m (idx+1) ω 0) /
        dot2 (valleyE0 T ω n) (T.mainVec n m (idx+1) ω 0))| ≤ Real.exp (-88*T.D_band n ω) := by
  have hs := (Complex.abs_re_le_norm _).trans
    (small g.entry.disk.large (by norm_num) (by norm_num) g.diff g.scalar_bound g.entry.p_small)
  rw [Complex.sub_re, g.entry.scalar_zero, Complex.ofReal_re] at hs
  exact hs

lemma covector_shift :
    ‖qCovector hω em n (em.p₀_Q n) - qCovector hω em n 0‖ ≤ Real.exp (-88*T.D_band n ω) := by
  have hs (v : ℝ × ℝ) (hv : norm2 v = 1) :
      |(qPeakDir hω em n v (ofReal2 (em.p₀_Q n))).re -
        (qPeakDir hω em n v (ofReal2 0)).re| ≤ Real.exp (-88*T.D_band n ω) := by
    have hD := g.entry.disk.large
    have hd := g.entry.dir_diff hω isOpen_ball
      (qBall_mono (by linarith only [hD] : 0 ≤ T.D_band n ω) (by norm_num : (10 : ℝ) ≤ 40))
      g.diff v
    rw [show ofReal2 0 = 0 by ext <;> simp [ofReal2], ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (small hD (by norm_num) (by norm_num)
      (hd.mono (qBall_mono (by linarith only [hD]) (by norm_num : (40 : ℝ) ≤ 41)))
      (g.dir_bound hv) g.entry.p_small)
  simp only [qCovector, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le (hs (1,0) (by simp [norm2,normSq2])) (hs (0,1) (by simp [norm2,normSq2]))


lemma position_shift :
    Real.exp (2*T.x_off n ω) *
      norm2 (rePair (anc.Y_arc n (T.s_move n m (idx+1) ω)) - valleyCoord T ω n m (idx+1)) ≤
        Real.exp (-79*T.D_band n ω) := by
  let D := T.D_band n ω
  let x := T.x_off n ω
  let p := ofReal2 (em.p₀_Q n)
  let z := em.Φ_Q n 0 p
  have hD : 4 ≤ D := g.entry.disk.large
  have h₂ : 2 ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hb : ∀ y ∈ qBall D 10, ‖em.Φ_Q n 0 y‖ ≤ Real.exp (0 * D) := by
    simpa using g.entry.disk.bound g.entry.cons g.entry.hz
  have hz := small hD (by norm_num) (by norm_num) (g.entry.disk.diff _ g.entry.hz) hb g.entry.p_small
  rw [g.entry.disk.zero _ g.entry.hz, sub_zero] at hz
  have hz' : norm2C z ≤ Real.exp D * Real.exp (-88*D) :=
    (qBall_norm2C _).trans (mul_le_mul h₂ hz (norm_nonneg _) (exp_pos _).le)
  have hy : ofReal2 (rePair (anc.Y_arc n (T.s_move n m (idx+1) ω)) -
      valleyCoord T ω n m (idx+1)) = (Real.exp x : ℂ) • matAppComplex (valleyU T ω n)⁻¹ z := by
    have he : ofReal2 (rePair z) = z := (g.entry.disk.real _ g.entry.hz _ g.entry.p_mem).coe
    rw [← g.entry.bar]
    change ofReal2 (rePair (ofReal2 _ + (Real.exp x : ℂ) • matAppComplex _ z) - _) = _
    rw [← he, matAppComplex_ofReal2]
    ext <;> simp [ofReal2,rePair]
  rw [← norm2C_ofReal2, hy, norm2C_smul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  have hs : Real.sqrt 2 ≤ Real.exp D := (show Real.sqrt 2 ≤ 2 by nlinarith [Real.sq_sqrt zero_le_two]).trans h₂
  have hx' : Real.exp x ≤ Real.exp (2*D) := exp_le_exp.mpr g.hxD
  have hx'' : Real.exp (2*x) ≤ Real.exp (4*D) := exp_le_exp.mpr (by dsimp [x,D]; linarith only [g.hxD])
  have ht := (norm2C_matAppComplex_le (valleyU T ω n)⁻¹ z).trans
    (mul_le_mul (mul_le_mul hs g.hUi (norm_nonneg _) (exp_pos _).le) hz' (norm2C_nonneg _) (by positivity))
  refine (mul_le_mul hx'' (mul_le_mul hx' ht (norm2C_nonneg _) (exp_pos _).le)
    (mul_nonneg (exp_pos _).le (norm2C_nonneg _)) (exp_pos _).le).trans_eq ?_
  simp only [← Real.exp_add]
  congr 1
  ring

end QPeakRegular

private lemma qPeak_limit {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {D : ℕ → ℝ} {c : ℝ}
    (hD : Tendsto D atTop atTop) (hc : c < 0)
    (h : ∀ᶠ n in atTop, ‖f n‖ ≤ Real.exp (c * D n)) : Tendsto f atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_atBot.comp (hD.const_mul_atTop_of_neg hc)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h,ht.eventually (gt_mem_nhds hε)] with n hn ht'
  rw [dist_zero_right]
  exact hn.trans_lt ht'

/-- The three shift limits used in the finite grid. The first uses the full
amplitude scale, so any reference supremum bounded by a fixed multiple works. -/
theorem qPeak_shift
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {idx K m : ℕ} (hidx : idx < M_idx) (hm : m ≤ M_idx)
    {anc : AnchorArcData T deg M_idx ω idx false}
    {extZ : AnchorExtZData T deg M_idx ω idx false anc K}
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    Tendsto (fun n => Real.exp (2*T.x_off n ω) *
      norm2 (rePair (anc.Y_arc n (T.s_move n m (idx+1) ω)) - valleyCoord T ω n m (idx+1)))
      atTop (𝓝 0) ∧
    Tendsto (fun n => (qPeakScalar hω em n (ofReal2 (em.p₀_Q n))).re -
      Real.exp (2*T.x_off n ω) * (det2 (valleyE0 T ω n) (T.mainVec n m (idx+1) ω 0) /
        dot2 (valleyE0 T ω n) (T.mainVec n m (idx+1) ω 0))) atTop (𝓝 0) ∧
    Tendsto (fun n => qCovector hω em n (em.p₀_Q n) - qCovector hω em n 0) atTop (𝓝 (0,0)) := by
  have hr := qPeak_regular hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le hidx hm em
  refine ⟨qPeak_limit hω.D_top (by norm_num : (-79 : ℝ) < 0) ?_,
    qPeak_limit hω.D_top (by norm_num : (-88 : ℝ) < 0) ?_,
    qPeak_limit hω.D_top (by norm_num : (-88 : ℝ) < 0) (hr.mono fun _ h => h.covector_shift)⟩
  · filter_upwards [hr] with n h
    rw [Real.norm_of_nonneg (by unfold norm2; positivity)]
    exact h.position_shift
  · filter_upwards [hr] with n h
    rw [Real.norm_eq_abs]
    exact h.scalar_shift

end

end SmallParameterStandardMap.R22.Step6
