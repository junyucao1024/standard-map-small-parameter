module

public import SmallParameterStandardMap.Convergence.R22.Step6a3d4_QOuterVector

@[expose] public section

/-!
# R22 Step 6a3d5. Transverse derivative on the short Q exterior

After changing base, both derivatives of the displaced line involve only the
short exterior disk. In the transverse direction the derivative of the change
of base cancels the matching adjugate by the determinant-one identity.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}

local notation "V" => (ℂ × ℂ)

namespace QPeakDisk

variable {orb : ℤ → Torus} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
  {D d : ℝ} {l r l' r' J a o o' : ℤ} {Φ Ψ : ℤ → V → V} {L : V → V}
  (s : QPeakDisk F k orb d l' r' o Ψ)

include s

lemma line_diff (ha : a ∈ Finset.Icc l' r') (he : o' ∈ Finset.Icc l' r')
    (hL : Differentiable ℂ L) :
    DifferentiableOn ℂ (qLinePush Ψ a o' L) (qBall d 10) :=
  qDiff_apply (differentiableOn_fderiv_apply_pair isOpen_ball (s.diff _ ha))
    (qDiff_adj isOpen_ball (s.diff _ he) (hL.comp_differentiableOn (s.diff _ he)))

lemma line_bound (hc : IsConsistentSectionOrbit F k orb H e)
    (ha : a ∈ Finset.Icc l' r') (he : o' ∈ Finset.Icc l' r')
    (hb : ∀ v, ‖v‖ ≤ 1 → ‖L v‖ ≤ Real.exp d) :
    ∀ z ∈ qBall d 11, ‖qLinePush Ψ a o' L z‖ ≤ Real.exp (26*d) := by
  intro z hz
  have hd := s.large
  have hline := hb _ (s.bound hc he z (qBall_mono (by linarith) (by norm_num) hz))
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul (s.deriv_bound hc ha hz)
    ((qAdj_bound _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (s.deriv_bound hc he hz) zero_le_two)
      hline (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans ?_
  calc _ ≤ Real.exp (12*d) * (Real.exp d * Real.exp (12*d) * Real.exp d) := by
          gcongr
          linarith [Real.add_one_le_exp d]
       _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma line_det_bound (hc : IsConsistentSectionOrbit F k orb H e)
    (ha : a ∈ Finset.Icc l' r') (he : o' ∈ Finset.Icc l' r')
    (hL : Differentiable ℂ L) (hb : ∀ v, ‖v‖ ≤ 1 → ‖L v‖ ≤ Real.exp d)
    {p : V} (hp : p ∈ qBall d 12) {w : V} (hw : ‖w‖ ≤ Real.exp (5*d)) :
    ‖Step3.det2C (qLinePush Ψ a o' L p) (fderiv ℂ (qLinePush Ψ a o' L) p
      (clm2C_adj (fderiv ℂ (Ψ a) p) w))‖ ≤ Real.exp (95*d) := by
  let f := qLinePush Ψ a o' L
  let v := clm2C_adj (fderiv ℂ (Ψ a) p) w
  have hd := s.large
  have hd0 : 0 ≤ d := by linarith
  have htwo : 2 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have hp' := qBall_mono hd0 (by norm_num : (11 : ℝ) ≤ 12) hp
  have hfb := s.line_bound hc ha he hb
  have hdf : ‖fderiv ℂ f p‖ ≤ Real.exp (39*d) := by
    have h := qBall_deriv hd
      ((s.line_diff ha he hL).mono (qBall_mono hd0 (by norm_num : (10 : ℝ) ≤ 11)))
      hfb (p := p) (by norm_num; exact hp)
    norm_num at h
    exact h
  have hv : ‖v‖ ≤ Real.exp (18*d) := by
    refine (qAdj_bound _ _).trans ?_
    calc _ ≤ Real.exp d * Real.exp (12*d) * Real.exp (5*d) :=
            mul_le_mul (mul_le_mul htwo (s.deriv_bound hc ha hp') (norm_nonneg _) (exp_pos _).le)
              hw (norm_nonneg _) (by positivity)
         _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hfv := ((fderiv ℂ f p).le_opNorm v).trans (mul_le_mul hdf hv (norm_nonneg _) (exp_pos _).le)
  refine (Step3.norm_det2C_le (f p) (fderiv ℂ f p v)).trans ?_
  refine (mul_le_mul
    ((qBall_norm2C _).trans (mul_le_mul htwo (hfb p hp') (norm_nonneg _) (exp_pos _).le))
    ((qBall_norm2C _).trans (mul_le_mul htwo hfv (norm_nonneg _) (exp_pos _).le))
    (norm2C_nonneg _) (by positivity)).trans ?_
  simp only [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Pull the short-disk bound back to peak coordinates. -/
lemma outer_bound (h : QPeakDisk F k orb D l r J Φ)
    (hc : IsConsistentSectionOrbit F k orb H e) (hd : d ≤ D) (ho : o ∈ Finset.Icc l r)
    (ha : a ∈ Finset.Icc l r) (ha' : a ∈ Finset.Icc l' r')
    (he : o' ∈ Finset.Icc l r) (he' : o' ∈ Finset.Icc l' r')
    (hL : Differentiable ℂ L) (hb : ∀ v, ‖v‖ ≤ 1 → ‖L v‖ ≤ Real.exp d)
    {p : V} (hp : p ∈ qBall D 40) {w : V} (hw : ‖w‖ ≤ Real.exp (5*d)) :
    DifferentiableAt ℂ (qLinePush Φ a o' L) p ∧
    ‖Step3.det2C (qLinePush Φ a o' L p) (fderiv ℂ (qLinePush Φ a o' L) p
      (clm2C_adj (fderiv ℂ (Φ a) p) w))‖ ≤ Real.exp (95*d) := by
  have hu := h.map_outer hc hd ho hp
  have heq : qLinePush Φ a o' L =ᶠ[𝓝 p] qLinePush Ψ a o' L ∘ Φ o :=
    eventually_of_mem (isOpen_ball.mem_nhds hp) fun _ hy =>
      h.rebase_line s hc hd ho ha ha' he he' L hy
  have h₁ := (h.diff _ ho).differentiableAt (isOpen_ball.mem_nhds
    (qBall_mono (by linarith [h.large]) (by norm_num) hp))
  have h₂ := (s.line_diff ha' he' hL).differentiableAt (isOpen_ball.mem_nhds
    (qBall_mono (by linarith [s.large]) (by norm_num) hu))
  refine ⟨(h₂.comp p h₁).congr_of_eventuallyEq heq,?_⟩
  rw [heq.eq_of_nhds, heq.fderiv_eq, fderiv_comp p h₂ h₁,
    ContinuousLinearMap.comp_apply, h.rebase_adj s hc hd ho ha ha' hp, Function.comp_apply]
  exact s.line_det_bound hc ha' he' hL hb hu hw

end QPeakDisk

variable {D_plus D_minus ℓ : ℝ} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx K m : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

private lemma qOuter_line_bound {em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) {n : ℕ} (h : QEntryDisk em n)
    {A d : ℝ} (hA : 1 ≤ A) (hAd : 2*A ≤ d)
    (hL : ∀ v, ‖mainFormC hω false m (idx+1) n v‖ ≤ A * norm2C v) :
    ∀ z, ‖z‖ ≤ 1 → ‖mainLineC hω false m (idx+1) n z‖ ≤ Real.exp d := by
  intro z hz
  let o := T.extQ_x n m (idx+1) ω
  let v := T.mainVec n m (idx+1) ω o
  have hv : norm2 v = 1 := (h.cons.2 o).2.2.2.2.1
  have hr : norm2 (rot90 v) = 1 := by simpa [norm2,normSq2,rot90,add_comm] using hv
  have hd := (qBall_norm2C z).trans (mul_le_mul_of_nonneg_left hz zero_le_two)
  change ‖ofReal2 v + mainFormC hω false m (idx+1) n z • ofReal2 (rot90 v)‖ ≤ _
  refine (Step2.norm_le_norm2C _).trans ((norm2C_add_le _ _).trans ?_)
  rw [norm2C_smul, norm2C_ofReal2, norm2C_ofReal2, hv, hr, mul_one]
  have hf := (hL z).trans (mul_le_mul_of_nonneg_left hd (by linarith only [hA]))
  linarith only [hf, hAd, Real.add_one_le_exp d]

/-- The short exterior contribution at the corrected sample. The bound applies
to the transverse tangent obtained by pulling the column vector back to the peak. -/
theorem qOuter_bound (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hm : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop,
      let p := ofReal2 (em.p₀_Q n)
      let a := T.extQ_X n 0 (idx+1) ω
      let s := T.s_move n m (idx+1) ω
      let q := clm2C_adj (fderiv ℂ (em.Φ_Q n a) p) (anc.D_1 n s)
      DifferentiableAt ℂ (qOuterVec hω em n) p ∧
        ‖Step3.det2C (qOuterVec hω em n p) (fderiv ℂ (qOuterVec hω em n) p q)‖ ≤
          Real.exp (0.95 * T.x_off n ω) := by
  obtain ⟨A,hA,hL⟩ := mainForm_bounds hω false hm (show idx+1 ≤ M_idx from hidx)
  obtain ⟨_,_,hshort⟩ := col_shortOuter_and_peak_perturbation T hω hm (show idx+1 ≤ M_idx from hidx)
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  have ht := (goodOmega_x_off_top hω).1
  have htop := Real.tendsto_exp_atTop.comp (ht.const_mul_atTop deg.hccol_pos)
  filter_upwards [qPeak_disks hks_pos hks_lim hω hidx hm em, hL, hshort, anc.hmain_ev,
    eventually_ge_atTop n₀, ht.eventually (eventually_ge_atTop 400),
    ht.eventually (eventually_ge_atTop (200*A)), htop.eventually (eventually_ge_atTop 4)]
    with n h hform hs hanc hn hx hax hball
  intro p a s q
  let x := T.x_off n ω
  let d := x / 100
  let o := T.extQ_x n 0 (idx+1) ω
  let o' := T.extQ_x n m (idx+1) ω
  let a' := T.extQ_X n m (idx+1) ω
  let l := min (min o o') (min a a')
  let r := max (max o o') (max a a')
  have hD := h.disk.large
  have hd : 4 ≤ d := by unfold d x; linarith only [hx]
  have hAd : 2*A ≤ d := by unfold d x; linarith only [hax]
  have hdD : d ≤ T.D_band n ω := by
    have ht' := hlaw n hn
    unfold d x
    linarith only [ht'.edge_upper, ht'.width.trans (min_le_right _ _), hD]
  have hw : ‖anc.D_1 n s‖ ≤ Real.exp (5*d) := by
    have hD1 := hanc.column_bound
    have hparams := hanc.sample
    have hm' : (s : ℂ) ∈ closedBall (0 : ℂ) (Real.exp (deg.c_col*x)) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (hparams m hm1 hm).1.trans hball
    refine (Step2.norm_le_norm2C _).trans (((hD1 _ hm').1).trans (exp_le_exp.mpr ?_))
    unfold d x
    linarith only [hx]
  obtain ⟨_,ha,_,ho,he,_,ho',he',ha',_,_,_,_,hout⟩ := hs
  obtain ⟨hrad,Ψ,_,hid,hreg,hstep,_⟩ := hout
  let U := {z : V | ‖z.1‖^2 + ‖z.2‖^2 <
    (Real.exp (-(x ^ (9/10 : ℝ))) / Real.exp (3*d))^2}
  have hsub : qBall d 10 ⊆ U := by
    intro z hz
    have hnorm := (qBall_norm2C z).trans_lt (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz)
      (by norm_num : (0 : ℝ) < 2))
    have hgap := qBall_gap (a := 9) hd
    rw [show (9 : ℝ) + 1 = 10 by norm_num] at hgap
    have hrad' : Real.exp (-9*d) ≤ Real.exp (-4*d) := exp_le_exp.mpr (by linarith only [hd])
    have hsq := pow_lt_pow_left₀ (hnorm.trans_le (hgap.trans (hrad'.trans hrad)))
      (norm2C_nonneg z) (by decide : 2 ≠ 0)
    rwa [norm2C_sq] at hsq
  have hs' : QPeakDisk F (ks (T.sub n)) (T.mainOrb n m (idx+1) ω) d l r o Ψ :=
    ⟨hd,ho',fun z hz => hid z (hsub hz),fun i hi => (hreg i hi).1,
      fun i hi => (hreg i hi).2.1.mono hsub,
      fun i hi u hu => (hreg i hi).2.2.1 u.1 u.2 (hsub hu),
      fun i hi hj z hz => hstep i hi hj z (hsub hz), h.disk.step_det⟩
  have hp : p ∈ qBall (T.D_band n ω) 40 :=
    qBall_exp (by linarith only [hD]) (by norm_num : (40 : ℝ) < 190) h.p_small
  rw [show (0.95 : ℝ) * T.x_off n ω = 95*d by unfold d x; ring]
  exact hs'.outer_bound h.disk h.cons hdD ho ha ha' he he'
    (differentiable_mainLineC hω false m (idx+1) n)
    (qOuter_line_bound hω h hA hAd hform.2) hp hw

end

end SmallParameterStandardMap.R22.Step6
