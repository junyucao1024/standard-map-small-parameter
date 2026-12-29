module

public import SmallParameterStandardMap.Convergence.R22.Step6a3c4_AnchorRegular
public import SmallParameterStandardMap.Convergence.R22.Step6a3c6_AnchorPeakChain

@[expose] public section

/-!
# R22 Step 6a3c. The holomorphic column jet

The diagonal jet on the column disk is a difference of two peak Hessians.
The transfer identity on the larger anchor disk gives its mixed counterpart
by differentiation. Common translations identify the derivatives of the
two spatial families at each corrected sample.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}

namespace ColumnJet

open Real

local notation "V" => ℂ × ℂ
local notation "Lin" => (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)

variable {n : ℕ} {M₀ C₁ : ℝ}

private lemma det_pull {B : Lin} {u v : V}
    (hB : Step3.det2C (B (1,0)) (B (0,1)) = 1) (hu : Step3.det2C (B u) (B v) = 1) :
    Step3.det2C u v = 1 := by
  rw [Step3.det2C_clm_apply,mul_comm (B (0,1)).1,← Step3.det2C,hB,one_mul] at hu
  exact hu

private lemma complement_regular {Y D : ℂ → V} {R r₀ : ℝ} {U : ℂ → ℂ} {q : ℕ}
    (hr : 0 < r₀) (hu : DifferentiableOn ℂ U (openBox 4 r₀))
    (hur : ∀ t : ℝ, |t| < 4 + r₀ → (U t).im = 0)
    (hy : DifferentiableOn ℂ Y (ball 0 R))
    (hyr : ∀ t : ℝ, (t : ℂ) ∈ ball 0 R → realPair (Y t))
    (hd : ∀ t ∈ ball (0 : ℂ) R, D t = eucCompC (Y t) + taylorPolyZero U q t • Y t)
    (hdet : ∀ t ∈ ball (0 : ℂ) R, Step3.det2C (D t) (Y t) = 1) :
    DifferentiableOn ℂ D (ball 0 R) ∧ ∀ t : ℝ, (t : ℂ) ∈ ball 0 R → realPair (D t) := by
  let B := ∑ i ∈ Finset.range (q+1), ‖iteratedDslope U i 0‖
  have hb (k) (hk : k ≤ q) : ‖iteratedDslope U k 0‖ ≤ B :=
    Finset.single_le_sum (f := fun i => ‖iteratedDslope U i 0‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  obtain ⟨hpol,hpolr,_⟩ := taylorPolyZero_real_and_bound (by norm_num : (0:ℝ) < 4) hr
    ((norm_nonneg _).trans (hb 0 (Nat.zero_le _))) hu hur hb
  have hn (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : (Y t).1^2 + (Y t).2^2 ≠ 0 := by
    intro he
    have he' : eucCompC (Y t) = 0 := by simp [eucCompC,he]
    have hh := hdet t ht
    rw [hd t ht,he',zero_add,Step3.det2C_smul_left,Step3.det2C_self,mul_zero] at hh
    exact zero_ne_one hh
  have hden := (hy.fst.pow 2).add (hy.snd.pow 2)
  have hcomp : DifferentiableOn ℂ (fun t => eucCompC (Y t)) (ball 0 R) :=
    (hy.snd.div hden hn).prodMk (hy.fst.neg.div hden hn)
  refine ⟨(hcomp.add (hpol.differentiableOn.smul hy)).congr hd,?_⟩
  intro t ht
  rw [hd t ht,← (hyr t ht).coe,eucCompC_ofReal2]
  simp [realPair,ofReal2,hpolr t]

private lemma frame_ev (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx false)
    (hR : ∀ᶠ n in atTop, LiftRules F (ks (T.sub n)) M₀ C₁) :
    ∀ᶠ n in atTop,
      let Ω := ball (0 : ℂ) (exp (deg.c_disk * T.x_off n ω))
      DifferentiableOn ℂ (anc.u_a n) Ω ∧ DifferentiableOn ℂ (anc.Z_in n) Ω ∧
      DifferentiableOn ℂ (anc.D_1 n) Ω ∧ DifferentiableOn ℂ (anc.N_vec n) Ω ∧
      DifferentiableOn ℂ (anc.T_az n) Ω ∧
      (∀ t : ℝ, (t : ℂ) ∈ Ω →
        realPair (anc.u_a n t) ∧ realPair (anc.Z_in n t) ∧
        realPair (anc.D_1 n t) ∧ realPair (anc.N_vec n t) ∧
        ∀ w, realPair w → realPair (anc.T_az n t w)) ∧
      (∀ t ∈ Ω, Step3.det2C (anc.D_1 n t) (deriv (anc.u_a n) t) = 1 ∧
        anc.N_vec n t = anc.T_az n t (anc.D_1 n t)) := by
  filter_upwards [peak_disks hω deg hidx,PeakDisk.onAxis_ev hω hidx anc hR,
    anchor_N_Z_regular T hω deg hidx anc,anc.hmain_ev] with n hd hax hzn hmain
  obtain ⟨d⟩ := hd
  have h := hax d
  have hU := hmain.shear_diff
  have hUr := hmain.shear_real
  have hf := hmain.transfer
  obtain ⟨_,_,_,_,_,_,_,hΦ,_⟩ := d.data
  let Ω := ball (0 : ℂ) (exp (deg.c_disk * T.x_off n ω))
  let a := T.extQ_X n 0 (idx+1) ω
  let p := fun t : ℂ => t • ofReal2 (colPeakVel T ω idx n)
  have ha : a ∈ Icc (min a 0) (max a 0) := ⟨min_le_left _ _,le_max_left _ _⟩
  have h0 : 0 ∈ Icc (min a 0) (max a 0) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hm : MapsTo p Ω (ball 0 d.r) := fun _ ht => d.mem ht
  have hp : DifferentiableOn ℂ p Ω := differentiableOn_id.smul_const _
  have hpr (t : ℝ) : realPair (p t) := by simp [p,realPair,ofReal2]
  have hA := hΦ.diff a ha
  have hZ := hΦ.diff 0 h0
  have hu : DifferentiableOn ℂ (anc.u_a n) Ω :=
    (hA.comp hp hm).congr fun t ht => (h t ht).1
  have hur (t : ℝ) (ht : (t:ℂ) ∈ Ω) : realPair (anc.u_a n t) := by
    rw [(h t ht).1]
    exact hΦ.real _ ha _ (hm ht) (hpr t)
  have hd (t : ℂ) (ht : t ∈ Ω) : Step3.det2C (anc.D_1 n t) (deriv (anc.u_a n) t) = 1 := by
    obtain ⟨hN,hY,_,hdet,hdet',_⟩ := hf t ht
    exact det_pull hdet (by rw [← hN,hY]; exact hdet')
  obtain ⟨hD,hDr⟩ := complement_regular anc.hr₀_pos hU hUr (hu.deriv isOpen_ball)
    (fun t ht => deriv_pair_im_zero_of_real hu (fun s hs => hur s (by simpa [Ω,mem_ball] using hs))
      (by simpa [Ω,mem_ball] using ht)) (fun t ht => (hf t ht).2.2.1) hd
  have hL : DifferentiableOn ℂ (anc.T_az n) Ω :=
    (((diff_jac hΦ.op hZ).comp hp hm).clm_comp
      (diff_adj ((diff_jac hΦ.op hA).comp hp hm))).congr fun t ht => (h t ht).2.2.1
  refine ⟨hu,hzn.1,hD,hzn.2.1,hL,?_,fun t ht => ⟨hd t ht,(hf t ht).1⟩⟩
  intro t ht
  obtain ⟨hz,hn⟩ := hzn.2.2 t ht
  refine ⟨hur t ht,hz,hDr t ht,hn,?_⟩
  intro w hw
  rw [(h t ht).2.2.1,ContinuousLinearMap.comp_apply]
  exact jac_real hΦ.op hZ (hΦ.real _ h0) (hm ht) (hpr t) _
    (real_adj (jac_real hΦ.op hA (hΦ.real _ ha) (hm ht) (hpr t)) hw)


private def jet (anc : AnchorArcData T deg M_idx ω idx false) (n : ℕ) : ℂ → V :=
  if hd : Nonempty (PeakDisk T deg M_idx ω idx n) then
    let d := Classical.choice hd
    fun t => diagonal (d.Φ (T.extQ_X n 0 (idx+1) ω)) (d.Φ 0)
      (t • ofReal2 (colPeakVel T ω idx n)) (anc.T_az n t) (anc.D_1 n t)
  else fun _ => 0

private lemma jet_ev (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx false)
    (hR : ∀ᶠ n in atTop, LiftRules F (ks (T.sub n)) M₀ C₁) :
    ∀ᶠ n in atTop,
      let x := T.x_off n ω
      let Ω := ball (0 : ℂ) (exp (deg.c_col * x))
      DifferentiableOn ℂ (jet anc n) Ω ∧
      (∀ t ∈ Ω, norm2C (jet anc n t) ≤ exp (704 * x)) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Ω → realPair (jet anc n t)) := by
  filter_upwards [peak_disks hω deg hidx,PeakDisk.onAxis_ev hω hidx anc hR,
    frame_ev hω hidx anc hR,anc.hmain_ev] with n hd hax hf hmain
  let d := Classical.choice hd
  have h := hax d
  obtain ⟨hx,hg,_,_,_,hr,hp₄,hΦ,hb,_⟩ := d.data
  have hD := hmain.column_bound
  obtain ⟨_,_,hd',_,hL,hreal,_⟩ := hf
  let x := T.x_off n ω
  let a := T.extQ_X n 0 (idx+1) ω
  let Ω := ball (0 : ℂ) (exp (deg.c_col * x))
  let p := fun t : ℂ => t • ofReal2 (colPeakVel T ω idx n)
  have ha : a ∈ Icc (min a 0) (max a 0) := ⟨min_le_left _ _,le_max_left _ _⟩
  have h0 : 0 ∈ Icc (min a 0) (max a 0) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hsub : Ω ⊆ ball (0 : ℂ) (exp (deg.c_disk*x)) := ball_subset_ball
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right deg.hccol_lt_c.le (by linarith)))
  have hm : MapsTo p Ω (ball 0 d.r) := fun _ ht => d.mem (hsub ht)
  have hp : DifferentiableOn ℂ p Ω := differentiableOn_id.smul_const _
  have hbd (i) (hi : i ∈ Icc (min a 0) (max a 0)) (z) (hz : z ∈ ball 0 d.r) :
      norm2C (d.Φ i z) ≤ 1 := ((hb i hi).2 z hz).trans (exp_le_one_iff.mpr (by linarith))
  have hA := hΦ.diff _ ha
  have hZ := hΦ.diff _ h0
  simp only [jet,dite_eq_left hd]
  refine ⟨diagonal_diff hΦ.op hA hZ hp hm (hL.mono hsub) (hd'.mono hsub),?_,?_⟩
  · intro t ht
    exact diagonal_bound hx hr hA hZ (hbd _ ha) (hbd _ h0) (hp₄ _ (hsub ht))
      (h t (hsub ht)).2.2.1 (hD t (ball_subset_closedBall ht)).1
  · intro t ht
    obtain ⟨_,_,hDr,_,hLr⟩ := hreal t (hsub ht)
    exact diagonal_real hΦ.op hA hZ (hΦ.real _ ha) (hΦ.real _ h0) (hm ht)
      (by simp [realPair,ofReal2]) hLr hDr


end ColumnJet

open ColumnJet

/-- The column jet at all sufficiently late levels. The sample statement
uses only the identification of the two peak lifts and the entry data. -/
theorem build_column_jet
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hidx : idx < M_idx) (anc : AnchorArcData T deg M_idx ω idx false) :
    Nonempty (ColumnJet anc) := by
  obtain ⟨M₀,C₁,hr⟩ := eventually_liftRules F hSplit hC hks_pos hks_lim hDp hDm
  have hR := T.strictMono_sub.tendsto_atTop.eventually hr
  have hf := frame_ev hω hidx anc hR
  refine ⟨jet anc,jet_ev hω hidx anc hR,hf,?_⟩
  intro K extZ m em _ hm hpeak
  filter_upwards [peak_disks hω deg hidx,PeakDisk.onAxis_ev hω hidx anc hR,
    peak_match_ev hω hidx hm em hpeak hR,hf] with n hd hax hmatch hframe
  let d := Classical.choice hd
  let s : ℂ := T.s_move n m (idx+1) ω
  let a := T.extQ_X n 0 (idx+1) ω
  let v := ofReal2 (colPeakVel T ω idx n)
  let p := fun t : ℂ => t • v
  let Ω := ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω))
  have h := hax d
  have hs : s ∈ Ω := hmatch.1
  have hs' := isOpen_ball.mem_nhds hs
  have ht := d.mem hs
  have hv : HasDerivAt p v s := by simpa [p] using (hasDerivAt_id s).smul_const v
  have ha : a ∈ Icc (min a 0) (max a 0) := ⟨min_le_left _ _,le_max_left _ _⟩
  have h0 : 0 ∈ Icc (min a 0) (max a 0) := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨_,_,_,_,_,_,_,hΦ,_⟩ := d.data
  obtain ⟨_,_,hD,_,hL,_,hN⟩ := hframe
  have hA := hΦ.diff _ ha
  have hZ := hΦ.diff _ h0
  have hu := ((hA.differentiableAt (hΦ.op.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt s hv)
    |>.congr_of_eventuallyEq (f₁ := anc.u_a n) (eventually_of_mem hs' fun t ht => (h t ht).1)
  have hz := ((hZ.differentiableAt (hΦ.op.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt s hv)
    |>.congr_of_eventuallyEq (f₁ := anc.Z_in n) (eventually_of_mem hs' fun t ht => (h t ht).2.1)
  obtain ⟨hfa,hha⟩ := hmatch.2 d _ ha
  obtain ⟨hfz,hhz⟩ := hmatch.2 d _ h0
  dsimp only
  rw [← hfa,← hfz,← hha,← hhz]
  refine ⟨hu.deriv.symm,hz.deriv.symm,(h s hs).2.2.1,?_⟩
  intro q hq
  have hadj := clm2C_adj_comp (h s hs).2.2.2
  have hq' : clm2C_adj (fderiv ℂ (d.Φ a) (p s)) (anc.D_1 n s) = q := by
    rw [← hq,← ContinuousLinearMap.comp_apply,hadj,ContinuousLinearMap.id_apply]
  constructor
  · simp only [jet,dite_eq_left hd,ColumnJet.diagonal]
    change fderiv ℂ (fderiv ℂ (d.Φ 0)) (p s) _ _ - anc.T_az n s
      (fderiv ℂ (fderiv ℂ (d.Φ a)) (p s) _ _) = _
    rw [hq']
  · refine mixed hΦ.op hA hZ hv ht (hL.differentiableAt hs') (hD.differentiableAt hs')
      (eventually_of_mem hs' fun t ht => (hN t ht).2) ?_ hq
    filter_upwards [hs'] with t ht
    rw [(h t ht).2.2.1,ContinuousLinearMap.comp_assoc,clm2C_adj_comp (h t ht).2.2.2,
      ContinuousLinearMap.comp_id]

end

end SmallParameterStandardMap.R22.Step6
