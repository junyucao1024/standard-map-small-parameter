/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Convergence.R22.Step6a3c3_ColumnCalculus
public import SmallParameterStandardMap.Convergence.R22.Step6a3d1_QPeakTools
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# R22 Step 6a3l. The spatial Hessian identity for a column

Let `A` and `Z` be the displacements from a corrected peak to the intermediate
date and to the valley. Their Jacobians have determinant one on the peak disk.
The transfer `G = DZ ∘ adj(DA)` therefore satisfies `G ∘ DA = DZ` pointwise.

Differentiating this identity in a fixed direction `q` gives both entries of
the spatial derivative of the transfer on the column frame. For the second
entry we use symmetry of the Hessians of `A` and `Z`. Finally the determinant
of the image of a *fixed* pair of vectors is constant as the peak point varies.
Its derivative relates the two entries without differentiating the frame.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

namespace ColumnHessian

local notation "V" => (ℂ × ℂ)
local notation "Lin" => ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))

variable {A Z : V → V} {G : V → Lin} {U : Set V} {p : V}

/-! ## The transfer on the open peak disk -/

/-- The adjugate is linear in dimension two, including at singular matrices. -/
private def adjLinear : Lin →ₗ[ℂ] Lin where
  toFun := clm2C_adj
  map_add' B C := by
    refine ContinuousLinearMap.ext fun w => Prod.ext ?_ ?_ <;>
      simp only [clm2C_adj_apply, add_apply, Prod.fst_add, Prod.snd_add] <;>
      ring
  map_smul' a B := by
    refine ContinuousLinearMap.ext fun w => Prod.ext ?_ ?_ <;>
      simp only [clm2C_adj_apply, RingHom.id_apply, smul_apply,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring

/-- The transfer is a function of the two spatial coordinates of the peak. -/
def transfer (A Z : V → V) (t : V) : Lin :=
  (fderiv ℂ Z t).comp (clm2C_adj (fderiv ℂ A t))

lemma transfer_differentiableOn (hu : IsOpen U)
    (ha : DifferentiableOn ℂ A U) (hz : DifferentiableOn ℂ Z U) :
    DifferentiableOn ℂ (transfer A Z) U := by
  let adj : Lin →L[ℂ] Lin := adjLinear.toContinuousLinearMap
  have hA := ColumnJet.diff_jac hu ha
  have hZ := ColumnJet.diff_jac hu hz
  exact hZ.clm_comp (adj.differentiable.comp_differentiableOn hA)

/-- At a determinant-one point the adjugate recovers the input direction
corresponding to any prescribed vector `D` at the intermediate date. -/
lemma pullback_apply {B : Lin} (hb : Step3.det2C (B (1, 0)) (B (0, 1)) = 1) (D : V) :
    B (clm2C_adj B D) = D := by
  rw [← ContinuousLinearMap.comp_apply, clm2C_comp_adj hb, ContinuousLinearMap.id_apply]

lemma transfer_comp
    (ha : Step3.det2C (fderiv ℂ A p (1, 0)) (fderiv ℂ A p (0, 1)) = 1) :
    (transfer A Z p).comp (fderiv ℂ A p) = fderiv ℂ Z p := by
  rw [transfer, ContinuousLinearMap.comp_assoc, clm2C_adj_comp ha,
    ContinuousLinearMap.comp_id]

private lemma det_apply {B : Lin} (hb : Step3.det2C (B (1, 0)) (B (0, 1)) = 1) (u v : V) :
    Step3.det2C (B u) (B v) = Step3.det2C u v := by
  rw [Step3.det2C_clm_apply, mul_comm (B (0, 1)).1]
  change Step3.det2C (B (1, 0)) (B (0, 1)) * Step3.det2C u v = _
  rw [hb, one_mul]

/-- The transfer preserves the determinant of every pair of input vectors. -/
lemma transfer_det
    (ha : Step3.det2C (fderiv ℂ A p (1, 0)) (fderiv ℂ A p (0, 1)) = 1)
    (hz : Step3.det2C (fderiv ℂ Z p (1, 0)) (fderiv ℂ Z p (0, 1)) = 1) (u v : V) :
    Step3.det2C (transfer A Z p u) (transfer A Z p v) = Step3.det2C u v :=
  (det_apply hz _ _).trans (det_apply (clm2C_adj_det_one ha) u v)

/-! ## Differentiating the spatial identities -/

/-- Symmetry needs a derivative on a neighborhood and a derivative of this
Jacobian at the center. Both follow from holomorphy on the open disk. -/
private lemma hessian_symm (hu : IsOpen U) (ha : DifferentiableOn ℂ A U)
    (hp : p ∈ U) (q w : V) :
    fderiv ℂ (fderiv ℂ A) p q w = fderiv ℂ (fderiv ℂ A) p w q := by
  have h₁ : ∀ᶠ t in 𝓝 p, HasFDerivAt A (fderiv ℂ A t) t :=
    eventually_of_mem (hu.mem_nhds hp) fun _ ht =>
      (ha.differentiableAt (hu.mem_nhds ht)).hasFDerivAt
  have h₂ := (ColumnJet.diff_jac hu ha).differentiableAt (hu.mem_nhds hp)
  exact second_derivative_symmetric_of_eventually h₁ h₂.hasFDerivAt q w

/-- Differentiate the composition of Jacobians, then evaluate the resulting
linear-map identity on the fixed vectors `q` and `w`, in this order. -/
lemma fderiv_chain (ha : DifferentiableAt ℂ (fderiv ℂ A) p)
    (hz : DifferentiableAt ℂ (fderiv ℂ Z) p) (hg : DifferentiableAt ℂ G p)
    (he : ∀ᶠ t in 𝓝 p, (G t).comp (fderiv ℂ A t) = fderiv ℂ Z t)
    (q w : V) :
    fderiv ℂ G p q (fderiv ℂ A p w) =
      fderiv ℂ (fderiv ℂ Z) p q w - G p (fderiv ℂ (fderiv ℂ A) p q w) := by
  have h := (hg.hasFDerivAt.clm_comp ha.hasFDerivAt).unique
    (hz.hasFDerivAt.congr_of_eventuallyEq he)
  have hqw := congrArg (fun H : V →L[ℂ] Lin => H q w) h
  change G p (fderiv ℂ (fderiv ℂ A) p q w) + fderiv ℂ G p q (fderiv ℂ A p w) =
    fderiv ℂ (fderiv ℂ Z) p q w at hqw
  exact eq_sub_of_add_eq' hqw

/-- With the arguments on the right interchanged, the formula matches the
order of spatial differentiation in the column jet. -/
lemma fderiv_transfer_apply (hu : IsOpen U) (hp : p ∈ U)
    (ha : DifferentiableOn ℂ A U) (hz : DifferentiableOn ℂ Z U)
    (hda : ∀ t ∈ U, Step3.det2C (fderiv ℂ A t (1, 0)) (fderiv ℂ A t (0, 1)) = 1)
    (q w : V) :
    fderiv ℂ (transfer A Z) p q (fderiv ℂ A p w) =
      fderiv ℂ (fderiv ℂ Z) p w q - transfer A Z p (fderiv ℂ (fderiv ℂ A) p w q) := by
  have he : ∀ᶠ t in 𝓝 p, (transfer A Z t).comp (fderiv ℂ A t) = fderiv ℂ Z t :=
    eventually_of_mem (hu.mem_nhds hp) fun t ht => transfer_comp (hda t ht)
  have h₁ := (ColumnJet.diff_jac hu ha).differentiableAt (hu.mem_nhds hp)
  have h₂ := (ColumnJet.diff_jac hu hz).differentiableAt (hu.mem_nhds hp)
  have h₃ := (transfer_differentiableOn hu ha hz).differentiableAt (hu.mem_nhds hp)
  rw [fderiv_chain h₁ h₂ h₃ he, hessian_symm hu hz hp q w, hessian_symm hu ha hp q w]

/-- The derivative of a linear-map field acting on a fixed vector. -/
private lemma hasFDerivAt_apply (hg : DifferentiableAt ℂ G p) (u : V) :
    HasFDerivAt (fun t => G t u) ((fderiv ℂ G p).flip u) p :=
  (ContinuousLinearMap.apply ℂ V u).hasFDerivAt.comp p hg.hasFDerivAt

/-- Apply the product rule to both coordinates of a determinant which is
constant in a neighborhood. The second term changes sign on swapping the pair. -/
lemma fderiv_det (hg : DifferentiableAt ℂ G p) (q Y D : V)
    (he : ∀ᶠ t in 𝓝 p, Step3.det2C (G t Y) (G t D) = Step3.det2C Y D) :
    Step3.det2C (G p Y) (fderiv ℂ G p q D) =
      Step3.det2C (G p D) (fderiv ℂ G p q Y) := by
  have hY := hasFDerivAt_apply hg Y
  have hD := hasFDerivAt_apply hg D
  have hdet := (hY.fst.mul hD.snd).sub (hY.snd.mul hD.fst)
  have hzero : HasFDerivAt (fun t => Step3.det2C (G t Y) (G t D)) 0 p :=
    (hasFDerivAt_const (𝕜 := ℂ) (Step3.det2C Y D) p).congr_of_eventuallyEq he
  have h := congrArg (fun H : V →L[ℂ] ℂ => H q) (hdet.unique hzero)
  change (G p Y).1 * (fderiv ℂ G p q D).2 + (G p D).2 * (fderiv ℂ G p q Y).1 -
    ((G p Y).2 * (fderiv ℂ G p q D).1 + (G p D).1 * (fderiv ℂ G p q Y).2) = 0 at h
  unfold Step3.det2C
  linear_combination h

/-! ## Evaluation on the two frame vectors -/

/-- The spatial identity at a single point. The direction `v` differentiates
the peak along the column. The direction `q` is obtained by pulling the
transverse vector `D` back to the peak. Only the value of the frame at `p`
enters the determinant computation. -/
theorem at_point (hu : IsOpen U) (hp : p ∈ U)
    (ha : DifferentiableOn ℂ A U) (hz : DifferentiableOn ℂ Z U)
    (hda : ∀ t ∈ U, Step3.det2C (fderiv ℂ A t (1, 0)) (fderiv ℂ A t (0, 1)) = 1)
    (hdz : ∀ t ∈ U, Step3.det2C (fderiv ℂ Z t (1, 0)) (fderiv ℂ Z t (0, 1)) = 1)
    {v Y X D N J M : V} {L : Lin}
    (hav : fderiv ℂ A p v = Y) (hzv : fderiv ℂ Z p v = X)
    (hL : L = (fderiv ℂ Z p).comp (clm2C_adj (fderiv ℂ A p)))
    (hN : N = L D)
    (hr : ∀ w, realPair w → realPair (fderiv ℂ A p w))
    (hD : realPair D) (hJ : realPair J)
    (hjets : ∀ q, fderiv ℂ A p q = D →
        J = fderiv ℂ (fderiv ℂ Z) p q q - L (fderiv ℂ (fderiv ℂ A) p q q) ∧
        M = fderiv ℂ (fderiv ℂ Z) p v q - L (fderiv ℂ (fderiv ℂ A) p v q)) :
    let q := clm2C_adj (fderiv ℂ A p) D
    let G := transfer A Z
    DifferentiableAt ℂ G p ∧ G p = L ∧ realPair q ∧ realPair J ∧
    fderiv ℂ G p q D = J ∧ fderiv ℂ G p q Y = M ∧
    Step3.det2C X J = Step3.det2C N M := by
  intro q G
  have hg : DifferentiableAt ℂ G p :=
    (transfer_differentiableOn hu ha hz).differentiableAt (hu.mem_nhds hp)
  have he : G p = L := hL.symm
  have hq : fderiv ℂ A p q = D := pullback_apply (hda p hp) D
  obtain ⟨hj, hm⟩ := hjets q hq
  have hchain (w : V) : fderiv ℂ G p q (fderiv ℂ A p w) =
      fderiv ℂ (fderiv ℂ Z) p w q - L (fderiv ℂ (fderiv ℂ A) p w q) := by
    rw [← he]
    exact fderiv_transfer_apply hu hp ha hz hda q w
  have h₁ : fderiv ℂ G p q D = J := by
    have e := hchain q
    rw [hq] at e
    exact e.trans hj.symm
  have h₂ : fderiv ℂ G p q Y = M := by
    have e := hchain v
    rw [hav] at e
    exact e.trans hm.symm
  refine ⟨hg, he, ColumnJet.real_adj hr hD, hJ, h₁, h₂, ?_⟩
  have hY : G p Y = X := by
    rw [← hav]
    change ((transfer A Z p).comp (fderiv ℂ A p)) v = X
    rw [transfer_comp (hda p hp), hzv]
  have hGD : G p D = N := by rw [he, hN]
  have hdet : ∀ᶠ t in 𝓝 p, Step3.det2C (G t Y) (G t D) = Step3.det2C Y D :=
    eventually_of_mem (hu.mem_nhds hp) fun t ht => transfer_det (hda t ht) (hdz t ht) Y D
  have hh := fderiv_det hg q Y D hdet
  rwa [hY, hGD, h₁, h₂] at hh

end ColumnHessian

/-! ## Corrected column samples -/

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx K m : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

/-- The sample lies in the domains of the frame and its second jet. Its
intermediate date belongs to the interval of the corrected peak chart. -/
private lemma column_sample_domains (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop,
      let s : ℂ := T.s_move n m (idx + 1) ω
      T.extQ_X n 0 (idx + 1) ω ∈ Finset.Icc (qFirst em n) (qLast em n) ∧
      s ∈ ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω)) ∧
      s ∈ ball (0 : ℂ) (Real.exp (deg.c_col * T.x_off n ω)) := by
  have hx := (goodOmega_x_off_top hω).1
  have hcol : ∀ᶠ n in atTop, (4 : ℝ) < Real.exp (deg.c_col * T.x_off n ω) :=
    (Real.tendsto_exp_atTop.comp (hx.const_mul_atTop deg.hccol_pos)).eventually
      (eventually_gt_atTop _)
  filter_upwards [em.hQ_exact rfl, anc.hmain_ev, hcol] with n he hmain hc
  obtain ⟨_, ha, _, _, _, _, _, _, _, _, _, _, hδ, hsm⟩ := he
  have hs := (hsm (T.s_move n m (idx + 1) ω)
    ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩).1
  refine ⟨ha, ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hs.trans_le (by linarith only [hmain.radius])
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hs.trans hc

/-- On the real slice the peak Jacobian carries real directions to real
directions, since entry matching identifies its matrix with a real matrix. -/
private lemma column_peak_jac_real
    {em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m} {n : ℕ}
    (d : QEntryDisk em n) {i : ℤ} (hi : i ∈ Finset.Icc (qFirst em n) (qLast em n))
    {p : ℝ × ℝ} (hp : ofReal2 p ∈ qBall (T.D_band n ω) 10) (w : ℂ × ℂ) (hw : realPair w) :
    realPair (fderiv ℂ (em.Φ_Q n i) (ofReal2 p) w) := by
  rw [← hw.coe, d.fd_mat _ hi _ hp, matAppComplex_ofReal2]
  exact realPair.ofReal _

/-- At each sufficiently late corrected peak, the derivative of the spatial
transfer on the two frame vectors is given by the diagonal and mixed column
jets. Preservation of area gives the determinant identity between them. -/
theorem column_hessian_identity (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hm : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m)
    (jet : ColumnJet anc) (hpeak : colPeakMatch em) :
    ∀ᶠ n in atTop,
      let s : ℂ := T.s_move n m (idx + 1) ω
      let p := ofReal2 (em.p₀_Q n)
      let A := em.Φ_Q n (T.extQ_X n 0 (idx + 1) ω)
      let Z := em.Φ_Q n 0
      let L := anc.T_az n s
      let q := clm2C_adj (fderiv ℂ A p) (anc.D_1 n s)
      let G := fun t => (fderiv ℂ Z t).comp (clm2C_adj (fderiv ℂ A t))
      DifferentiableAt ℂ G p ∧ G p = L ∧ realPair q ∧ realPair (jet.J n s) ∧
      fderiv ℂ G p q (anc.D_1 n s) = jet.J n s ∧
      fderiv ℂ G p q (deriv (anc.u_a n) s) =
        deriv (anc.N_vec n) s - L (deriv (anc.D_1 n) s) ∧
      Step3.det2C (deriv (anc.Z_in n) s) (jet.J n s) =
        Step3.det2C (anc.N_vec n s) (deriv (anc.N_vec n) s - L (deriv (anc.D_1 n) s)) := by
  filter_upwards [qPeak_disks hks_pos hks_lim hω hidx hm em, column_sample_domains hω em,
    jet.hmatch em hm1 hm hpeak, jet.hframe, jet.hmain] with n d hdom hmatch hframe hmain
  intro s p A Z L q G
  obtain ⟨hi, hs, hsc⟩ := hdom
  obtain ⟨hav, hzv, hl, hjets⟩ := hmatch
  obtain ⟨_, _, _, _, _, hreal, htransport⟩ := hframe
  have hD : realPair (anc.D_1 n s) := (hreal _ hs).2.2.1
  have hN : anc.N_vec n s = L (anc.D_1 n s) := (htransport s hs).2
  have hJ : realPair (jet.J n s) := hmain.2.2 _ hsc
  have hp : p ∈ qBall (T.D_band n ω) 10 :=
    qBall_exp (b := 190) (by linarith only [d.disk.large]) (by norm_num) d.p_small
  exact ColumnHessian.at_point (A := A) (Z := Z) (p := p) (v := ofReal2 (colPeakVel T ω idx n))
    (Y := deriv (anc.u_a n) s) (X := deriv (anc.Z_in n) s) (D := anc.D_1 n s)
    (N := anc.N_vec n s) (J := jet.J n s) (L := L)
    (M := deriv (anc.N_vec n) s - L (deriv (anc.D_1 n) s))
    isOpen_ball hp (d.disk.diff _ hi) (d.disk.diff _ d.hz)
    (fun _ ht => d.disk.det d.cons hi ht) (fun _ ht => d.disk.det d.cons d.hz ht)
    hav hzv hl hN (column_peak_jac_real d hi hp) hD hJ hjets

end SmallParameterStandardMap.R22.Step6
