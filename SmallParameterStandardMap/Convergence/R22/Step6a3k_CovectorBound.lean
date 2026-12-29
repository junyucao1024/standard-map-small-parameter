/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Convergence.R22.Step6b1_GridInputs
public import SmallParameterStandardMap.Convergence.R22.Step5a2a_CurvedArrayBase

@[expose] public section

/-! # R22. Bound for the corrected covector at a grid entry

The row and column scalar derivatives are controlled by Cauchy's estimate
on the growing disks. For the column, a fixed-radius Cauchy estimate also
gives convergence of its tangent to the second coordinate vector.

The sparse comparison controls the row component of the corrected
covector. Multiplying this comparison by the row speed factor transfers it
to the actual row tangent, which converges to the first coordinate vector.
The two directional bounds then control the full covector norm.
-/

set_option autoImplicit false

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Filter
open SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped Topology

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}

namespace CovectorBounds

section Cauchy

/-- Every sample is at distance at most four from the origin. Use a circle
about the sample whose radius fits in the given disk. -/
private lemma cauchy {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {R r B t : ℝ} (ht : |t| ≤ 4) (hr : 0 < r) (hgap : 4 + r < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hb : ∀ w ∈ closedBall (0 : ℂ) (4 + r), ‖f w‖ ≤ B) :
    ‖deriv f (t : ℂ)‖ ≤ B / r := by
  have hsub : closedBall (t : ℂ) r ⊆ closedBall (0 : ℂ) (4 + r) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hw
    calc
      ‖w‖ = ‖(t : ℂ) + (w - t)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(t : ℂ)‖ + ‖w - t‖ := norm_add_le _ _
      _ ≤ 4 + r := by rw [Complex.norm_real, Real.norm_eq_abs]; exact add_le_add ht hw
  rw [← Complex.cderiv_eq_deriv isOpen_ball hf hr (hsub.trans (closedBall_subset_ball hgap))]
  exact Complex.norm_cderiv_le hr fun w hw => hb w (hsub (sphere_subset_closedBall hw))

/-- The scalar derivative pays one inverse factor of the disk radius. -/
private lemma scalar_deriv {A : ℂ → ℂ} {R G t : ℝ}
    (ht : |t| ≤ 4) (hR : 5 ≤ R / 2)
    (hd : DifferentiableOn ℂ A (ball 0 R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ 2 * G) :
    |(deriv A (t : ℂ)).re| ≤ 2 * (G / (R / 2)) := by
  have hgap : 4 + R / 2 < R := by linarith
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← mul_div_assoc]
  exact cauchy ht (by linarith) hgap hd fun w hw => hb w (closedBall_subset_ball hgap hw)

/-- At a moving sample, subtract the constant and linear parts of the
column before applying the radius-one estimate. -/
private lemma column_deriv {Y : ℂ → ℂ × ℂ} {u : ℂ × ℂ} {R ε s : ℝ}
    (hs : |s| ≤ 4) (hR : 5 ≤ R / 2) (hε : 0 ≤ ε)
    (hY : DifferentiableOn ℂ Y (ball 0 R))
    (hlin : ∀ w ∈ closedBall (0 : ℂ) (R / 2),
      ‖(Y w).1 - u.1‖ ≤ ε * ‖w‖ ∧ ‖(Y w).2 - u.2 - w‖ ≤ ε * ‖w‖) :
    ‖deriv Y (s : ℂ) - (0, 1)‖ ≤ 5 * ε := by
  let f : ℂ → ℂ × ℂ := fun w => Y w - u - w • (0, 1)
  have hf : DifferentiableOn ℂ f (ball 0 R) :=
    (hY.fun_sub (differentiableOn_const u)).fun_sub
      (differentiableOn_id.fun_smul (differentiableOn_const _))
  have hb : ∀ w ∈ closedBall (0 : ℂ) (4 + 1), ‖f w‖ ≤ 5 * ε := by
    intro w hw
    have hw' : ‖w‖ ≤ 5 := (mem_closedBall_zero_iff.mp hw).trans (by norm_num)
    obtain ⟨h₁, h₂⟩ := hlin w (mem_closedBall_zero_iff.mpr (hw'.trans hR))
    have hεw : ε * ‖w‖ ≤ 5 * ε :=
      (mul_le_mul_of_nonneg_left hw' hε).trans_eq (mul_comm _ _)
    rw [Prod.norm_def]
    simpa [f] using max_le (h₁.trans hεw) (h₂.trans hεw)
  have hsR : (s : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hlinear : HasDerivAt (fun w : ℂ => w • ((0, 1) : ℂ × ℂ)) (0, 1) (s : ℂ) := by
    simpa using (hasDerivAt_id (s : ℂ)).smul_const ((0, 1) : ℂ × ℂ)
  have hdf : deriv f (s : ℂ) = deriv Y (s : ℂ) - (0, 1) :=
    (((hY.differentiableAt (isOpen_ball.mem_nhds hsR)).hasDerivAt.sub_const u).sub
      hlinear).deriv
  have h := cauchy hs zero_lt_one (by linarith) hf hb
  rwa [hdf, div_one] at h

end Cauchy

variable {D_exc : Set ℝ} {M_idx i j : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}

/-- Collect the Cauchy estimates for both scalar functions, the column
tangent estimate, and the exact row tangent at the same grid entry. -/
private lemma samples (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : i < M_idx) (hj : j < M_idx)
    (P : AnchorArcData T deg M_idx ω i true) (Q : AnchorArcData T deg M_idx ω j false) :
    ∀ᶠ n in atTop,
      let x := T.x_off n ω
      let g := Real.exp (2 * x) / (Real.exp (deg.c_disk * x) / 2)
      let t := T.t_move n (i+1) (j+1) ω
      let s := T.s_move n (i+1) (j+1) ω
      rePair (deriv (P.Y_arc n) t) =
        valleyAlpha T ω n (i+1) (j+1) • valleyV T ω n (i+1) (j+1) ∧
      |(deriv (P.A_fn n) t).re| ≤ 2 * g ∧
      |(deriv (Q.A_fn n) s).re| ≤ 2 * g ∧
      ‖deriv (Q.Y_arc n) s - (0, 1)‖ ≤ 5 * Real.exp (-(55 / 10000 : ℝ) * x) := by
  have hx := (goodOmega_x_off_top hω).1
  have htop := Real.tendsto_exp_atTop.comp (hx.const_mul_atTop deg.hc_pos)
  filter_upwards [P.hmain_ev, Q.hmain_ev, htop.eventually_ge_atTop 10] with n hP hQ hR
  have hdP := hP.scalar_diff
  have hbP := hP.scalar_bound
  have hsP := hP.sample
  have hdQ := hQ.scalar_diff
  have hbQ := hQ.scalar_bound
  have hY := hQ.arc_diff
  have hlin := hQ.arc_close
  have hsQ := hQ.sample
  obtain ⟨ht, _, hspeed, _⟩ := hsP (j+1) (Nat.succ_pos _) hj
  have hs : |T.s_move n (i+1) (j+1) ω| ≤ 4 := (hsQ (i+1) (Nat.succ_pos _) hi).1
  have hr : 5 ≤ Real.exp (deg.c_disk * T.x_off n ω) / 2 := by
    change 10 ≤ Real.exp (deg.c_disk * T.x_off n ω) at hR
    linarith
  refine ⟨hspeed, scalar_deriv ht hr hdP hbP, scalar_deriv hs hr hdQ hbQ, ?_⟩
  apply column_deriv (u := ofReal2 (valleyCoord T ω n 0 (j+1))) hs hr (Real.exp_pos _).le hY
  intro w hw
  simpa [ofReal2] using hlin w hw

/-- The second tangent limit follows directly from the Cauchy estimate
for the deviation from the coordinate direction. -/
private lemma column_limit {z : ℕ → ℂ × ℂ} {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hz : ∀ᶠ n in atTop, ‖z n - (0, 1)‖ ≤ 5 * Real.exp (-(55 / 10000 : ℝ) * x n)) :
    Tendsto (fun n => rePair (z n)) atTop (𝓝 (0, 1)) := by
  have herr : Tendsto (fun n => 5 * Real.exp (-(55 / 10000 : ℝ) * x n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (hx.const_mul_atTop_of_neg (by norm_num : -(55 / 10000 : ℝ) < 0))).const_mul 5
  have hlim : Tendsto z atTop (𝓝 (0, 1)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hz herr)
  have hc : Continuous rePair :=
    (Complex.continuous_re.comp continuous_fst).prodMk
      (Complex.continuous_re.comp continuous_snd)
  simpa only [Function.comp_def, rePair, Complex.zero_re, Complex.one_re] using
    (hc.tendsto _).comp hlim

/-- Transfer the first directional comparison to the corrected covector.
The sparse test compares the two uncorrected covectors along `v`. Its
error is multiplied by the same factor as the row tangent. -/
private lemma corrected_row {dP dQ dQ_bar v t : ℕ → ℝ × ℝ} {α a H : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 (1, 0))) (hα : Tendsto α atTop (𝓝 1))
    (ht : ∀ᶠ n in atTop, t n = α n • v n)
    (hP : Tendsto (fun n => dot2 (dP n) (t n) - (a n + H n)) atTop (𝓝 0))
    (hshift : Tendsto (fun n => dQ_bar n - dQ n) atTop (𝓝 (0, 0)))
    (hsparse : Tendsto (fun n => dot2 (dP n - dQ n) (v n)) atTop (𝓝 0)) :
    Tendsto t atTop (𝓝 (1, 0)) ∧
      Tendsto (fun n => dot2 (dQ_bar n) (t n) - (a n + H n)) atTop (𝓝 0) := by
  have htv := hα.smul hv
  rw [one_smul] at htv
  refine ⟨htv.congr' (ht.mono fun _ he => he.symm), ?_⟩
  have hc : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dot2 z.1 z.2) := by
    unfold dot2
    fun_prop
  have hd : Tendsto (fun n => dot2 (dQ_bar n - dQ n) (v n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, dot2] using (hc.tendsto _).comp (hshift.prodMk_nhds hv)
  have hlim := hP.add (hα.mul (hd.sub hsparse))
  rw [sub_zero, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [ht] with n hn
  rw [hn]
  simp only [dot2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A bounded profile derivative and a vanishing comparison error only
add a constant to the scalar derivative estimate. -/
private lemma directional_bound {f a H g : ℕ → ℝ}
    (hcmp : Tendsto (fun n => f n - (a n + H n)) atTop (𝓝 0))
    (hb : ∃ B : ℝ, ∀ᶠ n in atTop, |H n| ≤ B)
    (ha : ∀ᶠ n in atTop, |a n| ≤ 2 * g n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f n| ≤ B + 2 * g n := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨|B| + 1, by positivity, ?_⟩
  filter_upwards [hB, ha, Metric.tendsto_nhds.mp hcmp 1 zero_lt_one] with n hH hA he
  rw [Real.dist_eq, sub_zero] at he
  calc
    |f n| = |f n - (a n + H n) + (a n + H n)| := by rw [sub_add_cancel]
    _ ≤ |f n - (a n + H n)| + |a n + H n| := abs_add_le _ _
    _ ≤ 1 + (2 * g n + B) :=
      add_le_add he.le ((abs_add_le _ _).trans (add_le_add hA hH))
    _ ≤ _ := by linarith [le_abs_self B]

/-- Combine estimates in a basis converging to the coordinate vectors. -/
private lemma assemble {d u v : ℕ → ℝ × ℝ} {g : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) (hu : Tendsto u atTop (𝓝 (1, 0))) (hv : Tendsto v atTop (𝓝 (0, 1)))
    (hb₁ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |dot2 (d n) (u n)| ≤ B + 2 * g n)
    (hb₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |dot2 (d n) (v n)| ≤ B + 2 * g n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, norm2 (d n) ≤ C * (1 + g n) := by
  obtain ⟨B₁, h₁, hB₁⟩ := hb₁
  obtain ⟨B₂, h₂, hB₂⟩ := hb₂
  refine ⟨4 * (B₁ + B₂ + 4), by positivity, ?_⟩
  filter_upwards [covector_norm_le_of_basis_tendsto hu hv, hB₁, hB₂] with n he he₁ he₂
  refine (he (d n)).trans ?_
  linarith [mul_nonneg (add_nonneg h₁ h₂) (hg n)]

end CovectorBounds

open CovectorBounds

/-- Eventual norm control of the corrected column covector at one sample.
Only boundedness of the two profile derivatives is needed here. -/
theorem corrected_covector_bound
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx)
    {i j : ℕ} (hi : i < M_idx) (hj : j < M_idx)
    (P : AnchorArcData T deg M_idx ω i true) (Q : AnchorArcData T deg M_idx ω j false)
    (dP dQ dQ_bar : ℕ → ℝ × ℝ) (HP' HQ' : ℕ → ℝ)
    (hbP : ∃ B : ℝ, ∀ᶠ n in atTop, |HP' n| ≤ B)
    (hbQ : ∃ B : ℝ, ∀ᶠ n in atTop, |HQ' n| ≤ B)
    (hdP_arc : Tendsto (fun n =>
      let t := T.t_move n (i+1) (j+1) ω
      dot2 (dP n) (rePair (deriv (P.Y_arc n) t)) -
        ((deriv (P.A_fn n) t).re + HP' n)) atTop (𝓝 0))
    (hdQ_arc : Tendsto (fun n =>
      let s := T.s_move n (i+1) (j+1) ω
      dot2 (dQ_bar n) (rePair (deriv (Q.Y_arc n) s)) -
        ((deriv (Q.A_fn n) s).re + HQ' n)) atTop (𝓝 0))
    (hdQ_shift : Tendsto (fun n => dQ_bar n - dQ n) atTop (𝓝 (0, 0)))
    (hsparse_v : Tendsto (fun n => dot2 (dP n - dQ n) (valleyV T ω n (i+1) (j+1)))
      atTop (𝓝 0)) :
    ∃ C_dQ : ℝ, 0 ≤ C_dQ ∧ ∀ᶠ n in atTop,
      norm2 (dQ_bar n) ≤ C_dQ *
        (1 + Real.exp (2 * T.x_off n ω) / (Real.exp (deg.c_disk * T.x_off n ω) / 2)) := by
  let t := fun n => T.t_move n (i+1) (j+1) ω
  let s := fun n => T.s_move n (i+1) (j+1) ω
  let u := fun n => rePair (deriv (P.Y_arc n) (t n))
  let w := fun n => rePair (deriv (Q.Y_arc n) (s n))
  let g := fun n => Real.exp (2 * T.x_off n ω) / (Real.exp (deg.c_disk * T.x_off n ω) / 2)
  have hs := samples hω hi hj P Q
  obtain ⟨hv, _, hα⟩ :=
    (valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le).2
      (i+1) hi (j+1) hj
  obtain ⟨hu, hPu⟩ := corrected_row (t := u) (a := fun n => (deriv (P.A_fn n) (t n)).re)
    (H := HP') hv hα (hs.mono fun _ h => h.1) hdP_arc hdQ_shift hsparse_v
  have hw : Tendsto w atTop (𝓝 (0, 1)) :=
    column_limit (z := fun n => deriv (Q.Y_arc n) (s n)) (goodOmega_x_off_top hω).1
      (hs.mono fun _ h => h.2.2.2)
  refine assemble (d := dQ_bar) (g := g) (fun _ => by unfold g; positivity) hu hw ?_ ?_
  · exact directional_bound hPu hbP (hs.mono fun _ h => h.2.1)
  · exact directional_bound (a := fun n => (deriv (Q.A_fn n) (s n)).re)
      hdQ_arc hbQ (hs.mono fun _ h => h.2.2.1)

end

end SmallParameterStandardMap.R22.Step6
