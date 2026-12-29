module

public import SmallParameterStandardMap.Convergence.R22.Step6a3c4_AnchorRegular

@[expose] public section

/-!
# R22 Step 6a3f. The tangential scalar error

For both choices of anchor, the extra term in the projective scalar is exactly
the profile divided by two scaled projections. At the sample both projections
tend to one with derivatives tending to zero. Only the first jet of the profile
at that sample needs to be bounded.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {deg : R22Degrees T.lam} {M_idx : ℕ} {ω : T.Ω} {idx : ℕ} {isP : Bool}
  {D_exc : Set ℝ}

/-- Pull the scalar back along the arc with the sample-dependent profile term. -/
def anchoredScalar (anc : AnchorArcData T deg M_idx ω idx isP) (n : ℕ)
    (H : ℕ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ((Real.exp (2 * T.x_off n ω) : ℂ) * F_C_ratio (valleyE0 T ω n)
    (anc.N_vec n s + (H n s : ℂ) • deriv (anc.Z_in n) s)).re

private def scaledProj (e : ℝ × ℝ) (x : ℝ) (v : ℂ × ℂ) : ℂ :=
  (Real.exp (-x) : ℂ) * dot2C (ofReal2 e) v

private lemma unit_dot {e : ℝ × ℝ} (he : norm2 e = 1) :
    dot2C (ofReal2 e) (ofReal2 e) = 1 := by
  have h := congrArg (· ^ 2) he
  rw [norm2, Real.sq_sqrt (normSq2_nonneg _), one_pow] at h
  rw [dot2C_ofReal2, show dot2 e e = 1 by simpa [dot2, normSq2, sq] using h, Complex.ofReal_one]

/-- The determinant-one identity keeps the increment exact at the level of germs. -/
private lemma ratio_increment {e : ℝ × ℝ} {x : ℝ} {N X : ℂ × ℂ} {h : ℂ}
    (he : norm2 e = 1) (hd : Step3.det2C N X = 1)
    (hne : scaledProj e x N * (scaledProj e x N + h * scaledProj e x X) ≠ 0) :
    (Real.exp (2 * x) : ℂ) * F_C_ratio e (N + h • X) =
      (Real.exp (2 * x) : ℂ) * F_C_ratio e N + h +
        h * ((scaledProj e x N * (scaledProj e x N + h * scaledProj e x X))⁻¹ - 1) := by
  let E := ofReal2 e
  let a := dot2C E N
  let b := dot2C E X
  let r := (Real.exp (-x) : ℂ)
  have hdet : Step3.det2C E X * a - Step3.det2C E N * b = 1 := by
    calc
      _ = dot2C E E * Step3.det2C N X := by unfold a b dot2C Step3.det2C; ring
      _ = 1 := by rw [hd, mul_one]; exact unit_dot he
  have hD : scaledProj e x N * (scaledProj e x N + h * scaledProj e x X) =
      r * r * (a * (a + h * b)) := by unfold scaledProj; dsimp only [r, a, b, E]; ring
  rw [hD] at hne ⊢
  have hab := right_ne_zero_of_mul hne
  have hf : F_C_ratio e (N + h • X) = F_C_ratio e N + h / (a * (a + h * b)) := by
    change Step3.det2C E (N + h • X) / dot2C E (N + h • X) =
      Step3.det2C E N / a + h / (a * (a + h * b))
    rw [show Step3.det2C E (N + h • X) = Step3.det2C E N + h * Step3.det2C E X by
          simp only [Step3.det2C, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring,
        show dot2C E (N + h • X) = a + h * b by
          simp only [a, b, dot2C, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring]
    field_simp [left_ne_zero_of_mul hab, right_ne_zero_of_mul hab]
    linear_combination h * hdet
  have hscale : (Real.exp (2 * x) : ℂ) = (r * r)⁻¹ := by
    rw [show 2 * x = x + x by ring, Real.exp_add]
    simp only [r, Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv, inv_inv]
  rw [hf, hscale, mul_inv (r * r) (a * (a + h * b)), div_eq_mul_inv]
  ring

/-- A limiting value together with a vanishing first derivative at moving real samples. -/
private structure FlatJet (t : ℕ → ℝ) (f : ℕ → ℝ → ℂ) (a : ℂ) : Prop where
  diff : ∀ᶠ n in atTop, DifferentiableAt ℝ (f n) (t n)
  value : Tendsto (fun n => f n (t n)) atTop (𝓝 a)
  slope : Tendsto (fun n => deriv (f n) (t n)) atTop (𝓝 0)

section JetCalculus

variable {t : ℕ → ℝ} {f g : ℕ → ℝ → ℂ} {a b : ℂ}

private lemma FlatJet.mul (hf : FlatJet t f a) (hg : FlatJet t g b) :
    FlatJet t (fun n s => f n s * g n s) (a * b) := by
  refine ⟨(hf.diff.and hg.diff).mono fun _ h => h.1.mul h.2, hf.value.mul hg.value, ?_⟩
  have h := (hf.slope.mul hg.value).add (hf.value.mul hg.slope)
  rw [zero_mul, mul_zero, add_zero] at h
  exact h.congr' ((hf.diff.and hg.diff).mono fun _ hn =>
    (hn.1.hasDerivAt.mul hn.2.hasDerivAt).deriv.symm)

private lemma FlatJet.add_zero (hf : FlatJet t f a) (hg : FlatJet t g 0) :
    FlatJet t (fun n s => f n s + g n s) a := by
  refine ⟨(hf.diff.and hg.diff).mono fun _ h => h.1.add h.2, ?_, ?_⟩
  · simpa only [_root_.add_zero] using hf.value.add hg.value
  have h := hf.slope.add hg.slope
  rw [_root_.add_zero] at h
  exact h.congr' ((hf.diff.and hg.diff).mono fun _ hn =>
    (hn.1.hasDerivAt.add hn.2.hasDerivAt).deriv.symm)

private lemma FlatJet.inv_error (hf : FlatJet t f 1) :
    FlatJet t (fun n s => (f n s)⁻¹ - 1) 0 := by
  have he := hf.diff.and (hf.value.eventually_ne one_ne_zero)
  refine ⟨he.mono fun _ h => ((h.1.hasDerivAt.inv h.2).sub_const 1).differentiableAt, ?_, ?_⟩
  · simpa only [inv_one, sub_self] using (hf.value.inv₀ one_ne_zero).sub_const 1
  have h := hf.slope.neg.div (hf.value.pow 2) (by simp)
  rw [neg_zero, zero_div] at h
  exact h.congr' (he.mono fun _ hn => ((hn.1.hasDerivAt.inv hn.2).sub_const 1).deriv.symm)

private lemma bounded_mul_null {u v : ℕ → ℂ} {B : ℝ}
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ B) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => u n * v n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (by simpa using hv.norm.const_mul B)
  exact hu.mono fun n hn => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

private lemma FlatJet.profile_mul (hf : FlatJet t f 0) {H : ℕ → ℝ → ℝ}
    (hdH : ∀ᶠ n in atTop, DifferentiableAt ℝ (H n) (t n))
    (hbound : ∃ B, ∀ᶠ n in atTop, |H n (t n)| ≤ B ∧ |deriv (H n) (t n)| ≤ B) :
    FlatJet t (fun n s => (H n s : ℂ) * f n s) 0 := by
  obtain ⟨B, hB⟩ := hbound
  have h₁ : ∀ᶠ n in atTop, ‖(H n (t n) : ℂ)‖ ≤ B := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hB.mono fun _ h => h.1
  have h₂ : ∀ᶠ n in atTop, ‖((deriv (H n) (t n) : ℝ) : ℂ)‖ ≤ B := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hB.mono fun _ h => h.2
  have he := (hdH.and hf.diff).mono fun _ h => h.1.hasDerivAt.ofReal_comp.mul h.2.hasDerivAt
  refine ⟨he.mono fun _ h => h.differentiableAt, bounded_mul_null h₁ hf.value, ?_⟩
  have h := (bounded_mul_null h₂ hf.value).add (bounded_mul_null h₁ hf.slope)
  rw [zero_add] at h
  exact h.congr' (he.mono fun _ hn => hn.deriv.symm)

end JetCalculus

/-- Cauchy's bound shows that convergence to a constant on the fixed disk also
controls the derivative at all our moving samples. -/
private lemma flatJet_of_disk {u : ℕ → ℂ → ℂ} {a : ℂ} {t ε : ℕ → ℝ}
    (ht : ∀ᶠ n in atTop, |t n| ≤ 7 / 2) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, DifferentiableOn ℂ (u n) (ball 0 6) ∧
      ∀ z ∈ closedBall (0 : ℂ) 5, ‖u n z - a‖ ≤ ε n) :
    FlatJet t (fun n s => u n s) a := by
  have he : ∀ᶠ n in atTop,
      HasDerivAt (fun s : ℝ => u n s) (deriv (u n) (t n)) (t n) ∧
      ‖u n (t n) - a‖ ≤ ε n ∧ ‖deriv (u n) (t n)‖ ≤ ε n := by
    filter_upwards [ht, h] with n hn hmain
    have h₄ : (t n : ℂ) ∈ closedBall (0 : ℂ) 4 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hd := hmain.1.differentiableAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by norm_num : (4 : ℝ) < 6) h₄))
    have hv := hmain.2 (t n) (closedBall_subset_closedBall (by norm_num : (4 : ℝ) ≤ 5) h₄)
    refine ⟨hd.hasDerivAt.comp_ofReal, hv, ?_⟩
    have hder := norm_deriv_le_of_closedBall isOpen_ball
      (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) < 5) ((norm_nonneg _).trans hv)
      (closedBall_subset_ball (by norm_num : (5 : ℝ) < 6))
      (hmain.1.sub (differentiableOn_const a)) hmain.2 (t n) h₄
    norm_num [Pi.sub_def, deriv_sub_const] at hder
    exact hder
  refine ⟨he.mono fun _ hn => hn.1.differentiableAt, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (he.mono fun _ hn => hn.2.1) hε
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (he.mono fun _ hn => by rw [hn.1.deriv]; exact hn.2.2) hε

/-- Undo the valley change of variables on a fixed disk. Its large coordinate
factor dominates the growth of the frame, giving a uniform bound for `Z`. -/
private lemma valley_motion_bound {x : ℝ} {U : Matrix (Fin 2) (Fin 2) ℝ}
    {Y Z : ℂ → ℂ × ℂ} {b d : ℝ × ℝ}
    (hx : 0 ≤ x) (hu : U.det ≠ 0) (hU : eucOpNorm U ≤ Real.exp (x / 1000))
    (hd : d = (1, 0) ∨ d = (0, 1))
    (hY : ∀ z, Y z = ofReal2 b + (Real.exp x : ℂ) • matAppComplex U⁻¹ (Z z))
    (hlin : ∀ z ∈ ball (0 : ℂ) 6,
      ‖(Y z).1 - (b.1 : ℂ) - (d.1 : ℂ) * z‖ ≤ Real.exp (-(55 / 10000 : ℝ) * x) * ‖z‖ ∧
      ‖(Y z).2 - (b.2 : ℂ) - (d.2 : ℂ) * z‖ ≤ Real.exp (-(55 / 10000 : ℝ) * x) * ‖z‖) :
    ∀ z ∈ ball (0 : ℂ) 6, norm2C (Z z) ≤ 24 := by
  intro z hz
  have hcomp {w : ℂ} {a : ℝ} (ha : |a| ≤ 1)
      (hw : ‖w - (a : ℂ) * z‖ ≤ Real.exp (-(55 / 10000 : ℝ) * x) * ‖z‖) :
      ‖w‖ ≤ 12 := by
    have he := Real.exp_le_one_iff.mpr (by linarith : -(55 / 10000 : ℝ) * x ≤ 0)
    have hz₆ := (mem_ball_zero_iff.mp hz).le
    have hp : ‖(a : ℂ) * z‖ ≤ 1 * 6 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ha hz₆ (norm_nonneg _) zero_le_one
    exact (norm_le_norm_sub_add w ((a : ℂ) * z)).trans
      ((add_le_add (hw.trans (mul_le_mul he hz₆ (norm_nonneg _) zero_le_one)) hp).trans (by norm_num))
  have hdb : |d.1| ≤ 1 ∧ |d.2| ≤ 1 := by rcases hd with rfl | rfl <;> norm_num
  have hy : ‖Y z - ofReal2 b‖ ≤ 12 := by
    rw [Prod.norm_def]
    exact max_le (hcomp hdb.1 (hlin z hz).1) (hcomp hdb.2 (hlin z hz).2)
  have hy₂ : norm2C (Y z - ofReal2 b) ≤ 24 := by
    have h₂ : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    exact (norm2C_le_sqrt2_norm _).trans
      ((mul_le_mul h₂ hy (norm_nonneg _) zero_le_two).trans (by norm_num))
  have hz_eq : Z z = (Real.exp (-x) : ℂ) • matAppC U (Y z - ofReal2 b) := by
    rw [hY, add_sub_cancel_left]
    change Z z = (Real.exp (-x) : ℂ) • matAppC U ((Real.exp x : ℂ) • matAppC U⁻¹ (Z z))
    rw [matAppC_smul, ← matAppC_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
      matAppC_one, Real.exp_neg, Complex.ofReal_inv,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  rw [hz_eq, norm2C_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left ((norm2C_matAppC_le _ _).trans
    (mul_le_mul hU hy₂ (norm2C_nonneg _) (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_of_le_one_left (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))

private lemma scaledProj_diff {Ω : Set ℂ} {f : ℂ → ℂ × ℂ} {e : ℝ × ℝ} {x : ℝ}
    (h : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (fun z => scaledProj e x (f z)) Ω :=
  ((h.fst.const_mul _).add (h.snd.const_mul _)).const_mul _

/-- Estimates for the two projection factors on concentric fixed disks. -/
private structure ProjectionBounds (e : ℝ × ℝ) (x : ℝ) (N Z : ℂ → ℂ × ℂ) (A : ℂ → ℂ) : Prop where
  unit : norm2 e = 1
  det : ∀ z ∈ ball (0 : ℂ) 6, Step3.det2C (N z) (deriv Z z) = 1
  analytic : DifferentiableOn ℂ A (ball 0 6)
  first : DifferentiableOn ℂ (fun z => scaledProj e x (N z)) (ball 0 6) ∧
    ∀ z ∈ closedBall (0 : ℂ) 5, ‖scaledProj e x (N z) - 1‖ ≤ Real.exp (-(8 / 1000 : ℝ) * x)
  second : DifferentiableOn ℂ (fun z => scaledProj e x (deriv Z z)) (ball 0 6) ∧
    ∀ z ∈ closedBall (0 : ℂ) 5, ‖scaledProj e x (deriv Z z) - 0‖ ≤
      Real.exp (-x) * (2 * Real.sqrt 2 * 24 / (6 - 5))

private lemma anchor_projection_bounds
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx isP)
    (hfr : ∀ᶠ n in atTop, valleySigma T ω n ≠ 0 ∧
      eucOpNorm (valleyU T ω n) ≤ Real.exp (T.x_off n ω / 1000)) :
    ∀ᶠ n in atTop, ProjectionBounds (valleyE0 T ω n) (T.x_off n ω)
      (anc.N_vec n) (anc.Z_in n) (anc.A_fn n) := by
  obtain ⟨_, _, n₀, _, _, hlaw⟩ := hω.array_laws
  have hx := (goodOmega_x_off_top hω).1
  have hr : Tendsto (fun n => Real.exp (deg.c_disk * T.x_off n ω)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hx.const_mul_atTop deg.hc_pos)
  filter_upwards [anc.hmain_ev, hfr, eventually_ge_atTop n₀, hx.eventually_ge_atTop 0,
    hr.eventually_ge_atTop 12, anchor_N_Z_regular T hω deg hidx anc]
    with n hn hU hn₀ hxn hrn hreg
  have h₀ := (hlaw n hn₀).cell 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  have he : norm2 (valleyE0 T ω n) = 1 := (h₀.consistent.2 0).2.2.2.2.1
  have hdetU : (valleyU T ω n).det ≠ 0 := by rw [valleyU, colMat_det]; exact hU.1
  have ha := hn.scalar_diff
  have hlin := hn.arc_close
  have hpt := hn.transfer
  have h₆ : ball (0 : ℂ) 6 ⊆ ball 0 (Real.exp (deg.c_disk * T.x_off n ω)) :=
    ball_subset_ball (by linarith only [hrn])
  have h₅ := (closedBall_subset_ball (by norm_num : (5 : ℝ) < 6)).trans h₆
  have hz := hreg.1.mono h₆
  refine ⟨he, fun z hz => (hpt z (h₆ hz)).2.2.2.2.1, ha.mono h₆,
    ⟨scaledProj_diff (hreg.2.1.mono h₆), fun z h => dot2C_close_unit he (hpt z (h₅ h)).2.2.2.2.2.1⟩,
    ⟨scaledProj_diff (hz.deriv isOpen_ball), ?_⟩⟩
  have hZ := valley_motion_bound hxn hdetU hU.2
    (d := if isP then (1, 0) else (0, 1)) (by cases isP <;> simp) (anc.hY_def n)
    (fun z h => hlin z (ball_subset_closedBall (ball_subset_ball
      (by linarith only [hrn] : 6 ≤ Real.exp (deg.c_disk * T.x_off n ω) / 2) h)))
  have hdZ := norm2C_deriv_le_of_ball (by norm_num : (0 : ℝ) ≤ 5)
    (by norm_num : (5 : ℝ) < 6) (by norm_num : (0 : ℝ) ≤ 24) hz hZ
  intro z h
  rw [sub_zero, scaledProj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ((norm_dot2C_le _ _).trans ?_) (Real.exp_pos _).le
  rw [norm2C_ofReal2, he, one_mul]
  exact hdZ z h

/-- R20 tangential first-jet comparison on a row or corrected column. No derivative
of a choice of lines across different entries is involved. -/
theorem anchoredScalar_jet
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx) (hidx : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx isP) (t : ℕ → ℝ) (H : ℕ → ℝ → ℝ)
    (ht : ∀ᶠ n in atTop, |t n| ≤ 7 / 2)
    (hdH : ∀ᶠ n in atTop, DifferentiableAt ℝ (H n) (t n))
    (hbound : ∃ B, ∀ᶠ n in atTop, |H n (t n)| ≤ B ∧ |deriv (H n) (t n)| ≤ B) :
    (∀ᶠ n in atTop, DifferentiableAt ℝ (anchoredScalar anc n H) (t n)) ∧
    Tendsto (fun n => anchoredScalar anc n H (t n) -
      ((anc.A_fn n (t n)).re + H n (t n))) atTop (𝓝 0) ∧
    Tendsto (fun n => deriv (anchoredScalar anc n H) (t n) -
      ((deriv (anc.A_fn n) (t n)).re + deriv (H n) (t n))) atTop (𝓝 0) := by
  have hfr := (valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le).1
  have hmain := anchor_projection_bounds hω hidx anc
    (hfr.mono fun _ hn => ⟨hn.1, hn.2.2.2.1⟩)
  let P (n : ℕ) (z : ℂ) := scaledProj (valleyE0 T ω n) (T.x_off n ω) (anc.N_vec n z)
  let Q (n : ℕ) (z : ℂ) := scaledProj (valleyE0 T ω n) (T.x_off n ω) (deriv (anc.Z_in n) z)
  have hx := (goodOmega_x_off_top hω).1
  have hp : FlatJet t (fun n s => P n s) 1 :=
    flatJet_of_disk (u := P) ht (Real.tendsto_exp_atBot.comp
      (hx.const_mul_atTop_of_neg (by norm_num : -(8 / 1000 : ℝ) < 0))) (hmain.mono fun _ h => h.first)
  have hq : FlatJet t (fun n s => Q n s) 0 := by
    refine flatJet_of_disk (u := Q) ht ?_ (hmain.mono fun _ h => h.second)
    have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)).mul_const
      (2 * Real.sqrt 2 * 24 / (6 - 5))
    rw [zero_mul] at h
    exact h
  let D (n : ℕ) (s : ℝ) := P n s * (P n s + (H n s : ℂ) * Q n s)
  have hD : FlatJet t D 1 := by
    have h := hp.mul (hp.add_zero (hq.profile_mul hdH hbound))
    rw [one_mul] at h
    exact h
  let R (n : ℕ) (s : ℝ) := (H n s : ℂ) * ((D n s)⁻¹ - 1)
  have hR : FlatJet t R 0 := hD.inv_error.profile_mul hdH hbound
  have hjets : ∀ᶠ n in atTop,
      DifferentiableAt ℝ (anchoredScalar anc n H) (t n) ∧
      anchoredScalar anc n H (t n) - ((anc.A_fn n (t n)).re + H n (t n)) = (R n (t n)).re ∧
      deriv (anchoredScalar anc n H) (t n) -
        ((deriv (anc.A_fn n) (t n)).re + deriv (H n) (t n)) = (deriv (R n) (t n)).re := by
    filter_upwards [hmain, ht, hdH, hD.diff, hD.value.eventually_ne one_ne_zero, hR.diff]
      with n hn htn hdHn hDn hne hRn
    have hmem : (t n : ℂ) ∈ ball (0 : ℂ) 6 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hA := (hn.analytic.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt.real_of_complex
    have hEq : anchoredScalar anc n H =ᶠ[𝓝 (t n)]
        (fun s => (anc.A_fn n s).re + H n s + (R n s).re) := by
      filter_upwards [hDn.continuousAt.eventually_ne hne,
        Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds hmem)] with s hs hsz
      rw [anchoredScalar, anc.hA_def]
      exact congrArg Complex.re (ratio_increment (h := (H n s : ℂ)) (x := T.x_off n ω)
        hn.unit (hn.det s hsz) hs)
    have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (t n) hRn.hasDerivAt
    have hder := ((hA.add hdHn.hasDerivAt).add hRe).congr_of_eventuallyEq hEq
    exact ⟨hder.differentiableAt, by rw [hEq.eq_of_nhds]; exact add_sub_cancel_left _ _,
      by rw [hder.deriv]; exact add_sub_cancel_left _ _⟩
  refine ⟨hjets.mono fun _ h => h.1, ?_, ?_⟩
  · exact ((Complex.continuous_re.tendsto 0).comp hR.value).congr'
      (hjets.mono fun _ h => h.2.1.symm)
  exact ((Complex.continuous_re.tendsto 0).comp hR.slope).congr'
    (hjets.mono fun _ h => h.2.2.symm)

end

end SmallParameterStandardMap.R22.Step6
