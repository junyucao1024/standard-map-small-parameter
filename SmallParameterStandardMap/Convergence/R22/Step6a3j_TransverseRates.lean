module

public import SmallParameterStandardMap.Convergence.R22.Step6a3g_GridColumn

@[expose] public section

/-!
# R22. Error estimates in the transverse quotient derivative

The two arm motions have different sizes. At the intermediate exterior the
speed stays bounded. At the valley the change of parameter contributes
`exp (-5*x/6)`, and the last deep boundary supplies the remaining
`exp (-x/6)` up to a polynomial factor.

Cauchy's estimate for the normal field uses the full anchor disk. Half
of its exponential rate absorbs both the polynomial loss in the valley
speed and the subexponential growth of the frame determinant. This proves
tests (5) and (6) of R20 for arbitrary bounded real samples and profiles.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {Q : AnchorArcData T deg M_idx ω idx false}

namespace TransverseRates

/-- At a sufficiently deep boundary the polynomial prefactor costs at most
`exp (δ*m)` for any given positive `δ`. -/
private lemma boundary_threshold (A : ℝ) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∀ᶠ m : ℝ in atTop, 8 ≤ Real.exp (8 * κ * m) ∧
      A * (2 + m) ^ A ≤ Real.exp (δ * m) := by
  have hr := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < 8 * κ))
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A δ hδ).comp
    (tendsto_atTop_add_const_left atTop 2 tendsto_id)
  have h := hp.const_mul (A * Real.exp (δ * 2))
  rw [mul_zero] at h
  filter_upwards [hr.eventually_ge_atTop 8, h.eventually (gt_mem_nhds zero_lt_one)] with m hm h'
  refine ⟨hm, (div_le_one (Real.exp_pos _)).mp ?_⟩
  calc
    _ = (A * Real.exp (δ * 2)) * ((2 + m) ^ A * Real.exp (-δ * (2 + m))) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, show -(δ * m) = δ * 2 + -δ * (2 + m) by ring,
        Real.exp_add]
      ring
    _ ≤ 1 := le_of_lt h'

private def majorant (L : ℝ) := max (4 * Real.sqrt 2 * L) L + 1

private lemma boundary_motion {k κ L C_adj M δ m : ℝ} {orb : ℤ → Torus} {H : ℤ → ℝ}
    {J i : ℤ} {goNeg : Bool} {len splitIdx : ℕ} {v : ℝ × ℝ} {d : ℝ}
    (out : DeepArmMotionOutput F k orb H J goNeg len splitIdx v d κ L C_adj M)
    (r : Fin (out.numBlocks + 1))
    (hi : (if goNeg then J - (out.idx r : ℤ) else J + (out.idx r : ℤ)) = i)
    (hm : H i = m)
    (hth : 8 ≤ Real.exp (8 * κ * m) ∧
      majorant L * (2 + m) ^ majorant L ≤ Real.exp (δ * m))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 8) :
    norm2C (out.u_arm i z) ≤ ‖z‖ * Real.exp (δ * m - m) := by
  have hb := out.boundary_bounds r
  dsimp only at hb
  rw [hi, hm] at hb
  apply (hb.2.2.2.1 z (ball_subset_ball hth.1 hz)).2.trans
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_comm ‖z‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hth.2 (Real.exp_pos _).le) (norm_nonneg _)

/-- Uniform motion bounds on a fixed disk around all real sample points. -/
private lemma motion_bounds (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx)
    (Q : AnchorArcData T deg M_idx ω idx false) :
    ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 8,
      norm2C (Q.u_a n z) ≤ ‖z‖ * 1 ∧
      norm2C (Q.Z_in n z) ≤
        ‖z‖ * (Real.exp (deg.c_disk / 2 * T.x_off n ω) / Real.exp (T.x_off n ω)) := by
  obtain ⟨B, _, n₀, _, _, hlaw⟩ := hω.array_laws
  let x n := T.x_off n ω
  let a n := T.extQ_X n 0 (idx + 1) ω
  let h n := T.mainH n 0 (idx + 1) ω
  have hx : Tendsto x atTop atTop := (goodOmega_x_off_top hω).1
  have ha : Tendsto (fun n => h n (a n) + x n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (-B) (hx.atTop_div_const (by norm_num : (0:ℝ) < 100)))
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hr := (hlaw n hn).2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) (idx + 1) hidx
    have hb : |h n (a n) + 99 / 100 * x n| ≤ B :=
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith only [(abs_le.mp hb).1]
  have hκ : 0 < (2 - T.lam) / 1000 := deg.hκ_eq ▸ deg.hκ_pos
  have ho := ha.eventually (boundary_threshold (majorant Q.C_tr_out) hκ zero_lt_one)
  have hi := (hx.atTop_div_const (by norm_num : (0:ℝ) < 6)).eventually
    (boundary_threshold (majorant Q.C_tr_in) hκ
      (mul_pos (by norm_num : (0:ℝ) < 3) deg.hc_pos))
  filter_upwards [Q.hmain_ev, eventually_ge_atTop n₀, hx.eventually_ge_atTop 0, ho, hi]
    with n hQ hn hxn h₁ h₂
  have hr := (hlaw n hn).2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) (idx + 1) hidx
  have hord := hr.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hdeep, _⟩ := hQ
  obtain ⟨out, r, inn, _, _, hr₁, hr₂, hu, hZ, _⟩ := hdeep
  let J := T.dateQ n 0 (idx + 1) ω
  have h₃ : (if !T.pOnLeft then J - (out.idx r : ℤ) else J + (out.idx r : ℤ)) = a n := by
    change out.idx r = (J - a n).natAbs at hr₁
    rw [hr₁]
    dsimp [a, J]
    cases hp : T.pOnLeft <;>
      simp only [hp, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have h₄ : (if T.pOnLeft then J - (inn.idx (Fin.last inn.numBlocks) : ℤ)
      else J + (inn.idx (Fin.last inn.numBlocks) : ℤ)) = 0 := by
    change inn.idx (Fin.last inn.numBlocks) = J.natAbs at hr₂
    rw [hr₂]
    dsimp [J]
    cases hp : T.pOnLeft <;>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hzero : h n 0 + x n / 6 = x n / 6 := by rw [show h n 0 = 0 from hr.1.1, zero_add]
  intro z hz
  change Q.u_a n = out.u_arm (a n) at hu
  rw [hu, hZ]
  constructor
  · simpa only [one_mul, sub_self, Real.exp_zero] using
      boundary_motion out r h₃ rfl h₁ hz
  · have hz' : (Real.exp (-(5 / 6 : ℝ) * x n) : ℂ) * z ∈ ball (0 : ℂ) 8 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith only [hxn]))).trans_lt (mem_ball_zero_iff.mp hz)
    apply (boundary_motion inn _ h₄ hzero h₂ hz').trans_eq
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_comm _ ‖z‖,
      mul_assoc, ← Real.exp_add, ← Real.exp_sub]
    congr 2
    unfold x
    ring

private lemma re_norm_le (v : ℂ × ℂ) : norm2 (rePair v) ≤ norm2C v := by
  apply Real.sqrt_le_sqrt
  unfold normSq2 rePair
  exact add_le_add (sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _))
    (sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _))

private lemma speed_bound {U : ℂ → ℂ × ℂ} {E : ℝ} {z : ℂ} (hE : 0 ≤ E)
    (hu : DifferentiableOn ℂ U (ball (0 : ℂ) 8))
    (hb : ∀ w ∈ ball (0 : ℂ) 8, norm2C (U w) ≤ ‖w‖ * E)
    (hz : z ∈ closedBall (0 : ℂ) 4) :
    norm2 (rePair (deriv U z)) ≤ 8 * E := by
  have h := norm2C_deriv_sub_linear_le_of_ball (V := 0) (by norm_num : (0:ℝ) ≤ 4)
    (by norm_num : (0:ℝ) < 8) (by norm_num) hE hu (by simpa using hb) z hz
  rw [sub_zero] at h
  refine (re_norm_le _).trans (h.trans (mul_le_mul_of_nonneg_right ?_ hE))
  linarith [show Real.sqrt 2 ≤ 2 by norm_num [Real.sqrt_le_iff]]

/-- The derivative of the normal field gains the reciprocal of the full
disk radius, independently of the smaller column disk. -/
private lemma normal_derivative {N : ℂ → ℂ × ℂ} {S R : ℝ} {z : ℂ}
    (hS : 0 < S) (hR : 8 ≤ R) (hN : DifferentiableOn ℂ N (ball (0 : ℂ) R))
    (hb : ∀ w ∈ ball (0 : ℂ) R, norm2C (N w) ≤ 2 * S)
    (hz : z ∈ closedBall (0 : ℂ) 4) :
    norm2 (rePair (deriv N z)) ≤ 16 * (S / R) := by
  have h := norm2C_deriv_le_of_ball (by norm_num : (0:ℝ) ≤ 4)
    (by linarith : 4 < R) (by positivity) hN hb z hz
  refine (re_norm_le _).trans (h.trans ?_)
  calc
    _ ≤ (2 * 2 * (2 * S)) / (R / 2) := by
      have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
      refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
      gcongr
    _ = _ := by ring

/-- Here `S = exp x` and `W²` is the full disk radius. -/
private structure Pointwise (S W : ℝ) (e N N' X D D' Y : ℝ × ℝ) : Prop where
  one : 1 ≤ S
  pos : 0 < W
  radius : W ^ 2 ≤ S
  unit : norm2 e = 1
  denominator : S / 2 ≤ |dot2 e N|
  velocity : norm2 X ≤ 8 * (W / S)
  normal : norm2 N ≤ 8 * S
  normal' : norm2 N' ≤ 16 * (S / W ^ 2)
  initial : norm2 D ≤ 8 * S
  initial' : norm2 D' ≤ 16 * (S / W ^ 2)
  exterior : norm2 Y ≤ 8 * S

private lemma estimates {x c : ℝ} {z : ℂ} {e : ℝ × ℝ}
    {N Z D U : ℂ → ℂ × ℂ} (hx : 1000 ≤ x) (hc : c < 1 / 1000)
    (hR : 8 ≤ Real.exp (c * x)) (hz : z ∈ closedBall (0 : ℂ) 4)
    (he : norm2 e = 1) (hreal : realPair (N z))
    (hn : DifferentiableOn ℂ N (ball (0 : ℂ) (Real.exp (c * x))))
    (hu : DifferentiableOn ℂ U (ball (0 : ℂ) (Real.exp (c * x))))
    (hZ : DifferentiableOn ℂ Z (ball (0 : ℂ) (Real.exp (c * x))))
    (hnorm : ∀ w ∈ ball (0 : ℂ) (Real.exp (c * x)),
      norm2C ((Real.exp (-x) : ℂ) • N w - ofReal2 e) ≤ Real.exp (-(8 / 1000 : ℝ) * x))
    (hD : norm2C (D z) ≤ Real.exp (45 / 1000 * x) ∧
      norm2C (deriv D z) ≤ Real.exp (45 / 1000 * x))
    (hb : ∀ w ∈ ball (0 : ℂ) 8, norm2C (U w) ≤ ‖w‖ * 1 ∧
      norm2C (Z w) ≤ ‖w‖ * (Real.exp (c / 2 * x) / Real.exp x)) :
    Pointwise (Real.exp x) (Real.exp (c / 2 * x)) e (rePair (N z))
      (rePair (deriv N z)) (rePair (deriv Z z)) (rePair (D z))
      (rePair (deriv D z)) (rePair (deriv U z)) := by
  have hx₀ : 0 ≤ x := by linarith
  have hs := Real.one_le_exp_iff.mpr hx₀
  have hw : Real.exp (c / 2 * x) ^ 2 = Real.exp (c * x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hc' : c * x ≤ 1 / 1000 * x := mul_le_mul_of_nonneg_right hc.le hx₀
  have hnb := fun w h => ColumnBounds.normal_bounds hx he (hnorm w h)
  have hN := hnb z (closedBall_subset_ball (by linarith) hz)
  have hden := hN.2
  rw [← hreal.coe, dot2C_ofReal2, Complex.norm_real, Real.norm_eq_abs] at hden
  refine ⟨hs, Real.exp_pos _, by rw [hw, Real.exp_le_exp]; linarith, he, hden,
    speed_bound (by positivity) (hZ.mono (ball_subset_ball hR)) (fun w h => (hb w h).2) hz,
    (re_norm_le _).trans (hN.1.trans (by linarith)), ?_, ?_, ?_, ?_⟩
  · rw [hw]
    exact normal_derivative (Real.exp_pos _) hR hn (fun w h => (hnb w h).1) hz
  · refine (re_norm_le _).trans (hD.1.trans ?_)
    exact (Real.exp_le_exp.mpr (show 45 / 1000 * x ≤ x by linarith)).trans (by linarith)
  · rw [hw, ← Real.exp_sub]
    refine (re_norm_le _).trans (hD.2.trans ?_)
    apply le_trans (Real.exp_le_exp.mpr (show 45 / 1000 * x ≤ x - c * x by linarith))
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
  · exact (speed_bound zero_le_one (hu.mono (ball_subset_ball hR))
      (fun w h => (hb w h).1) hz).trans (mul_le_mul_of_nonneg_left hs (by norm_num))

private lemma sampled_estimates (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hidx : idx < M_idx) (jet : ColumnJet Q) {s : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, |s n| ≤ 7 / 2) :
    ∀ᶠ n in atTop, Pointwise (Real.exp (T.x_off n ω)) (Real.exp (deg.c_disk / 2 * T.x_off n ω))
      (valleyE0 T ω n) (rePair (Q.N_vec n (s n))) (rePair (deriv (Q.N_vec n) (s n)))
      (rePair (deriv (Q.Z_in n) (s n))) (rePair (Q.D_1 n (s n)))
      (rePair (deriv (Q.D_1 n) (s n))) (rePair (deriv (Q.u_a n) (s n))) := by
  have hx := (goodOmega_x_off_top hω).1
  have hr := Real.tendsto_exp_atTop.comp (hx.const_mul_atTop deg.hccol_pos)
  filter_upwards [Q.hmain_ev, jet.hframe, motion_bounds hω hidx Q, ColumnBounds.frame_identity hω,
    hx.eventually_ge_atTop 1000, hr.eventually_ge_atTop 4, hs] with n hQ hf hm he hxn hrn hsn
  obtain ⟨hR, _, _, _, _, _, _, _, _, hD, _, _, hN, _⟩ := hQ
  have hz : (s n : ℂ) ∈ closedBall (0 : ℂ) 4 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith only [hsn]
  have hR' : 8 ≤ Real.exp (deg.c_disk * T.x_off n ω) := by linarith only [hR]
  have hz' := closedBall_subset_ball (by linarith : 4 < Real.exp (deg.c_disk * T.x_off n ω)) hz
  exact estimates hxn deg.hc_lt hR' hz he.1 (hf.2.2.2.2.2.1 _ hz').2.2.2.1
    hf.2.2.2.1 hf.1 hf.2.1 (fun w hw => (hN w hw).2.2.2.2.2.1)
    (hD _ (closedBall_subset_closedBall hrn hz)) hm

section Algebra

variable {S W H K σ : ℝ} {e N N' X D D' Y B dB : ℝ × ℝ}

private lemma scale_le (hs : 1 ≤ S) (hw : 0 < W) (hr : W ^ 2 ≤ S) :
    S ≤ S ^ 2 / W ^ 2 := by
  rw [le_div_iff₀ (by positivity), sq S]
  exact mul_le_mul_of_nonneg_left hr (zero_le_one.trans hs)

private lemma Pointwise.nonzero (h : Pointwise S W e N N' X D D' Y) :
    dot2 e N ≠ 0 :=
  abs_pos.mp ((half_pos (zero_lt_one.trans_le h.one)).trans_le h.denominator)

/-- The speed estimate cancels both factors of the peak scale. -/
private lemma Pointwise.test5 (h : Pointwise S W e N N' X D D' Y) (hH : |H| ≤ K) :
    (1 + S ^ 2 / (W ^ 2 / 2)) * |H * dot2 e X / dot2 e N| ≤ 48 * K / W := by
  have hS := zero_lt_one.trans_le h.one
  have hW := h.pos
  have hK := (abs_nonneg _).trans hH
  have hx : |dot2 e X| ≤ 8 * (W / S) := by
    have h₁ := norm_dot2C_le (ofReal2 e) (ofReal2 X)
    rw [dot2C_ofReal2, Complex.norm_real, Real.norm_eq_abs, norm2C_ofReal2, norm2C_ofReal2,
      h.unit, one_mul] at h₁
    exact h₁.trans h.velocity
  have hfac : 1 + S ^ 2 / (W ^ 2 / 2) ≤ 3 * (S ^ 2 / W ^ 2) := by
    have h₁ := h.one.trans (scale_le h.one hW h.radius)
    rw [show S ^ 2 / (W ^ 2 / 2) = 2 * (S ^ 2 / W ^ 2) by ring]
    linarith only [h₁]
  rw [abs_div, abs_mul]
  calc
    _ ≤ (3 * (S ^ 2 / W ^ 2)) * (K * (8 * (W / S)) / (S / 2)) := by
      exact mul_le_mul hfac (div_le_div₀ (by positivity)
        (mul_le_mul hH hx (abs_nonneg _) hK) (half_pos hS) h.denominator)
        (by positivity) (by positivity)
    _ = _ := by field_simp; ring

private lemma det_estimate {U V : ℝ × ℝ} (hs : 0 < S)
    (hu : norm2 U ≤ 8 * S) (hv : norm2 V ≤ 16 * (S / W ^ 2)) :
    |det2 U V| ≤ 128 * (S ^ 2 / W ^ 2) := by
  have h := Step3.norm_det2C_le (ofReal2 U) (ofReal2 V)
  rw [Step3.det2C_ofReal2, Complex.norm_real, Real.norm_eq_abs, norm2C_ofReal2,
    norm2C_ofReal2] at h
  exact h.trans ((mul_le_mul hu hv (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

/-- Both determinant differences are bounded by the same scale. The
remaining exterior determinant is of smaller order at that scale. -/
private lemma Pointwise.test6 (h : Pointwise S W e N N' X D D' Y) (hH : |H| ≤ K)
    (hσ : |σ| ≤ W) (hB : |det2 B dB| ≤ S) :
    (|σ| / (dot2 e N) ^ 2) *
      (|H| * |det2 N N' - det2 D D'| + H ^ 2 * |det2 X N' - det2 Y D'| + |det2 B dB|) ≤
        4 * (256 * K + 256 * K ^ 2 + 1) / W := by
  have hS := zero_lt_one.trans_le h.one
  have hW := h.pos
  have hK := (abs_nonneg _).trans hH
  have hX : norm2 X ≤ 8 * S := by
    have hx : W ≤ S := le_of_sq_le_sq (h.radius.trans (by nlinarith only [h.one])) hS.le
    exact h.velocity.trans (mul_le_mul_of_nonneg_left
      (((div_le_one hS).mpr hx).trans h.one) (by norm_num))
  have h₁ : |det2 N N' - det2 D D'| ≤ 256 * (S ^ 2 / W ^ 2) :=
    (abs_sub _ _).trans ((add_le_add (det_estimate hS h.normal h.normal')
      (det_estimate hS h.initial h.initial')).trans_eq (by ring))
  have h₂ : |det2 X N' - det2 Y D'| ≤ 256 * (S ^ 2 / W ^ 2) :=
    (abs_sub _ _).trans ((add_le_add (det_estimate hS hX h.normal')
      (det_estimate hS h.exterior h.initial')).trans_eq (by ring))
  have hd : (S / 2) ^ 2 ≤ (dot2 e N) ^ 2 := by
    rw [← sq_abs (dot2 e N)]
    exact pow_le_pow_left₀ (by positivity) h.denominator 2
  have hh : H ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs H]
    exact pow_le_pow_left₀ (abs_nonneg _) hH 2
  calc
    _ ≤ W / (S / 2) ^ 2 *
        (K * (256 * (S ^ 2 / W ^ 2)) + K ^ 2 * (256 * (S ^ 2 / W ^ 2)) + S ^ 2 / W ^ 2) :=
      mul_le_mul (div_le_div₀ hW.le hσ (by positivity) hd)
        (add_le_add (add_le_add (mul_le_mul hH h₁ (abs_nonneg _) hK)
          (mul_le_mul hh h₂ (abs_nonneg _) (sq_nonneg _)))
          (hB.trans (scale_le h.one hW h.radius))) (by positivity) (by positivity)
    _ = _ := by field_simp; ring

private lemma adjusted_nonzero {a : ℝ} (ha : 0 ≤ a) (hn : dot2 e N ≠ 0)
    (h : (1 + a) * |H * dot2 e X / dot2 e N| < 1) :
    dot2 e (N + H • X) ≠ 0 := by
  intro hzero
  have hid : H * dot2 e X = -(dot2 e N) := by
    apply eq_neg_of_add_eq_zero_left
    convert hzero using 1
    simp only [dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hid, neg_div, div_self hn, abs_neg, abs_one, mul_one] at h
  linarith

end Algebra

end TransverseRates

open TransverseRates

/-- The denominator hypotheses and the two transverse error tests of
`Step5.transverse_quotSlope_limit` for a sampled column. -/
theorem transverse_rates
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (jet : ColumnJet Q)
    {s H : ℕ → ℝ} {B_a dB : ℕ → ℝ × ℝ} (hs : ∀ᶠ n in atTop, |s n| ≤ 7 / 2)
    (hH : ∃ K : ℝ, ∀ᶠ n in atTop, |H n| ≤ K)
    (hB : ∀ᶠ n in atTop, |det2 (B_a n) (dB n)| ≤ Real.exp (T.x_off n ω)) :
    let G n := Real.exp (2 * T.x_off n ω)
    let R n := Real.exp (deg.c_disk * T.x_off n ω) / 2
    let e := valleyE0 T ω
    let σ := valleySigma T ω
    let N n := rePair (Q.N_vec n (s n))
    let N' n := rePair (deriv (Q.N_vec n) (s n))
    let X n := rePair (deriv (Q.Z_in n) (s n))
    let D n := rePair (Q.D_1 n (s n))
    let D' n := rePair (deriv (Q.D_1 n) (s n))
    let Y n := rePair (deriv (Q.u_a n) (s n))
    (∀ᶠ n in atTop, dot2 (e n) (N n) ≠ 0) ∧
    (∀ᶠ n in atTop, dot2 (e n) (N n + H n • X n) ≠ 0) ∧
    Tendsto (fun n => (1 + G n / R n) * |H n * dot2 (e n) (X n) / dot2 (e n) (N n)|)
      atTop (𝓝 0) ∧
    Tendsto (fun n => (|σ n| / (dot2 (e n) (N n)) ^ 2) *
      (|H n| * |det2 (N n) (N' n) - det2 (D n) (D' n)| +
       (H n) ^ 2 * |det2 (X n) (N' n) - det2 (Y n) (D' n)| +
       |det2 (B_a n) (dB n)|)) atTop (𝓝 0) := by
  intro G R e σ N N' X D D' Y
  obtain ⟨K, hK⟩ := hH
  have hpt := sampled_estimates hω hidx jet hs
  have hσ := ColumnBounds.sigma_subexponential hks_pos hks_lim hω (half_pos deg.hc_pos)
  have hw := Real.tendsto_exp_atTop.comp
    ((goodOmega_x_off_top hω).1.const_mul_atTop (half_pos deg.hc_pos))
  have hg : ∀ n, 0 ≤ G n / R n := fun n => by unfold G R; positivity
  have h₅ : Tendsto (fun n =>
      (1 + G n / R n) * |H n * dot2 (e n) (X n) / dot2 (e n) (N n)|) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => mul_nonneg (add_nonneg zero_le_one (hg n))
      (abs_nonneg _)) ?_ (hw.const_div_atTop (48 * K))
    filter_upwards [hpt, hK] with n hn hk
    have h := hn.test5 hk
    rw [sq (Real.exp (T.x_off n ω)), ← Real.exp_add, ← two_mul,
      sq (Real.exp _), ← Real.exp_add, ← add_mul, add_halves] at h
    exact h
  refine ⟨hpt.mono fun _ hn => hn.nonzero, ?_, h₅, ?_⟩
  · filter_upwards [hpt, h₅.eventually (gt_mem_nhds zero_lt_one)] with n hn hlt
    exact adjusted_nonzero (hg n) hn.nonzero hlt
  · refine squeeze_zero' (.of_forall fun _ => by positivity) ?_
      (hw.const_div_atTop (4 * (256 * K + 256 * K ^ 2 + 1)))
    filter_upwards [hpt, hσ, hK, hB] with n hn hσn hk hb
    exact hn.test6 hk hσn hb

end

end SmallParameterStandardMap.R22.Step6
