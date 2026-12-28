module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b1b2_SparseShift

@[expose] public section

/-!
# R22 Step 6a3b1b3. Analytic valley displacement from a sampled entry

The inner arm gives the bound on the complex disk. The parameter change gives
the derivative at the center, and exact comparison on both arms gives the
physical lift at every tiny parameter.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}

private lemma sparse_valley_poly (A : ℝ) :
    ∀ᶠ y : ℝ in atTop, 40 * A * (2+y)^A ≤ Real.exp (0.00006*y) := by
  have h : Tendsto (fun y : ℝ => 40 * A * (2+y)^A / Real.exp (0.00006*y)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A 0.00006 (by norm_num)).comp
      (tendsto_atTop_add_const_left atTop 2 tendsto_id)
    have h0 := ht.const_mul (40 * A * Real.exp 0.00012)
    rw [mul_zero] at h0
    refine h0.congr fun y => ?_
    simp only [Function.comp_def,id,div_eq_mul_inv,← Real.exp_neg]
    calc
      _ = 40 * A * (2+y)^A * (Real.exp 0.00012 * Real.exp (-0.00006 * (2+y))) := by ring
      _ = _ := by rw [← Real.exp_add, show (0.00012 : ℝ) + -0.00006 * (2+y) = -(0.00006*y) by ring]
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with y hy
  exact (div_le_one (Real.exp_pos _)).mp (le_of_lt hy)

/-- Quantitative control of the valley coordinate on an unscaled row disk. -/
structure SparseZBounds (Z : ℂ → ℂ × ℂ) (x b : ℝ) : Prop where
  diff : DifferentiableOn ℂ Z (ball (0 : ℂ) 6)
  real : ∀ y : ℝ, |y| < 6 → realPair (Z y)
  bound : ∀ t ∈ ball (0 : ℂ) 4,
    norm2C (deriv Z t) ≤ Real.exp (-x + 0.001*(b-x)) / 4
  small : ∀ t ∈ ball (0 : ℂ) 4, norm2C (deriv Z t) ≤ 1

private lemma sparse_valley_of_arm {Z f : ℂ → ℂ × ℂ} {x b ρ A : ℝ}
    (hx : 20 ≤ x) (hxb : x ≤ 64*(b-x)) (hbx : b ≤ 64*x)
    (hρ : 1 ≤ ρ) (hpoly : 40 * A * (2+x/6)^A ≤ Real.exp (0.00006*(x/6)))
    (hZ : Z = fun t => f ((Real.exp (-(5/6 : ℝ)*x) : ℂ)*t))
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hr : ∀ y : ℝ, |y| < ρ → realPair (f y))
    (hb : ∀ w ∈ ball (0 : ℂ) ρ, norm2C (f w) ≤
      A * (2 + x/6) ^ A * Real.exp (-(x/6)) * ‖w‖) :
    SparseZBounds Z x b := by
  let p := Real.exp (-(5/6 : ℝ)*x)
  let D := Real.exp (-x + 0.001*(b-x))
  have hp : 0 < p := Real.exp_pos _
  have hD : 0 < D := Real.exp_pos _
  have hD1 : D ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp6 : p*6 ≤ 1 := by
    rw [show p = (Real.exp (5/6*x))⁻¹ by dsimp [p]; rw [neg_mul,Real.exp_neg],
      inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith only [hx,Real.add_one_le_exp (5/6*x)]
  have hm : MapsTo (fun t : ℂ => (p:ℂ)*t) (ball 0 6) (ball 0 ρ) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_lt_mul_of_pos_left ht hp).trans_le (hp6.trans hρ)
  have hZ' : Z = f ∘ (fun t : ℂ => (p:ℂ)*t) := hZ
  have hdiff : DifferentiableOn ℂ Z (ball (0 : ℂ) 6) := by
    rw [hZ']; exact hd.comp ((differentiable_const _).mul differentiable_id).differentiableOn hm
  have hreal : ∀ y : ℝ, |y| < 6 → realPair (Z y) := by
    intro y hy
    rw [hZ',Function.comp_apply,← Complex.ofReal_mul]
    apply hr
    rw [abs_mul,abs_of_pos hp]
    exact (mul_lt_mul_of_pos_left hy hp).trans_le (hp6.trans hρ)
  have hzbd : ∀ w ∈ closedBall (0 : ℂ) (4+1), norm2C (Z w) ≤ D/8 := by
    intro w hw
    have hw' := hm (closedBall_subset_ball (by norm_num) hw)
    rw [hZ',Function.comp_apply]
    refine (hb _ hw').trans ?_
    rw [mem_closedBall_zero_iff] at hw
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    have he : Real.exp (-(x/6)) * p = Real.exp (-x) := by
      dsimp [p]; rw [← Real.exp_add]; congr 1; ring
    have hpoly' : 40 * A * (2+x/6)^A * Real.exp (-x) ≤ D := by
      refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      _ = (40 * A * (2 + x/6)^A * Real.exp (-x)) * ‖w‖ / 40 := by rw [← he]; ring
      _ ≤ D * ‖w‖ / 40 := by gcongr
      _ ≤ D / 8 := by nlinarith only [hw,hD]
  have hdb : ∀ t ∈ ball (0 : ℂ) 4, norm2C (deriv Z t) ≤ D/4 := by
    intro t ht
    refine (norm2C_deriv_le_of_closedBall (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num) (by positivity) hdiff hzbd t (ball_subset_closedBall ht)).trans ?_
    linarith
  exact ⟨hdiff,hreal,hdb,fun t ht => (hdb t ht).trans (by linarith)⟩


variable {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx c K : ℕ} {ω : T.Ω}

variable {anc : AnchorArcData T deg M_idx ω idx true}
  {extZ : AnchorExtZData T deg M_idx ω idx true anc K}

set_option maxHeartbeats 600000 in
theorem eventually_sparse_z_bounds (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx true) :
    ∀ᶠ n in atTop, SparseZBounds (anc.Z_in n) (T.x_off n ω) (T.b_edge n ω) := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  let A := max (4 * Real.sqrt 2 * anc.C_tr_in) anc.C_tr_in + 1
  have hx := (goodOmega_x_off_top hω).1
  have hx6 : Tendsto (fun n => T.x_off n ω / 6) atTop atTop :=
    hx.atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop n₀,anc.hmain_ev,hx.eventually_ge_atTop 20,
    hx6.eventually (sparse_valley_poly A)] with n hn hanc h₀ hpoly
  let x := T.x_off n ω
  have hl := hlaw n hn
  have h₁ := hl.2.2.2.1
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp hl.2.2.2.2.1
  have hrc := hl.2.2.2.2.2.2.2.2.2 (idx+1) hi 0 (Nat.zero_le _)
  have hord := hrc.2.2.1
  have hz := hrc.1.1
  simp only [↓reduceIte] at hanc
  obtain ⟨_,_,inn,_,_,_,hlast,_,hZ,_⟩ := hanc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let J := T.dateP n (idx+1) 0 ω
  have hlast' : (if !T.pOnLeft then J - (inn.idx (Fin.last inn.numBlocks) : ℤ)
        else J + (inn.idx (Fin.last inn.numBlocks) : ℤ)) = 0 := by
    change inn.idx (Fin.last inn.numBlocks) = J.natAbs at hlast
    dsimp only [J] at hlast ⊢
    rcases Bool.eq_false_or_eq_true T.pOnLeft with hp | hp <;>
      simp only [hp,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at hord ⊢ <;> omega
  have hbb := inn.boundary_bounds (Fin.last inn.numBlocks)
  dsimp only [J] at hlast'
  simp only [↓reduceIte,hlast',hz,zero_add] at hbb
  have hpos : 1 ≤ Real.exp (8 * ((2 - T.lam) / 1000) * (x/6)) := by
    have hlam := T.lam_lt_two
    apply Real.one_le_exp_iff.mpr
    have hκ : 0 < (2 - T.lam) / 1000 := by linarith
    have hx0 : 0 < x := by linarith only [h₀]
    positivity
  exact sparse_valley_of_arm h₀ (by linarith only [h₁,h₃,h₀]) (by linarith only [h₁,h₂])
    hpos hpoly hZ hbb.2.1 hbb.2.2.1 (fun w hw => (hbb.2.2.2.1 w hw).2)


private lemma sparse_velocity_eq {α x : ℝ} {u : ℝ × ℝ} {v : ℂ × ℂ}
    (ha : α ≠ 0) (hr : realPair v) (h : α • u = Real.exp x • rePair v) :
    ((α⁻¹ : ℝ) : ℂ) • v = (Real.exp (-x) : ℂ) • ofReal2 u := by
  have h' : rePair v = (Real.exp (-x) * α) • u := by
    rw [mul_smul,h,← mul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]
  have hc := hr.coe
  rw [h'] at hc
  rw [← hc]
  have hs (s : ℝ) : ofReal2 (s • u) = (s : ℂ) • ofReal2 u := by
    ext <;> simp [ofReal2]
  rw [hs,← mul_smul,← Complex.ofReal_mul,mul_comm _ (_*_),mul_assoc,mul_inv_cancel₀ ha,mul_one]

/-- The exact displacement of the valley in the entry parameter. -/
def sparseValley (anc : AnchorArcData T deg M_idx ω idx true) (n c : ℕ) : ℂ → ℂ × ℂ :=
  sparseDisp (anc.Z_in n) (T.t_move n (idx+1) c ω) (valleyAlpha T ω n (idx+1) c)

set_option maxHeartbeats 600000 in
private theorem eventually_sparse_valley_deriv (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hc1 : 1 ≤ c) (hc : c ≤ M_idx)
    (anc : AnchorArcData T deg M_idx ω idx true) :
    ∀ᶠ n in atTop, ∀ {R : ℝ}, SparseShiftAt T ω n (idx+1) c R →
      SparseZBounds (anc.Z_in n) (T.x_off n ω) (T.b_edge n ω) →
      deriv (sparseValley anc n c) 0 =
        (Real.exp (-T.x_off n ω) : ℂ) • ofReal2 (valleyWP T ω n (idx+1) c) := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop n₀,anc.hmain_ev] with n hn hanc
  intro R hshift hZ
  let s := T.t_move n (idx+1) c ω
  have hU : (valleyU T ω n).det ≠ 0 := by
    rw [valleyU,colMat_det]
    exact ((hlaw n hn).2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hR,_,_,_,_,_,_,_,_,_,_,_,hT,_,hgrid⟩ := hanc
  have hs : |s| < 6 := lt_trans hshift.ht (by norm_num)
  have hsb : (s : ℂ) ∈ ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω)) := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hs,hR]
  have hz : deriv (anc.Z_in n) (s : ℂ) ≠ 0 := by
    intro h
    have hdet := (hT s hsb).2.2.2.2.1
    rw [h] at hdet
    simp [Step3.det2C] at hdet
  have hv := jet_valley_velocity (s := (s : ℂ)) hU (anc.hY_def n) hz
  have hs' : rePair (deriv (anc.Y_arc n) (s : ℂ)) =
      valleyAlpha T ω n (idx+1) c • valleyV T ω n (idx+1) c := (hgrid c hc1 hc).2.2.1
  rw [hs',matApp_smul,valleyV,matApp_inv_cancel_right (isUnit_iff_ne_zero.mpr hU)] at hv
  have hmem : (s : ℂ) ∈ ball (0 : ℂ) 6 := by
    rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
  rw [sparseValley,sparseDisp_deriv (hZ.diff.differentiableAt (isOpen_ball.mem_nhds hmem))]
  exact sparse_velocity_eq hshift.hα (deriv_pair_im_zero_of_real hZ.diff hZ.real hs) hv

set_option maxHeartbeats 800000 in
/-- A common row arc gives the analytic germ and all exact lift comparisons. -/
theorem eventually_sparse_valley (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (hc1 : 1 ≤ c) (hc : c ≤ M_idx)
    (anc : AnchorArcData T deg M_idx ω idx true) :
    ∀ᶠ n in atTop, ∀ {M₀ C₁ R : ℝ}, LiftRules F (ks (T.sub n)) M₀ C₁ →
      SparseShiftAt T ω n (idx+1) c R → R ≤ 1/8 →
      SparseValleyAt T ω n (idx+1) c R (sparseValley anc n c) := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop n₀,eventually_sparse_z_bounds hω hi anc,
    eventually_sparse_valley_deriv hω hc1 hc anc,eventually_row_inner_motion hω hi anc]
    with n hn hz hv hm
  intro M₀ C₁ R rules hshift hR
  have hd := hz.diff.mono (ball_subset_ball (by norm_num : (7/2 : ℝ) ≤ 6))
  refine ⟨sparseDisp_diff hshift.ht hshift.ha hR hd,sparseDisp_zero _ _ _,hv hshift hz,?_,?_,?_⟩
  · exact fun _ hs => sparseDisp_real hshift.ht hshift.ha hR
      (fun y hy => hz.real y (by linarith)) hs
  · intro s hs
    have hb := sparseDisp_bound hshift.ht hshift.ha hR (by positivity) hd
      (fun t ht => hz.bound t (ball_subset_ball (by norm_num) ht)) hs
    refine hb.trans ?_
    exact le_of_eq (by ring)
  · intro l
    have hrc := (hlaw n hn).2.2.2.2.2.2.2.2.2 (idx+1) hi c hc
    have hco := (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l).1
    obtain ⟨hτ,ht⟩ := hshift.tiny l
    have h₁ := (hm rules hrc.1 _ (le_trans hshift.ht.le (by norm_num)) hshift.start).1
    have h₂ := (hm rules hco _ (sparseArg_real_lt hshift.ht hshift.ha hR hτ).le ht).1
    refine ⟨hτ,?_⟩
    rw [sparseValley,sparseDisp,sparseArg_real]
    exact sparse_lift_sub h₁ h₂

end

end SmallParameterStandardMap.R22.Step6
