module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b1b1_DeepStepMatch
public import SmallParameterStandardMap.Convergence.R22.Step6a3b1a2_SparsePInterface
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2c2_JetDeterminant

@[expose] public section

/-!
# R22 Step 6a3b1b2. Changing the base point of the P parameter

The row and entry parameters measure displacement along the same physical axis
in two different normalizations. Their exact ratio fixes both the tiny
positions and the velocity after changing the base point.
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

/-- The change from entry to anchor parameter. -/
def sparseArg (t α : ℝ) (s : ℂ) : ℂ := t + ((α⁻¹ : ℝ) : ℂ) * s

/-- Entry-based displacement, expressed in the physical coordinates. -/
def sparseDisp (f : ℂ → ℂ × ℂ) (t α : ℝ) (s : ℂ) : ℂ × ℂ :=
  f (sparseArg t α s) - f t

lemma sparseArg_real (t α s : ℝ) :
    sparseArg t α s = ((t + α⁻¹ * s : ℝ) : ℂ) := by
  simp only [sparseArg,Complex.ofReal_add,Complex.ofReal_mul]

lemma sparseArg_shift_le {t α : ℝ} (ha : |α⁻¹| ≤ 2) (s : ℂ) :
    ‖sparseArg t α s - t‖ ≤ 2 * ‖s‖ := by
  rw [sparseArg,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

lemma sparseArg_mem {t α R : ℝ} (ht : |t| < 3) (ha : |α⁻¹| ≤ 2) (hR : R ≤ 1/8)
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) R) : sparseArg t α s ∈ ball (0 : ℂ) (7/2) := by
  rw [mem_ball_zero_iff] at hs ⊢
  have h := norm_le_norm_sub_add (sparseArg t α s) (t : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,ht,sparseArg_shift_le (t := t) ha s,hs,hR]

lemma sparseArg_real_lt {t α R s : ℝ} (ht : |t| < 3) (ha : |α⁻¹| ≤ 2) (hR : R ≤ 1/8)
    (hs : |s| < R) : |t + α⁻¹ * s| < 7/2 := by
  have h := sparseArg_mem ht ha hR (s := (s : ℂ))
    (by rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs])
  rwa [sparseArg_real,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] at h

lemma sparseArg_hasDeriv (t α : ℝ) (s : ℂ) :
    HasDerivAt (sparseArg t α) ((α⁻¹ : ℝ) : ℂ) s := by
  unfold sparseArg
  simpa only [mul_one] using
    (((hasDerivAt_id' s).const_mul ((α⁻¹ : ℝ) : ℂ)).const_add (t : ℂ))

lemma sparseDisp_zero (f : ℂ → ℂ × ℂ) (t α : ℝ) : sparseDisp f t α 0 = 0 := by
  simp [sparseDisp,sparseArg]

lemma sparseDisp_deriv {f : ℂ → ℂ × ℂ} {t α : ℝ} (hd : DifferentiableAt ℂ f (t : ℂ)) :
    deriv (sparseDisp f t α) 0 = ((α⁻¹ : ℝ) : ℂ) • deriv f t := by
  have h₀ : sparseArg t α 0 = t := by simp [sparseArg]
  have hd' : HasDerivAt f (deriv f t) (sparseArg t α 0) := h₀.symm ▸ hd.hasDerivAt
  exact ((hd'.scomp 0 (sparseArg_hasDeriv t α _)).sub_const (f t)).deriv

lemma sparseDisp_diff {f : ℂ → ℂ × ℂ} {t α R : ℝ} (ht : |t| < 3) (ha : |α⁻¹| ≤ 2)
    (hR : R ≤ 1/8) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) (7/2))) :
    DifferentiableOn ℂ (sparseDisp f t α) (ball (0 : ℂ) R) := by
  intro s hs
  exact (((hf.differentiableAt (isOpen_ball.mem_nhds (sparseArg_mem ht ha hR hs))).comp s
    (sparseArg_hasDeriv t α s).differentiableAt).sub_const (f t)).differentiableWithinAt

lemma sparseDisp_real {f : ℂ → ℂ × ℂ} {t α R : ℝ} (ht : |t| < 3) (ha : |α⁻¹| ≤ 2)
    (hR : R ≤ 1/8) (hf : ∀ y : ℝ, |y| < 7/2 → realPair (f y))
    {s : ℝ} (hs : |s| < R) : realPair (sparseDisp f t α s) := by
  rw [sparseDisp,sparseArg_real]
  obtain ⟨h₁,h₂⟩ := hf t (by linarith)
  obtain ⟨h₃,h₄⟩ := hf _ (sparseArg_real_lt ht ha hR hs)
  simp only [realPair,Prod.fst_sub,Prod.snd_sub,Complex.sub_im,h₁,h₂,h₃,h₄,sub_zero,and_self]

lemma sparseDisp_bound {f : ℂ → ℂ × ℂ} {t α R M : ℝ} (ht : |t| < 3) (ha : |α⁻¹| ≤ 2)
    (hR : R ≤ 1/8) (hM : 0 ≤ M) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) (7/2)))
    (hb : ∀ w ∈ ball (0 : ℂ) (7/2), norm2C (deriv f w) ≤ M) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) R) : norm2C (sparseDisp f t α s) ≤ 4 * M * ‖s‖ := by
  have hm : (t : ℂ) ∈ ball (0 : ℂ) (7/2) := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]; linarith
  have hg := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hf.differentiableAt (isOpen_ball.mem_nhds hw))
    (fun w hw => (Step2.norm_le_norm2C _).trans (hb w hw))
    (convex_ball (0 : ℂ) (7/2)) hm (sparseArg_mem ht ha hR hs)
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  refine (Step2.norm2C_le_sqrt2_norm _).trans ?_
  calc
    _ ≤ 2 * (M * (2 * ‖s‖)) := mul_le_mul h2
      (hg.trans (mul_le_mul_of_nonneg_left (sparseArg_shift_le ha _) hM)) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma sparse_lift_sub {k : ℝ} {z₀ z₁ z₂ : Torus} {u₁ u₂ : ℂ × ℂ}
    (h₁ : LiftMatch F k z₀ z₁ u₁ 0) (h₂ : LiftMatch F k z₀ z₂ u₂ 0) :
    LiftMatch F k z₁ z₂ (u₂ - u₁) 0 := by
  obtain ⟨h₁,m₁,hx₁,hy₁⟩ := h₁
  obtain ⟨h₂,m₂,hx₂,hy₂⟩ := h₂
  refine ⟨h₁.symm.trans h₂,m₂-m₁,?_⟩
  simp only [Int.cast_sub,Prod.fst_sub,Prod.snd_sub,Complex.sub_re,Prod.fst_zero,Prod.snd_zero,
    Complex.zero_re] at *
  constructor <;> linarith

private lemma sparse_lift_add {k : ℝ} {z₀ z₁ z₂ : Torus} {u₁ u₂ : ℂ × ℂ}
    (h₁ : LiftMatch F k z₀ z₁ u₁ 0) (h₂ : LiftMatch F k z₁ z₂ u₂ 0) :
    LiftMatch F k z₀ z₂ (u₁ + u₂) 0 := by
  obtain ⟨h₁,m₁,hx₁,hy₁⟩ := h₁
  obtain ⟨h₂,m₂,hx₂,hy₂⟩ := h₂
  refine ⟨h₁.trans h₂,m₁+m₂,?_⟩
  simp only [Int.cast_add,Prod.fst_add,Prod.snd_add,Complex.add_re,Prod.fst_zero,Prod.snd_zero,
    Complex.zero_re] at *
  constructor <;> linarith


private lemma sparse_lift_peak {k : ℝ} {z₀ z₁ : Torus} {v : ℝ × ℝ} {H x d t : ℝ}
    (hs : (F.sec k).sheet z₁ = (F.sec k).sheet z₀)
    (hm : ∃ m : ℤ, (F.phaseLift k z₁ + (m : ℝ) - F.phaseLift k z₀,
        (F.sec k).energy z₁ - (F.sec k).energy z₀) = (Real.exp (-H - x) * t / d) • v) :
    LiftMatch F k z₀ z₁ ((t : ℂ) • ofReal2 ((Real.exp (-(H+x)) / d) • v)) 0 := by
  obtain ⟨m,h⟩ := hm
  rw [neg_add,← sub_eq_add_neg] -- normalize the exponential
  refine ⟨hs.symm,m,?_⟩
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [ofReal2,-Complex.ofReal_exp] at h₁ h₂ ⊢
  constructor
  · linear_combination -h₁
  · linear_combination -h₂

private lemma sparse_scaling_eq {H H₀ d d₀ x t s : ℝ} {v : ℝ × ℝ}
    (hd : d ≠ 0) (hd₀ : d₀ ≠ 0) :
    ((t + (Real.exp (H-H₀) * (d/d₀))⁻¹ * s : ℝ) : ℂ) •
      ofReal2 ((Real.exp (-(H₀+x)) / d₀) • v) =
    (t : ℂ) • ofReal2 ((Real.exp (-(H₀+x)) / d₀) • v) +
    (s : ℂ) • ofReal2 ((Real.exp (-(H+x)) / d) • v) := by
  have he : Real.exp (-(H₀+x)) = Real.exp (H-H₀) * Real.exp (-(H+x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hscale : (Real.exp (H-H₀) * (d/d₀))⁻¹ * (Real.exp (-(H₀+x)) / d₀) =
      Real.exp (-(H+x)) / d := by
    rw [he]; field_simp
  rw [← hscale,Complex.ofReal_add,Complex.ofReal_mul,add_smul]
  congr 1
  rw [mul_comm, mul_smul]
  congr 1
  ext <;> simp [ofReal2] <;> ring


variable {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx c K : ℕ} {ω : T.Ω}

variable {anc : AnchorArcData T deg M_idx ω idx true}
  {extZ : AnchorExtZData T deg M_idx ω idx true anc K}

/-- The two peak positions in the common row chart. -/
structure SparseShiftAt
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) (R : ℝ) : Prop where
  ht : |T.t_move n r c ω| < 3
  hα : valleyAlpha T ω n r c ≠ 0
  ha : |(valleyAlpha T ω n r c)⁻¹| ≤ 2
  start :
    let J := T.dateP n r 0 ω
    LiftMatch F (ks (T.sub n)) (T.mainOrb n r 0 ω J) (T.mainOrb n r c ω J)
      ((T.t_move n r c ω : ℂ) • ofReal2 (sparsePeakVelocity T ω n r)) 0
  tiny : ∀ l : Fin 216,
    let J := T.dateP n r 0 ω
    let τ := T.tinyParam n r c l ω
    |τ| < R ∧ LiftMatch F (ks (T.sub n)) (T.mainOrb n r 0 ω J) (T.tinyOrbP n r c l ω J)
      (((T.t_move n r c ω + (valleyAlpha T ω n r c)⁻¹ * τ : ℝ) : ℂ) •
        ofReal2 (sparsePeakVelocity T ω n r)) 0

set_option maxHeartbeats 900000 in
theorem eventually_sparse_shift
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hq_le : deg.q ≤ M_idx)
    (hi : idx < M_idx) (hc1 : 1 ≤ c) (hc : c ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n in atTop, SparseShiftAt T ω n (idx+1) c R := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  obtain ⟨ht,hlim⟩ := jetParam_limit hω hi hc1 hc em
  have ha := ((valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim hDp hDm hω
    deg hq_le).2 (idx+1) hi c hc).2.2
  have htiny : Tendsto (fun n => Real.exp (-1.6 * (T.b_edge n ω - T.x_off n ω)))
      atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((goodOmega_x_off_top hω).2.const_mul_atTop
        (by norm_num : (0 : ℝ) < 1.6)))
  filter_upwards [eventually_ge_atTop n₀,ht.abs.eventually (gt_mem_nhds hlim),
    ha.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1)),htiny.eventually (gt_mem_nhds hR)]
    with n hn ht ha hs
  let r := idx + 1
  let k := ks (T.sub n)
  let J := T.dateP n r 0 ω
  let J' := T.dateP n r c ω
  have hr := (hlaw n hn).2.2.2.2.2.2.2.2.2 r hi
  have hrc := hr c hc
  have hα : 0 < valleyAlpha T ω n r c := lt_trans (by norm_num : (0 : ℝ) < 1/2) ha
  have hα' : |(valleyAlpha T ω n r c)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hα)]
    exact (inv_le_comm₀ hα (by norm_num)).mpr (by rw [← one_div]; exact ha.le)
  obtain ⟨hJ,hsh,hpos⟩ := hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJ' : J = J' := hJ
  have hd : det2 (T.mainVec n r c ω J') (T.axisP n ω) ≠ 0 :=
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hrc.2.2.2.2.2.1).ne'
  have hd₀ : det2 (T.mainVec n r 0 ω J) (T.axisP n ω) ≠ 0 :=
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) (hr 0 (Nat.zero_le _)).2.2.2.2.2.1).ne'
  have hbase : LiftMatch F k (T.mainOrb n r 0 ω J) (T.mainOrb n r c ω J)
      ((T.t_move n r c ω : ℂ) • ofReal2 (sparsePeakVelocity T ω n r)) 0 := by
    simp only [sparsePeakVelocity,centralVel,transferMat_self,matApp_one]
    rw [← hJ] at hsh hpos
    exact sparse_lift_peak hsh hpos
  refine ⟨ht,hα.ne',hα',hbase,?_⟩
  intro l
  have hl := hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l
  refine ⟨lt_of_le_of_lt hl.2.2.1 hs,?_⟩
  have hlift : LiftMatch F k (T.mainOrb n r c ω J') (T.tinyOrbP n r c l ω J')
      ((T.tinyParam n r c l ω : ℂ) • ofReal2 ((Real.exp (-(T.mainH n r c ω J' + T.x_off n ω)) /
        det2 (T.mainVec n r c ω J') (T.axisP n ω)) • T.axisP n ω)) 0 :=
    sparse_lift_peak hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbase' := hbase
  rw [hJ'] at hbase'
  have he := sparse_lift_add hbase' hlift
  simp only [valleyAlpha,sparsePeakVelocity,centralVel,transferMat_self,matApp_one] at he ⊢
  rw [sparse_scaling_eq hd hd₀]
  change LiftMatch F k (T.mainOrb n r 0 ω J) (T.tinyOrbP n r c l ω J) _ _
  dsimp only [J,J',r] at he ⊢
  dsimp only [r] at hJ
  rw [hJ] at he ⊢
  exact he

end

end SmallParameterStandardMap.R22.Step6
