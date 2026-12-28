module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2d_RecordChoice

@[expose] public section

/-!
# R22. Sampled exterior motion on a moving grid

The origin of the displacement used in the affine line germ is the actual
entry. Its evaluation is zero for a row, and the displacement of the
corrected column for a column. Only the displacement varies in this germ.
This file also evaluates the uniform curve and matrix limits at moving
arguments, including on the subsequences with fixed integer shift.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx K m : ℕ} {ω : T.Ω} {isP : Bool}
  {anc : AnchorArcData T deg M_idx ω idx isP}
  {extZ : AnchorExtZData T deg M_idx ω idx isP anc K}


section Definitions

/-- Row of the sample in the array, with index zero reserved for anchors. -/
def jetRow (_em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) : ℕ :=
  if isP then idx + 1 else m

def jetCol (_em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) : ℕ :=
  if isP then m else idx + 1

/-- Moving argument on the anchor arc. -/
def jetParam (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) : ℝ :=
  if isP then T.t_move n (jetRow em) (jetCol em) ω else T.s_move n (jetRow em) (jetCol em) ω

def jetLimit (_em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) : ℝ :=
  if isP then T.t_pos (m - 1) ω else T.s_pos (m - 1) ω

/-- Exterior date of the actual sample, before any column correction. -/
def jetExterior (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) : ℤ :=
  mainExterior T ω isP (jetRow em) (jetCol em) n

def jetHeight (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) : ℝ :=
  T.mainH n (jetRow em) (jetCol em) ω (jetExterior em n) + T.x_off n ω

def jetStart (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) : ℝ × ℝ :=
  T.mainVec n (jetRow em) (jetCol em) ω (jetExterior em n)

/-- Shift in the inward reading, so a step to the past decreases the shift. -/
def jetShift (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) : ℤ :=
  let o := if isP then T.extP_x n (idx + 1) 0 ω else T.extQ_x n 0 (idx + 1) ω
  if anc.EA.S.inwardFwd then jetExterior em n - o else o - jetExterior em n

/-- The affine exterior germ is based at the actual entry even on a corrected column. -/
def jetDisp (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) (s : ℝ) : ℝ × ℝ :=
  rePair (extZ.u_ext_Z n (jetShift em n) s - extZ.u_ext_Z n (jetShift em n) (jetParam em n) +
    (if isP then 0 else em.Φ_Q n (jetExterior em n) (ofReal2 (em.p₀_Q n))))

def jetVel (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) (s : ℝ) : ℝ × ℝ :=
  rePair (deriv (extZ.u_ext_Z n (jetShift em n)) (s : ℂ))

def jetVel0 (_em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) (s : ℝ) : ℝ × ℝ :=
  rePair (deriv (anc.u_ext n 0) (s : ℂ))

/-- The unnormalized germ transported from the sample exterior to the anchor exterior. -/
def jetLine (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) (s : ℝ) : ℝ × ℝ :=
  matApp (extZ.M_tr_Z n (jetShift em n) s)
    (mainLine hω isP (jetRow em) (jetCol em) n (jetDisp em n s))

def jetDen (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) (s : ℝ) : ℝ :=
  det2 (jetLine hω em n s) (jetVel0 em n s)

def jetCoeff (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) (s : ℝ) : ℝ :=
  det2 (eucComp (jetVel0 em n s)) ((jetDen hω em n s)⁻¹ • jetLine hω em n s)

/-- The sampled profile as a local function of the real arc parameter. -/
def sampledJetH (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) (s : ℝ) : ℝ :=
  (taylorRemZero (anc.U_o n) deg.q (s : ℂ)).re + jetCoeff hω em n s

end Definitions

lemma jet_indices (hidx : idx < M_idx) (hmM : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    jetRow em ≤ M_idx ∧ jetCol em ≤ M_idx := by
  cases isP
  · exact ⟨hmM, hidx⟩
  · exact ⟨hidx, hmM⟩

lemma jetParam_limit (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    Tendsto (jetParam em) atTop (𝓝 (jetLimit em)) ∧ |jetLimit em| < 3 := by
  obtain ⟨hr,hc⟩ := jet_indices hidx hmM em
  have mv := hω.moves (jetRow em) hr (jetCol em) hc
  obtain ⟨hl,_,hu,hl',_,hu',hs,ht⟩ := hω.intervals
  cases isP
  · exact ⟨mv.1 hm1, abs_lt.mpr ⟨hl.trans_lt (hs _).1, (hs _).2.trans_le hu⟩⟩
  · exact ⟨mv.2.1 hm1, abs_lt.mpr ⟨hl'.trans_lt (ht _).1, (ht _).2.trans_le hu'⟩⟩

lemma jetParam_mem (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop, |jetParam em n| < 7 / 2 := by
  obtain ⟨ht,hlt⟩ := jetParam_limit hω hidx hm1 hmM em
  exact ht.abs.eventually (gt_mem_nhds (by linarith))

lemma jetExterior_eq (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) :
    jetExterior em n = if anc.EA.S.inwardFwd then anc.EA.S.o_ext n + jetShift em n
      else anc.EA.S.o_ext n - jetShift em n := by
  rw [anc.hEA_o]
  unfold jetShift
  split <;> simp_all only [add_sub_cancel, sub_sub_cancel]

lemma jetEntry_bounds (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hidx : idx < M_idx) (hmM : m ≤ M_idx) (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop,
      IsConsistentSectionOrbit F (ks (T.sub n)) (T.mainOrb n (jetRow em) (jetCol em) ω)
        (T.mainH n (jetRow em) (jetCol em) ω) (T.mainVec n (jetRow em) (jetCol em) ω) ∧
      norm2 (jetStart em n) = 1 ∧ |jetHeight em n| ≤ hω.array_laws.choose ∧
      |jetShift em n| ≤ (K : ℤ) := by
  obtain ⟨hr,hc⟩ := jet_indices hidx hmM em
  obtain ⟨_,n₀,_,_,hlaw⟩ := hω.array_laws.choose_spec
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hrc := (hlaw n hn).2.2.2.2.2.2.2.2.2 (jetRow em) hr (jetCol em) hc
  refine ⟨hrc.1, (hrc.1.2 _).2.2.2.2.1, ?_, ?_⟩
  · have hh := hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    cases isP
    · exact hh.2.1
    · exact hh.1
  · have hh := hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine le_trans ?_ (Int.ofNat_le.mpr hK)
    dsimp only [jetShift]
    split
    · cases isP
      · exact hh.2.1
      · exact hh.1
    · rw [abs_sub_comm]
      cases isP
      · exact hh.2.1
      · exact hh.1

/-- Restriction of a complex vector-valued velocity to the real parameter. -/
lemma hasDerivAt_jetRePair {f : ℂ → ℂ × ℂ} {s : ℝ} (hf : DifferentiableAt ℂ f (s : ℂ)) :
    HasDerivAt (fun t : ℝ => rePair (f (t : ℂ))) (rePair (deriv f (s : ℂ))) s :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hf.hasDerivAt).comp_ofReal).prodMk
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hf.hasDerivAt).comp_ofReal)

lemma jetShift_regular (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop,
      HasDerivAt (jetDisp em n) (jetVel em n (jetParam em n)) (jetParam em n) ∧
      (extZ.M_tr_Z n (jetShift em n) (jetParam em n)).det = 1 ∧
      (∀ a b, DifferentiableAt ℝ (fun s => extZ.M_tr_Z n (jetShift em n) s a b) (jetParam em n)) ∧
      matApp (extZ.M_tr_Z n (jetShift em n) (jetParam em n)) (jetVel em n (jetParam em n)) =
        jetVel0 em n (jetParam em n) := by
  have hv : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc (-(K : ℤ)) K,
      ∀ s : ℝ, |s| < 4 →
        DifferentiableAt ℂ (extZ.u_ext_Z n j) (s : ℂ) ∧
        (extZ.M_tr_Z n j s).det = 1 ∧
        (∀ a b, DifferentiableAt ℝ (fun t => extZ.M_tr_Z n j t a b) s) ∧
        matApp (extZ.M_tr_Z n j s) (rePair (deriv (extZ.u_ext_Z n j) (s : ℂ))) = jetVel0 em n s := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hj' := abs_le.mpr (Finset.mem_Icc.mp hj)
    filter_upwards [extZ.hu_ev j hj',extZ.hM_ev j hj'] with n hu hM s hs
    refine ⟨hu.1.differentiableAt (isOpen_ball.mem_nhds ?_), hM s (abs_lt.mp hs)⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith
  filter_upwards [jetEntry_bounds hω hidx hmM hK em, jetParam_mem hω hidx hm1 hmM em, hv] with n hn ht hvn
  obtain ⟨hd,hr⟩ := hvn (jetShift em n) (Finset.mem_Icc.mpr (abs_le.mp hn.2.2.2)) (jetParam em n) (by linarith)
  let c := if isP then (0 : ℂ × ℂ) else em.Φ_Q n (jetExterior em n) (ofReal2 (em.p₀_Q n))
  refine ⟨?_,hr⟩
  have h := ((hasDerivAt_jetRePair hd).sub_const
    (rePair (extZ.u_ext_Z n (jetShift em n) (jetParam em n)))).add_const (rePair c)
  exact h

lemma jetDisp_sample (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) :
    jetDisp em n (jetParam em n) =
      rePair (if isP then 0 else em.Φ_Q n (jetExterior em n) (ofReal2 (em.p₀_Q n))) := by
  rw [jetDisp, sub_self, zero_add]

lemma jetDisp_small (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop, norm2 (jetDisp em n (jetParam em n)) ≤ Real.exp (-187 * T.D_band n ω) := by
  cases isP
  · filter_upwards [em.hQ_exact rfl] with n hn
    obtain ⟨_,_,_,ho,_,_,_,_,_,hb,_,hp,_⟩ := hn
    rw [jetDisp_sample]
    exact (hb _ hp _ ho).1
  · exact Eventually.of_forall fun n => by
      rw [jetDisp_sample]
      simpa [rePair,norm2,normSq2] using (Real.exp_pos (-187 * T.D_band n ω)).le

lemma jetDisp_tendsto (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    Tendsto (fun n => jetDisp em n (jetParam em n)) atTop (𝓝 (0, 0)) := by
  have ht := Real.tendsto_exp_atBot.comp
    (hω.D_top.const_mul_atTop_of_neg (show (-187 : ℝ) < 0 by norm_num))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [jetDisp_small em] with n hn
  apply le_trans _ hn
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  constructor <;> rw [← Real.sqrt_sq_eq_abs] <;> apply Real.sqrt_le_sqrt <;>
    unfold normSq2 <;> nlinarith [sq_nonneg (jetDisp em n (jetParam em n)).1,
      sq_nonneg (jetDisp em n (jetParam em n)).2]

private lemma jet_matApp_deriv (B : Matrix (Fin 2) (Fin 2) ℝ) {v : ℝ → ℝ × ℝ} {s : ℝ}
    (hv : DifferentiableAt ℝ v s) :
    HasDerivAt (fun t => matApp B (v t)) (matApp B (deriv v s)) s := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hv.hasDerivAt
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hv.hasDerivAt
  exact ((h1.const_mul (B 0 0)).add (h2.const_mul (B 0 1))).prodMk
    ((h1.const_mul (B 1 0)).add (h2.const_mul (B 1 1)))

/-- At the anchor exterior the limit of the acceleration is the derivative
of the limiting physical velocity. -/
lemma jetVel0_limits (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    let γ := anc.EA.C_canon.Γ 0
    (∀ᶠ n in atTop, DifferentiableAt ℝ (jetVel0 em n) (jetParam em n)) ∧
    Tendsto (fun n => jetVel0 em n (jetParam em n)) atTop
      (𝓝 (matApp B (deriv γ (jetLimit em)))) ∧
    Tendsto (fun n => deriv (jetVel0 em n) (jetParam em n)) atTop
      (𝓝 (matApp B (deriv (deriv γ) (jetLimit em)))) := by
  intro B γ
  obtain ⟨ht,hlt⟩ := jetParam_limit hω hidx hm1 hmM em
  have htn : Tendsto (fun n => (jetParam em n : ℂ)) atTop (𝓝[closedBall (0 : ℂ) 4] (jetLimit em : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
    filter_upwards [jetParam_mem hω hidx hm1 hmM em] with n hn
    rw [mem_closedBall, dist_zero_right, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hd : ∀ᶠ n in atTop, HasDerivAt (jetVel0 em n)
      (rePair (deriv (deriv (anc.u_ext n 0)) (jetParam em n : ℂ))) (jetParam em n) := by
    filter_upwards [anc.harm_full 4 (by norm_num), jetParam_mem hω hidx hm1 hmM em] with n hu hn
    apply hasDerivAt_jetRePair
    apply ((hu.2.1 0 (Nat.zero_le _)).1.analyticAt (isOpen_ball.mem_nhds ?_)).deriv.differentiableAt
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hc : Continuous rePair := Complex.continuous_re.comp continuous_fst |>.prodMk
    (Complex.continuous_re.comp continuous_snd)
  have heq : (fun s : ℝ => rePair (deriv (anc.u_canon 0) (s : ℂ))) = fun s => matApp B (deriv γ s) := by
    funext s
    rw [(deriv_u_canon_ne_zero anc.EA anc.hcanon_diff anc.hcanon_real 0 s).1]
    rfl
  have ha := (anc.hcanon_diff 0).analyticAt (jetLimit em : ℂ)
  have heq' : rePair (deriv (deriv (anc.u_canon 0)) (jetLimit em : ℂ)) =
      matApp B (deriv (deriv γ) (jetLimit em)) := by
    have h1 := hasDerivAt_jetRePair ha.deriv.differentiableAt
    rw [heq] at h1
    exact h1.unique (jet_matApp_deriv B (anc.EA.C_canon.analytic 0 _ trivial).deriv.differentiableAt)
  obtain ⟨_,h1,h2⟩ := anc.hunif 0 4 (by norm_num)
  have hl := hc.continuousAt.tendsto.comp (h1.tendsto_comp ha.deriv.continuousAt.continuousWithinAt htn)
  have hl' := hc.continuousAt.tendsto.comp (h2.tendsto_comp ha.deriv.deriv.continuousAt.continuousWithinAt htn)
  refine ⟨hd.mono (fun _ h => h.differentiableAt), ?_, ?_⟩
  · rw [← congrFun heq (jetLimit em)]
    exact hl
  · rw [← heq']
    exact hl'.congr' (hd.mono fun _ h => h.deriv.symm)

/-- Analyticity of the limiting transfer, for either sign of the finite shift. -/
private lemma jet_canon_transfer_analyticAt {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.det ≠ 0) {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ} {μ : ℝ}
    (G : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ μ) (k : ℤ) (s : ℝ) :
    ∀ a b, AnalyticAt ℝ (fun t => canonPhysTransferToZero B G k t a b) s := by
  have hmul {U V : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
      (hu : ∀ a b, AnalyticAt ℝ (fun t => U t a b) s)
      (hv : ∀ a b, AnalyticAt ℝ (fun t => V t a b) s) :
      ∀ a b, AnalyticAt ℝ (fun t => (U t * V t) a b) s := by
    intro a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hu a 0).mul (hv 0 b)).add ((hu a 1).mul (hv 1 b))
  have hstep (j : ℤ) : ∀ a b, AnalyticAt ℝ (fun t => canonPhysStepMat B G j t a b) s := by
    unfold canonPhysStepMat
    refine hmul (U := fun t => B * scheduleLiftDeriv A d (i₀ + j) (G.Γ j t)) (V := fun _ => B⁻¹)
      ?_ (fun _ _ => analyticAt_const)
    refine hmul (U := fun _ => B) (V := fun t => scheduleLiftDeriv A d (i₀ + j) (G.Γ j t))
      (fun _ _ => analyticAt_const) ?_
    have hcos : AnalyticAt ℝ (fun t => Real.cos (G.Γ j t).1) s :=
      Real.analyticAt_cos.comp (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (G.analytic j s trivial))
    intro a b
    fin_cases a <;> fin_cases b
    · exact analyticAt_const.add (analyticAt_const.mul hcos)
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
  have hinv (j : ℤ) : ∀ a b, AnalyticAt ℝ (fun t => (canonPhysStepMat B G j t)⁻¹ a b) s := by
    have hdet (t : ℝ) : (canonPhysStepMat B G j t).det = 1 := by
      rw [canonPhysStepMat, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
        show (scheduleLiftDeriv A d (i₀ + j) (G.Γ j t)).det = 1 by simp [scheduleLiftDeriv, Matrix.det_fin_two],
        mul_one, Ring.inverse_eq_inv', mul_inv_cancel₀ hB]
    intro a b
    simp_rw [← adj2_eq_inv_of_det_one (hdet _)]
    fin_cases a <;> fin_cases b
    · exact hstep j 1 1
    · exact (hstep j 0 1).neg
    · exact (hstep j 1 0).neg
    · exact hstep j 0 0
  cases k with
  | ofNat n =>
    induction n with
    | zero => exact fun _ _ => analyticAt_const
    | succ n ih => exact hmul ih (hinv n)
  | negSucc n =>
    induction n with
    | zero => exact hstep (-1)
    | succ n ih => exact hmul ih (hstep (.negSucc (n + 1)))

/-- The three limits required by the sampled line theorem along *any* subsequence
with constant signed shift. The outward maps are centered at the uncorrected
entry throughout. -/
theorem jetShift_limits (hC : 0 < C) (hDp : 0 < D_plus)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (k : ℤ)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (hsh : ∀ n, jetShift em (σ n) = k) :
    let S := anc.EA.S
    let B := inwardFrame S.s₀ S.inwardFwd
    let G := anc.EA.C_canon
    let A := anc.EA.A
    let d := anc.EA.d
    let i₀ := (anc.EA.i_sched.val : ℤ)
    let orb n := T.mainOrb n (jetRow em) (jetCol em) ω
    let g := mainOutward T isP
    let t := jetLimit em
    Tendsto (fun n => jetVel em (σ n) (jetParam em (σ n))) atTop (𝓝 (matApp B (deriv (G.Γ k) t))) ∧
    (∀ u : ℕ,
      let z := scheduleTwoSidedOrb A d (i₀ + k) (G.Γ k t) (-(u : ℤ))
      let j := i₀ + k - ((u + 1 : ℕ) : ℤ)
      (∀ a b, Tendsto (fun n =>
        outwardStepMat F (ks (T.sub (σ n))) (orb (σ n)) (jetExterior em (σ n)) g u a b) atTop
        (𝓝 ((B * invStepDerivMat A d j z * B⁻¹) a b))) ∧
      (∀ v a b, Tendsto (fun n =>
        outwardStepD2 F (ks (T.sub (σ n))) (orb (σ n)) (jetExterior em (σ n)) g u v a b) atTop
        (𝓝 ((B * invStepDerivMatD A d j z (matApp B⁻¹ v) * B⁻¹) a b)))) ∧
    (∀ a b, Tendsto (fun n => extZ.M_tr_Z (σ n) (jetShift em (σ n)) (jetParam em (σ n)) a b)
        atTop (𝓝 (canonPhysTransferToZero B G k t a b)) ∧
      Tendsto (fun n => deriv (fun s => extZ.M_tr_Z (σ n) (jetShift em (σ n)) s a b) (jetParam em (σ n)))
        atTop (𝓝 (deriv (fun s => canonPhysTransferToZero B G k s a b) t))) := by
  intro S B G A d i₀ orb g t
  have hb := hσ.tendsto_atTop.eventually (jetEntry_bounds hω hidx hmM hK em)
  have hk : |k| ≤ (K : ℤ) := by
    obtain ⟨n,hn⟩ := hb.exists
    rw [← hsh n]
    exact hn.2.2.2
  have ht : Tendsto (jetParam em) atTop (𝓝[Set.Icc (-(7 / 2 : ℝ)) (7 / 2)] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (jetParam_limit hω hidx hm1 hmM em).1
      ((jetParam_mem hω hidx hm1 hmM em).mono fun _ h => abs_le.mp h.le)
  refine ⟨?_,?_,?_⟩
  · have hc := (jet_matApp_deriv B (G.analytic k t trivial).deriv.differentiableAt).continuousAt
    have hv := (extZ.hu_deriv_unif k hk).tendsto_comp hc.continuousWithinAt ht
    simp only [jetVel, hsh]
    exact hv.comp hσ.tendsto_atTop
  · have heq : ∀ n, jetExterior em (σ n) =
        if S.inwardFwd then S.o_ext (σ n) + k else S.o_ext (σ n) - k := fun n => by
      rw [jetExterior_eq em (σ n), hsh n]
    have hlim := outward_A_DA_converges hC anc.EA (t_lim := t) hσ k (orb_rc := fun n => orb (σ n))
      (by rw [anc.hEA_ks]; exact hb.mono fun _ hn j => (hn.1.2 j).1)
      (by rw [anc.hEA_ks]; exact hb.mono fun _ hn j => (hn.1.2 j).2.2.1)
      (by rw [anc.hEA_ks]; exact hσ.tendsto_atTop.eventually em.hsh_0)
      (by rw [anc.hEA_ks]; exact em.hs_0.comp hσ.tendsto_atTop)
      (by rw [anc.hEA_ks]; exact em.hq_0.comp hσ.tendsto_atTop)
      (by rw [anc.hEA_ks]; exact em.hp_0.comp hσ.tendsto_atTop)
      (anchor_hK_all T hDp hω hidx anc)
    simp only [heq, show g = S.inwardFwd from anc.hEA_fwd.symm]
    rw [anc.hEA_ks] at hlim
    exact hlim
  · intro a b
    have ha := jet_canon_transfer_analyticAt (inwardFrame_det_ne_zero S.hs₀ S.inwardFwd) G k t a b
    obtain ⟨h1,h2⟩ := extZ.hM_unif k hk a b
    simp only [hsh]
    exact ⟨(h1.tendsto_comp ha.continuousAt.continuousWithinAt ht).comp hσ.tendsto_atTop,
      (h2.tendsto_comp ha.deriv.continuousAt.continuousWithinAt ht).comp hσ.tendsto_atTop⟩

end

end SmallParameterStandardMap.R22.Step6
