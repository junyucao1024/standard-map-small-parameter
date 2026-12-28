module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2c3_JetNormalization

@[expose] public section

/-!
# R22. Limits of sampled exterior jets

The record first reaches a growing depth at a date escaping every fixed
window. This permits the sampled coefficient convergence theorem to be
applied with the *same* stop as the local comparison. The analytic
remainder and its derivative then give the two marked profile limits.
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


open SmallParameterStandardMap.R27.Step6

/-- A fixed number of steps can see only a bounded record depth, in either
time direction. The start of a backward step is indexed by its end date. -/
lemma HasRecordStop.depth_le {k : ℝ} {orb : ℤ → Torus} {h : ℤ → ℝ}
    {e : ℤ → ℝ × ℝ} {o : ℤ} {g : Bool} {l B : ℝ} {M N : ℕ}
    (hr : HasRecordStop F k orb (e o) o g l B N)
    (hc : IsConsistentSectionOrbit F k orb h e) (hB : 1 ≤ B) (hM : N ≤ M) :
    (97 / 100 : ℝ) * l ≤ (M : ℝ) * (Real.sqrt 2 * (2 * (B * (2 + (M : ℝ)) ^ B))) := by
  let R := Real.sqrt 2 * (2 * (B * (2 + (M : ℝ)) ^ B))
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hR : 0 ≤ R := by unfold R; positivity
  have hstep : ∀ j ≤ N, |h (outwardDate o g j + 1) - h (outwardDate o g j)| ≤ R := by
    intro j hj
    let i := outwardDate o g j
    have hi := hc.2 i
    have hd := abs_sub_height_le_log_eucOpNorm hi.2.2.2.1 hi.2.2.2.2.1
      (hc.2 (i + 1)).2.2.2.2.1 hi.2.2.2.2.2.1
    refine hd.trans ((Real.log_le_self (mul_nonneg (Real.sqrt_nonneg _) (eucOpNorm_nonneg _))).trans ?_)
    refine mul_le_mul_of_nonneg_left ((eucOpNorm_returnDeriv_le_two_mul_stepBound hc i).trans ?_)
      (Real.sqrt_nonneg _)
    have hjM : (j : ℝ) ≤ M := by exact_mod_cast hj.trans hM
    exact mul_le_mul_of_nonneg_left (((hr.2.2 j hj).2.2.2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (add_le_add_right hjM 2) hB0) hB0)) zero_le_two
  have htel : ∀ j ≤ N, h o - h (outwardDate o g j) ≤ (j : ℝ) * R := by
    intro j
    induction j with
    | zero => simp [outwardDate_zero]
    | succ j ih =>
      intro hj
      have hp := ih (Nat.le_of_succ_le hj)
      have hdiff : h (outwardDate o g j) - h (outwardDate o g (j+1)) ≤ R := by
        cases g with
        | false =>
          have h1 := (abs_le.mp (hstep j (Nat.le_of_succ_le hj))).1
          rw [show outwardDate o false (j+1) = outwardDate o false j + 1 by
            simp [outwardDate,add_assoc]]
          linarith only [h1]
        | true =>
          have h1 := (abs_le.mp (hstep (j+1) hj)).2
          rwa [show outwardDate o true (j+1) + 1 = outwardDate o true j by
            simp [outwardDate]; omega] at h1
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add hp hdiff)
  refine hr.1.trans (Finset.sup'_le _ _ fun j hj => ?_)
  have hjN := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  change -Real.log (norm2 (matApp (transferMat (F.sec k).returnDeriv orb o
    (outwardDate o g j)) (e o))) ≤ (M : ℝ) * R
  rw [transferMat_e_eq hc,Step4a.norm2_smul,abs_of_pos (Real.exp_pos _),
    (hc.2 _).2.2.2.2.1,mul_one,Real.log_exp,neg_sub]
  exact (htel j hjN).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjN.trans hM) hR)

/-- The chosen stops escape to infinity on every fixed grid entry. -/
theorem mainStop_tendsto (hω : GoodTwoPeakOmega T D_exc M_idx ω) (isP : Bool)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    Tendsto (mainStop hω isP r c) atTop atTop := by
  obtain ⟨_,n₀,hB,_,hlaw⟩ := hω.array_laws.choose_spec
  let B := hω.array_laws.choose
  have ht := (goodOmega_x_off_top hω).2.const_mul_atTop (by norm_num : (0 : ℝ) < 97 / 100)
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [mainStop_spec hω isP hr hc,eventually_ge_atTop n₀,
    ht.eventually (eventually_gt_atTop ((M : ℝ) * (Real.sqrt 2 * (2 * (B * (2 + (M : ℝ)) ^ B)))))]
      with n hn hn₀ hgt
  have hcons := ((hlaw n hn₀).2.2.2.2.2.2.2.2.2 r hr c hc).1
  exact le_of_not_gt fun hlt => hgt.not_ge (hn.depth_le hcons hB hlt.le)


/-- Both sampled coefficient limits, with the secant series at the
limiting parameter. The exterior time shift need not be constant. -/
theorem jetCoeff_limits (hC : 0 < C) (hDp : 0 < D_plus)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m)
    {E : ℝ × ℝ} {χ : ℝ}
    (hbr : (inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd).det *
      det2 E (deriv (anc.EA.C_canon.Γ 0) (jetLimit em)) = 1)
    (hreg : IsScheduleRegular anc.EA.A anc.EA.d
      (anc.EA.i_sched, radianLiftProj (anc.EA.C_canon.Γ 0 (jetLimit em)))
      E (deriv (anc.EA.C_canon.Γ 0) (jetLimit em)) χ) :
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    let G := anc.EA.C_canon
    let t := jetLimit em
    let c := B.det * det2 (curveCompSeq B G 0 t) E
    Summable (scheduleSecantTerm anc.EA.A anc.EA.d anc.EA.i_sched.val
      (G.Γ 0 t) E (deriv (G.Γ 0) t) 0) ∧
    Tendsto (fun n => jetCoeff hω em n (jetParam em n)) atTop (𝓝 c) ∧
    Tendsto (fun n => deriv (jetCoeff hω em n) (jetParam em n)) atTop
      (𝓝 (B.det * scheduleSignedSecant anc.EA.A anc.EA.d anc.EA.i_sched.val
        (G.Γ 0 t) E (deriv (G.Γ 0) t) 0 -
        B.det * det2 E (deriv (curveCompSeq B G 0) t + c • deriv (deriv (G.Γ 0)) t))) := by
  obtain ⟨hr,hc⟩ := jet_indices hidx hmM em
  have hB := inwardFrame_det_ne_zero anc.EA.S.hs₀ anc.EA.S.inwardFwd
  obtain ⟨_,_,hB1,_,_⟩ := hω.array_laws.choose_spec
  have hb := jetEntry_bounds hω hidx hmM hK em
  have hs := mainStop_spec hω isP hr hc
  have hd := jetShift_regular hω hidx hm1 hmM hK em
  obtain ⟨hv,hv₀,hv₀'⟩ := jetVel0_limits hω hidx hm1 hmM em
  let orb n := T.mainOrb n (jetRow em) (jetCol em) ω
  exact sampled_coeff_jet_full_convergence (i₀ := anc.EA.i_sched) hB anc.EA.C_canon hbr hreg
    (hB1.trans (le_recordBound hB1)) (show 0 < Real.exp (-hω.array_laws.choose) / 2 by positivity)
    (K_shift := K) (t_n := jetParam em) (k_n := jetShift em) (e_start := jetStart em)
    (A_out := fun n => outwardStepMat F (ks (T.sub n)) (orb n) (jetExterior em n) (mainOutward T isP))
    (DA_out := fun n => outwardStepD2 F (ks (T.sub n)) (orb n) (jetExterior em n) (mainOutward T isP))
    (V_0 := jetVel0 em) (V_k := jetVel em) (ζ_k := jetDisp em)
    (M_tr := fun n => extZ.M_tr_Z n (jetShift em n))
    (hb.mono fun _ h => h.2.2.2) (mainStop_tendsto hω isP hr hc)
    (hb.mono fun _ h => h.2.1)
    ((hs.and hb).mono fun _ h => h.1.hrec h.2.1 hB1)
    ((hs.and hb).mono fun _ h => h.1.hDA_bd h.2.1 hB1)
    hv (hd.mono fun _ h => h.2.1) (hd.mono fun _ h => h.2.2.1) (hd.mono fun _ h => h.1)
    (jetDisp_tendsto hω em) (jetStart_det_lower hω hidx hm1 hmM hK em)
    hv₀ hv₀' (jetShift_limits hC hDp hω hidx hm1 hmM hK em)

/-- The uniform shear limits may be evaluated at the moving arguments.
Continuity on the interior follows directly from the holomorphic boxes. -/
lemma jetShear_limits (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    let G := curveShearSeries B anc.EA.C_canon
    let t := jetLimit em
    Tendsto (fun n => (taylorRemZero (anc.U_o n) deg.q (jetParam em n : ℂ)).re)
      atTop (𝓝 (G t - tayQ G deg.q t)) ∧
    Tendsto (fun n => (deriv (taylorRemZero (anc.U_o n) deg.q) (jetParam em n : ℂ)).re)
      atTop (𝓝 (deriv (fun s => G s - tayQ G deg.q s) t)) := by
  intro B G t
  obtain ⟨ht,ht₃⟩ := jetParam_limit hω hidx hm1 hmM em
  have ht₄ : t ∈ Set.Ioo (-4 : ℝ) 4 := abs_lt.mp (ht₃.trans (by norm_num))
  have ht' : Tendsto (jetParam em) atTop (𝓝[Set.Ioo (-4 : ℝ) 4] t) := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht₄)]
  have hu := anc.hUo_unif.mono Set.Ioo_subset_Icc_self
  have hd := anc.hUo'_unif.mono Set.Ioo_subset_Icc_self
  have ha : ∀ᶠ n in atTop, ∀ s ∈ Set.Ioo (-4 : ℝ) 4,
      AnalyticAt ℂ (taylorRemZero (anc.U_o n) deg.q) (s : ℂ) := by
    filter_upwards [anc.hmain_ev] with n hn s hs
    obtain ⟨_,_,_,_,_,_,_,hdiff,_⟩ := hn
    have ho := isOpen_openBox 4 anc.r₀_box
    apply (differentiableOn_taylorRemZero ho
      (zero_mem_openBox (by norm_num) anc.hr₀_pos) hdiff deg.q).analyticAt
    exact ho.mem_nhds ⟨(abs_lt.mpr hs).trans (lt_add_of_pos_right _ anc.hr₀_pos),
      by simpa using anc.hr₀_pos⟩
  refine ⟨hu.tendsto_comp (hu.continuousOn ?_ t ht₄) ht',
    hd.tendsto_comp (hd.continuousOn ?_ t ht₄) ht'⟩
  · exact (ha.mono fun n hn s hs => (Complex.continuous_re.continuousAt.comp
      ((hn s hs).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt).frequently
  · exact (ha.mono fun n hn s hs => (Complex.continuous_re.continuousAt.comp
      ((hn s hs).deriv.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt).frequently

/-- The schedule index lives in a finite type depending on the schedule.
Identify it by its value after the two schedules have been identified. -/
private lemma jet_profiles_congr {B B' : Matrix (Fin 2) (Fin 2) ℝ}
    {A A' : ℝ} {d d' : SineSchedule} {i : Fin d.period} {i' : Fin d'.period}
    {z z' Y Y' : ℝ × ℝ} (hB : B = B') (hA : A = A') (hd : d = d')
    (hi : i.val = i'.val) (hz : z = z') (hY : Y = Y') (t : ℝ) :
    borelProfile B A d i z Y t = borelProfile B' A' d' i' z' Y' t ∧
    borelDirDeriv B A d i z Y t = borelDirDeriv B' A' d' i' z' Y' t := by
  subst B' A' d' z' Y'
  rw [Fin.ext hi]
  exact ⟨rfl,rfl⟩

/-- Sampled profile value and derivative on either anchor. Both limits
use the same marked crossing, orientation and Taylor subtraction. -/
theorem sampledJetH_convergence (hC : 0 < C) (hR23 : RegularProfilesProp)
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    let W := if isP then T.P_mark idx ω else T.Q_mark idx ω
    let k := r22FrameIdx D_plus D_minus (if isP then !T.pOnLeft else T.pOnLeft) W.encode
    let G := curveShearSeries (inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd) anc.EA.C_canon
    let t := jetLimit em
    Tendsto (fun n => sampledJetH hω em n (jetParam em n)) atTop
      (𝓝 (r22MarkProfile D_plus D_minus (k,W.encode) t - tayQ G deg.q t)) ∧
    Tendsto (fun n => deriv (sampledJetH hω em n) (jetParam em n)) atTop
      (𝓝 (r22MarkProfileDeriv D_plus D_minus (k,W.encode) t - deriv (tayQ G deg.q) t)) := by
  intro W k G t
  obtain ⟨hframe,hB,hbr₀,⟨χ₀,hreg₀⟩,hcross⟩ :=
    anchor_frame_and_cross T hR23 hDp hDm hω hidx anc
  obtain ⟨E,χ,hbr,hreg⟩ := hcross m hm1 hmM
  obtain ⟨hsum,hc,hc'⟩ := jetCoeff_limits hC hDp hω hidx hm1 hmM hK em hbr hreg
  obtain ⟨hu,hu'⟩ := jetShear_limits hω hidx hm1 hmM em
  obtain ⟨hval,hder⟩ := sampled_profile_jet_convergence
    (q := deg.q) (t_lim := t) hR23 anc.hA_pos hB hbr₀ hreg₀ anc.EA.C_canon hbr hreg hsum hu hu' hc hc'
  have hrev : (!anc.EA.S.inwardFwd) = (if isP then !T.pOnLeft else T.pOnLeft) := by
    rw [anc.hEA_fwd]
    cases isP <;> simp
  rw [hrev] at hframe
  obtain ⟨hp,hp'⟩ := jet_profiles_congr hframe anc.hEA_A anc.hEA_d_sched
    anc.hEA_i_sched anc.hEA_lift anc.hEA_Y t
  rw [r22MarkProfile_encode_eq, r22MarkProfileDeriv_encode_eq, ← hp, ← hp']
  exact ⟨hval,hder.congr' ((sampledJetH_regular hω hidx hm1 hmM hK em).mono fun _ h => h.2.symm)⟩

/-- Joint bound used for the anchored scalar expansion. -/
lemma sampledJetH_bounded (hC : 0 < C) (hR23 : RegularProfilesProp)
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∃ B, ∀ᶠ n in atTop, |sampledJetH hω em n (jetParam em n)| ≤ B ∧
      |deriv (sampledJetH hω em n) (jetParam em n)| ≤ B := by
  obtain ⟨hv,hd⟩ := sampledJetH_convergence hC hR23 hDp hDm hω hidx hm1 hmM hK em
  exact ⟨_, ((hv.abs.max hd.abs).eventually (gt_mem_nhds (lt_add_one _))).mono
    fun _ hn => max_le_iff.mp hn.le⟩

/-- Reconstruct the limiting physical line from the coefficient limit. -/
private lemma jet_reconstruct {E V : ℝ × ℝ} (hdet : det2 E V = 1) :
    eucComp V + det2 (eucComp V) E • V = E := by
  have hv : V ≠ 0 := fun he => by simp [he,det2] at hdet
  have hd := det2_eucComp_self hv
  have h : det2 E V • eucComp V + det2 (eucComp V) E • V = E := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      unfold det2 at hd ⊢
    · linear_combination E.1 * hd
    · linear_combination E.2 * hd
  rwa [hdet,one_smul] at h

/-- Both normalization by the determinant and rescaling by the exterior
height converge to the same canonical line in physical coordinates. -/
theorem jetLine_limits (hC : 0 < C) (hDp : 0 < D_plus)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m)
    {E : ℝ × ℝ} {χ : ℝ}
    (hbr : (inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd).det *
      det2 E (deriv (anc.EA.C_canon.Γ 0) (jetLimit em)) = 1)
    (hreg : IsScheduleRegular anc.EA.A anc.EA.d
      (anc.EA.i_sched, radianLiftProj (anc.EA.C_canon.Γ 0 (jetLimit em)))
      E (deriv (anc.EA.C_canon.Γ 0) (jetLimit em)) χ) :
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    Tendsto (fun n => (jetDen hω em n (jetParam em n))⁻¹ • jetLine hω em n (jetParam em n))
      atTop (𝓝 (matApp B E)) ∧
    Tendsto (fun n => Real.exp (jetHeight em n) • jetLine hω em n (jetParam em n))
      atTop (𝓝 (matApp B E)) := by
  intro B
  let V := matApp B (deriv (anc.EA.C_canon.Γ 0) (jetLimit em))
  let D := curveCompSeq B anc.EA.C_canon 0 (jetLimit em)
  have hdet : det2 (matApp B E) V = 1 := by unfold V; rw [det2_matApp]; exact hbr
  have hv : V ≠ 0 := fun h => by simp [h,det2] at hdet
  have hns := normSq2_ne_zero_of_ne_zero hv
  have hcomp : ContinuousAt eucComp V :=
    (continuousAt_snd.div ((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2)) hns).prodMk
      (continuousAt_fst.neg.div ((continuousAt_fst.pow 2).add (continuousAt_snd.pow 2)) hns)
  have hB : B.det ≠ 0 := inwardFrame_det_ne_zero anc.EA.S.hs₀ anc.EA.S.inwardFwd
  have hc : B.det * det2 D E = det2 (eucComp V) (matApp B E) := by
    rw [← det2_matApp,show matApp B D = eucComp V from
      matApp_inv_cancel_right (isUnit_iff_ne_zero.mpr hB) _]
  have hvlim := (jetVel0_limits hω hidx hm1 hmM em).2.1
  have hcoeff := (jetCoeff_limits hC hDp hω hidx hm1 hmM hK em hbr hreg).2.1
  have hl := (hcomp.tendsto.comp hvlim).add (hcoeff.smul hvlim)
  change Tendsto _ atTop (𝓝 (eucComp V + (B.det * det2 D E) • V)) at hl
  rw [hc,jet_reconstruct hdet] at hl
  have he : Tendsto (fun n => (jetDen hω em n (jetParam em n))⁻¹ • jetLine hω em n (jetParam em n))
      atTop (𝓝 (matApp B E)) :=
    hl.congr' ((jetDen_pos hω hidx hm1 hmM hK em).mono fun n hn =>
      (jet_normalization hω em n _ hn.ne').symm)
  have hs := (jetDen_limit hω hidx hm1 hmM hK em).smul he
  rw [one_smul] at hs
  refine ⟨he,hs.congr' ?_⟩
  filter_upwards [jetDen_pos hω hidx hm1 hmM hK em] with n hn
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]

/-- A bounded height permits removal of the exterior scale from errors. -/
private lemma jet_unscale {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {u : ℕ → α} {U : α} {x : ℕ → ℝ} {B : ℝ}
    (hx : ∀ᶠ n in atTop, |x n| ≤ B)
    (hu : Tendsto (fun n => Real.exp (x n) • u n) atTop (𝓝 U)) :
    Tendsto (fun n => u n - Real.exp (-x n) • U) atTop (𝓝 0) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n => Real.exp (-x n)) := by
    refine ⟨Real.exp B,?_⟩
    change ∀ᶠ n in atTop, ‖Real.exp (-x n)‖ ≤ Real.exp B
    filter_upwards [hx] with n hn
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact (neg_le_abs _).trans hn
  have hz := hu.sub (tendsto_const_nhds (x := U))
  rw [sub_self] at hz
  refine (hb.smul_tendsto_zero hz).congr' (Eventually.of_forall fun n => ?_)
  rw [smul_sub,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

/-- Without normalization, the scalar and the vector track the same
height factor. This form does not require convergence of the height. -/
theorem jet_raw_limits (hC : 0 < C) (hDp : 0 < D_plus)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m)
    {E : ℝ × ℝ} {χ : ℝ}
    (hbr : (inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd).det *
      det2 E (deriv (anc.EA.C_canon.Γ 0) (jetLimit em)) = 1)
    (hreg : IsScheduleRegular anc.EA.A anc.EA.d
      (anc.EA.i_sched, radianLiftProj (anc.EA.C_canon.Γ 0 (jetLimit em)))
      E (deriv (anc.EA.C_canon.Γ 0) (jetLimit em)) χ) :
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    Tendsto (fun n => jetDen hω em n (jetParam em n) - Real.exp (-jetHeight em n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => jetLine hω em n (jetParam em n) -
      Real.exp (-jetHeight em n) • matApp B E) atTop (𝓝 (0,0)) := by
  have hx := (jetEntry_bounds hω hidx hmM hK em).mono fun _ h => h.2.2.1
  have hd := jet_unscale (u := fun n => jetDen hω em n (jetParam em n))
    hx (jetDen_limit hω hidx hm1 hmM hK em)
  simp only [smul_eq_mul,mul_one] at hd
  exact ⟨hd,jet_unscale hx (jetLine_limits hC hDp hω hidx hm1 hmM hK em hbr hreg).2⟩

/-- Along any subsequence with a limiting height, the two raw quantities
converge in the ordinary sense. -/
theorem jet_raw_subseq (hC : 0 < C) (hDp : 0 < D_plus)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m)
    {E : ℝ × ℝ} {χ : ℝ}
    (hbr : (inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd).det *
      det2 E (deriv (anc.EA.C_canon.Γ 0) (jetLimit em)) = 1)
    (hreg : IsScheduleRegular anc.EA.A anc.EA.d
      (anc.EA.i_sched, radianLiftProj (anc.EA.C_canon.Γ 0 (jetLimit em)))
      E (deriv (anc.EA.C_canon.Γ 0) (jetLimit em)) χ)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {x : ℝ}
    (hx : Tendsto (jetHeight em ∘ σ) atTop (𝓝 x)) :
    let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
    Tendsto (fun n => jetDen hω em (σ n) (jetParam em (σ n))) atTop (𝓝 (Real.exp (-x))) ∧
    Tendsto (fun n => jetLine hω em (σ n) (jetParam em (σ n))) atTop
      (𝓝 (Real.exp (-x) • matApp B E)) := by
  intro B
  obtain ⟨hd,hl⟩ := jet_raw_limits hC hDp hω hidx hm1 hmM hK em hbr hreg
  have ht := hx.neg.rexp
  have hd' := (hd.comp hσ).add ht
  have hl' := (hl.comp hσ).add (ht.smul (tendsto_const_nhds (x := matApp B E)))
  rw [zero_add] at hd'
  rw [show ((0,0) : ℝ × ℝ) = 0 by rfl,zero_add] at hl'
  exact ⟨hd'.congr' (Eventually.of_forall fun n => sub_add_cancel _ _),
    hl'.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)⟩

/-- Uniform bounds at the sample for the unnormalized vector and scalar. -/
theorem jetLine_bounded (hC : 0 < C) (hR23 : RegularProfilesProp)
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, norm2 (jetLine hω em n (jetParam em n)) ≤ A ∧
      |jetDen hω em n (jetParam em n)| ≤ A := by
  obtain ⟨_,_,_,_,hcross⟩ := anchor_frame_and_cross T hR23 hDp hDm hω hidx anc
  obtain ⟨E,χ,hbr,hreg⟩ := hcross m hm1 hmM
  have hl := (jetLine_limits hC hDp hω hidx hm1 hmM hK em hbr hreg).2
  have hd := jetDen_limit hω hidx hm1 hmM hK em
  have hn : Continuous norm2 := by unfold norm2 normSq2; fun_prop
  let A := norm2 (matApp (inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd) E) + 2
  have hA : 2 ≤ A := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hL := (hn.continuousAt.tendsto.comp hl).eventually
    (gt_mem_nhds (show norm2 (matApp (inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd) E) < A from
      lt_add_of_pos_right _ zero_lt_two))
  have hD := hd.abs.eventually (gt_mem_nhds (show |(1 : ℝ)| < A by simpa using one_lt_two.trans_le hA))
  refine ⟨Real.exp hω.array_laws.choose * A, mul_nonneg (exp_pos _).le (zero_le_two.trans hA),?_⟩
  filter_upwards [hL,hD,jetEntry_bounds hω hidx hmM hK em] with n hL' hD' hb
  have he := Real.exp_le_exp.mpr ((neg_le_abs _).trans hb.2.2.1)
  have h1 := mul_le_mul he hL'.le (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have h2 := mul_le_mul he hD'.le (abs_nonneg _) (Real.exp_pos _).le
  rw [Function.comp_apply,Step4a.norm2_smul,abs_of_pos (Real.exp_pos _),← mul_assoc,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h1
  rw [abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul] at h2
  exact ⟨h1,h2⟩

end

end SmallParameterStandardMap.R22.Step6
