module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2c2_JetDeterminant

@[expose] public section

/-!
# R22. Normalization of the local line and the valley identity

The normalizing determinant is computed before the bounded transfer. The
affine correction contributes a vanishing term there. Its nonvanishing
allows the normalized line to be differentiated on each individual arc.
The adjugate identity holds on a neighborhood, so it can also be differentiated.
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


/-- Uniform boundedness of the velocity at the sample's own exterior.
The finite maximum runs over both signs of the date shift. -/
lemma jetVel_bounded (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, norm2 (jetVel em n (jetParam em n)) ≤ A := by
  let I := Finset.Icc (-(K : ℤ)) K
  have hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  let B := inwardFrame anc.EA.S.s₀ anc.EA.S.inwardFwd
  let y := fun j => matApp B (deriv (anc.EA.C_canon.Γ j) (jetLimit em))
  let M := I.sup' hI (fun j => norm2 (y j) + 1)
  have hu : ∀ᶠ n in atTop, ∀ j ∈ I,
      norm2 (rePair (deriv (extZ.u_ext_Z n j) (jetParam em n : ℂ))) ≤ M := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have ht : Tendsto (jetParam em) atTop (𝓝[Set.Icc (-(7 / 2 : ℝ)) (7 / 2)] (jetLimit em)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (jetParam_limit hω hidx hm1 hmM em).1
        ((jetParam_mem hω hidx hm1 hmM em).mono fun _ h => abs_le.mp h.le)
    have hγ := (anc.EA.C_canon.analytic j (jetLimit em) trivial).deriv.continuousAt
    have hc : Continuous (matApp B) := by unfold matApp; fun_prop
    have hv := (extZ.hu_deriv_unif j (abs_le.mpr (Finset.mem_Icc.mp hj))).tendsto_comp
      (hc.continuousAt.comp hγ).continuousWithinAt ht
    have hn : Continuous norm2 := by unfold norm2 normSq2; fun_prop
    have hb : norm2 (y j) < M :=
      (lt_add_one _).trans_le (Finset.le_sup' (fun j => norm2 (y j) + 1) hj)
    exact ((hn.continuousAt.tendsto.comp hv).eventually (gt_mem_nhds hb)).mono fun _ h => h.le
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  filter_upwards [hu,jetEntry_bounds hω hidx hmM hK em] with n hn h
  exact (hn _ (Finset.mem_Icc.mpr (abs_le.mp h.2.2.2))).trans (le_max_right _ _)

/-- Transport preserves the determinant pairing with the velocity. -/
lemma jetDen_at_entry (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop, jetDen hω em n (jetParam em n) =
      det2 (mainLine hω isP (jetRow em) (jetCol em) n (jetDisp em n (jetParam em n)))
        (jetVel em n (jetParam em n)) := by
  filter_upwards [jetShift_regular hω hidx hm1 hmM hK em] with n hn
  rw [jetDen,jetLine,← hn.2.2.2,det2_matApp,hn.2.1,one_mul]

/-- The correction to the local affine line does not change the limiting
determinant after multiplication by the exterior scale. -/
theorem jetDen_limit (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    Tendsto (fun n => Real.exp (jetHeight em n) * jetDen hω em n (jetParam em n))
      atTop (𝓝 1) := by
  obtain ⟨hr,hc⟩ := jet_indices hidx hmM em
  obtain ⟨A,hA,hv⟩ := jetVel_bounded hω hidx hm1 hmM hK em
  obtain ⟨L,hL,hform⟩ := mainForm_bounds hω isP hr hc
  let B := hω.array_laws.choose
  have hsmall : Tendsto (fun n => Real.exp B * (L * Real.exp (-187 * T.D_band n ω) * A)) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp (hω.D_top.const_mul_atTop_of_neg (show (-187 : ℝ) < 0 by norm_num))
    simpa only [Function.comp_apply,zero_mul,mul_zero] using ((ht.const_mul L).mul_const A).const_mul (Real.exp B)
  let d := fun n => Real.exp (jetHeight em n) * jetDen hω em n (jetParam em n)
  let d₀ := fun n => Real.exp (jetHeight em n) * det2 (jetStart em n) (jetVel em n (jetParam em n))
  have hdiff : Tendsto (fun n => d n - d₀ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsmall
    filter_upwards [jetEntry_bounds hω hidx hmM hK em, jetDen_at_entry hω hidx hm1 hmM hK em,
      jetDisp_small em,hv,hform] with n hn he hz hw hf
    let V := jetVel em n (jetParam em n)
    let e := jetStart em n
    let l := mainForm hω isP (jetRow em) (jetCol em) n (jetDisp em n (jetParam em n))
    have hl : |l| ≤ L * Real.exp (-187 * T.D_band n ω) :=
      (hf.1 _).trans (mul_le_mul_of_nonneg_left hz (by linarith))
    have hrot : norm2 (rot90 e) = 1 := by
      simpa [rot90,norm2,normSq2,add_comm,e] using hn.2.1
    have hdet : |det2 (rot90 e) V| ≤ A := by
      refine (jet_abs_det2 _ _).trans ?_
      rw [hrot,one_mul]
      exact hw
    dsimp only [d,d₀]
    rw [he,← mul_sub]
    change ‖Real.exp (jetHeight em n) * (det2 (e + l • rot90 e) V - det2 e V)‖ ≤ _
    rw [det2_add_left,add_sub_cancel_left,det2_smul_left,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans hn.2.2.1))
      (mul_le_mul hl hdet (abs_nonneg _) ((abs_nonneg _).trans hl))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
  have h0 : Tendsto d₀ atTop (𝓝 1) := jetStart_det_limit hω hidx hm1 hmM hK em
  simpa only [sub_add_cancel,zero_add] using hdiff.add h0

lemma jetDen_lower (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop, Real.exp (-hω.array_laws.choose) / 2 ≤ jetDen hω em n (jetParam em n) := by
  have hl := jetDen_limit hω hidx hm1 hmM hK em
  filter_upwards [jetEntry_bounds hω hidx hmM hK em,
    hl.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn ht
  rw [div_eq_mul_one_div]
  have h1 := Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans hn.2.2.1))
  have h2 := mul_le_mul h1 ht.le (by norm_num) (Real.exp_pos _).le
  rwa [← mul_assoc, ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h2

lemma jetDen_pos (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop, 0 < jetDen hω em n (jetParam em n) :=
  (jetDen_lower hω hidx hm1 hmM hK em).mono fun _ hn => lt_of_lt_of_le (by positivity) hn

private lemma jet_det_diff {u v : ℝ → ℝ × ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    DifferentiableAt ℝ (fun t => det2 (u t) (v t)) s :=
  (hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)

/-- Differentiability is asserted for one fixed affine germ at a time. -/
lemma jetCoeff_regular (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop,
      DifferentiableAt ℝ (jetLine hω em n) (jetParam em n) ∧
      DifferentiableAt ℝ (jetDen hω em n) (jetParam em n) ∧
      DifferentiableAt ℝ (jetCoeff hω em n) (jetParam em n) := by
  filter_upwards [jetShift_regular hω hidx hm1 hmM hK em, jetDen_pos hω hidx hm1 hmM hK em,
    (jetVel0_limits hω hidx hm1 hmM em).1] with n hn hp hv
  let l : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := mainForm hω isP (jetRow em) (jetCol em) n
      map_add' := mainForm_add _ _ _ _ _
      map_smul' := mainForm_smul _ _ _ _ _ }
  let t := jetParam em n
  let e := jetStart em n
  let M := extZ.M_tr_Z n (jetShift em n)
  let M' : Matrix (Fin 2) (Fin 2) ℝ := fun a b => deriv (fun s => M s a b) t
  have hl := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hn.1
  have he := (hl.smul_const (rot90 e)).const_add e
  have hL : DifferentiableAt ℝ (jetLine hω em n) t :=
    (det2_pushforward_deriv_step (M := M) (M' := M') hn.2.1
      (fun a b => (hn.2.2.1 a b).hasDerivAt) he).1.differentiableAt
  have hd : DifferentiableAt ℝ (jetDen hω em n) t := jet_det_diff hL hv
  have hne : jetVel0 em n t ≠ (0,0) := by
    intro h
    exact hp.ne' (by change det2 _ (jetVel0 em n t) = 0; rw [h]; simp [det2])
  exact ⟨hL,hd,jet_det_diff (hasDerivAt_eucComp hv.hasDerivAt hne).differentiableAt
    ((hd.inv hp.ne').smul hL)⟩

/-- Resolve a determinant-one line in the Euclidean complementary frame. -/
private lemma jet_resolve {l V : ℝ × ℝ} (hdet : det2 l V ≠ 0) :
    (det2 l V)⁻¹ • l = eucComp V + det2 (eucComp V) ((det2 l V)⁻¹ • l) • V := by
  have hv : V ≠ 0 := fun h => hdet (by rw [h]; simp [det2])
  have h1 := det2_eucComp_self hv
  let u := (det2 l V)⁻¹ • l
  have hu : det2 u V = 1 := by unfold u; rw [det2_smul_left,inv_mul_cancel₀ hdet]
  have h : u = det2 u V • eucComp V + det2 (eucComp V) u • V := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      unfold det2 at h1 ⊢
    · linear_combination -u.1 * h1
    · linear_combination -u.2 * h1
  rwa [hu,one_smul] at h

lemma jet_normalization (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) (n : ℕ) (s : ℝ)
    (hn : jetDen hω em n s ≠ 0) :
    (jetDen hω em n s)⁻¹ • jetLine hω em n s =
      eucComp (jetVel0 em n s) + jetCoeff hω em n s • jetVel0 em n s :=
  jet_resolve hn

lemma jet_normalization_nhds (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop, ∀ᶠ s in 𝓝 (jetParam em n),
      0 < jetDen hω em n s ∧
      (jetDen hω em n s)⁻¹ • jetLine hω em n s =
        eucComp (jetVel0 em n s) + jetCoeff hω em n s • jetVel0 em n s := by
  filter_upwards [jetCoeff_regular hω hidx hm1 hmM hK em, jetDen_pos hω hidx hm1 hmM hK em] with n hd hp
  filter_upwards [hd.2.1.continuousAt.eventually (lt_mem_nhds hp)] with s hs
  exact ⟨hs,jet_normalization hω em n s hs.ne'⟩

/-- The complex Taylor remainder is real on the real portion of the box. -/
lemma jetShear_regular (anc : AnchorArcData T deg M_idx ω idx isP) :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| < 4 →
      DifferentiableAt ℂ (taylorRemZero (anc.U_o n) deg.q) (s : ℂ) ∧
      (taylorRemZero (anc.U_o n) deg.q (s : ℂ)).im = 0 := by
  filter_upwards [anc.hmain_ev] with n hn s hs
  have hd := hn.shear_diff
  have hr := hn.shear_real
  have hsr : |s| < 4 + anc.r₀_box := hs.trans (lt_add_of_pos_right _ anc.hr₀_pos)
  have hmem : (s : ℂ) ∈ openBox 4 anc.r₀_box := ⟨hsr, by simpa using anc.hr₀_pos⟩
  have ho := isOpen_openBox 4 anc.r₀_box
  refine ⟨(differentiableOn_taylorRemZero ho (zero_mem_openBox (by norm_num) anc.hr₀_pos) hd deg.q).differentiableAt
    (ho.mem_nhds hmem), ?_⟩
  rw [taylorRemZero,Complex.sub_im,hr s hsr, taylorPolyZero, Complex.im_sum]
  have hz : ∀ k : ℕ, (iteratedDslope (anc.U_o n) k 0).im = 0 := fun k => by
    simpa using iteratedDslope_real_im_zero (by norm_num : (0 : ℝ) < 4)
      anc.hr₀_pos hd hr k 0 (by simp [anc.hr₀_pos])
  simp only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,mul_zero,hz,zero_mul,add_zero,
    Finset.sum_const_zero,sub_zero]

/-- The derivative appearing in the limiting theorem is the derivative of
the actual sum defining the sampled jet. -/
theorem sampledJetH_regular (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop,
      DifferentiableAt ℝ (sampledJetH hω em n) (jetParam em n) ∧
      deriv (sampledJetH hω em n) (jetParam em n) =
        (deriv (taylorRemZero (anc.U_o n) deg.q) (jetParam em n : ℂ)).re +
        deriv (jetCoeff hω em n) (jetParam em n) := by
  filter_upwards [jetCoeff_regular hω hidx hm1 hmM hK em, jetShear_regular anc,
    jetParam_mem hω hidx hm1 hmM em] with n hc hs ht
  have hd := (hs _ (ht.trans (by norm_num))).1
  have hd' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (jetParam em n) hd.hasDerivAt.comp_ofReal
  have h := hd'.add hc.2.2.hasDerivAt
  exact ⟨h.differentiableAt,h.deriv⟩

/-- Convert a normalized line to the outer complementary frame.
The determinant of that frame is inherited from its valley image. -/
private lemma jet_outer_identity {L T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    {D Y N Z : ℂ × ℂ} {v l : ℝ × ℝ} {a c : ℝ} {u : ℂ}
    (ha : a ≠ 0) (hv : v ≠ 0) (hu : u.im = 0)
    (he : a⁻¹ • l = eucComp v + c • v)
    (hL : L D = eucCompC (ofReal2 v) - u • ofReal2 v) (hY : L Y = ofReal2 v)
    (hN : N = T D) (hZ : T Y = Z) (hT : Step3.det2C (T (1,0)) (T (0,1)) = 1)
    (hdet : Step3.det2C N Z = 1) :
    clm2C_adj L (ofReal2 l) = (a : ℂ) • (D + ((u.re + c : ℝ) : ℂ) • Y) := by
  have hD : Step3.det2C D Y = 1 := by
    rw [hN, ← hZ, det2C_clm_apply] at hdet
    unfold Step3.det2C at hT
    rw [mul_comm (T (0,1)).1 (T (1,0)).2, hT, one_mul] at hdet
    exact hdet
  have hD' : Step3.det2C (eucCompC (ofReal2 v)) (ofReal2 v) = 1 := by
    rw [eucCompC_ofReal2, Step3.det2C_ofReal2, det2_eucComp_self hv, Complex.ofReal_one]
  have hs : IsFrameShearC L D Y (eucCompC (ofReal2 v)) (ofReal2 v) (-u) :=
    ⟨hY, by rw [hL,neg_smul,sub_eq_add_neg]⟩
  have hadj := isFrameShearC_adj hD hD' hs
  have he' : ofReal2 l =
      (a : ℂ) • (eucCompC (ofReal2 v) + (c : ℂ) • ofReal2 v) := by
    have hl : l = a • (eucComp v + c • v) := by rw [← he,smul_smul,mul_inv_cancel₀ ha,one_smul]
    rw [hl,eucCompC_ofReal2]
    ext <;> simp [ofReal2,mul_add]
  have hur : (u.re : ℂ) = u := Complex.ext rfl hu.symm
  rw [he',map_smul,map_add,map_smul,hadj.1,hadj.2,neg_neg,add_assoc,← add_smul,Complex.ofReal_add,hur]

/-- Exact identity at the intermediate exterior on a real neighborhood of
each sample. This supplies the column input for the transverse estimate. -/
theorem jet_outer_normalization (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop, ∀ᶠ s : ℝ in 𝓝 (jetParam em n),
      clm2C_adj (anc.L_ao n s) (ofReal2 (jetLine hω em n s)) =
        (jetDen hω em n s : ℂ) • (anc.D_1 n s + (sampledJetH hω em n s : ℂ) • deriv (anc.u_a n) s) := by
  filter_upwards [jet_normalization_nhds hω hidx hm1 hmM hK em, jetParam_mem hω hidx hm1 hmM em,
    jetShear_regular anc, anc.hmain_ev, anc.harm_full 4 (by norm_num)] with n hn ht hu hm hf
  have hlim : ∀ᶠ s : ℝ in 𝓝 (jetParam em n), |s| < 4 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (ht.trans (by norm_num)))
  filter_upwards [hn,hlim] with s he hs
  have hR := hm.radius
  have hL := hm.chain
  have hT := hm.transfer
  have hsbox : (s : ℂ) ∈ openBox 4 anc.r₀_box :=
    ⟨hs.trans (lt_add_of_pos_right _ anc.hr₀_pos), by simpa using anc.hr₀_pos⟩
  have hsb : (s : ℂ) ∈ ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω)) := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hs,hR]
  have hne : jetVel0 em n s ≠ 0 := fun h => he.1.ne' (by rw [jetDen,h]; simp [det2])
  have hv : ofReal2 (jetVel0 em n s) = deriv (anc.u_ext n 0) (s : ℂ) := by
    have ha := hf.2.1 0 (Nat.zero_le _)
    exact realPair.coe (deriv_pair_im_zero_of_real ha.1 ha.2.2 hs)
  have hL' := hL s hsbox
  obtain ⟨hN,hZ,_,hTdet,hdet,_⟩ := hT s hsb
  exact jet_outer_identity he.1.ne' hne (hu s hs).2 he.2
    (by rw [hv]; exact hL'.1) (by rw [hv]; exact hL'.2.1) hN hZ hTdet hdet

/-- The exact transported line at the valley is a scalar multiple of
the profile vector, as germs at the sampled parameter. -/
theorem jet_valley_normalization (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop, ∀ᶠ s : ℝ in 𝓝 (jetParam em n),
      anc.T_az n s (clm2C_adj (anc.L_ao n s) (ofReal2 (jetLine hω em n s))) =
        (jetDen hω em n s : ℂ) • (anc.N_vec n s + (sampledJetH hω em n s : ℂ) • deriv (anc.Z_in n) s) := by
  filter_upwards [jet_outer_normalization hω hidx hm1 hmM hK em, jetParam_mem hω hidx hm1 hmM em,
    anc.hmain_ev] with n hn ht hm
  have hlim : ∀ᶠ s : ℝ in 𝓝 (jetParam em n), |s| < 4 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (ht.trans (by norm_num)))
  filter_upwards [hn,hlim] with s he hs
  have hR := hm.radius
  have hT := hm.transfer
  have hsb : (s : ℂ) ∈ ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω)) := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hs,hR]
  rw [he,map_smul,map_add,map_smul,← (hT s hsb).1,(hT s hsb).2.1]

section Row

variable {anc : AnchorArcData T deg M_idx ω idx true}
  {extZ : AnchorExtZData T deg M_idx ω idx true anc K}

/-- The uncorrected row displacement is the difference of the two values
of the extended anchor curve, in the complex lift itself. -/
theorem jetLine_row (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ m) :
    ∀ᶠ n in atTop, ∀ᶠ s in 𝓝 (jetParam em n),
      ofReal2 (jetLine hω em n s) =
        matAppComplex (extZ.M_tr_Z n (jetShift em n) s)
          (mainLineC hω true (idx + 1) m n
            (extZ.u_ext_Z n (jetShift em n) s - extZ.u_ext_Z n (jetShift em n) (jetParam em n))) := by
  have hu : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc (-(K : ℤ)) K,
      ∀ s : ℝ, |s| < 9/2 → realPair (extZ.u_ext_Z n j s) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    exact (extZ.hu_ev j (abs_le.mpr (Finset.mem_Icc.mp hj))).mono fun _ h => h.2.2
  filter_upwards [jetEntry_bounds hω hidx hmM hK em, jetParam_mem hω hidx hm1 hmM em,
    hu] with n hn ht hv
  have hreal := hv _ (Finset.mem_Icc.mpr (abs_le.mp hn.2.2.2))
  have hp : |jetParam em n| < 9/2 := ht.trans (by norm_num)
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hp)] with s hs
  have hdiff : realPair (extZ.u_ext_Z n (jetShift em n) s -
      extZ.u_ext_Z n (jetShift em n) (jetParam em n)) := by
    have h1 := hreal s hs
    have h2 := hreal _ hp
    simp [realPair,h1.1,h1.2,h2.1,h2.2]
  have hd : ofReal2 (jetDisp em n s) =
      extZ.u_ext_Z n (jetShift em n) s - extZ.u_ext_Z n (jetShift em n) (jetParam em n) := by
    simp only [jetDisp,↓reduceIte,add_zero]
    exact hdiff.coe
  rw [← hd,mainLineC_ofReal,matAppComplex_ofReal2]
  rfl

end Row

section Column

variable {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

/-- The column line uses the local germ at the corrected peak image. -/
theorem jetLine_column (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop, ∀ᶠ s in 𝓝 (jetParam em n),
      let p := em.p₀_Q n + (s - jetParam em n) • jetQInput em n
      ofReal2 (jetLine hω em n s) =
        matAppComplex (extZ.M_tr_Z n (jetShift em n) s)
          (mainLineC hω false m (idx + 1) n (em.Φ_Q n (jetExterior em n) (ofReal2 p))) := by
  filter_upwards [jetDisp_column em] with n hn
  filter_upwards [hn] with s hs
  dsimp only at hs ⊢
  rw [← hs,mainLineC_ofReal,matAppComplex_ofReal2]
  rfl

end Column

end

end SmallParameterStandardMap.R22.Step6
