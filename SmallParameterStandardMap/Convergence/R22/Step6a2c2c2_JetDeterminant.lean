module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2c1_SampleMotion

@[expose] public section

/-!
# R22. The normalizing determinant at a sampled exterior

The row identity uses the exact tangent in valley coordinates and transports
it back through the two anchor transfers. On columns we differentiate the
corrected peak displacement and compare the resulting matrix to the central
transfer. In both cases the peak scale ratio tends to one.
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


/-- Ratio of the scales of two nearby peak inputs. -/
private lemma jet_scale_ratio {D a b d e : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (h : ∀ᶠ n in atTop, |a n - b n| ≤ (D n)⁻¹ ∧ |d n - e n| ≤ (D n)⁻¹ ∧
      1 / Real.sqrt 2 ≤ e n) :
    Tendsto (fun n => Real.exp (a n - b n) * (d n / e n)) atTop (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero.comp hD
  have ha : Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (h.mono fun _ hn => by rw [Real.norm_eq_abs]; exact hn.1) hi
  have hr : Tendsto (fun n => d n / e n) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h, (hi.mul_const (Real.sqrt 2)).eventually
      (gt_mem_nhds (by simpa using hε))] with n hn hlt
    have he := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hn.2.2
    have he' : (e n)⁻¹ ≤ Real.sqrt 2 := by
      simpa only [one_div, inv_inv] using inv_anti₀ (by positivity) hn.2.2
    rw [Real.dist_eq, show d n / e n - 1 = (d n - e n) / e n by field_simp,
      abs_div, abs_of_pos he, div_eq_mul_inv]
    exact (mul_le_mul hn.2.1 he' (inv_nonneg.mpr he.le)
      ((abs_nonneg _).trans hn.2.1)).trans_lt hlt
  simpa only [Real.exp_zero, one_mul] using ha.rexp.mul hr

private lemma jet_re_matApp (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    rePair (matAppComplex M z) = matApp M (rePair z) := by
  ext <;> simp [matAppComplex,matApp,rePair]

/-- Recover the physical valley velocity by undoing the fixed coordinate change. -/
lemma jet_valley_velocity {Y Z : ℂ → ℂ × ℂ} {y : ℂ × ℂ} {x : ℝ} {s : ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0)
    (hy : ∀ t, Y t = y + (Real.exp x : ℂ) • matAppComplex U⁻¹ (Z t))
    (hz : deriv Z s ≠ 0) :
    matApp U (rePair (deriv Y s)) = Real.exp x • rePair (deriv Z s) := by
  have hd : DifferentiableAt ℂ Z s := by
    by_contra h
    exact hz (deriv_zero_of_not_differentiableAt h)
  have hd1 := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
  have hd2 := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
  have hY : HasDerivAt Y ((Real.exp x : ℂ) • matAppComplex U⁻¹ (deriv Z s)) s := by
    rw [funext hy]
    exact (((((hd1.const_mul (U⁻¹ 0 0 : ℂ)).add (hd2.const_mul (U⁻¹ 0 1 : ℂ)))).const_mul
      (Real.exp x : ℂ)).const_add y.1).prodMk
      (((((hd1.const_mul (U⁻¹ 1 0 : ℂ)).add (hd2.const_mul (U⁻¹ 1 1 : ℂ)))).const_mul
        (Real.exp x : ℂ)).const_add y.2)
  rw [hY.deriv, ← matAppComplex_smul, jet_re_matApp,
    matApp_inv_cancel_right (isUnit_iff_ne_zero.mpr hU)]
  ext <;> simp [rePair, -Complex.ofReal_exp]

private lemma jet_row_transport {k : ℝ} {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (o' o a J : ℤ) (x α : ℝ) (v w V : ℝ × ℝ)
    (hd : det2 (e J) v ≠ 0)
    (ho : matApp (transferMat (F.sec k).returnDeriv orb o' o) V =
      matApp (transferMat (F.sec k).returnDeriv orb a o) w)
    (hz : Real.exp x • matApp (transferMat (F.sec k).returnDeriv orb a 0) w =
      α • centralVel (F.sec k).returnDeriv orb h J v (det2 (e J) v) 0) :
    Real.exp (h o' + x) * det2 (e o') V = α := by
  have hdet : ∀ t, ((F.sec k).returnDeriv (orb t)).det = 1 := fun t => (hcons.2 t).2.2.2.1
  have h1 := det2_centralVel_eq_one (H := h) (e := e) hdet
    (fun t => (hcons.2 t).2.2.2.2.2.1) rfl hd 0
  rw [hcons.1,Real.exp_zero,one_smul] at h1
  have hw := congrArg (matApp (transferMat (F.sec k).returnDeriv orb o 0)) ho
  rw [← matApp_mul, ← matApp_mul, transferMat_comp hdet, transferMat_comp hdet] at hw
  have h2 := det2_matApp (transferMat (F.sec k).returnDeriv orb o' 0) (e o') V
  rw [transferMat_det hdet, one_mul, transferMat_e_eq hcons, hcons.1, hw, zero_sub, det2_smul_left] at h2
  rw [← h2, ← mul_assoc, ← Real.exp_add, add_neg_cancel_comm, ← det2_smul_right, hz,
    det2_smul_right,h1,mul_one]

section Row

variable {anc : AnchorArcData T deg M_idx ω idx true}
  {extZ : AnchorExtZData T deg M_idx ω idx true anc K}

/-- Exact row determinant, computed at the common valley using the speed
ratio of the two peak normalizations. -/
lemma jet_row_det (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ m) :
    ∀ᶠ n in atTop, Real.exp (jetHeight em n) *
      det2 (jetStart em n) (jetVel em n (jetParam em n)) = valleyAlpha T ω n (idx + 1) m := by
  obtain ⟨_,n₀,_,_,hlaw⟩ := hω.array_laws.choose_spec
  filter_upwards [eventually_ge_atTop n₀, jetShift_regular hω hidx hm1 hmM hK em,
    jetParam_mem hω hidx hm1 hmM em, em.hP_exact rfl, anc.hmain_ev] with n hn hreg ht he hanc
  let r := idx + 1
  let s := jetParam em n
  let k := ks (T.sub n)
  let a := T.extP_X n r 0 ω
  let o := T.extP_x n r 0 ω
  let o' := T.extP_x n r m ω
  let M := transferMat (F.sec k).returnDeriv (T.mainOrb n r m ω)
  have hl := (hlaw n hn).2.2.2.2.2.2.2.2.2
  have hrc := hl r hidx m hmM
  have hU : (valleyU T ω n).det ≠ 0 := by
    rw [valleyU,colMat_det]
    exact (hl 0 (Nat.zero_le _) 0 (Nat.zero_le _)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hR,_,_,_,_,_,_,_,_,_,_,hL,hT,_,hgrid⟩ := hanc
  obtain ⟨_,_,hspeed,M_T,hMT,h₀⟩ := hgrid m hm1 hmM
  have hs : |s| < 4 := lt_trans ht (by norm_num)
  have hsbox : (s : ℂ) ∈ openBox 4 anc.r₀_box :=
    ⟨hs.trans (lt_add_of_pos_right _ anc.hr₀_pos), by simpa using anc.hr₀_pos⟩
  have hsb : (s : ℂ) ∈ ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω)) := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hs,hR]
  have heq : M_T = M a 0 := by
    apply sub_eq_zero.mp
    ext i j
    exact abs_nonpos_iff.mp ((abs_entry_le_eucOpNorm (M_T - M a 0) i j).trans h₀)
  have hZ := (hT s hsb).2.1
  have hz : deriv (anc.Z_in n) (s : ℂ) ≠ 0 := by
    intro h
    have hdet := (hT s hsb).2.2.2.2.1
    rw [h] at hdet
    simp [Step3.det2C] at hdet
  let w := rePair (deriv (anc.u_a n) (s : ℂ))
  have hd : det2 (T.mainVec n r m ω (T.dateP n r m ω)) (T.axisP n ω) ≠ 0 :=
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hrc.2.2.2.2.2.1).ne'
  refine jet_row_transport hrc.1 o' o a (T.dateP n r m ω) (T.x_off n ω) _ (T.axisP n ω) w _ hd ?_ ?_
  · have hv := hreg.2.2.2
    have heM : extZ.M_tr_Z n (jetShift em n) s = M o' o := he.1
    change matApp (extZ.M_tr_Z n (jetShift em n) s) _ = _ at hv
    rw [heM] at hv
    refine hv.trans ?_
    have hLvel := (hL s hsbox).2.1
    have hLeq : ∀ w, anc.L_ao n (s : ℂ) w = matAppComplex (M a o) w := he.2
    rw [hLeq] at hLvel
    exact (congrArg rePair hLvel.symm).trans (jet_re_matApp _ _)
  · have hv := jet_valley_velocity (s := (s : ℂ)) hU (anc.hY_def n) hz
    have hs' : rePair (deriv (anc.Y_arc n) (s : ℂ)) =
        valleyAlpha T ω n r m • valleyV T ω n r m := hspeed
    rw [hs', matApp_smul, valleyV, matApp_inv_cancel_right (isUnit_iff_ne_zero.mpr hU)] at hv
    have hTeq : ∀ w, anc.T_az n (s : ℂ) w = matAppComplex M_T w := hMT
    rw [hTeq, heq] at hZ
    rw [← hZ, jet_re_matApp] at hv
    exact hv.symm

private lemma jet_row_det_limit (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ m) :
    Tendsto (fun n => Real.exp (jetHeight em n) * det2 (jetStart em n) (jetVel em n (jetParam em n)))
      atTop (𝓝 1) := by
  have hα : Tendsto (fun n => valleyAlpha T ω n (idx + 1) m) atTop (𝓝 1) := by
    unfold valleyAlpha
    refine jet_scale_ratio hω.D_top ?_
    obtain ⟨_,n₀,_,_,hlaw⟩ := hω.array_laws.choose_spec
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have h := (hlaw n hn).2.2.2.2.2.2.2.2.2 (idx+1) hidx
    have hr := h m hmM
    exact ⟨hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, (h 0 (Nat.zero_le _)).2.2.2.2.2.1⟩
  exact hα.congr' ((jet_row_det hω hidx hm1 hmM hK em).mono fun _ h => h.symm)

end Row

lemma jet_abs_det2 (v w : ℝ × ℝ) : |det2 v w| ≤ norm2 v * norm2 w := by
  rw [← Real.sqrt_sq_eq_abs, norm2, norm2, ← Real.sqrt_mul (normSq2_nonneg _)]
  exact Real.sqrt_le_sqrt (by unfold det2 normSq2; nlinarith [sq_nonneg (v.1 * w.1 + v.2 * w.2)])

/-- Differentiate the real part of a displacement on the shifted peak line. -/
private lemma jet_corrected_velocity {s : ℝ} {v p : ℝ × ℝ} {f : ℂ × ℂ → ℂ × ℂ}
    {J : Matrix (Fin 2) (Fin 2) ℂ} (hf : DifferentiableAt ℂ f (ofReal2 p))
    (hJ : ∀ w : ℂ × ℂ, fderiv ℂ f (ofReal2 p) w =
      (J 0 0 * w.1 + J 0 1 * w.2, J 1 0 * w.1 + J 1 1 * w.2)) :
    HasDerivAt (fun t : ℝ => rePair (f (ofReal2 (p + (t-s) • v))))
      (matApp (Matrix.of fun a b => (J a b).re) v) s := by
  let g := fun t : ℝ => ofReal2 (p + (t-s) • v)
  have hg : HasDerivAt g (ofReal2 v) s := by
    have h (a b : ℝ) : HasDerivAt (fun t : ℝ => ((a + (t - s) * b : ℝ) : ℂ)) (b : ℂ) s := by
      simpa using ((((hasDerivAt_id' s).sub_const s).mul_const b).const_add a).ofReal_comp
    exact (h p.1 v.1).prodMk (h p.2 v.2)
  have hd : HasFDerivAt f ((fderiv ℂ f (ofReal2 p)).restrictScalars ℝ) (g s) := by
    rw [show g s = ofReal2 p by simp [g]]
    exact hf.hasFDerivAt.restrictScalars ℝ
  have h := hd.comp_hasDerivAt s hg
  have he : HasDerivAt (fun t => rePair (f (g t))) (rePair (fderiv ℂ f (ofReal2 p) (ofReal2 v))) s :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s h)).prodMk
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s h))
  rw [hJ] at he
  simpa [g,matApp,rePair,ofReal2] using he

private lemma jet_column_transport {k : ℝ} {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (o J : ℤ) (x h₀ d₀ : ℝ) (v : ℝ × ℝ) :
    Real.exp (h o + x) * det2 (e o) (matApp (transferMat (F.sec k).returnDeriv orb J o)
      ((Real.exp (-(h₀ + x)) / d₀) • v)) = Real.exp (h J - h₀) * (det2 (e J) v / d₀) := by
  have hdet : ∀ t, ((F.sec k).returnDeriv (orb t)).det = 1 := fun t => (hcons.2 t).2.2.2.1
  have he : e o = matApp (transferMat (F.sec k).returnDeriv orb J o)
      (Real.exp (h J - h o) • e J) := by
    rw [matApp_smul,transferMat_e_eq hcons,smul_smul,← Real.exp_add,
      show h J - h o + (h o - h J) = 0 by ring,Real.exp_zero,one_smul]
  rw [he,det2_matApp,transferMat_det hdet,one_mul,det2_smul_left,det2_smul_right]
  have hh : Real.exp (h o + x) * Real.exp (h J - h o) * Real.exp (-(h₀+x)) = Real.exp (h J - h₀) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← hh]
  ring

section Column

variable {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

/-- The input tangent on the exact column, expressed at the common peak. -/
def jetQInput (_em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) (n : ℕ) : ℝ × ℝ :=
  let J := T.dateQ n m (idx + 1) ω
  let v := T.axisQ n ω
  centralVel (F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n 0 (idx + 1) ω)
    (fun i => T.mainH n 0 (idx + 1) ω i + T.x_off n ω) J v (det2 (T.mainVec n 0 (idx + 1) ω J) v) J

/-- Local formula for the displacement on the corrected column. -/
lemma jetDisp_column (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (jetParam em n),
      let p := em.p₀_Q n + (t - jetParam em n) • jetQInput em n
      ofReal2 (jetDisp em n t) = em.Φ_Q n (jetExterior em n) (ofReal2 p) := by
  filter_upwards [em.hQ_exact rfl] with n hn
  obtain ⟨_,_,_,ho,_,_,_,hreg,_,_,_,_,hδ,hs⟩ := hn
  filter_upwards [Ioo_mem_nhds (sub_lt_self (jetParam em n) hδ) (lt_add_of_pos_right _ hδ)] with t ht
  intro p
  have he := hs t ht
  have hr : realPair (em.Φ_Q n (jetExterior em n) (ofReal2 p)) :=
    (hreg _ ho).2.2.1 p.1 p.2 he.2.2.1
  rw [← hr.coe]
  apply congrArg ofReal2
  exact congrArg rePair he.2.2.2.1.symm

/-- The transfer used for the corrected tangent differs from the central
transfer by at most the peak-disk matrix error. -/
lemma jet_column_velocity (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop,
      let J := T.dateQ n m (idx + 1) ω
      let k := ks (T.sub n)
      let o := jetExterior em n
      let M := Matrix.of (fun a b => (em.DΦ_Q n o (ofReal2 (em.p₀_Q n)) a b).re)
      jetVel em n (jetParam em n) = matApp M (jetQInput em n) ∧
      eucOpNorm (M - transferMat (F.sec k).returnDeriv (T.mainOrb n m (idx + 1) ω) J o) ≤
        Real.exp (-178 * T.D_band n ω) := by
  filter_upwards [jetShift_regular hω hidx hm1 hmM hK em, em.hQ_exact rfl, jetDisp_column em] with n hv hn he
  intro J k o M
  obtain ⟨_,_,_,ho,_,_,_,hr,_,hb,_,hp,hδ,hs⟩ := hn
  refine ⟨?_, (hb _ hp _ ho).2⟩
  have hmem := (hs (T.s_move n m (idx + 1) ω)
    (Set.mem_Ioo.mpr ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩)).2.2.1
  simp only [sub_self, zero_smul, add_zero] at hmem
  have hd := (hr _ ho).2.1.differentiableAt ((isOpen_eucBallC _).mem_nhds hmem)
  have hder := jet_corrected_velocity (v := jetQInput em n) (s := jetParam em n) (p := em.p₀_Q n)
    (J := em.DΦ_Q n o (ofReal2 (em.p₀_Q n))) hd ((hr _ ho).2.2.2 _ hmem)
  apply hv.1.unique
  exact hder.congr_of_eventuallyEq (he.mono fun _ h => by have h' := congrArg rePair h; exact h')

/-- The common peak is at nonnegative height, so the column input is bounded. -/
private lemma jetQInput_bound (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hidx : idx < M_idx) (hmM : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop, norm2 (jetQInput em n) ≤ 2 := by
  obtain ⟨_,n₀,_,_,hlaw⟩ := hω.array_laws.choose_spec
  filter_upwards [eventually_ge_atTop n₀, (goodOmega_x_off_top hω).1.eventually (eventually_ge_atTop 0)]
      with n hn hx
  have hl := (hlaw n hn).2.2.2.2.2.2.2.2.2
  have h0 := hl 0 (Nat.zero_le _) (idx+1) hidx
  have hJ : T.dateQ n m (idx+1) ω = T.dateQ n 0 (idx+1) ω :=
    (hl m hmM (idx+1) hidx).2.1.trans h0.2.1.symm
  let J := T.dateQ n 0 (idx+1) ω
  let d := det2 (T.mainVec n 0 (idx+1) ω J) (T.axisQ n ω)
  have hd : 1 / Real.sqrt 2 ≤ d := h0.2.2.2.2.2.2.1
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hdinv : d⁻¹ ≤ Real.sqrt 2 := by simpa only [one_div,inv_inv] using inv_anti₀ (by positivity) hd
  have hh : 0 ≤ T.mainH n 0 (idx + 1) ω J :=
    (h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      J (min_le_right _ _) (le_max_right _ _)).1
  have hl' : Real.exp (-(T.mainH n 0 (idx + 1) ω J + T.x_off n ω)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg hh hx))
  dsimp only [jetQInput,centralVel]
  rw [hJ, transferMat_self, matApp_one, norm2_smul, (hlaw n hn).2.2.2.2.2.2.1, mul_one,
    abs_of_pos (div_pos (Real.exp_pos _) hd0), div_eq_mul_inv]
  exact (mul_le_mul hl' hdinv (inv_nonneg.mpr hd0.le) zero_le_one).trans
    (by rw [one_mul,Real.sqrt_le_left (by norm_num)]; norm_num)


private lemma jet_column_det_limit (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    Tendsto (fun n => Real.exp (jetHeight em n) * det2 (jetStart em n) (jetVel em n (jetParam em n)))
      atTop (𝓝 1) := by
  let c := idx + 1
  let J := fun n => T.dateQ n m c ω
  let h := fun n => T.mainH n m c ω (J n)
  let h₀ := fun n => T.mainH n 0 c ω (J n)
  let d := fun n => det2 (T.mainVec n m c ω (J n)) (T.axisQ n ω)
  let d₀ := fun n => det2 (T.mainVec n 0 c ω (J n)) (T.axisQ n ω)
  let α := fun n => Real.exp (h n - h₀ n) * (d n / d₀ n)
  have hα : Tendsto α atTop (𝓝 1) := by
    refine jet_scale_ratio hω.D_top ?_
    obtain ⟨_,n₀,_,_,hlaw⟩ := hω.array_laws.choose_spec
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hl := (hlaw n hn).2.2.2.2.2.2.2.2.2
    have hr := hl m hmM c hidx
    have h0 := hl 0 (Nat.zero_le _) c hidx
    refine ⟨hr.2.2.2.2.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2.2.1,?_⟩
    dsimp only [d₀,J]
    rw [hr.2.1.trans h0.2.1.symm]
    exact h0.2.2.2.2.2.2.1
  let B := hω.array_laws.choose
  have herr : Tendsto (fun n => Real.exp B * (Real.exp (-178 * T.D_band n ω) * 2)) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp (hω.D_top.const_mul_atTop_of_neg (show (-178 : ℝ) < 0 by norm_num))
    simpa only [Function.comp_apply,zero_mul,mul_zero] using (ht.mul_const 2).const_mul (Real.exp B)
  let b := fun n => Real.exp (jetHeight em n) * det2 (jetStart em n) (jetVel em n (jetParam em n))
  have hz : Tendsto (fun n => b n - α n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr
    filter_upwards [jetEntry_bounds hω hidx hmM hK em, jetQInput_bound hω hidx hmM em,
      jet_column_velocity hω hidx hm1 hmM hK em] with n hn hv hm
    let v := jetQInput em n
    let M := transferMat (F.sec (ks (T.sub n))).returnDeriv (T.mainOrb n m c ω) (J n) (jetExterior em n)
    let D := Matrix.of (fun a b => (em.DΦ_Q n (jetExterior em n) (ofReal2 (em.p₀_Q n)) a b).re)
    have he : Real.exp (jetHeight em n) * det2 (jetStart em n) (matApp M v) = α n := by
      dsimp only [v,jetQInput,centralVel]
      rw [transferMat_self,matApp_one]
      exact jet_column_transport hn.1 (jetExterior em n) (J n) (T.x_off n ω) (h₀ n) (d₀ n) (T.axisQ n ω)
    have hd : jetVel em n (jetParam em n) - matApp M v = matApp (D - M) v := by
      rw [show jetVel em n (jetParam em n) = matApp D v from hm.1]
      ext <;> simp [matApp] <;> ring
    have hdiff : norm2 (matApp (D - M) v) ≤ Real.exp (-178 * T.D_band n ω) * 2 :=
      (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul hm.2 hv (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    dsimp only [b]
    rw [Real.norm_eq_abs, ← he, ← mul_sub, ← det2_sub_right, hd, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans hn.2.2.1)) ?_
      (abs_nonneg _) (Real.exp_pos _).le
    refine (jet_abs_det2 _ _).trans ?_
    rw [hn.2.1,one_mul]
    exact hdiff
  simpa only [sub_add_cancel,zero_add] using hz.add hα

end Column

/-- The unit-start determinant at the sample's own exterior is asymptotic
to the reciprocal exterior scale on either side. -/
theorem jetStart_det_limit (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    Tendsto (fun n => Real.exp (jetHeight em n) * det2 (jetStart em n) (jetVel em n (jetParam em n)))
      atTop (𝓝 1) := by
  cases isP
  · exact jet_column_det_limit hω hidx hm1 hmM hK em
  · exact jet_row_det_limit hω hidx hm1 hmM hK em

/-- Uniform nondegeneracy for the uncorrected unit start. -/
lemma jetStart_det_lower (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ m) :
    ∀ᶠ n in atTop, Real.exp (-hω.array_laws.choose) / 2 ≤
      |det2 (jetStart em n) (jetVel em n (jetParam em n))| := by
  have hl := jetStart_det_limit hω hidx hm1 hmM hK em
  filter_upwards [jetEntry_bounds hω hidx hmM hK em,
    hl.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn ht
  apply le_trans _ (le_abs_self _)
  rw [div_eq_mul_one_div]
  have h1 := Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans hn.2.2.1))
  have h2 := mul_le_mul h1 ht.le (by norm_num) (Real.exp_pos _).le
  rwa [← mul_assoc, ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h2

end

end SmallParameterStandardMap.R22.Step6
