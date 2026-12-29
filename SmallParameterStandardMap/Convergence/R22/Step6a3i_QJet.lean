module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2c_SampledJet
public import SmallParameterStandardMap.Convergence.R22.Step6a3d3_QPeakShift
public import SmallParameterStandardMap.Convergence.R22.Step6a3d4_QOuterVector
public import SmallParameterStandardMap.Convergence.R22.Step6a3f_TangentialError

@[expose] public section

/-!
# R22. Tangential jet of a corrected column

On a real neighborhood of the sample, the common peak disk realizes both
the line at the intermediate date and its image in the valley. Transporting
the sampled normalization gives exact equalities there. Differentiating
this identity on the affine peak curve identifies the required covector
pairing with the derivative of the anchored scalar.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx K m : ℕ} {ω : T.Ω}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}


local notation "V" => (ℂ × ℂ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The affine input curve through the corrected peak displacement. -/
def qJetPath (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) (n : ℕ) (s : ℝ) : V :=
  ofReal2 (em.p₀_Q n + (s - jetParam em n) • jetQInput em n)

lemma qJetPath_at (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) (n : ℕ) :
    qJetPath em n (jetParam em n) = ofReal2 (em.p₀_Q n) := by
  simp only [qJetPath,sub_self,zero_smul,add_zero]

lemma qJetPath_deriv (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) (n : ℕ) :
    HasDerivAt (qJetPath em n) (ofReal2 (jetQInput em n)) (jetParam em n) := by
  let t := jetParam em n
  have h (a b : ℝ) : HasDerivAt (fun s : ℝ => ((a + (s - t) * b : ℝ) : ℂ)) (b : ℂ) t := by
    simpa using ((((hasDerivAt_id' t).sub_const t).mul_const b).const_add a).ofReal_comp
  exact (h (em.p₀_Q n).1 (jetQInput em n).1).prodMk (h (em.p₀_Q n).2 (jetQInput em n).2)

/-- The peak disk contains a neighborhood on the input path. -/
lemma QEntryDisk.jetPath_mem {em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m}
    {n : ℕ} (hd : QEntryDisk em n) :
    ∀ᶠ s in 𝓝 (jetParam em n), qJetPath em n s ∈ qBall (T.D_band n ω) 10 := by
  apply (qJetPath_deriv em n).continuousAt.eventually
  exact isOpen_ball.mem_nhds ((qJetPath_at em n).symm ▸ hd.p_mem)

/-- The product of the two short transfers agrees with the single peak
transfer, including the adjugate used to pull the line back. Here A is
the derivative at the intermediate date, O at the anchor exterior,
E at the actual exterior and Z at the valley. -/
private lemma qJet_transport {A O E Z : Mat} {dA dE dZ L T : V →L[ℂ] V} {v l : V}
    (hA : A.det = 1) (hO : O.det = 1) (hE : E.det = 1)
    (hdA : ∀ w, dA w = matAppComplex A w)
    (hdE : ∀ w, dE w = matAppComplex E w)
    (hdZ : ∀ w, dZ w = matAppComplex Z w)
    (hL : ∀ w, L w = matAppComplex (O * A⁻¹) w)
    (hT : ∀ w, T w = matAppComplex (Z * A⁻¹) w)
    (hl : l = matAppComplex (O * E⁻¹) v) :
    dA (clm2C_adj dE v) = clm2C_adj L l ∧
    dZ (clm2C_adj dE v) = T (clm2C_adj L l) := by
  have hstep (P : Mat) : P * A⁻¹ * A = P := by
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (by rw [hA]; exact isUnit_one),Matrix.mul_one]
  have hdet : (O * A⁻¹).det = 1 := by
    rw [Matrix.det_mul,Matrix.det_nonsing_inv,hO,hA,Ring.inverse_one,one_mul]
  have hpush : L (dA (clm2C_adj dE v)) = l := by
    rw [hL,hdA,qAdj_mat hdE,adj2_eq_inv_of_det_one hE,← matAppComplex_mul,hstep,
      ← matAppComplex_mul,hl]
  have hout : dA (clm2C_adj dE v) = clm2C_adj L l := by
    rw [← hpush,qAdj_mat hL,hL,← matAppComplex_mul,adj2_mul_self_of_det_one hdet,matAppComplex_one]
  refine ⟨hout,?_⟩
  rw [← hout,hT,hdA,← matAppComplex_mul,hstep,hdZ]

/-- Exact peak-to-arc matching near the sample. The position and both
vectors use the same correction and the same fixed exterior line. -/
theorem qJet_transport_germ (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hmM : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop, ∀ᶠ s : ℝ in 𝓝 (jetParam em n),
      let p := qJetPath em n s
      let w := clm2C_adj (anc.L_ao n s) (ofReal2 (jetLine hω em n s))
      ofReal2 (valleyCoord T ω n m (idx+1)) +
        (Real.exp (T.x_off n ω) : ℂ) • matAppComplex (valleyU T ω n)⁻¹ (em.Φ_Q n 0 p) =
          anc.Y_arc n s ∧
      qOuterVec hω em n p = w ∧ qPeakVec hω em n p = anc.T_az n s w := by
  filter_upwards [qPeak_disks hks_pos hks_lim hω hidx hmM em,em.hQ_exact rfl,
    jetLine_column hω em] with n hd he hl
  obtain ⟨_,ha,ho,he',hz,_,_,_,_,_,_,_,hδ,hs⟩ := he
  filter_upwards [hd.jetPath_mem,hl,Ioo_mem_nhds (sub_lt_self (jetParam em n) hδ)
    (lt_add_of_pos_right _ hδ)] with s hp hline ht
  let p := em.p₀_Q n + (s - jetParam em n) • jetQInput em n
  obtain ⟨_,_,_,_,hY,hdet,hM,hL,hT⟩ := hs s ht
  refine ⟨hY,?_⟩
  refine qJet_transport (hdet _ ha) (hdet _ ho) (hdet _ he') (hd.fd_mat _ ha p hp)
    (hd.fd_mat _ he' p hp) (hd.fd_mat _ hz p hp) hL hT ?_
  rw [← hM]
  exact hline


/-- Both corrected vectors carry exactly the scalar used for the
determinant normalization of the sampled line. -/
theorem qJet_vectors_germ (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop, ∀ᶠ s : ℝ in 𝓝 (jetParam em n),
      let p := qJetPath em n s
      let H := (sampledJetH hω em n s : ℂ)
      let a := (jetDen hω em n s : ℂ)
      qOuterVec hω em n p = a • (anc.D_1 n s + H • deriv (anc.u_a n) s) ∧
      qPeakVec hω em n p = a • (anc.N_vec n s + H • deriv (anc.Z_in n) s) := by
  filter_upwards [qJet_transport_germ hks_pos hks_lim hω hidx hmM em,
    jet_outer_normalization hω hidx hm1 hmM hK em,
    jet_valley_normalization hω hidx hm1 hmM hK em] with n ht ho hv
  filter_upwards [ht,ho,hv] with s h ho' hv'
  exact ⟨h.2.1.trans ho',h.2.2.trans hv'⟩

/-- The two vectors at the corrected sample, in their respective frames. -/
theorem qJet_vectors (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop,
      let s := jetParam em n
      let p := ofReal2 (em.p₀_Q n)
      let H := (sampledJetH hω em n s : ℂ)
      let a := (jetDen hω em n s : ℂ)
      qOuterVec hω em n p = a • (anc.D_1 n s + H • deriv (anc.u_a n) s) ∧
      qPeakVec hω em n p = a • (anc.N_vec n s + H • deriv (anc.Z_in n) s) := by
  filter_upwards [qJet_vectors_germ hks_pos hks_lim hω hidx hm1 hmM hK em] with n hn
  simpa only [qJetPath_at] using hn.self_of_nhds

/-- The projective scalar eliminates the common exterior scale. -/
theorem qJet_scalar_germ (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop,
      (fun s : ℝ => (qPeakScalar hω em n (qJetPath em n s)).re) =ᶠ[𝓝 (jetParam em n)]
        anchoredScalar anc n (sampledJetH hω em) := by
  filter_upwards [qJet_vectors_germ hks_pos hks_lim hω hidx hm1 hmM hK em,
    jet_normalization_nhds hω hidx hm1 hmM hK em] with n hv hd
  filter_upwards [hv,hd] with s h hp
  rw [qPeakScalar,h.2,F_C_ratio_smul (Complex.ofReal_ne_zero.mpr hp.1.ne')]
  rfl

/-- Differentiate the real coordinate identity coming from the peak
displacement. The matrix and the exponential are constant along the arc. -/
private lemma qJet_velocity_calc {s : ℝ} {γ : ℝ → V} {v y : V} {f : V → V} {Y : ℂ → V}
    {U : Mat} {a : ℝ}
    (hγ : HasDerivAt γ v s) (hf : DifferentiableAt ℂ f (γ s))
    (hy : DifferentiableAt ℂ Y (s : ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝 s, y + (a : ℂ) • matAppComplex U (f (γ t)) = Y (t : ℂ)) :
    rePair (deriv Y (s : ℂ)) = a • matApp U (rePair (fderiv ℂ f (γ s) v)) := by
  have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hγ
  have h₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hd
  have h₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hd
  have hp : HasDerivAt (fun t => y + (a : ℂ) • matAppComplex U (f (γ t)))
      ((a : ℂ) • matAppComplex U (fderiv ℂ f (γ s) v)) s :=
    ((((h₁.const_mul (U 0 0 : ℂ)).add (h₂.const_mul (U 0 1 : ℂ))).const_mul (a : ℂ)).const_add y.1).prodMk
      ((((h₁.const_mul (U 1 0 : ℂ)).add (h₂.const_mul (U 1 1 : ℂ))).const_mul (a : ℂ)).const_add y.2)
  have hY₀ : HasDerivAt (fun t : ℝ => Y (t : ℂ)) (deriv Y (s : ℂ)) s :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hy.hasDerivAt).comp_ofReal.prodMk
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hy.hasDerivAt).comp_ofReal
  have hY : HasDerivAt (fun t => y + (a : ℂ) • matAppComplex U (f (γ t)))
      (deriv Y (s : ℂ)) s := hY₀.congr_of_eventuallyEq he
  rw [hY.unique hp]
  ext <;> simp [matAppComplex,matApp,rePair]

/-- The valley arc tangent equals the image of the affine input tangent
under the derivative at the corrected displacement. -/
lemma qJet_velocity (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    ∀ᶠ n in atTop,
      rePair (deriv (anc.Y_arc n) (jetParam em n : ℂ)) =
        Real.exp (T.x_off n ω) • matApp (valleyU T ω n)⁻¹
          (rePair (fderiv ℂ (em.Φ_Q n 0) (ofReal2 (em.p₀_Q n)) (ofReal2 (jetQInput em n)))) := by
  filter_upwards [anc.hmain_ev,jetParam_mem hω hidx hm1 hmM em,
    qPeak_disks hks_pos hks_lim hω hidx hmM em,
    qJet_transport_germ hks_pos hks_lim hω hidx hmM em] with n hm ht hd hg
  have hR := hm.radius
  have hY := hm.arc_diff
  have hmem : (jetParam em n : ℂ) ∈ ball (0 : ℂ) (Real.exp (deg.c_disk * T.x_off n ω)) := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    linarith only [ht,hR]
  have hf : DifferentiableAt ℂ (em.Φ_Q n 0) (qJetPath em n (jetParam em n)) :=
    (hd.disk.diff _ hd.hz).differentiableAt (isOpen_ball.mem_nhds hd.jetPath_mem.self_of_nhds)
  rw [← qJetPath_at em n]
  exact qJet_velocity_calc (qJetPath_deriv em n) hf
    (hY.differentiableAt (isOpen_ball.mem_nhds hmem))
    (y := ofReal2 (valleyCoord T ω n m (idx+1))) (hg.mono fun _ h => h.1)

/-- Exact value and tangential derivative of the corrected peak scalar
along the anchor. No estimate is used for this change of coordinates. -/
theorem qJet_arc (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hidx : idx < M_idx) (hm1 : 1 ≤ m) (hmM : m ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m)
    (hr : ∀ᶠ n in atTop, QPeakRegular hω em n) :
    ∀ᶠ n in atTop,
      let s := jetParam em n
      let H := sampledJetH hω em
      (qPeakScalar hω em n (ofReal2 (em.p₀_Q n))).re = anchoredScalar anc n H s ∧
      HasDerivAt (anchoredScalar anc n H)
        (dot2 (qCovector hω em n (em.p₀_Q n)) (rePair (deriv (anc.Y_arc n) s))) s := by
  filter_upwards [hr,qJet_scalar_germ hks_pos hks_lim hω hidx hm1 hmM hK em,
    qJet_velocity hks_pos hks_lim hω hidx hm1 hmM em] with n hn he hv
  refine ⟨?_,?_⟩
  · simpa only [qJetPath_at] using he.eq_of_nhds
  · have hd := hn.entry.chain_curve hω hn.sigma hn.entry.p_mem hn.diff_bar
      (qJetPath_at em n) (qJetPath_deriv em n)
    rw [hv]
    exact hd.congr_of_eventuallyEq he.symm

/-- Transfer the anchored scalar error to the corrected peak, under only
a uniform bound on the sampled profile and its first derivative. -/
theorem qJet_tangential_of_bounded
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx) (hidx : idx < M_idx)
    (hm1 : 1 ≤ m) (hmM : m ≤ M_idx) (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    {anc : AnchorArcData T deg M_idx ω idx false}
    {extZ : AnchorExtZData T deg M_idx ω idx false anc K}
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m)
    (hbound : ∃ B, ∀ᶠ n in atTop, |sampledJetH hω em n (jetParam em n)| ≤ B ∧
      |deriv (sampledJetH hω em n) (jetParam em n)| ≤ B) :
    Tendsto (fun n =>
      let s := jetParam em n
      (qPeakScalar hω em n (ofReal2 (em.p₀_Q n))).re -
        ((anc.A_fn n s).re + sampledJetH hω em n s)) atTop (𝓝 0) ∧
    Tendsto (fun n =>
      let s := jetParam em n
      dot2 (qCovector hω em n (em.p₀_Q n)) (rePair (deriv (anc.Y_arc n) s)) -
        ((deriv (anc.A_fn n) s).re + deriv (sampledJetH hω em n) s)) atTop (𝓝 0) := by
  have hr := qPeak_regular hSplit hC T hks_pos hks_lim hDp_lim hDm_lim hω deg hq_le hidx hmM em
  have he := qJet_arc hks_pos hks_lim hω hidx hm1 hmM hK em hr
  obtain ⟨_,hv,hd⟩ := anchoredScalar_jet hSplit hC T hks_pos hks_lim hDp_lim hDm_lim
    hω deg hq_le hidx anc (jetParam em) (sampledJetH hω em)
    ((jetParam_mem hω hidx hm1 hmM em).mono fun _ h => h.le)
    ((sampledJetH_regular hω hidx hm1 hmM hK em).mono fun _ h => h.1) hbound
  exact ⟨hv.congr' (he.mono fun _ hn => congrArg (· - _) hn.1.symm),
    hd.congr' (he.mono fun _ hn => congrArg (· - _) hn.2.deriv)⟩

/-- The corrected column scalar and its covector satisfy the two
tangential limits required for the curved grid. -/
theorem qJet_tangential
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hR23 : RegularProfilesProp) (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx) (hidx : idx < M_idx)
    (hm1 : 1 ≤ m) (hmM : m ≤ M_idx) (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    {anc : AnchorArcData T deg M_idx ω idx false}
    {extZ : AnchorExtZData T deg M_idx ω idx false anc K}
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) :
    Tendsto (fun n =>
      let s := jetParam em n
      (qPeakScalar hω em n (ofReal2 (em.p₀_Q n))).re -
        ((anc.A_fn n s).re + sampledJetH hω em n s)) atTop (𝓝 0) ∧
    Tendsto (fun n =>
      let s := jetParam em n
      dot2 (qCovector hω em n (em.p₀_Q n)) (rePair (deriv (anc.Y_arc n) s)) -
        ((deriv (anc.A_fn n) s).re + deriv (sampledJetH hω em n) s)) atTop (𝓝 0) :=
  qJet_tangential_of_bounded hSplit hC T hks_pos hks_lim hDp_lim hDm_lim hω deg hq_le
    hidx hm1 hmM hK em (sampledJetH_bounded hC hR23 hDp hDm hω hidx hm1 hmM hK em)

end

end SmallParameterStandardMap.R22.Step6
