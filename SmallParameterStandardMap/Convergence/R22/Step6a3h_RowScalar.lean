module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b1a2_SparsePInterface
public import SmallParameterStandardMap.Convergence.R22.Step6a2c2c3_JetNormalization
public import SmallParameterStandardMap.Convergence.R22.Step6a3f_TangentialError

@[expose] public section

/-!
# R22 Step 6a3h. Scalar and tangential covector on an exact row

The sparse motion uses the parameter at the entry. In the anchor parameter its
first derivative picks up precisely the factor in the row speed. Thus one
covector realizes both the sparse test and the pulled-back first derivative.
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
  {deg : R22Degrees T.lam} {M_idx : ℕ} {ω : T.Ω} {idx K c : ℕ} {D_exc : Set ℝ}

/-- A common bound for the two jet components follows from their individual limits. -/
lemma sampledJet_bound {isP : Bool} {anc : AnchorArcData T deg M_idx ω idx isP}
    {extZ : AnchorExtZData T deg M_idx ω idx isP anc K}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx isP anc K extZ c) {a b₁ : ℝ}
    (hv : Tendsto (fun n => sampledJetH hω em n (jetParam em n)) atTop (𝓝 a))
    (hd : Tendsto (fun n => deriv (sampledJetH hω em n) (jetParam em n)) atTop (𝓝 b₁)) :
    ∃ B, ∀ᶠ n in atTop, |sampledJetH hω em n (jetParam em n)| ≤ B ∧
      |deriv (sampledJetH hω em n) (jetParam em n)| ≤ B :=
  ⟨_, ((hv.abs.max hd.abs).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => max_le_iff.mp h.le⟩

/-- Restrict the complex scalar of the sparse line to the real axis and
identify its germ, keeping the exact affine change of parameter. -/
private lemma row_scalar_germ
    {anc : AnchorArcData T deg M_idx ω idx true}
    {extZ : AnchorExtZData T deg M_idx ω idx true anc K}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hidx : idx < M_idx) (hc1 : 1 ≤ c) (hc : c ≤ M_idx) (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c)
    {R M : ℝ} {Z LP : ℕ → ℂ → ℂ × ℂ}
    (hP : ∀ᶠ n in atTop, SparsePAt hω em n R M (Z n) (LP n)) :
    ∀ᶠ n in atTop,
      (fun s : ℝ => ((Real.exp (2 * T.x_off n ω) : ℂ) *
        F_C_ratio (valleyE0 T ω n) (LP n s)).re) =ᶠ[𝓝 0]
      fun s => anchoredScalar anc n (sampledJetH hω em)
        (jetParam em n + (valleyAlpha T ω n (idx+1) c)⁻¹ * s) := by
  filter_upwards [hP, jet_normalization_nhds hω hidx hc1 hc hK em,
    jet_valley_normalization hω hidx hc1 hc hK em] with n hp hd hv
  have hR : 0 < R := (abs_nonneg _).trans_lt (hp.valley.tiny 0).1
  have ht : Tendsto (fun s : ℝ => jetParam em n + (valleyAlpha T ω n (idx+1) c)⁻¹ * s)
      (𝓝 0) (𝓝 (jetParam em n)) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul
      (valleyAlpha T ω n (idx+1) c)⁻¹).const_add (jetParam em n)
  filter_upwards [ht.eventually hd, ht.eventually hv,
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hR : |(0 : ℝ)| < R))]
    with s hden hval hs
  rw [hp.match_real s hs, hval, F_C_ratio_smul (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    F_C_ratio_smul (Complex.ofReal_ne_zero.mpr hden.1.ne')]
  rfl

/-- The row scalar equals the actual value up to the tangential jet error.
The covector is specified only on the row direction, whose first component tends to one. -/
theorem row_scalar
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx) (hidx : idx < M_idx)
    (hc1 : 1 ≤ c) (hc : c ≤ M_idx) (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    {anc : AnchorArcData T deg M_idx ω idx true}
    {extZ : AnchorExtZData T deg M_idx ω idx true anc K}
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c)
    {R M : ℝ} {Z LP : ℕ → ℂ → ℂ × ℂ}
    (hP : ∀ᶠ n in atTop, SparsePAt hω em n R M (Z n) (LP n))
    (hdiff : ∀ᶠ n in atTop, DifferentiableAt ℂ (fun z => F_C_ratio (valleyE0 T ω n) (LP n z)) 0)
    (hbound : ∃ B, ∀ᶠ n in atTop, |sampledJetH hω em n (jetParam em n)| ≤ B ∧
      |deriv (sampledJetH hω em n) (jetParam em n)| ≤ B) :
    ∃ dP : ℕ → ℝ × ℝ,
      Tendsto (fun n =>
        let t := jetParam em n
        Real.exp (2 * T.x_off n ω) * (det2 (valleyE0 T ω n) (T.mainVec n (idx+1) c ω 0) /
          dot2 (valleyE0 T ω n) (T.mainVec n (idx+1) c ω 0)) -
          ((anc.A_fn n t).re + sampledJetH hω em n t)) atTop (𝓝 0) ∧
      Tendsto (fun n =>
        let t := jetParam em n
        dot2 (dP n) (rePair (deriv (anc.Y_arc n) t)) -
          ((deriv (anc.A_fn n) t).re + deriv (sampledJetH hω em n) t)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, dot2 (dP n) (valleyV T ω n (idx+1) c) =
        (deriv (fun z : ℂ => (Real.exp (2 * T.x_off n ω) : ℂ) *
          F_C_ratio (valleyE0 T ω n) (LP n z)) 0).re := by
  let t := jetParam em
  let H := sampledJetH hω em
  let α (n : ℕ) := valleyAlpha T ω n (idx+1) c
  let v (n : ℕ) := valleyV T ω n (idx+1) c
  let S (n : ℕ) (z : ℂ) := (Real.exp (2 * T.x_off n ω) : ℂ) *
    F_C_ratio (valleyE0 T ω n) (LP n z)
  let dP (n : ℕ) : ℝ × ℝ := ((deriv (S n) 0).re / (v n).1, 0)
  have hvel := (valley_frame_and_velocity_limits hSplit hC T hks_pos hks_lim hDp hDm hω
    deg hq_le).2 _ hidx _ hc
  have hdP : ∀ᶠ n in atTop, dot2 (dP n) (v n) = (deriv (S n) 0).re := by
    filter_upwards [hvel.1.fst_nhds.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)] with n hn
    simp only [dot2, dP, zero_mul, add_zero]
    exact div_mul_cancel₀ _ hn
  have hgerm := row_scalar_germ hω hidx hc1 hc hK em hP
  obtain ⟨hd, hv, hs⟩ := anchoredScalar_jet hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le hidx anc t H
    ((jetParam_mem hω hidx hc1 hc em).mono fun _ h => h.le)
    ((sampledJetH_regular hω hidx hc1 hc hK em).mono fun _ h => h.1) hbound
  refine ⟨dP, hv.congr' ?_, hs.congr' ?_, hdP⟩
  · filter_upwards [hgerm, hP] with n hn hp
    have hvn := hn.eq_of_nhds
    rw [Complex.ofReal_zero, hp.zero, F_C_ratio_smul (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      F_C_ratio_ofReal2, ← Complex.ofReal_mul, Complex.ofReal_re, mul_zero, add_zero] at hvn
    exact congrArg (· - ((anc.A_fn n (t n)).re + H n (t n))) hvn.symm
  filter_upwards [hgerm, hd, hdiff, hdP, hvel.2.2.eventually_ne one_ne_zero, anc.hmain_ev]
    with n hn hdn hsn hpn han hmain
  have hγ : HasDerivAt (fun s : ℝ => t n + (α n)⁻¹ * s) (α n)⁻¹ 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (α n)⁻¹).const_add (t n))
  have hS : DifferentiableAt ℂ (S n) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact hsn.const_mul _
  have hchain : (deriv (S n) 0).re = deriv (anchoredScalar anc n H) (t n) * (α n)⁻¹ := by
    rw [← Complex.ofReal_zero]
    exact hS.hasDerivAt.real_of_complex.unique
      ((hdn.hasDerivAt.comp_of_eq 0 hγ (by simp)).congr_of_eventuallyEq hn)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsample⟩ := hmain
  have hspeed : rePair (deriv (anc.Y_arc n) (t n)) = α n • v n := (hsample c hc1 hc).2.2.1
  have hmatch : dot2 (dP n) (rePair (deriv (anc.Y_arc n) (t n))) = deriv (anchoredScalar anc n H) (t n) := by
    rw [hspeed, show dot2 (dP n) (α n • v n) = α n * dot2 (dP n) (v n) by
      simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring, hpn, hchain]
    change α n ≠ 0 at han
    field_simp
  exact congrArg (· - ((deriv (anc.A_fn n) (t n)).re + deriv (H n) (t n))) hmatch.symm

end

end SmallParameterStandardMap.R22.Step6
