module

public import SmallParameterStandardMap.Convergence.R22.Step6a3d2_QPeakScalar
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# R22 Step 6a3d4. Change of base for the short Q exterior

The short transfer starts at the anchor exterior, while the full transfer starts
at the actual peak. On the overlap the two orbit maps agree after a change of
base. For backward steps local injectivity first gives equality at the center,
then the identity theorem on complex lines gives equality on the full subdisk.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2
  SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}

variable {D_plus D_minus ℓ : ℝ} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx idx K m : ℕ} {ω : T.Ω} {deg : R22Degrees T.lam}
  {anc : AnchorArcData T deg M_idx ω idx false}
  {extZ : AnchorExtZData T deg M_idx ω idx false anc K}

/-- The actual exterior line transported to the anchor's intermediate date,
before dividing by the normalizing determinant. -/
def qOuterVec (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx false anc K extZ m) (n : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  let o := T.extQ_x n m (idx+1) ω
  let a := T.extQ_X n 0 (idx+1) ω
  fderiv ℂ (em.Φ_Q n a) p (clm2C_adj (fderiv ℂ (em.Φ_Q n o) p)
    (mainLineC hω false m (idx+1) n (em.Φ_Q n o p)))

local notation "V" => (ℂ × ℂ)

private lemma qBall_identity {r : ℝ} {f g : V → V} (hf : DifferentiableOn ℂ f (ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 r)) (he : f =ᶠ[𝓝 0] g) : EqOn f g (ball 0 r) := by
  intro p hp
  by_cases h : p = 0
  · rw [h]; exact he.eq_of_nhds
  let u := fun t : ℂ => t • p
  have hn := norm_pos_iff.mpr h
  have hr : 1 < r / ‖p‖ := (one_lt_div hn).mpr (mem_ball_zero_iff.mp hp)
  have hu : Differentiable ℂ u := by unfold u; fun_prop
  have hm : MapsTo u (ball 0 (r / ‖p‖)) (ball 0 r) := by
    intro z hz
    rw [mem_ball_zero_iff, show u z = z • p by rfl, norm_smul]
    exact (lt_div_iff₀ hn).mp (mem_ball_zero_iff.mp hz)
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa [u] using (hu.continuous.tendsto 0)
  have hfg := ((hf.comp hu.differentiableOn hm).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    ((hg.comp hu.differentiableOn hm).analyticOnNhd isOpen_ball) isPreconnected_ball
    (mem_ball_self (zero_lt_one.trans hr)) (he.comp_tendsto ht)
  simpa [u] using hfg (show (1 : ℂ) ∈ ball 0 (r / ‖p‖) by simpa [mem_ball_zero_iff] using hr)

/-- Push an affine exterior line through a family of displacement maps. -/
def qLinePush (Φ : ℤ → V → V) (a o : ℤ) (L : V → V) (p : V) : V :=
  fderiv ℂ (Φ a) p (clm2C_adj (fderiv ℂ (Φ o) p) (L (Φ o p)))

namespace QPeakDisk

variable {orb : ℤ → Torus} {H : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
  {D d : ℝ} {l r l' r' J a o o' : ℤ} {Φ Ψ : ℤ → V → V}
  (h : QPeakDisk F k orb D l r J Φ)
include h

/-- In anchor-exterior coordinates the image is well inside the short disk. -/
lemma map_outer (hc : IsConsistentSectionOrbit F k orb H e)
    (hd : d ≤ D) (ho : o ∈ Finset.Icc l r) :
    MapsTo (Φ o) (qBall D 40) (qBall d 12) := by
  intro p hp
  have hb : ∀ y ∈ qBall D 10, ‖Φ o y‖ ≤ Real.exp (0 * D) := by simpa using h.bound hc ho
  have hD := h.large
  have hv := qBall_variation hD (h.diff o ho) hb
    (qBall_mono (by linarith : 0 ≤ D) (by norm_num : (10 : ℝ) ≤ 40) hp)
  rw [h.zero _ ho, sub_zero] at hv
  refine mem_ball_zero_iff.mpr (hv.trans_lt ?_)
  refine (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hp) (exp_pos _)).trans_le ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hd,hD]

variable (s : QPeakDisk F k orb d l' r' o Ψ)
  (hc : IsConsistentSectionOrbit F k orb H e) (hd : d ≤ D) (ho : o ∈ Finset.Icc l r)
include s hc hd ho

lemma rebase {i : ℤ} (hi : i ∈ Finset.Icc l r) (hi' : i ∈ Finset.Icc l' r') :
    EqOn (Φ i) (Ψ i ∘ Φ o) (qBall D 40) := by
  have h₀ := Finset.mem_Icc.mp ho
  have h₀' := Finset.mem_Icc.mp s.peak
  have hsub : qBall D 40 ⊆ qBall D 10 := qBall_mono (by linarith [h.large]) (by norm_num)
  have hmap : MapsTo (Φ o) (qBall D 40) (qBall d 10) :=
    (h.map_outer hc hd ho).mono_right (qBall_mono (by linarith [s.large]) (by norm_num))
  rw [Finset.mem_Icc] at hi hi'
  induction i using Int.inductionOn' (b := o) with
  | zero => exact fun _ hp => (s.id _ (hmap hp)).symm
  | succ i _ ih =>
    intro p hp
    have he := ih (by omega) (by omega) hp
    simp only [Function.comp_apply] at he ⊢
    rw [(h.step i (by omega) (by omega) p (hsub hp)).2,
      (s.step i (by omega) (by omega) _ (hmap hp)).2, he]
  | pred i _ ih =>
    have hi₁ : i-1 ∈ Finset.Icc l r := Finset.mem_Icc.mpr hi
    have hi₂ : i-1 ∈ Finset.Icc l' r' := Finset.mem_Icc.mpr hi'
    have hf := (h.diff _ hi₁).mono hsub
    have hg := (s.diff _ hi₂).comp ((h.diff _ ho).mono hsub) hmap
    refine qBall_identity hf hg ?_
    have ht := (hf.differentiableAt (isOpen_ball.mem_nhds (qBall_zero _ _))).continuousAt.tendsto
    have ht' := (hg.differentiableAt (isOpen_ball.mem_nhds (qBall_zero _ _))).continuousAt.tendsto
    rw [h.zero _ hi₁] at ht
    rw [Function.comp_apply, h.zero _ ho, s.zero _ hi₂] at ht'
    obtain ⟨hB,_,_,g,gI,_,_,he,_,_,hgI,_⟩ := (hc.2 (i-1)).2.2.2.2.2.2
    obtain ⟨ρ,hρ,hin⟩ := centeredSectionLiftStep_local_inj (F := F) (k := k) (z := orb (i-1))
      hB ⟨g,gI,he,fun z hz => (hgI z hz).2.1⟩
    have hu : {z : V | ‖z.1‖^2 + ‖z.2‖^2 < ρ^2} ∈ 𝓝 (0 : V) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp; positivity)
    filter_upwards [ht hu, ht' hu, isOpen_ball.mem_nhds (qBall_zero D 40)] with p hp₁ hp₂ hp
    apply hin _ _ hp₁ hp₂
    simp only [Function.comp_apply]
    rw [← (h.step (i-1) (by omega) (by omega) p (hsub hp)).2,
      ← (s.step (i-1) (by omega) (by omega) _ (hmap hp)).2, sub_add_cancel]
    exact ih (by omega) (by omega) hp

lemma fd_rebase {i : ℤ} (hi : i ∈ Finset.Icc l r) (hi' : i ∈ Finset.Icc l' r')
    {p : V} (hp : p ∈ qBall D 40) :
    fderiv ℂ (Φ i) p = (fderiv ℂ (Ψ i) (Φ o p)).comp (fderiv ℂ (Φ o) p) := by
  have he : Φ i =ᶠ[𝓝 p] Ψ i ∘ Φ o :=
    eventually_of_mem (isOpen_ball.mem_nhds hp) fun _ hy => h.rebase s hc hd ho hi hi' hy
  rw [he.fderiv_eq]
  exact fderiv_comp p
    ((s.diff _ hi').differentiableAt (isOpen_ball.mem_nhds
      (qBall_mono (by linarith [s.large]) (by norm_num) (h.map_outer hc hd ho hp))))
    ((h.diff _ ho).differentiableAt (isOpen_ball.mem_nhds
      (qBall_mono (by linarith [h.large]) (by norm_num) hp)))

lemma rebase_adj {i : ℤ} (hi : i ∈ Finset.Icc l r) (hi' : i ∈ Finset.Icc l' r')
    {p : V} (hp : p ∈ qBall D 40) (w : V) :
    fderiv ℂ (Φ o) p (clm2C_adj (fderiv ℂ (Φ i) p) w) =
      clm2C_adj (fderiv ℂ (Ψ i) (Φ o p)) w := by
  rw [h.fd_rebase s hc hd ho hi hi' hp, qAdj_comp, ← ContinuousLinearMap.comp_apply,
    clm2C_comp_adj (h.det hc ho (qBall_mono (by linarith [h.large]) (by norm_num) hp)),
    ContinuousLinearMap.id_apply]

lemma rebase_line (ha : a ∈ Finset.Icc l r) (ha' : a ∈ Finset.Icc l' r')
    (he : o' ∈ Finset.Icc l r) (he' : o' ∈ Finset.Icc l' r') (L : V → V) :
    EqOn (qLinePush Φ a o' L) (qLinePush Ψ a o' L ∘ Φ o) (qBall D 40) := by
  intro p hp
  rw [Function.comp_apply, qLinePush, qLinePush, h.fd_rebase s hc hd ho ha ha' hp,
    ContinuousLinearMap.comp_apply, h.rebase_adj s hc hd ho he he' hp,
    h.rebase s hc hd ho he he' hp, Function.comp_apply]

end QPeakDisk

end

end SmallParameterStandardMap.R22.Step6
