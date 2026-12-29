module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b1b3_SparseValley

@[expose] public section

/-!
# R22 Step 6a3b1d1. The exterior frame on a fixed complex neighborhood

The canonical immersion gives a common complex neighborhood for the
Euclidean complement. The exact frame equations identify the anchor's
outer shear with the shear of the exterior arm, including the Taylor
remainder on this neighborhood.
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

local notation "V" => (ℂ × ℂ)
local notation "Lin" => ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))

namespace SparseFrame

private lemma uniform_bound {f : ℕ → ℂ → V} {g : ℂ → V}
    (hg : Continuous g) (hu : TendstoUniformlyOn f g atTop (closedBall (0 : ℂ) 5)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) (4 + 1/2),
      norm2C (f n z) ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 5).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨1 + Real.sqrt 2 * (|M|+1),le_add_of_nonneg_right (by positivity),?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with n h z hz
  have hz' : z ∈ closedBall (0:ℂ) 5 := closedBall_subset_closedBall (by norm_num) hz
  have hd := h _ hz'
  rw [dist_eq_norm] at hd
  have hn := (neg_le_abs (‖g z‖ - ‖f n z‖)).trans (abs_norm_sub_norm_le _ _)
  have hle : ‖f n z‖ ≤ |M|+1 := by linarith only [hd,hn,hM z hz',le_abs_self M]
  exact (Step2.norm2C_le_sqrt2_norm _).trans
    ((mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))

private lemma uniform_lower {f : ℕ → ℂ → V} {g : ℂ → V}
    (hg : Continuous g) (hne : ∀ s : ℝ, g s ≠ 0)
    (hu : TendstoUniformlyOn f g atTop (closedBall (0 : ℂ) 5)) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ n in atTop, ∀ s ∈ Icc (-4:ℝ) 4, m ≤ norm2C (f n s) := by
  have hcp : IsCompact (Icc (-4:ℝ) 4) := isCompact_Icc
  obtain ⟨s₀,_,hmin⟩ := hcp.exists_isMinOn ⟨0,by norm_num,by norm_num⟩
    (continuous_norm.comp (hg.comp Complex.continuous_ofReal)).continuousOn
  have hp : 0 < ‖g s₀‖ / 2 := half_pos (norm_pos_iff.mpr (hne _))
  refine ⟨_,hp,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hp] with n hn s hs
  have h : ‖g s₀‖ ≤ ‖g s‖ := hmin hs
  have hs' : (s:ℂ) ∈ closedBall (0:ℂ) 5 := by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr hs).trans (by norm_num)
  have hd := hn _ hs'
  rw [dist_eq_norm] at hd
  have hb := (le_abs_self (‖g s‖ - ‖f n s‖)).trans (abs_norm_sub_norm_le _ _)
  exact le_trans (by linarith only [h,hb,hd]) (Step2.norm_le_norm2C _)

lemma box_mono {r r' : ℝ} (h : r ≤ r') : openBox 4 r ⊆ openBox 4 r' := by
  intro z hz
  exact ⟨hz.1.trans_le (by linarith),hz.2.trans_le h⟩

lemma mem_box {s r : ℝ} (hr : 0 < r) (hs : |s| < 4) : (s:ℂ) ∈ openBox 4 r :=
  ⟨hs.trans (lt_add_of_pos_right _ hr),by simpa using hr⟩

/-- Uniform control of a determinant-one holomorphic frame. -/
structure Basis (D X : ℂ → V) (r A : ℝ) : Prop where
  diffD : DifferentiableOn ℂ D (openBox 4 r)
  diffX : DifferentiableOn ℂ X (openBox 4 r)
  realD : ∀ s : ℝ, |s| < 4 → realPair (D s)
  realX : ∀ s : ℝ, |s| < 4 → realPair (X s)
  det : ∀ w ∈ openBox 4 r, Step3.det2C (D w) (X w) = 1
  boundD : ∀ w ∈ openBox 4 r, norm2C (D w) ≤ A
  boundX : ∀ w ∈ openBox 4 r, norm2C (X w) ≤ A

lemma Basis.mono {D X : ℂ → V} {r r' A : ℝ} (h : Basis D X r A) (hr : r' ≤ r) :
    Basis D X r' A :=
  ⟨h.diffD.mono (box_mono hr),h.diffX.mono (box_mono hr),h.realD,h.realX,
    fun _ hw => h.det _ (box_mono hr hw),fun _ hw => h.boundD _ (box_mono hr hw),
    fun _ hw => h.boundX _ (box_mono hr hw)⟩


variable {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx c K : ℕ} {ω : T.Ω}

variable {isP : Bool} {anc : AnchorArcData T deg M_idx ω idx isP}

def velocity (anc : AnchorArcData T deg M_idx ω idx isP) (n : ℕ) : ℂ → V :=
  deriv (anc.u_ext n 0)

def complement (anc : AnchorArcData T deg M_idx ω idx isP) (n : ℕ) (z : ℂ) : V :=
  eucCompC (velocity anc n z)

private theorem velocity_basis (anc : AnchorArcData T deg M_idx ω idx isP) :
    ∃ r A : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 1 ≤ A ∧
      ∀ᶠ n in atTop, Basis (complement anc n) (velocity anc n) r A := by
  have hcd := (anc.hcanon_diff 0).differentiableOn (s := (univ : Set ℂ))
  have hc := hcd.deriv isOpen_univ
  have hc' := hc.deriv isOpen_univ
  have hu := (anc.hunif 0 5 (by norm_num)).2
  obtain ⟨A,hA,ha⟩ := uniform_bound (continuousOn_univ.mp hc.continuousOn) hu.1
  obtain ⟨B,hB,hb⟩ := uniform_bound (continuousOn_univ.mp hc'.continuousOn) hu.2
  obtain ⟨m,hm,hl⟩ := uniform_lower (continuousOn_univ.mp hc.continuousOn)
    (fun s => (deriv_u_canon_ne_zero anc.EA anc.hcanon_diff anc.hcanon_real 0 s).2) hu.1
  let r := min (1/4) (m ^ 2 / (16 * A * B))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr' : r ≤ 1/4 := min_le_left _ _
  refine ⟨r,max A (2*A/m^2),hr,by linarith,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [ha,hb,hl,anc.harm_full (4+1) (by norm_num)] with n ha hb hl h
  have hu₀ := h.2.1 0 (Nat.zero_le _)
  have hdiff : DifferentiableOn ℂ (velocity anc n) (ball (0 : ℂ) (4+1)) :=
    hu₀.1.deriv isOpen_ball
  have hreal (s : ℝ) (hs : |s| < 4+1) : realPair (velocity anc n s) :=
    deriv_pair_im_zero_of_real hu₀.1 hu₀.2.2 hs
  obtain ⟨_,_,hd,hrd,hb'⟩ := eucCompC_on_openBox_of_real_lb (by norm_num : (1:ℝ) ≤ 4)
    hA hB hm hdiff hreal ha hb hl
  refine ⟨hd,hdiff.mono (openBox_subset_ball (by linarith : r ≤ 1/2)),
    fun s hs => hrd s (hs.trans (lt_add_of_pos_right _ hr)),fun s hs => hreal s (by linarith),
    fun z hz => (hb' z hz).2.1,fun z hz => (hb' z hz).2.2.trans (le_max_right _ _),?_⟩
  intro z hz
  refine (ha z ?_).trans (le_max_left _ _)
  rw [mem_closedBall_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [hz.1,hz.2,hr'])


private lemma rem_congr {r : ℝ} (hr : 0 < r) {U U' : ℂ → ℂ}
    (h : EqOn U U' (openBox 4 r)) (q : ℕ) : EqOn (taylorRemZero U q) (taylorRemZero U' q) (openBox 4 r) := by
  have h₀ := zero_mem_openBox (by norm_num : (0 : ℝ) < 4) hr
  have hd (i : ℕ) : EqOn (iteratedDslope U i) (iteratedDslope U' i) (openBox 4 r) := by
    induction i with
    | zero => exact h
    | succ i hi =>
      intro z hz
      change dslope (iteratedDslope U i) 0 z = dslope (iteratedDslope U' i) 0 z
      by_cases hzero : z = 0
      · subst z
        rw [dslope_same,dslope_same]
        exact Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem ((isOpen_openBox _ _).mem_nhds h₀) fun _ hw => hi hw)
      · rw [dslope_of_ne _ hzero,dslope_of_ne _ hzero,slope_def_field,slope_def_field,hi hz,hi h₀]
  intro z hz
  unfold taylorRemZero taylorPolyZero
  rw [h hz]
  exact congrArg (U' z - ·) (Finset.sum_congr rfl fun i _ => by rw [hd i h₀])

private lemma shear_unique {u u' p : ℂ} {X D Y D₁ : V} {L : Lin}
    (hX : Step3.det2C D X = 1)
    (h : IsFrameShearC L (eucCompC Y) Y D X (-u'))
    (ha : D₁ = eucCompC Y + p • Y) (he : L D₁ = D - (u-p) • X) : u = u' := by
  rw [ha,map_add,map_smul,h.1,h.2,sub_eq_add_neg,← neg_smul] at he
  have hd := congrArg (Step3.det2C D) he
  simp only [Step3.det2C_add_right,Step3.det2C_smul_right,Step3.det2C_self,hX] at hd
  linear_combination hd

set_option maxHeartbeats 1000000 in
private theorem shear_bound (hC : 0 < C) (hR23 : RegularProfilesProp)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx isP) {r A : ℝ} (hr : 0 < r)
    (hb : ∀ᶠ n in atTop, Basis (complement anc n) (velocity anc n) r A) :
    ∃ r' M : ℝ, 0 < r' ∧ r' ≤ r ∧ r' ≤ anc.r₀_box ∧ 0 ≤ M ∧
      ∀ᶠ n in atTop, ∀ z ∈ openBox 4 r', ‖taylorRemZero (anc.U_o n) deg.q z‖ ≤ M := by
  have hq : 3 < ((deg.q + 1 : ℕ) : ℝ) * ((2 - T.lam) / 1000) := by
    push_cast; rw [← deg.hκ_eq]; linarith [deg.hqκ]
  have hr₀ : (if isP then idx+1 else 0) ≤ M_idx := by split <;> omega
  have hc₀ : (if isP then 0 else idx+1) ≤ M_idx := by split <;> omega
  have ho : anc.EA.S.o_ext = fun n =>
      if isP then T.extP_x n (if isP then idx+1 else 0) (if isP then 0 else idx+1) ω
      else T.extQ_x n (if isP then idx+1 else 0) (if isP then 0 else idx+1) ω := by
    rw [anc.hEA_o]
    funext n; by_cases hp : isP = true <;> simp [hp]
  obtain ⟨ρ,M,U,L,hρ,_,hM,hU,_⟩ :=
    anchor_outer_shear_convergence hC T hR23 hω hr₀ hc₀ isP anc.EA anc.hA_pos anc.hEA_ks
      anc.hEA_orb ho anc.hEA_fwd anc.hEA_H
      (by rw [anc.hEA_arm]; funext n; by_cases hp : isP = true <;> simp [hp])
      anc.hEA_v (by rw [anc.hEA_d]; funext n; by_cases hp : isP = true <;> simp [hp])
      anc.hcanon_diff anc.hcanon_real anc.hunif anc.harm_full deg.hq_ge4 hq (by norm_num : (0 : ℝ) < 4)
  let r' := min r (min anc.r₀_box ρ)
  have hr' : 0 < r' := lt_min hr (lt_min anc.hr₀_pos hρ)
  have hr₁ : r' ≤ r := min_le_left _ _
  have hr₂ : r' ≤ anc.r₀_box := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃ : r' ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r',M,hr',hr₁,hr₂,hM,?_⟩
  filter_upwards [anc.hmain_ev,hU,hb] with n hanc hu hv
  have hR := hanc.radius
  have ha := hanc.arm_match
  have hl := hanc.chain
  have ht := hanc.transfer
  have hEq : EqOn (anc.U_o n) (U n) (openBox 4 r') := by
    intro z hz
    have hz' := box_mono hr₂ hz
    have hz5 : z ∈ ball (0:ℂ) 5 := by
      rw [show (5:ℝ) = 4+1 by norm_num]
      exact openBox_subset_ball anc.hr₀_le2 hz'
    have hzt : z ∈ ball (0:ℂ) (Real.exp (deg.c_disk * T.x_off n ω)) :=
      ball_subset_ball (by linarith only [hR]) hz5
    have hda := Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz5) (fun w hw => ha w hw))
    obtain ⟨hsh,hchain⟩ := hu.2.2.2.1 z (box_mono hr₃ hz)
    have hlz := hl z hz'
    have htz := ht z hzt
    rw [anc.hEA_ks,anc.hEA_orb,ho] at hchain
    have heq : anc.L_ao n z = L n z := by
      have hchain' := hlz.2.2
      by_cases hf : anc.EA.S.inwardFwd = true
      · rw [ite_eq_left hf] at hchain hchain'
        exact clm2C_eq_of_left_inv hchain' hchain
      · rw [ite_eq_right hf] at hchain hchain'
        exact hchain'.trans hchain.symm
    rw [← heq,← hda] at hsh
    exact shear_unique (hv.det _ (box_mono hr₁ hz)) hsh htz.2.2.1 hlz.1
  intro z hz
  rw [rem_congr hr' hEq deg.q hz]
  exact hu.2.2.1 z (box_mono hr₃ hz)


private lemma Basis.shear {D X : ℂ → V} {r A M : ℝ} (h : Basis D X r A)
    {U : ℂ → ℂ} (hA : 1 ≤ A) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ U (openBox 4 r))
    (hr : ∀ s : ℝ, |s| < 4 → (U s).im = 0)
    (hb : ∀ w ∈ openBox 4 r, ‖U w‖ ≤ M) :
    Basis (fun w => D w - U w • X w) X r (A + M*A) := by
  refine ⟨h.diffD.sub (hd.smul h.diffX),h.diffX,?_,h.realX,?_,?_,?_⟩
  · intro s hs
    obtain ⟨h₁,h₂⟩ := h.realD s hs
    obtain ⟨h₃,h₄⟩ := h.realX s hs
    simp [realPair,h₁,h₂,h₃,h₄,hr s hs]
  · intro w hw
    rw [Step3.det2C_swap,sub_eq_add_neg,← neg_smul,Step3.det2C_add_right,
      Step3.det2C_smul_right,Step3.det2C_self,Step3.det2C_swap (X w) (D w),h.det w hw]
    ring
  · intro w hw
    refine (norm2C_sub_le _ _).trans ?_
    rw [norm2C_smul]
    exact add_le_add (h.boundD w hw)
      (mul_le_mul (hb w hw) (h.boundX w hw) (norm2C_nonneg _) hM)
  · intro w hw
    exact (h.boundX w hw).trans (le_add_of_nonneg_right (by positivity))

/-- The complementary vector after removing the outer shear remainder. -/
def exteriorD (anc : AnchorArcData T deg M_idx ω idx isP) (n : ℕ) (z : ℂ) : V :=
  complement anc n z - taylorRemZero (anc.U_o n) deg.q z • velocity anc n z

theorem exterior_basis (hC : 0 < C) (hR23 : RegularProfilesProp)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx isP) :
    ∃ r A : ℝ, 0 < r ∧ r ≤ anc.r₀_box ∧ 1 ≤ A ∧
      ∀ᶠ n in atTop, Basis (exteriorD anc n) (velocity anc n) r A := by
  obtain ⟨r,A,hr,_,hA,hb⟩ := velocity_basis anc
  obtain ⟨r',M,hr',hrr,hρ,hM,hu⟩ := shear_bound hC hR23 hω hi anc hr hb
  refine ⟨r',A+M*A,hr',hρ,hA.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  filter_upwards [anc.hmain_ev,hb,hu] with n hn hb hu
  have hrem := taylorRemZero_real_and_vanish (by norm_num : (0 : ℝ) < 4)
    anc.hr₀_pos hn.shear_diff hn.shear_real deg.q
  exact (hb.mono hrr).shear hA hM (hrem.1.mono (box_mono hρ))
    (fun s hs => hrem.2.1 s (hs.trans (lt_add_of_pos_right _ anc.hr₀_pos))) hu

end SparseFrame

end

end SmallParameterStandardMap.R22.Step6
