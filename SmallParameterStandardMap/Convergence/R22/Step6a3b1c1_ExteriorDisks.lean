module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b3_AnchorTail
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# R22 Step 6a3b1c1. Uniform complex disks for signed exterior dates

Shifting the exterior sequence preserves convergence at every fixed date.
An inverse branch agrees with the signed exterior curve near zero, and the
identity theorem extends the agreement to the entire parameter disk.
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

namespace SparseExterior

/-- Start the exterior sequence at a fixed inward date, with either orientation. -/
private def moveNat (S : ConvergingExteriorSeq F) (j : ℕ) (f : Bool) :
    ConvergingExteriorSeq F :=
  let tr := inwardLimTriple S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ j
  let h := inward_fast_state_converges S j
  { S with
    o_ext := fun n => inwardDate (S.o_ext n) S.inwardFwd j
    inwardFwd := f
    q₀ := tr.2.1
    p₀ := tr.2.2
    i₀ := tr.1
    hsh0 := h.1
    hs0 := h.2.1
    hq0 := h.2.2.1
    hp0 := h.2.2.2 }

/-- Use the opposite reading for negative shifts. -/
private def move (S : ConvergingExteriorSeq F) (j : ℤ) (f : Bool) : ConvergingExteriorSeq F :=
  moveNat { S with inwardFwd := if 0 ≤ j then S.inwardFwd else !S.inwardFwd } j.natAbs f

private lemma move_date (S : ConvergingExteriorSeq F) (j : ℤ) (f : Bool) (n : ℕ) :
    (move S j f).o_ext n = chartDate (S.o_ext n) S.inwardFwd j := by
  simp only [move,moveNat,inwardDate,chartDate]
  cases S.inwardFwd <;> split <;>
    simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] <;> omega

private lemma move_next (S : ConvergingExteriorSeq F) (j : ℤ) (n : ℕ) :
    inwardDate ((move S j S.inwardFwd).o_ext n) S.inwardFwd 1 =
      chartDate (S.o_ext n) S.inwardFwd (j+1) := by
  rw [move_date]
  cases S.inwardFwd <;> simp [inwardDate,chartDate] <;> omega

private lemma move_past (S : ConvergingExteriorSeq F) (j : ℤ) (n : ℕ) :
    inwardDate ((move S (if S.inwardFwd then j+1 else j-1) false).o_ext n) false 1 =
      chartDate (S.o_ext n) S.inwardFwd j := by
  rw [move_date]
  cases S.inwardFwd <;> simp [inwardDate,chartDate] <;> omega

private lemma outward_bound (hC : 0 < C) (S : ConvergingExteriorSeq F)
    {R : ℝ} (hR : 0 < R) :
    ∃ (g : ℕ → V → V) (M : ℝ), 1 ≤ M ∧ ∀ᶠ n in atTop,
      DifferentiableOn ℂ (g n) (ball (0 : V) R) ∧
      g n 0 = 0 ∧
      (∀ ζ ∈ closedBall (0 : V) R, ‖g n ζ‖ ≤ M) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ ball (0 : V) R → realPair (g n (u,v))) ∧
      (∀ ζ ∈ ball (0 : V) R, if S.inwardFwd then
        centeredSectionLiftStep F (S.ks n) (S.orb n (S.o_ext n)) (g n ζ) = ζ
      else g n ζ = centeredSectionLiftStep F (S.ks n)
        (S.orb n (inwardDate (S.o_ext n) false 1)) ζ) := by
  obtain ⟨g,hd,hu,h₀,he,hr,_,_⟩ := exists_outward_step_seq hC S 0 R 1 hR zero_lt_one
  let G := outLimStep S.D_plus S.D_minus S.s₀ S.inwardFwd S.i₀ S.q₀ S.p₀ 0
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:V) R).exists_bound_of_continuousOn
    (show Continuous G from (differentiable_outLimStep _ _ _ _ _ _ _ _).continuous).continuousOn
  refine ⟨g,|M|+1,by linarith [abs_nonneg M],?_⟩
  filter_upwards [hd,h₀,he,hr,Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one]
    with n hd h₀ he hr hu
  refine ⟨hd,h₀,?_,fun u v huv => hr u v (ball_subset_closedBall huv),?_⟩
  · intro ζ hζ
    have h : dist (G ζ) (g n ζ) < 1 := hu _ hζ
    rw [dist_eq_norm] at h
    have hn := (neg_le_abs (‖G ζ‖ - ‖g n ζ‖)).trans (abs_norm_sub_norm_le _ _)
    linarith only [h,hn,hM ζ hζ,le_abs_self M]
  · intro ζ hζ
    simpa only [inwardDate_zero] using he ζ (ball_subset_closedBall hζ)

/-- The ordinary forward map has complex bounds on any prescribed fixed disk. -/
lemma forward_bound (hC : 0 < C) (S : ConvergingExteriorSeq F)
    (j : ℤ) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop,
      let g := centeredSectionLiftStep F (S.ks n) (S.orb n (chartDate (S.o_ext n) S.inwardFwd j))
      DifferentiableOn ℂ g (ball (0 : V) (R+1)) ∧
      (∀ ζ ∈ closedBall (0 : V) R, ‖g ζ‖ ≤ M) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ ball (0 : V) (R+1) → realPair (g (u,v))) := by
  let S' := move S (if S.inwardFwd then j+1 else j-1) false
  obtain ⟨g,M,hM,hev⟩ := outward_bound hC S' (R := R+1) (by positivity)
  refine ⟨M,hM,?_⟩
  filter_upwards [hev] with n hn
  intro f
  obtain ⟨hd,_,hb,hr,he⟩ := hn
  have hEq : EqOn f (g n) (ball (0 : V) (R+1)) := by
    intro ζ hζ
    have hd' : inwardDate (S'.o_ext n) false 1 = chartDate (S.o_ext n) S.inwardFwd j := move_past S j n
    have h := he ζ hζ
    simp only [show S'.inwardFwd = false from rfl,Bool.false_eq_true,↓reduceIte,hd'] at h
    exact h.symm
  refine ⟨hd.congr hEq,?_,fun u v huv => (hEq huv).symm ▸ hr u v huv⟩
  intro ζ hζ
  rw [hEq (closedBall_subset_ball (by linarith) hζ)]
  exact hb _ (closedBall_subset_closedBall (by linarith) hζ)

private lemma analytic_eq_of_local_inj {P : V → V}
    (hinj : ∃ r > 0, ∀ z w : V,
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2 → ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 → P z = P w → z = w)
    {f g : ℂ → V} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R))
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (he : ∀ t ∈ ball (0 : ℂ) R, P (f t) = P (g t)) : EqOn f g (ball (0 : ℂ) R) := by
  obtain ⟨r,hr,hinj⟩ := hinj
  have hU := isOpen_eucBallC r
  have h0U : (0 : V) ∈ {z : V | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2} := by simp [sq_pos_of_pos hr]
  have hball : ball (0 : ℂ) R ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self hR)
  have heq : f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [hball,(hf.differentiableAt hball).continuousAt.eventually
      (by rw [hf₀]; exact hU.mem_nhds h0U),(hg.differentiableAt hball).continuousAt.eventually
      (by rw [hg₀]; exact hU.mem_nhds h0U)] with t ht h₁ h₂
    exact hinj _ _ h₁ h₂ (he t ht)
  exact (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_ball) isPreconnected_ball (mem_ball_self hR) heq


variable {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx c K : ℕ} {ω : T.Ω}
variable {isP : Bool} {anc : AnchorArcData T deg M_idx ω idx isP}
  {E : AnchorExtZData T deg M_idx ω idx isP anc K}

/-- Every fixed signed index has a uniform bound on the full complex disk. -/
def HasBound (E : AnchorExtZData T deg M_idx ω idx isP anc K) (j : ℤ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, MapsTo (E.u_ext_Z n j) (ball 0 (9/2)) (ball 0 B)

private lemma bound_nat (E : AnchorExtZData T deg M_idx ω idx isP anc K) {j : ℕ} (hj : j ≤ K) :
    HasBound E j := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 5).exists_bound_of_continuousOn
    (anc.hcanon_diff j).continuous.continuousOn
  refine ⟨|M|+2,by positivity,?_⟩
  filter_upwards [E.hu_nonneg j hj,
    Metric.tendstoUniformlyOn_iff.mp (anc.hunif j 5 (by norm_num)).1 1 zero_lt_one]
    with n hu hb z hz
  have hz' := ball_subset_closedBall (ball_subset_ball (by norm_num : (9/2:ℝ) ≤ 5) hz)
  have hd := hb _ hz'
  rw [dist_eq_norm] at hd
  have hn := (neg_le_abs (‖anc.u_canon j z‖ - ‖anc.u_ext n j z‖)).trans (abs_norm_sub_norm_le _ _)
  rw [hu z hz,mem_ball_zero_iff]
  linarith only [hd,hn,hM z hz',le_abs_self M]

private lemma step_inj_ev (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx isP) :
    ∀ᶠ n in atTop, ∀ i : ℤ, ∃ r > 0, ∀ z w : V,
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2 → ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 →
      centeredSectionLiftStep F (anc.EA.S.ks n) (anc.EA.S.orb n i) z =
        centeredSectionLiftStep F (anc.EA.S.ks n) (anc.EA.S.orb n i) w → z = w := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop n₀] with n hn
  rw [anc.hEA_ks,anc.hEA_orb]
  have hl := (hlaw n hn).cell
  cases isP
  · exact consistent_step_inj (hl 0 (Nat.zero_le _) (idx+1) hi).consistent
  · exact consistent_step_inj (hl (idx+1) hi 0 (Nat.zero_le _)).consistent

private lemma bound_prev (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) {j : ℤ} (hl : -(K:ℤ) ≤ j) (hr : j < (K:ℤ))
    (hn : HasBound E (j+1)) : HasBound E j := by
  let S := anc.EA.S
  obtain ⟨B,hB,hu⟩ := hn
  obtain ⟨g,M,hM,hg⟩ := outward_bound hC (move S j S.inwardFwd) hB
  refine ⟨M+1,by linarith,?_⟩
  filter_upwards [hu,hg,E.hu_ev j (abs_le.mpr ⟨hl,hr.le⟩),
    E.hu_ev (j+1) (abs_le.mpr ⟨by omega,by omega⟩),E.hstep_ev j hl hr,step_inj_ev hω hi anc]
    with n hu hg hx hy he hinj
  let u := E.u_ext_Z n j
  let v := E.u_ext_Z n (j+1)
  let P (l : ℤ) := centeredSectionLiftStep F (S.ks n) (S.orb n (chartDate (S.o_ext n) S.inwardFwd l))
  have hstep (z : ℂ) (hz : z ∈ ball (0:ℂ) (9/2)) :
      if S.inwardFwd then P j (u z) = v z else u z = P (j+1) (v z) := he z hz
  have hgs (ζ : V) (hζ : ζ ∈ ball (0:V) B) :
      if S.inwardFwd then P j (g n ζ) = ζ else g n ζ = P (j+1) ζ := by
    have hh := hg.2.2.2.2 ζ hζ
    change (if S.inwardFwd then
        centeredSectionLiftStep F (S.ks n) (S.orb n ((move S j S.inwardFwd).o_ext n)) (g n ζ) = ζ
      else g n ζ = centeredSectionLiftStep F (S.ks n)
        (S.orb n (inwardDate ((move S j S.inwardFwd).o_ext n) false 1)) ζ) at hh
    by_cases hf : S.inwardFwd = true
    · rw [ite_eq_left hf,move_date] at hh
      rw [ite_eq_left hf]; exact hh
    · rw [ite_eq_right hf] at hh ⊢
      have hn' := move_next S j n
      have hf' := Bool.eq_false_iff.mpr hf
      conv_lhs at hn' => arg 2; rw [hf']
      rw [hn'] at hh
      exact hh
  have hEq : EqOn u (g n ∘ v) (ball (0:ℂ) (9/2)) := by
    by_cases hf : S.inwardFwd = true
    · refine analytic_eq_of_local_inj (P := P j) (hinj _) (by norm_num) hx.1
        (hg.1.comp hy.1 hu) hx.2.1 ?_ ?_
      · change g n (E.u_ext_Z n (j+1) 0) = 0
        rw [hy.2.1]; exact hg.2.1
      · intro z hz
        have h₁ := hstep z hz
        have h₂ := hgs (v z) (hu hz)
        rw [ite_eq_left hf] at h₁ h₂
        exact h₁.trans h₂.symm
    · intro z hz
      have h₁ := hstep z hz
      have h₂ := hgs (v z) (hu hz)
      rw [ite_eq_right hf] at h₁ h₂
      exact h₁.trans h₂.symm
  intro z hz
  change u z ∈ ball (0:V) (M+1)
  rw [hEq hz,mem_ball_zero_iff]
  exact lt_of_le_of_lt (hg.2.2.1 _ (ball_subset_closedBall (hu hz))) (by linarith)

theorem bound (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (E : AnchorExtZData T deg M_idx ω idx isP anc K) (j : ℤ) (hj : |j| ≤ (K:ℤ)) :
    HasBound E j := by
  obtain ⟨hl,hr⟩ := abs_le.mp hj
  by_cases h : 0 ≤ j
  · rw [← Int.toNat_of_nonneg h]
    exact bound_nat E (by omega)
  have hn (a : ℕ) (ha : a ≤ K) : HasBound E (-(a:ℤ)) := by
    induction a with
    | zero => simpa using bound_nat E (Nat.zero_le K)
    | succ a ih =>
      refine bound_prev hC hω hi (by omega) (by omega) ?_
      rw [show -((a+1:ℕ):ℤ) + 1 = -(a:ℤ) by omega]
      exact ih (by omega)
  rw [show j = -((-j).toNat:ℤ) by omega]
  exact hn _ (by omega)


/-- Uniform derivative bound for every signed exterior curve. -/
lemma deriv_bound (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (E : AnchorExtZData T deg M_idx ω idx isP anc K) (j : ℤ) (hj : |j| ≤ (K:ℤ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) (7/2),
      norm2C (deriv (E.u_ext_Z n j) z) ≤ B := by
  obtain ⟨B,hB,hb⟩ := bound hC hω hi E j hj
  refine ⟨1 + 4 * (Real.sqrt 2 * B),by linarith [show 0 < Real.sqrt 2 * B by positivity],?_⟩
  filter_upwards [hb,E.hu_ev j hj] with n hb hu z hz
  have hb' : ∀ w ∈ closedBall (0 : ℂ) 4, norm2C (E.u_ext_Z n j w) ≤ Real.sqrt 2 * B := by
    intro w hw
    have h := mem_ball_zero_iff.mp (hb (closedBall_subset_ball (by norm_num) hw))
    exact (Step2.norm2C_le_sqrt2_norm _).trans (mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg 2))
  refine (norm2C_deriv_le_of_closedBall_gap (by norm_num : (0 : ℝ) ≤ 7/2) (by norm_num)
    (by norm_num) (by positivity) hu.1 hb' z (ball_subset_closedBall hz)).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith

local notation "MatR" => (Matrix (Fin 2) (Fin 2) ℝ)
local notation "MatC" => (Matrix (Fin 2) (Fin 2) ℂ)

/-- An entrywise holomorphic extension of a real transfer matrix, on a fixed disk. -/
structure MatrixExtension (A : ℝ → MatR) (B : ℝ) (G : ℂ → MatC) : Prop where
  diff : ∀ a b, DifferentiableOn ℂ (fun z => G z a b) (ball (0 : ℂ) 4)
  bound : ∀ z ∈ ball (0 : ℂ) 4, ∀ a b, ‖G z a b‖ ≤ B
  eq : ∀ s : ℝ, |s| < 4 → ∀ a b, G s a b = (A s a b : ℂ)

/-- Holomorphic extensions for all large indices, with one common bound. -/
def Extendible (A : ℕ → ℝ → MatR) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, ∃ G, MatrixExtension (A n) B G

private lemma jac_bound {g : V → V} {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hg : DifferentiableOn ℂ g (ball (0 : V) (R+1)))
    (hb : ∀ ζ ∈ closedBall (0 : V) (R+1), ‖g ζ‖ ≤ B)
    {ζ : V} (hζ : ζ ∈ ball (0 : V) R) (a b : Fin 2) :
    ‖germMatC g ζ a b‖ ≤ 4 * B := by
  have hd := polydisk_fderiv_norm_le hR hB hg hb (ball_subset_closedBall hζ)
  have hd' (w : V) (hw : ‖w‖ ≤ 1) : ‖fderiv ℂ g ζ w‖ ≤ 4 * B := by
    refine ((fderiv ℂ g ζ).le_opNorm w).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans hd
  have h₁ := hd' (1,0) (by simp [Prod.norm_def])
  have h₂ := hd' (0,1) (by simp [Prod.norm_def])
  fin_cases a <;> fin_cases b
  · exact (norm_fst_le _).trans h₁
  · exact (norm_fst_le _).trans h₂
  · exact (norm_snd_le _).trans h₁
  · exact (norm_snd_le _).trans h₂

private lemma jac_real {g : V → V} {R : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : V) R))
    (hr : ∀ u v : ℝ, ((u:ℂ),(v:ℂ)) ∈ ball (0 : V) R → realPair (g (u,v)))
    {ζ : V} (hζ : ζ ∈ ball (0 : V) R) (hreal : realPair ζ) (a b : Fin 2) :
    germMatC g ζ a b = (germRealMat g (rePair ζ) a b : ℂ) := by
  have hm : ofReal2 (rePair ζ) ∈ ball (0 : V) R := by rwa [hreal.coe]
  have hz := germMatC_im_zero_of_real (x := ζ.1.re) (y := ζ.2.re) hg hm hr a b
  change germMatC g ζ a b = (((germMatC g (ofReal2 (rePair ζ)) a b).re : ℝ) : ℂ)
  change (germMatC g (ofReal2 (rePair ζ)) a b).im = 0 at hz
  rw [hreal.coe] at hz ⊢
  exact Complex.ext rfl hz

/-- Forward Jacobian at a fixed signed date in the inward indexing. -/
def stepMat (E : AnchorExtZData T deg M_idx ω idx isP anc K) (j : ℤ) (n : ℕ) (s : ℝ) : MatR :=
  let S := anc.EA.S
  germRealMat (centeredSectionLiftStep F (S.ks n) (S.orb n (chartDate (S.o_ext n) S.inwardFwd j)))
    (rePair (E.u_ext_Z n j s))

theorem extend_step (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (E : AnchorExtZData T deg M_idx ω idx isP anc K) (j : ℤ) (hj : |j| ≤ (K:ℤ)) :
    Extendible (stepMat E j) := by
  let S := anc.EA.S
  obtain ⟨R,hR,hu⟩ := bound hC hω hi E j hj
  obtain ⟨M,hM,hg⟩ := forward_bound hC S j (R := R+1) (by positivity)
  refine ⟨4*M,by linarith,?_⟩
  filter_upwards [hu,hg,E.hu_ev j hj] with n hu hg hd
  let g := centeredSectionLiftStep F (S.ks n) (S.orb n (chartDate (S.o_ext n) S.inwardFwd j))
  have hgd : DifferentiableOn ℂ g (ball (0 : V) (R+1)) := hg.1.mono (ball_subset_ball (by linarith))
  have hm : MapsTo (E.u_ext_Z n j) (ball (0:ℂ) 4) (ball (0:V) R) :=
    hu.mono_left (ball_subset_ball (by norm_num))
  refine ⟨fun z => germMatC g (E.u_ext_Z n j z),?_,?_,?_⟩
  · intro a b
    exact (differentiableOn_germMatC_ball (hgd.mono (ball_subset_ball (by linarith : R ≤ R+1))) a b).comp
      (hd.1.mono (ball_subset_ball (by norm_num))) hm
  · intro z hz a b
    exact jac_bound hR (by linarith) hgd hg.2.1 (hm hz) a b
  · intro s hs a b
    have hs' : (s:ℂ) ∈ ball (0:ℂ) 4 := by rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact jac_real hg.1 hg.2.2 (ball_subset_ball (by linarith) (hm hs')) (hd.2.2 s (by linarith)) a b

end SparseExterior

end

end SmallParameterStandardMap.R22.Step6
