module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b1d1_ExteriorFrame
public import SmallParameterStandardMap.Convergence.R22.Step6a3b1c2_ExteriorTransfer
public import SmallParameterStandardMap.Convergence.R22.Step6a3c4_AnchorRegular

@[expose] public section

/-!
# R22 Step 6a3b1d2. Bounded transport from the exterior to the valley

The adjugate moves from one side of the determinant to the other. This
expresses the actual normalized transfer in terms of the bounded exterior
frame and the scaled valley frame, without estimating the intermediate
operator norms.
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

private lemma adj_pair (L : Lin) (u v : V) :
    Step3.det2C (clm2C_adj L u) v = Step3.det2C u (L v) := by
  have hv : L v = v.1 • L (1,0) + v.2 • L (0,1) := by
    have h : v = v.1 • ((1:ℂ),(0:ℂ)) + v.2 • ((0:ℂ),(1:ℂ)) := by ext <;> simp
    conv_lhs => rw [h,map_add,map_smul,map_smul]
  rw [hv,clm2C_adj_apply]
  simp only [Step3.det2C,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private lemma det_preserved {L : Lin} (h : Step3.det2C (L (1,0)) (L (0,1)) = 1) (u v : V) :
    Step3.det2C (L u) (L v) = Step3.det2C u v := by
  rw [Step3.det2C_clm_apply,mul_comm (L (0,1)).1]
  unfold Step3.det2C at h
  rw [h,one_mul]

/-- Form the vector in the new frame by taking its coefficients in the old one. -/
def push (D X N Y w : V) : V :=
  Step3.det2C w X • N + Step3.det2C D w • Y

private lemma push_self {D X : V} (h : Step3.det2C D X = 1) (w : V) :
    push D X D X w = w := by
  unfold Step3.det2C at h
  apply Prod.ext <;> simp only [push,Step3.det2C,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  · linear_combination w.1 * h
  · linear_combination w.2 * h

lemma push_eq {D X D₁ X₁ N Y : V} {L T : Lin}
    (hLD : L D₁ = D) (hLX : L X₁ = X) (hN : N = T D₁) (hY : T X₁ = Y)
    (hT : Step3.det2C (T (1,0)) (T (0,1)) = 1) (hNY : Step3.det2C N Y = 1) (a : ℂ) (w : V) :
    a • T (clm2C_adj L w) = push D X (a • N) (a • Y) w := by
  have h₁ : Step3.det2C (T (clm2C_adj L w)) Y = Step3.det2C w X := by
    rw [← hY,det_preserved hT,adj_pair,hLX]
  have h₂ : Step3.det2C N (T (clm2C_adj L w)) = Step3.det2C D w := by
    rw [hN,det_preserved hT,Step3.det2C_swap,adj_pair,hLD,Step3.det2C_swap w D,neg_neg]
  conv_lhs => rw [← push_self hNY (T (clm2C_adj L w))]
  rw [push,push,h₁,h₂,smul_add,smul_comm a,smul_comm a]

/-- A real holomorphic vector with a Euclidean norm bound on the full disk. -/
structure OnDisk (f : ℂ → V) (R M : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (ball (0:ℂ) R)
  real : ∀ t : ℝ, |t| < R → realPair (f t)
  bound : ∀ t ∈ ball (0:ℂ) R, norm2C (f t) ≤ M

lemma OnDisk.congr {f g : ℂ → V} {R M : ℝ} (h : OnDisk f R M)
    (he : EqOn g f (ball (0:ℂ) R)) : OnDisk g R M := by
  refine ⟨h.diff.congr he,?_,fun t ht => by rw [he ht]; exact h.bound t ht⟩
  intro t ht
  rw [he (show (t:ℂ) ∈ ball (0:ℂ) R by rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs])]
  exact h.real t ht

private lemma det_diff {f g : ℂ → V} {U : Set ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (fun t => Step3.det2C (f t) (g t)) U :=
  (hf.fst.mul hg.snd).sub (hf.snd.mul hg.fst)

private lemma det_real {u v : V} (hu : realPair u) (hv : realPair v) :
    (Step3.det2C u v).im = 0 := by rw [← hu.coe,← hv.coe,Step3.det2C_ofReal2,Complex.ofReal_im]

private lemma push_real {D X N Y w : V} (hd : realPair D) (hx : realPair X)
    (hn : realPair N) (hy : realPair Y) (hw : realPair w) : realPair (push D X N Y w) := by
  have h₁ := det_real hw hx
  have h₂ := det_real hd hw
  simp [push,realPair,h₁,h₂,hn.1,hn.2,hy.1,hy.2]

private lemma push_bound {D X N Y w : V} {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hd : norm2C D ≤ A) (hx : norm2C X ≤ A) (hn : norm2C N ≤ 2) (hy : norm2C Y ≤ 1)
    (hw : norm2C w ≤ M) : norm2C (push D X N Y w) ≤ 3*A*M := by
  have h₁ := (Step3.norm_det2C_le w X).trans (mul_le_mul hw hx (norm2C_nonneg _) hM)
  have h₂ := (Step3.norm_det2C_le D w).trans (mul_le_mul hd hw (norm2C_nonneg _) hA)
  refine (norm2C_add_le _ _).trans ?_
  rw [norm2C_smul,norm2C_smul]
  exact (add_le_add (mul_le_mul h₁ hn (norm2C_nonneg _) (by positivity))
    (mul_le_mul h₂ hy (norm2C_nonneg _) (by positivity))).trans (le_of_eq (by ring))

private lemma push_onDisk {D X N Y W : ℂ → V} {R A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hd : OnDisk D R A) (hx : OnDisk X R A) (hn : OnDisk N R 2) (hy : OnDisk Y R 1)
    (hw : OnDisk W R M) :
    OnDisk (fun s => push (D s) (X s) (N s) (Y s) (W s)) R (3*A*M) := by
  exact ⟨((det_diff hw.diff hx.diff).smul hn.diff).add ((det_diff hd.diff hw.diff).smul hy.diff),
    fun s hs => push_real (hd.real s hs) (hx.real s hs) (hn.real s hs) (hy.real s hs) (hw.real s hs),
    fun s hs => push_bound hA hM (hd.bound s hs) (hx.bound s hs) (hn.bound s hs)
      (hy.bound s hs) (hw.bound s hs)⟩

private lemma sparseArg_box {r R t α : ℝ} (ht : |t| < 3) (ha : |α⁻¹| ≤ 2)
    (hR : R ≤ r/2) : MapsTo (sparseArg t α) (ball (0:ℂ) R) (openBox 4 r) := by
  intro s hs
  have h := sparseArg_shift_le (t := t) ha s
  have h₁ := Complex.abs_re_le_norm (sparseArg t α s - t)
  have h₂ := Complex.abs_im_le_norm (sparseArg t α s - t)
  rw [Complex.sub_re,Complex.ofReal_re] at h₁
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h₂
  rw [mem_ball_zero_iff] at hs
  have h₃ : |(sparseArg t α s).re| ≤ |(sparseArg t α s).re - t| + |t| := by
    simpa using abs_add_le ((sparseArg t α s).re - t) t
  exact ⟨by linarith only [hs,hR,h,h₁,h₃,ht],by linarith only [hs,hR,h,h₂]⟩

private lemma Basis.shift {D X : ℂ → V} {r R t α A : ℝ}
    (h : Basis D X r A) (ht : |t| < 3) (ha : |α⁻¹| ≤ 2) (hR : R ≤ 1/8) (hr : R ≤ r/2) :
    OnDisk (D ∘ sparseArg t α) R A ∧ OnDisk (X ∘ sparseArg t α) R A := by
  have hd : DifferentiableOn ℂ (sparseArg t α) (ball (0:ℂ) R) :=
    fun s _ => (sparseArg_hasDeriv t α s).differentiableAt.differentiableWithinAt
  have hm := sparseArg_box ht ha hr
  refine ⟨⟨h.diffD.comp hd hm,?_,fun _ hs => h.boundD _ (hm hs)⟩,
    ⟨h.diffX.comp hd hm,?_,fun _ hs => h.boundX _ (hm hs)⟩⟩
  · intro s hs
    rw [Function.comp_apply,sparseArg_real]
    exact h.realD _ ((sparseArg_real_lt ht ha hR hs).trans (by norm_num))
  · intro s hs
    rw [Function.comp_apply,sparseArg_real]
    exact h.realX _ ((sparseArg_real_lt ht ha hR hs).trans (by norm_num))

private lemma OnDisk.shift {f : ℂ → V} {R t α M : ℝ}
    (h : OnDisk f 4 M) (ht : |t| < 3) (ha : |α⁻¹| ≤ 2) (hR : R ≤ 1/8) :
    OnDisk (f ∘ sparseArg t α) R M := by
  have hm : MapsTo (sparseArg t α) (ball (0:ℂ) R) (ball (0:ℂ) 4) :=
    fun _ hs => ball_subset_ball (by norm_num) (sparseArg_mem ht ha hR hs)
  refine ⟨h.diff.comp (fun s _ => (sparseArg_hasDeriv t α s).differentiableAt.differentiableWithinAt)
    hm,?_,fun _ hs => h.bound _ (hm hs)⟩
  intro s hs
  rw [Function.comp_apply,sparseArg_real]
  exact h.real _ ((sparseArg_real_lt ht ha hR hs).trans (by norm_num))



variable {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx c K : ℕ} {ω : T.Ω}

variable {anc : AnchorArcData T deg M_idx ω idx true}
  {extZ : AnchorExtZData T deg M_idx ω idx true anc K}

/-- The two scaled vectors at the valley. -/
def scaledN (anc : AnchorArcData T deg M_idx ω idx true) (n : ℕ) (t : ℂ) : V :=
  (Real.exp (-(T.x_off n ω)):ℂ) • anc.N_vec n t

def scaledY (anc : AnchorArcData T deg M_idx ω idx true) (n : ℕ) (t : ℂ) : V :=
  (Real.exp (-(T.x_off n ω)):ℂ) • deriv (anc.Z_in n) t

private lemma real_smul {u : V} (h : realPair u) (a : ℝ) : realPair ((a:ℂ) • u) := by
  simp [realPair,h.1,h.2]

private theorem valley_bounds (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx)
    (anc : AnchorArcData T deg M_idx ω idx true) :
    ∀ᶠ n in atTop, OnDisk (scaledN anc n) 4 2 ∧ OnDisk (scaledY anc n) 4 1 := by
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  filter_upwards [eventually_ge_atTop n₀,anc.hmain_ev,anchor_N_Z_regular T hω deg hi anc,
    eventually_sparse_z_bounds hω hi anc,(goodOmega_x_off_top hω).1.eventually_ge_atTop 0]
    with n hn hanc hreg hz hx
  let x := T.x_off n ω
  have hR : (4:ℝ) ≤ Real.exp (deg.c_disk*x) := by linarith only [hanc.radius]
  have hsub := ball_subset_ball (x := (0:ℂ)) hR
  have he : norm2 (valleyE0 T ω n) = 1 :=
    (((hlaw n hn).cell 0 (Nat.zero_le _) 0 (Nat.zero_le _)).consistent.2 0).2.2.2.2.1
  refine ⟨⟨(hreg.2.1.mono hsub).const_smul (Real.exp (-x):ℂ),?_,?_⟩,
    ⟨((hz.diff.mono (ball_subset_ball (by norm_num : (4:ℝ) ≤ 6))).deriv isOpen_ball).const_smul (Real.exp (-x):ℂ),?_,?_⟩⟩
  · intro s hs
    have hs' : (s:ℂ) ∈ ball (0:ℂ) 4 := by rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact real_smul (hreg.2.2 s (hsub hs')).2 _
  · intro t ht
    have hc : norm2C (scaledN anc n t - ofReal2 (valleyE0 T ω n)) ≤ 1 :=
      (hanc.transfer t (hsub ht)).2.2.2.2.2.1.trans (Real.exp_le_one_iff.mpr (by linarith only [hx]))
    have hb := norm2C_add_le (scaledN anc n t - ofReal2 (valleyE0 T ω n)) (ofReal2 (valleyE0 T ω n))
    rw [sub_add_cancel,norm2C_ofReal2,he] at hb
    linarith only [hc,hb]
  · intro s hs
    exact real_smul (deriv_pair_im_zero_of_real hz.diff hz.real (hs.trans (by norm_num))) _
  · intro t ht
    rw [scaledY,norm2C_smul,Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm2C_nonneg _) (Real.exp_le_one_iff.mpr (by linarith only [hx]))).trans
      (hz.small _ ht)

/-- Evaluate the physical transfer without normalizing a projective chart. -/
def normalized (anc : AnchorArcData T deg M_idx ω idx true) (n : ℕ) (t : ℂ) (w : V) : V :=
  (Real.exp (-(T.x_off n ω)):ℂ) • anc.T_az n t (clm2C_adj (anc.L_ao n t) w)

private theorem normalized_eq (anc : AnchorArcData T deg M_idx ω idx true) :
    ∀ᶠ n in atTop, ∀ t ∈ openBox 4 anc.r₀_box, ∀ w : V,
      normalized anc n t w = push (exteriorD anc n t) (velocity anc n t)
        (scaledN anc n t) (scaledY anc n t) w := by
  filter_upwards [anc.hmain_ev] with n hn t ht w
  have hR := hn.radius
  have hl := hn.chain
  have hz := hn.transfer
  have ht' : t ∈ ball (0:ℂ) (Real.exp (deg.c_disk*T.x_off n ω)) :=
    ball_subset_ball (by linarith only [hR]) (openBox_subset_ball anc.hr₀_le2 ht)
  obtain ⟨hD,hX,_⟩ := hl t ht
  obtain ⟨hN,hY,_,hT,hNY,_⟩ := hz t ht'
  exact push_eq hD hX hN hY hT hNY _ _

/-- Analytic transport of the exterior line, including the real formula and
the exact exterior displacement used to evaluate the affine germ. -/
structure AnalyticAt (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c) (n : ℕ) (R M : ℝ)
    (L : ℂ → V) : Prop extends OnDisk L R M where
  eq : ∀ s : ℝ, |s| < R →
    let t := jetParam em n + (valleyAlpha T ω n (idx+1) c)⁻¹ * s
    L s = normalized anc n t (ofReal2 (jetLine hω em n t))
  disp : ∀ s : ℝ, |s| < R →
    let t := jetParam em n + (valleyAlpha T ω n (idx+1) c)⁻¹ * s
    ofReal2 (jetDisp em n t) = extZ.u_ext_Z n (jetShift em n) t -
        extZ.u_ext_Z n (jetShift em n) (jetParam em n) ∧
    norm2 (jetDisp em n t) ≤ Real.exp (0.01 * (T.b_edge n ω - T.x_off n ω)) * |s|

set_option maxHeartbeats 700000 in
theorem analytic_motion (hC : 0 < C) (hR23 : RegularProfilesProp)
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hi : idx < M_idx) (hc : c ≤ M_idx)
    (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx true anc K extZ c) :
    ∃ R M : ℝ, 0 < R ∧ R ≤ 1/8 ∧ 1 ≤ M ∧ ∀ᶠ n in atTop, SparseShiftAt T ω n (idx+1) c R →
      ∃ L, AnalyticAt hω em n R M L := by
  obtain ⟨r,A,hr,hr₀,hA,hbasis⟩ := exterior_basis hC hR23 hω hi anc
  obtain ⟨B,hB,hW⟩ := SparseExterior.motion hC hω hi hc hK em
  let R := min (1/8) (r/2)
  have hR : 0 < R := lt_min (by norm_num) (half_pos hr)
  have hR₁ : R ≤ 1/8 := min_le_left _ _
  have hR₂ : R ≤ r/2 := min_le_right _ _
  refine ⟨R,3*A*B,hR,hR₁,by nlinarith,?_⟩
  filter_upwards [hbasis,hW,valley_bounds hω hi anc,normalized_eq anc] with n hb hw hv heq
  intro hs
  obtain ⟨W,hW⟩ := hw hR₁ hs
  let t := jetParam em n
  let α := valleyAlpha T ω n (idx+1) c
  have ht : |t| < 3 := hs.ht
  have ha : |α⁻¹| ≤ 2 := hs.ha
  have hWd : OnDisk W R B := by
    refine ⟨hW.diff,?_,hW.bound⟩
    intro s h
    rw [hW.eq s h]
    exact realPair.ofReal _
  obtain ⟨hD,hX⟩ := hb.shift ht ha hR₁ hR₂
  have hN := hv.1.shift ht ha hR₁
  have hY := hv.2.shift ht ha hR₁
  have hp := push_onDisk (by linarith only [hA]) (by linarith only [hB]) hD hX hN hY hWd
  refine ⟨fun s => normalized anc n (sparseArg t α s) (W s),hp.congr ?_,?_,hW.disp⟩
  · intro s h
    exact heq _ (box_mono hr₀ (sparseArg_box ht ha hR₂ h)) _
  · intro s h
    rw [sparseArg_real,hW.eq s h]

end SparseFrame

end

end SmallParameterStandardMap.R22.Step6
