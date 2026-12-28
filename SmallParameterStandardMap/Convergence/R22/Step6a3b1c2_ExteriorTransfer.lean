module

public import SmallParameterStandardMap.Convergence.R22.Step6a3b1c1_ExteriorDisks
public import SmallParameterStandardMap.Convergence.R22.Step6a3b1b2_SparseShift

@[expose] public section

/-!
# R22 Step 6a3b1c2. Bounded extensions of the exterior transfers

Products and adjugates preserve a common disk of holomorphy. A signed induction
along the finite exterior window therefore gives the matrix bounds, with the
same bound for every choice of the entry's date.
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

namespace SparseExterior

local notation "MatR" => (Matrix (Fin 2) (Fin 2) ℝ)
local notation "MatC" => (Matrix (Fin 2) (Fin 2) ℂ)
local notation "V" => (ℂ × ℂ)

section Matrices

variable {A D : ℝ → MatR} {G H : ℂ → MatC} {M N : ℝ}

lemma MatrixExtension.mono (h : MatrixExtension A M G) (hMN : M ≤ N) : MatrixExtension A N G :=
  ⟨h.diff,fun z hz a b => (h.bound z hz a b).trans hMN,h.eq⟩

private def adjC (G : MatC) : MatC := !![G 1 1, -G 0 1; -G 1 0, G 0 0]

private lemma MatrixExtension.adj (h : MatrixExtension A M G) :
    MatrixExtension (fun s => adj2 (A s)) M (fun z => adjC (G z)) := by
  constructor
  · intro a b
    fin_cases a <;> fin_cases b
    · exact h.diff 1 1
    · exact (h.diff 0 1).neg
    · exact (h.diff 1 0).neg
    · exact h.diff 0 0
  · intro z hz a b
    fin_cases a <;> fin_cases b <;> simp [adjC] <;> exact h.bound z hz _ _
  · intro s hs a b
    fin_cases a <;> fin_cases b <;> simp [adjC,adj2,h.eq s hs]

private lemma MatrixExtension.mul (h : MatrixExtension A M G) (h' : MatrixExtension D N H)
    (hM : 0 ≤ M) :
    MatrixExtension (fun s => A s * D s) (2 * M * N) (fun z => G z * H z) := by
  constructor
  · intro a b
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact ((h.diff a 0).mul (h'.diff 0 b)).add ((h.diff a 1).mul (h'.diff 1 b))
  · intro z hz a b
    have hm (i : Fin 2) : ‖G z a i * H z i b‖ ≤ M * N := by
      rw [norm_mul]
      exact mul_le_mul (h.bound z hz _ _) (h'.bound z hz _ _) (norm_nonneg _) hM
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact (norm_add_le _ _).trans ((add_le_add (hm 0) (hm 1)).trans (le_of_eq (by ring)))
  · intro s hs a b
    simp [Matrix.mul_apply,Fin.sum_univ_two,h.eq s hs,h'.eq s hs]

end Matrices

namespace Extendible

variable {A D P : ℕ → ℝ → MatR}

lemma congr (h : Extendible A) (he : ∀ᶠ n in atTop, ∀ s : ℝ, |s| < 4 → A n s = D n s) :
    Extendible D := by
  obtain ⟨M,hM,h⟩ := h
  refine ⟨M,hM,?_⟩
  filter_upwards [h,he] with n h he
  obtain ⟨G,hG⟩ := h
  exact ⟨G,hG.diff,hG.bound,fun s hs a b => by rw [← he s hs,hG.eq s hs]⟩

lemma mul (h : Extendible A) (h' : Extendible D) :
    Extendible (fun n s => A n s * D n s) := by
  obtain ⟨M,hM,h⟩ := h
  obtain ⟨N,hN,h'⟩ := h'
  refine ⟨2 * M * N,by nlinarith,?_⟩
  filter_upwards [h,h'] with n h h'
  obtain ⟨G,hG⟩ := h
  obtain ⟨H,hH⟩ := h'
  exact ⟨_,hG.mul hH (by linarith)⟩

lemma adj (h : Extendible A) : Extendible (fun n s => adj2 (A n s)) := by
  obtain ⟨M,hM,h⟩ := h
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with n h
  obtain ⟨G,hG⟩ := h
  exact ⟨_,hG.adj⟩

lemma one : Extendible (fun _ _ => 1) := by
  refine ⟨1,le_rfl,Eventually.of_forall fun n => ⟨fun _ => 1,?_,?_,?_⟩⟩
  · exact fun _ _ => differentiableOn_const _
  · intro _ _ a b
    simp only [Matrix.one_apply]
    split <;> simp
  · intro _ _ a b
    simp only [Matrix.one_apply]
    split <;> simp

/-- A transfer equation may be used in either direction. -/
lemma iff_of_mul (hP : Extendible P)
    (he : ∀ᶠ n in atTop, ∀ s : ℝ, |s| < 4 →
      A n s * P n s = D n s ∧ (A n s).det = 1 ∧ (D n s).det = 1) :
    Extendible A ↔ Extendible D := by
  constructor
  · intro h
    exact (h.mul hP).congr (he.mono fun n hn s hs => (hn s hs).1)
  · intro h
    refine (h.mul hP.adj).congr ?_
    filter_upwards [he] with n he s hs
    obtain ⟨he,hA,hD⟩ := he s hs
    have hd := congrArg Matrix.det he
    rw [Matrix.det_mul,hA,hD,one_mul] at hd
    rw [← he,mul_assoc,self_mul_adj2_of_det_one hd,mul_one]

end Extendible

variable {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {deg : R22Degrees T.lam} {M_idx idx c K : ℕ} {ω : T.Ω}
variable {isP : Bool} {anc : AnchorArcData T deg M_idx ω idx isP}
  {E : AnchorExtZData T deg M_idx ω idx isP anc K}

private def transfer (E : AnchorExtZData T deg M_idx ω idx isP anc K) (j : ℤ)
    (n : ℕ) : ℝ → MatR := E.M_tr_Z n j

private lemma transfer_step (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (E : AnchorExtZData T deg M_idx ω idx isP anc K)
    {j : ℤ} (hl : -(K:ℤ) ≤ j) (hr : j < (K:ℤ)) :
    Extendible (transfer E j) ↔ Extendible (transfer E (j+1)) := by
  have hj : |j| ≤ (K:ℤ) := abs_le.mpr ⟨hl,hr.le⟩
  have hj' : |j+1| ≤ (K:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
  by_cases hf : anc.EA.S.inwardFwd = true
  · refine (Extendible.iff_of_mul (extend_step hC hω hi E j hj) ?_).symm
    filter_upwards [E.hM_ev j hj,E.hM_ev (j+1) hj',E.hM_step j hl hr] with n h₁ h₂ hstep s hs
    have hs' : s ∈ Ioo (-4:ℝ) 4 := abs_lt.mp hs
    have he := hstep s hs'
    rw [ite_eq_left hf] at he
    exact ⟨he,(h₂ s hs').1,(h₁ s hs').1⟩
  · refine Extendible.iff_of_mul (extend_step hC hω hi E (j+1) hj') ?_
    filter_upwards [E.hM_ev j hj,E.hM_ev (j+1) hj',E.hM_step j hl hr] with n h₁ h₂ hstep s hs
    have hs' : s ∈ Ioo (-4:ℝ) 4 := abs_lt.mp hs
    have he := hstep s hs'
    rw [ite_eq_right hf] at he
    exact ⟨he.symm,(h₁ s hs').1,(h₂ s hs').1⟩

theorem extend_transfer (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (E : AnchorExtZData T deg M_idx ω idx isP anc K)
    (j : ℤ) (hj : |j| ≤ (K:ℤ)) : Extendible (fun n => E.M_tr_Z n j) := by
  have h₀ : Extendible (transfer E 0) := Extendible.one.congr
    (E.hM_zero.mono fun _ h s hs => (h s (abs_lt.mp hs)).symm)
  have h (m : ℕ) (hm : m ≤ K) :
      Extendible (transfer E (m:ℤ)) ∧ Extendible (transfer E (-(m:ℤ))) := by
    induction m with
    | zero => simpa only [Nat.cast_zero,neg_zero,and_self]
    | succ m ih =>
      obtain ⟨hp,hn⟩ := ih (by omega)
      constructor
      · rw [Nat.cast_succ]
        exact (transfer_step hC hω hi E (by omega) (by omega)).mp hp
      · apply (transfer_step hC hω hi E (by omega) (by omega)).mpr
        rw [show -((m+1:ℕ):ℤ) + 1 = -(m:ℤ) by omega]
        exact hn
  obtain ⟨hl,hr⟩ := abs_le.mp hj
  by_cases hpos : 0 ≤ j
  · rw [← Int.toNat_of_nonneg hpos]
    exact (h _ (by omega)).1
  rw [show j = -((-j).toNat:ℤ) by omega]
  exact (h _ (by omega)).2


/-- Bounds and extensions at an individual exterior date. -/
structure WindowAt (E : AnchorExtZData T deg M_idx ω idx isP anc K) (n : ℕ) (j : ℤ) (B : ℝ) : Prop where
  diff : DifferentiableOn ℂ (E.u_ext_Z n j) (ball (0 : ℂ) (7/2))
  real : ∀ s : ℝ, |s| < 7/2 → realPair (E.u_ext_Z n j s)
  bound : ∀ z ∈ ball (0 : ℂ) (7/2), norm2C (deriv (E.u_ext_Z n j) z) ≤ B
  transfer : ∃ G, MatrixExtension (E.M_tr_Z n j) B G

lemma WindowAt.mono {n : ℕ} {j : ℤ} {M N : ℝ}
    (h : WindowAt E n j M) (hm : M ≤ N) : WindowAt E n j N := by
  obtain ⟨G,hG⟩ := h.transfer
  exact ⟨h.diff,h.real,fun z hz => (h.bound z hz).trans hm,G,hG.mono hm⟩

private lemma window_fixed (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (E : AnchorExtZData T deg M_idx ω idx isP anc K)
    (j : ℤ) (hj : |j| ≤ (K:ℤ)) : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, WindowAt E n j B := by
  obtain ⟨A,hA,ha⟩ := deriv_bound hC hω hi E j hj
  obtain ⟨M,_,hm⟩ := extend_transfer hC hω hi E j hj
  refine ⟨max A M,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [ha,hm,E.hu_ev j hj] with n ha hm hu
  obtain ⟨G,hG⟩ := hm
  exact ⟨hu.1.mono (ball_subset_ball (by norm_num)),fun s hs => hu.2.2 s (by linarith),
    fun z hz => (ha z hz).trans (le_max_left _ _),G,hG.mono (le_max_right _ _)⟩

/-- One uniform bound for the signed extension throughout the exterior window. -/
theorem window (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (E : AnchorExtZData T deg M_idx ω idx isP anc K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, ∀ j : ℤ, |j| ≤ (K:ℤ) → WindowAt E n j B := by
  have aux (I : Finset ℤ) (hI : ∀ j ∈ I, |j| ≤ (K:ℤ)) :
      ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, ∀ j ∈ I, WindowAt E n j B := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,le_rfl,Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert j I _ ih =>
      obtain ⟨A,hA,ha⟩ := ih (fun i hi' => hI _ (Finset.mem_insert_of_mem hi'))
      obtain ⟨M,_,hm⟩ := window_fixed hC hω hi E j (hI _ (Finset.mem_insert_self _ _))
      refine ⟨max A M,hA.trans (le_max_left _ _),?_⟩
      filter_upwards [ha,hm] with n ha hm i hi'
      rcases Finset.mem_insert.mp hi' with rfl | him
      · exact hm.mono (le_max_right _ _)
      · exact (ha i him).mono (le_max_left _ _)
  obtain ⟨B,hB,hb⟩ := aux (Finset.Icc (-(K:ℤ)) (K:ℤ))
    (fun _ h => abs_le.mpr (Finset.mem_Icc.mp h))
  exact ⟨B,hB,hb.mono fun _ hn _ h => hn _ (Finset.mem_Icc.mpr (abs_le.mp h))⟩

/-- Apply a complex matrix to a pair without changing the coordinates. -/
def applyMat (G : MatC) (v : V) : V :=
  (G 0 0 * v.1 + G 0 1 * v.2, G 1 0 * v.1 + G 1 1 * v.2)

namespace MatrixExtension

variable {A : ℝ → MatR} {G : ℂ → MatC} {M : ℝ}

lemma apply_real (h : MatrixExtension A M G) {s : ℝ} (hs : |s| < 4) (v : ℝ × ℝ) :
    applyMat (G s) (ofReal2 v) = ofReal2 (matApp (A s) v) := by
  ext <;> simp [applyMat,ofReal2,matApp,h.eq s hs]

lemma apply_diff (h : MatrixExtension A M G) {U : Set ℂ} {f : ℂ → ℂ} {v : ℂ → V}
    (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U (ball (0 : ℂ) 4))
    (hv : DifferentiableOn ℂ v U) :
    DifferentiableOn ℂ (fun z => applyMat (G (f z)) (v z)) U := by
  have hd (a b : Fin 2) := (h.diff a b).comp hf hm
  exact (((hd 0 0).mul hv.fst).add ((hd 0 1).mul hv.snd)).prodMk
    (((hd 1 0).mul hv.fst).add ((hd 1 1).mul hv.snd))

lemma apply_bound (h : MatrixExtension A M G) (hM : 0 ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) (v : V) :
    norm2C (applyMat (G z) v) ≤ 4 * M * norm2C v := by
  have hc := Step2.norm_le_norm2C v
  have h1 := (norm_fst_le v).trans hc
  have h2 := (norm_snd_le v).trans hc
  have hrow (a : Fin 2) : ‖G z a 0 * v.1 + G z a 1 * v.2‖ ≤ 2 * M * norm2C v := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (h.bound z hz a 0) h1 (norm_nonneg _) hM)
      (mul_le_mul (h.bound z hz a 1) h2 (norm_nonneg _) hM)).trans (le_of_eq (by ring))
  have hpair : ‖applyMat (G z) v‖ ≤ 2 * M * norm2C v := by
    rw [Prod.norm_def]
    exact max_le (hrow 0) (hrow 1)
  have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  exact (Step2.norm2C_le_sqrt2_norm _).trans
    ((mul_le_mul hs hpair (norm_nonneg _) (by norm_num)).trans (le_of_eq (by ring)))

end MatrixExtension


section Row

variable {P : AnchorArcData T deg M_idx ω idx true}
  {Z : AnchorExtZData T deg M_idx ω idx true P K}

/-- Holomorphic extension of the sampled exterior vector at its shifted parameter. -/
structure Motion (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (em : EntryExteriorMatch T deg M_idx ω idx true P K Z c)
    (n : ℕ) (R M : ℝ) (W : ℂ → V) : Prop where
  diff : DifferentiableOn ℂ W (ball (0 : ℂ) R)
  bound : ∀ s ∈ ball (0 : ℂ) R, norm2C (W s) ≤ M
  eq : ∀ s : ℝ, |s| < R →
    let t := jetParam em n + (valleyAlpha T ω n (idx+1) c)⁻¹ * s
    W s = ofReal2 (jetLine hω em n t)
  disp : ∀ s : ℝ, |s| < R →
    let t := jetParam em n + (valleyAlpha T ω n (idx+1) c)⁻¹ * s
    ofReal2 (jetDisp em n t) = Z.u_ext_Z n (jetShift em n) t - Z.u_ext_Z n (jetShift em n) (jetParam em n) ∧
    norm2 (jetDisp em n t) ≤ Real.exp (0.01 * (T.b_edge n ω - T.x_off n ω)) * |s|

private lemma line_bound (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {n r c : ℕ} {A B : ℝ} (hA : 0 ≤ A) (he : norm2 (T.mainVec n r c ω (T.extP_x n r c ω)) = 1)
    (hf : ∀ v, ‖mainFormC hω true r c n v‖ ≤ A * norm2C v)
    {v : V} (hv : norm2C v ≤ 4*B) : norm2C (mainLineC hω true r c n v) ≤ 1 + A * (4*B) := by
  let u := T.mainVec n r c ω (T.extP_x n r c ω)
  change norm2 u = 1 at he
  have hrot : norm2 (rot90 u) = norm2 u := by simp [norm2,normSq2,rot90,add_comm]
  change norm2C (ofReal2 u + mainFormC hω true r c n v • ofReal2 (rot90 u)) ≤ _
  refine (norm2C_add_le _ _).trans ?_
  rw [norm2C_smul,norm2C_ofReal2,norm2C_ofReal2,hrot,he,mul_one]
  exact add_le_add le_rfl ((hf v).trans (mul_le_mul_of_nonneg_left hv hA))

set_option maxHeartbeats 650000 in
/-- The extension agrees with the real jet on a disk of any radius up to 1/8. -/
theorem motion (hC : 0 < C) (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hi : idx < M_idx) (hc : c ≤ M_idx) (hK : ⌈hω.array_laws.choose⌉₊ ≤ K)
    (em : EntryExteriorMatch T deg M_idx ω idx true P K Z c) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, ∀ {R : ℝ}, R ≤ 1/8 → SparseShiftAt T ω n (idx+1) c R →
      ∃ W, Motion hω em n R M W := by
  obtain ⟨A,hA,hform⟩ := mainForm_bounds hω true hi hc
  obtain ⟨B,hB,hwindow⟩ := window hC hω hi Z
  have hA' : 0 ≤ A := by linarith
  have hB' : 0 ≤ B := by linarith
  have hM : 1 ≤ 4 * B * (1 + A * (4*B)) := by
    have hp : 0 ≤ A * (4*B) := by positivity
    nlinarith [mul_nonneg hB' hp]
  have hlarge := Real.tendsto_exp_atTop.comp
    ((goodOmega_x_off_top hω).2.const_mul_atTop (by norm_num : (0 : ℝ) < 0.01))
  refine ⟨_,hM,?_⟩
  filter_upwards [hform,hwindow,jetEntry_bounds hω hi hc hK em,hlarge.eventually_ge_atTop (4*B)]
    with n hf hw hentry he
  intro R hR hshift
  let t := jetParam em n
  let j := jetShift em n
  let α := valleyAlpha T ω n (idx+1) c
  let v := sparseDisp (Z.u_ext_Z n j) t α
  let L := mainLineC hω true (idx+1) c n
  have ht : |t| < 3 := hshift.ht
  have ha : |α⁻¹| ≤ 2 := hshift.ha
  have hwin := hw j hentry.2.2.2
  obtain ⟨G,hG⟩ := hwin.transfer
  have hv : DifferentiableOn ℂ v (ball 0 R) := sparseDisp_diff ht ha hR hwin.diff
  have hb : ∀ s ∈ ball (0:ℂ) R, norm2C (v s) ≤ 4 * B * ‖s‖ :=
    fun _ hs => sparseDisp_bound ht ha hR hB' hwin.diff hwin.bound hs
  have hreal (s : ℝ) (hs : |s| < R) :
      ofReal2 (jetDisp em n (t + α⁻¹*s)) = v s := by
    have hr : realPair (v s) := sparseDisp_real ht ha hR hwin.real hs
    rw [← hr.coe]
    congr 2
    simp only [jetDisp,↓reduceIte,add_zero,v,sparseDisp,sparseArg_real,t,j]
  refine ⟨fun s => applyMat (G (sparseArg t α s)) (L (v s)),?_,?_,?_,?_⟩
  · exact hG.apply_diff (fun s _ => (sparseArg_hasDeriv t α s).differentiableAt.differentiableWithinAt)
      (fun _ hs => ball_subset_ball (by norm_num) (sparseArg_mem ht ha hR hs))
      ((differentiable_mainLineC hω true (idx+1) c n).comp_differentiableOn hv)
  · intro s hs
    refine (hG.apply_bound hB' (ball_subset_ball (by norm_num) (sparseArg_mem ht ha hR hs)) _).trans ?_
    refine mul_le_mul_of_nonneg_left (line_bound hω hA' hentry.2.1 hf.2 ?_) (by positivity)
    exact (hb s hs).trans (mul_le_of_le_one_right (by positivity)
      ((mem_ball_zero_iff.mp hs).le.trans (by linarith only [hR])))
  · intro s hs
    dsimp only [L]
    rw [← hreal s hs,mainLineC_ofReal,sparseArg_real,hG.apply_real (by
      linarith only [sparseArg_real_lt ht ha hR hs])]
    rfl
  · intro s hs
    dsimp only
    have heq := hreal s hs
    constructor
    · rw [heq]
      exact congrArg (fun z => Z.u_ext_Z n j z - Z.u_ext_Z n j t) (sparseArg_real t α s)
    · rw [← norm2C_ofReal2,heq]
      have hb' := hb (s:ℂ) (by rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs])
      rw [Complex.norm_real,Real.norm_eq_abs] at hb'
      exact hb'.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))

end Row

end SparseExterior

end

end SmallParameterStandardMap.R22.Step6
