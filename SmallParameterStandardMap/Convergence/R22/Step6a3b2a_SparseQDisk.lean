module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b2_MixedOrbitMatch

@[expose] public section

/-!
# R22 Step 6a3b2a. The valley-to-Q disk for the sparse tests

For a displacement of size less than `exp (-x - 1.008 * ell)` at the valley, the
segment disk reaches the original Q exterior. Its radius uses the maximum transfer
along the segment. The exterior bounds use just the transfer to its endpoint.

On a matched real orbit we identify the derivative by differentiating the step
recurrence. This covers both time directions with the same valley normalization.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k M₀ C₁ : ℝ}
  {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
  {o : ℤ} {x ell K : ℝ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ}

/-- Valley displacements large enough to contain the row disk at scale `exp (-1.01 * ell)`. -/
def sparseQU (x ell : ℝ) : Set (ℂ × ℂ) :=
  {ζ | norm2C ζ < Real.exp (-x - 1.008 * ell)}

lemma isOpen_sparseQU (x ell : ℝ) : IsOpen (sparseQU x ell) := by
  unfold sparseQU norm2C
  exact isOpen_lt (by fun_prop) continuous_const

lemma zero_mem_sparseQU (x ell : ℝ) : 0 ∈ sparseQU x ell := by
  change norm2C 0 < _
  rw [norm2C_zero]
  exact Real.exp_pos _

/-- The Q-side segment based at the valley, including the reciprocal step-ball
conditions needed to compare real orbits and the sharp endpoint estimate. -/
structure SparseQDisk (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ)
    (orb : ℤ → Torus) (o : ℤ) (x ell K : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) : Prop where
  valley : ∀ ζ ∈ sparseQU x ell, Φ 0 ζ = ζ
  zero : ∀ i ∈ Set.Icc (min 0 o) (max 0 o), Φ i 0 = 0
  diff : ∀ i ∈ Set.Icc (min 0 o) (max 0 o), DifferentiableOn ℂ (Φ i) (sparseQU x ell)
  real : ∀ i ∈ Set.Icc (min 0 o) (max 0 o), ∀ ζ ∈ sparseQU x ell, realPair ζ → realPair (Φ i ζ)
  recurrence : ∀ i : ℤ, min 0 o ≤ i → i < max 0 o → ∀ ζ ∈ sparseQU x ell,
    let B := (F.sec k).stepBound (orb i)
    norm2C (Φ i ζ) < (2 * B ^ 2)⁻¹ ∧ norm2C (Φ (i+1) ζ) < (2 * B ^ 2)⁻¹ ∧
    ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < B⁻¹ ^ 2 ∧
    Φ (i+1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)
  fd_zero : ∀ w, fderiv ℂ (Φ o) 0 w = matAppComplex (transferMat (F.sec k).returnDeriv orb 0 o) w
  det : ∀ ζ ∈ sparseQU x ell, cJacDet (Φ o) ζ = 1
  bound : ∀ ζ ∈ sparseQU x ell, norm2C (Φ o ζ) ≤ K * Real.exp x * norm2C ζ
  adj : ∀ ζ ∈ sparseQU x ell, ∀ w, norm2C (clm2C_adj (fderiv ℂ (Φ o) ζ) w) ≤
    K * Real.exp x * norm2C w

namespace SparseQDisk

variable (S : SparseQDisk F k orb o x ell K Φ)
include S

lemma id : Φ 0 =ᶠ[𝓝 0] _root_.id :=
  Filter.eventually_of_mem ((isOpen_sparseQU x ell).mem_nhds (zero_mem_sparseQU x ell)) S.valley

lemma step (i : ℤ) (hi : min 0 o ≤ i) (hi' : i < max 0 o) :
    Φ (i+1) =ᶠ[𝓝 0] centeredSectionLiftStep F k (orb i) ∘ Φ i :=
  Filter.eventually_of_mem ((isOpen_sparseQU x ell).mem_nhds (zero_mem_sparseQU x ell))
    fun ζ hζ => (S.recurrence i hi hi' ζ hζ).2.2.2

lemma diff_zero (i : ℤ) (hi : i ∈ Set.Icc (min 0 o) (max 0 o)) :
    DifferentiableAt ℂ (Φ i) 0 :=
  (S.diff i hi).differentiableAt ((isOpen_sparseQU x ell).mem_nhds (zero_mem_sparseQU x ell))

/-- Match a displaced valley point to a genuine second orbit, with the exact
derivative of the second orbit at the original exterior date. -/
theorem match_real (R : LiftRules F k M₀ C₁) (ho : IsConsistentSectionOrbit F k orb h e)
    {orb' : ℤ → Torus} {h' : ℤ → ℝ} {e' : ℤ → ℝ × ℝ}
    (ho' : IsConsistentSectionOrbit F k orb' h' e') {ζ : ℂ × ℂ}
    (hζ : ζ ∈ sparseQU x ell) (hr : realPair ζ) (hm : LiftMatch F k (orb 0) (orb' 0) ζ 0) :
    realPair (Φ o ζ) ∧ LiftMatch F k (orb o) (orb' o) (Φ o ζ) 0 ∧
    ∀ w, fderiv ℂ (Φ o) ζ w = matAppComplex (transferMat (F.sec k).returnDeriv orb' 0 o) w := by
  have hi : o ∈ Set.Icc (min 0 o) (max 0 o) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hm' := R.mixed_match (orb₁ := orb) (orb₂ := orb')
    (u₁ := fun i => Φ i ζ) (u₂ := fun _ => 0) (min_le_left 0 o) (le_max_left 0 o)
    (fun i => ⟨(ho.2 i).1,(ho.2 i).2.2.1⟩) (fun i => ⟨(ho'.2 i).1,(ho'.2 i).2.2.1⟩)
    (fun i h => S.real i h ζ hζ hr) (fun _ _ => ⟨rfl,rfl⟩)
    (fun i h h' => (S.recurrence i h h' ζ hζ).2.2.2)
    (fun i _ _ => (centeredSectionLiftStep_zero F k (orb' i)).symm)
    (fun i h h' => by
      have hs := S.recurrence i h h' ζ hζ
      have hB := (ho'.2 i).2.2.2.2.2.2.1
      have hpos : (0 : ℝ) < (F.sec k).stepBound (orb' i) := by linarith only [hB]
      left
      simp only [norm2C_zero,add_zero]
      exact ⟨hs.1,hs.2.1,by positivity,by positivity⟩)
    (by rw [S.valley ζ hζ]; exact hm)
  refine ⟨S.real o hi ζ hζ hr,hm'.1 o hi,fun w => ?_⟩
  have hU := (isOpen_sparseQU x ell).mem_nhds hζ
  have hdet : ∀ i, ((F.sec k).returnDeriv (orb' i)).det = 1 := fun i => (ho'.2 i).2.2.2.1
  let T := transferMat (F.sec k).returnDeriv orb'
  let v := fun i => matAppComplex (T i 0) (fderiv ℂ (Φ i) ζ w)
  have hv : ∀ i : ℤ, min 0 o ≤ i → i < max 0 o → v (i+1) = v i := by
    intro i h₁ h₂
    have hs := S.recurrence i h₁ h₂ ζ hζ
    have hev : Φ (i+1) =ᶠ[𝓝 ζ] centeredSectionLiftStep F k (orb i) ∘ Φ i :=
      Filter.eventually_of_mem hU fun u hu => (S.recurrence i h₁ h₂ u hu).2.2.2
    have hd := (R.hgerm_gc (orb i) (ho.2 i).1).2.2.2.2.2.differentiableAt
      ((isOpen_eucBallC _).mem_nhds hs.2.2.1)
    have hfd := (hd.hasFDerivAt.comp ζ
      ((S.diff i ⟨h₁,h₂.le⟩).differentiableAt hU).hasFDerivAt).fderiv
    simp only [v,T,hev.fderiv_eq,hfd,ContinuousLinearMap.comp_apply,hm'.2 i h₁ h₂]
    rw [show (0 : ℂ × ℂ) = (0,0) by rfl, R.hfd _ (ho'.2 i).1, ← matAppComplex_mul, ← transferMat_step_fwd (F.sec k).returnDeriv orb' i,
      transferMat_comp hdet]
  have hv0 : v o = v 0 := by
    suffices ∀ i ∈ Set.Icc (min 0 o) (max 0 o), v i = v 0 from this o hi
    intro i h
    obtain ⟨ha,hb⟩ := h
    induction n : i.natAbs generalizing i with
    | zero => rw [show i = 0 by omega]
    | succ d ih =>
      rcases le_total i 0 with hl | hr'
      · exact (hv i ha (by omega)).symm.trans (ih _ (by omega) (by omega) (by omega))
      · have ht := hv (i-1) (by omega) (by omega)
        rw [sub_add_cancel] at ht
        exact ht.trans (ih _ (by omega) (by omega) (by omega))
  have hid : Φ 0 =ᶠ[𝓝 ζ] _root_.id := Filter.eventually_of_mem hU S.valley
  dsimp only [v,T] at hv0
  rw [hid.fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply,transferMat_self,matAppComplex_one] at hv0
  have he := congrArg (matAppComplex (T 0 o)) hv0
  dsimp only [T] at he
  rwa [← matAppComplex_mul,transferMat_comp hdet,transferMat_self,matAppComplex_one] at he

end SparseQDisk

private lemma sparse_adj_le {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hf : ∀ w, L w = (M 0 0 * w.1 + M 0 1 * w.2, M 1 0 * w.1 + M 1 1 * w.2))
    (hd : ∀ p q, ‖M p q - (A p q : ℂ)‖ ≤ eucOpNorm A) (w : ℂ × ℂ) :
    norm2C (clm2C_adj L w) ≤ 8 * eucOpNorm A * norm2C w := by
  have hb (p q : Fin 2) : ‖M p q‖ ≤ 2 * eucOpNorm A := by
    have h := norm_sub_norm_le (M p q) (A p q : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    linarith only [h, hd p q, abs_entry_le_eucOpNorm A p q]
  have h1 : ‖w.1‖ ≤ norm2C w := (norm_fst_le w).trans (Step2.norm_le_norm2C w)
  have h2 : ‖w.2‖ ≤ norm2C w := (norm_snd_le w).trans (Step2.norm_le_norm2C w)
  have he (p q : Fin 2) (z : ℂ) (hz : ‖z‖ ≤ norm2C w) :
      ‖M p q * z‖ ≤ 2 * eucOpNorm A * norm2C w := by
    rw [norm_mul]
    exact mul_le_mul (hb p q) hz (norm_nonneg _) (mul_nonneg zero_le_two (eucOpNorm_nonneg _))
  rw [clm2C_adj_apply,hf,hf]
  simp only [mul_one,mul_zero,zero_add,add_zero,neg_mul,neg_add_eq_sub]
  refine (show ∀ z : ℂ × ℂ, norm2C z ≤ ‖z.1‖ + ‖z.2‖ from fun z =>
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg z.1,norm_nonneg z.2]⟩) _ |>.trans ?_
  dsimp only
  linarith only [norm_sub_le (M 1 1 * w.1) (M 0 1 * w.2),
    norm_sub_le (M 0 0 * w.2) (M 1 0 * w.1),he 1 1 _ h1,he 0 1 _ h2,he 0 0 _ h2,he 1 0 _ h1]

/-- Restrict the segment disk to the valley scale. The estimate for the full
path fits the step comparison balls, while the endpoint loses only a constant
after multiplying by `exp (-x)`. -/
lemma exists_sparseQDisk {m W B : ℝ} (R : LiftRules F k M₀ C₁)
    (ho : IsConsistentSectionOrbit F k orb h e) (hs : HasScaleTransferDisks F k orb o W B)
    (hm : B ≤ m) (hex : m ^ (9 / 10 : ℝ) ≤ 0.002 * ell) (hell : 0 ≤ ell)
    (hwin : ∀ i ∈ Set.Icc (min 0 o) (max 0 o), ((i-o).natAbs : ℝ) ≤ W * m ^ (4 / 3 : ℝ))
    (hsmall : ∀ i ∈ Set.Icc (min 0 o) (max 0 o),
      5 * Real.exp (-0.003*ell) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹)
    (htr : ∀ i ∈ Set.Icc (min 0 o) (max 0 o),
      eucOpNorm (transferMat (F.sec k).returnDeriv orb 0 i) ≤ Real.exp (x + 1.001 * ell))
    (hend : eucOpNorm (transferMat (F.sec k).returnDeriv orb 0 o) ≤ K * Real.exp x) :
    ∃ Φ, SparseQDisk F k orb o x ell (8*K) Φ := by
  let I := Finset.Icc (min 0 o) (max 0 o)
  have hI : 0 ∈ I := Finset.mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩
  have he : o ∈ I := Finset.mem_Icc.mpr ⟨min_le_right _ _,le_max_right _ _⟩
  let A := transferMat (F.sec k).returnDeriv orb 0
  let M := I.sup' ⟨0,hI⟩ (fun i => eucOpNorm (A i))
  have hM : 0 < M := by
    have hv := norm2_matApp_le_eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (1,0)
    have h1 : 1 ≤ eucOpNorm (A 0) := by
      simpa [A,transferMat_self,matApp,norm2,normSq2] using hv
    exact zero_lt_one.trans_le (h1.trans (Finset.le_sup' (f := fun i => eucOpNorm (A i)) hI))
  have hM' : M ≤ Real.exp (x + 1.001 * ell) :=
    Finset.sup'_le ⟨0,hI⟩ _ fun i hi => htr i (Finset.mem_Icc.mp hi)
  let rad := Real.exp (-(m ^ (9/10 : ℝ))) / M
  have hrad : 0 < rad := by unfold rad; positivity
  have hsub : ∀ ζ ∈ sparseQU x ell, norm2C ζ < rad := by
    intro ζ hζ
    refine lt_of_lt_of_le hζ ((le_div_iff₀ hM).mpr ?_)
    apply (mul_le_mul_of_nonneg_left hM' (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hex,hell])
  have hmem : ∀ ζ ∈ sparseQU x ell, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 := by
    intro ζ hζ
    rw [← norm2C_sq]
    exact pow_lt_pow_left₀ (hsub ζ hζ) (norm2C_nonneg ζ) (by decide)
  obtain ⟨Φ,D,hid,hreg,hstep,herr⟩ := hs m hm _ _ 0 (min_le_left 0 o) (le_max_left 0 o)
    (hwin _ ⟨le_rfl,min_le_max⟩) (hwin _ ⟨min_le_max,le_rfl⟩)
  have hrel : ∀ ζ ∈ sparseQU x ell, Real.exp (m ^ (9 / 10 : ℝ)) * M * norm2C ζ ≤ 1 := by
    intro ζ hζ
    refine (mul_le_mul_of_nonneg_left (hsub ζ hζ).le (by positivity)).trans_eq ?_
    unfold rad
    rw [Real.exp_neg]
    field_simp
  have hpos : ∀ i ∈ I, ∀ ζ ∈ sparseQU x ell, norm2C (Φ i ζ) ≤ 5 * eucOpNorm (A i) * norm2C ζ := by
    intro i hi ζ hζ
    have hd := scaleTransferDisk_integrated_error (T := A i) (m := m) hM.le hrad
      (hreg i hi).1 (hreg i hi).2.1 (hreg i hi).2.2.2 (herr i hi) (hsub ζ hζ)
    have hu := norm2C_add_le (Φ i ζ - matAppC (A i) ζ) (matAppC (A i) ζ)
    rw [sub_add_cancel] at hu
    have hv := mul_le_mul_of_nonneg_left (hrel ζ hζ)
      (mul_nonneg (eucOpNorm_nonneg (A i)) (norm2C_nonneg ζ))
    linarith only [hu,hd,hv,norm2C_matAppC_le (A i) ζ]
  have hmid : ∀ i ∈ Set.Icc (min 0 o) (max 0 o), ∀ ζ ∈ sparseQU x ell,
      norm2C (Φ i ζ) ≤ 5 * Real.exp (-0.003*ell) := by
    intro i hi ζ hζ
    refine (hpos i (Finset.mem_Icc.mpr hi) ζ hζ).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hζ' : norm2C ζ < Real.exp (-x - 1.008 * ell) := hζ
    apply (mul_le_mul (htr i hi) hζ'.le (norm2C_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨Φ,fun ζ hζ => hid ζ (hmem ζ hζ),fun i hi => (hreg i (Finset.mem_Icc.mpr hi)).1,
    fun i hi => (hreg i (Finset.mem_Icc.mpr hi)).2.1.mono hmem,?_,?_,?_,?_,?_,?_⟩
  · intro i hi ζ hζ hr
    have hv := (hreg i (Finset.mem_Icc.mpr hi)).2.2.1 ζ.1.re ζ.2.re
    change ofReal2 (rePair ζ) ∈ _ → realPair (Φ i (ofReal2 (rePair ζ))) at hv
    rw [hr.coe] at hv
    exact hv (hmem ζ hζ)
  · intro i ha hb ζ hζ
    have hs' := hsmall i ⟨ha,hb.le⟩
    exact ⟨(hmid i ⟨ha,hb.le⟩ ζ hζ).trans_lt hs',
      (hmid (i+1) ⟨by omega,hb⟩ ζ hζ).trans_lt hs',hstep i ha hb ζ (hmem ζ hζ)⟩
  · intro w
    have h0 := hmem 0 (zero_mem_sparseQU x ell)
    have hd (p q : Fin 2) : D o 0 p q = (A o p q : ℂ) := by
      have h := herr o he 0 h0 p q
      simpa [A,sub_eq_zero] using h
    rw [(hreg o he).2.2.2 0 h0 w,hd,hd,hd,hd]
    rfl
  · intro ζ hζ
    rw [cJacDet_of_mat ((hreg o he).2.2.2 ζ (hmem ζ hζ))]
    exact hasScaleTransferDisks_det_one F (DΦ := D) (rad := rad) (min_le_left 0 o) (le_max_left 0 o)
      (fun i _ _ => (ho.2 i).1) (fun z hz => ⟨(R.hgerm_gc z hz).2.2.2.2.2,R.hdet z hz⟩)
      hid (fun i ha hb => (hreg i (Finset.mem_Icc.mpr ⟨ha,hb⟩)).2.1)
      (fun i ha hb => (hreg i (Finset.mem_Icc.mpr ⟨ha,hb⟩)).2.2.2) hstep o
      (min_le_right _ _) (le_max_right _ _) ζ (hmem ζ hζ)
  · intro ζ hζ
    refine (hpos o he ζ hζ).trans (mul_le_mul_of_nonneg_right ?_ (norm2C_nonneg ζ))
    change eucOpNorm (A o) ≤ _ at hend
    linarith only [hend,eucOpNorm_nonneg (A o)]
  · intro ζ hζ w
    have hδ (p q : Fin 2) : ‖D o ζ p q - (A o p q : ℂ)‖ ≤ eucOpNorm (A o) :=
      (herr o he ζ (hmem ζ hζ) p q).trans
        (mul_le_of_le_one_right (eucOpNorm_nonneg _) (hrel ζ hζ))
    refine (sparse_adj_le ((hreg o he).2.2.2 ζ (hmem ζ hζ)) hδ w).trans
      (mul_le_mul_of_nonneg_right ?_ (norm2C_nonneg w))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hend (by norm_num)

/-! ### Uniform valley transfer estimates on the Q side -/

private lemma sparseQ_poly (A p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℝ in atTop, A * m ^ p ≤ Real.exp (c * m) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with m hm
  change A * (m ^ p * Real.exp (-c * m)) < 1 at hm
  rw [← mul_assoc,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at hm
  exact hm.le

private lemma sparseQ_thresholds {B A c : ℝ} (hB : 1 ≤ B) (hc : 0 < c) :
    ∀ᶠ m : ℝ in atTop,
      m ^ (9 / 10 : ℝ) ≤ c * m ∧
      2 * (m ^ (5 / 4 : ℝ) + 1) + 1 ≤ m ^ (4 / 3 : ℝ) ∧
      B * (2 + m ^ (5 / 4 : ℝ)) ^ B ≤ Real.exp (c*m) ∧
      A * m ^ A * Real.exp (2*B) ≤ Real.exp (c*m) := by
  have ht : Tendsto (fun m : ℝ => m ^ (-(1/10 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds hc),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).eventually (eventually_ge_atTop 5),
    sparseQ_poly (B*3^B) (5/4*B) hc,sparseQ_poly (A*Real.exp (2*B)) A hc] with m hm hsub hg hs ha
  have h0 : 0 < m := zero_lt_one.trans_le hm
  have h1 := Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 5/4)
  refine ⟨?_,?_,?_,by linarith only [ha]⟩
  · have he : m ^ (9/10 : ℝ) = m ^ (-(1/10 : ℝ)) * m := by
      rw [← Real.rpow_add_one h0.ne']; norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_right hsub.le h0.le
  · have he : m ^ (4/3 : ℝ) = m ^ (1/12 : ℝ) * m ^ (5/4 : ℝ) := by
      rw [← Real.rpow_add h0]; norm_num
    rw [he]
    nlinarith only [hg,h1]
  · rw [Real.rpow_mul h0.le, mul_assoc B, ← Real.mul_rpow (by norm_num) (by positivity)] at hs
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith only [h1])
      (by linarith only [hB])) (by linarith only [hB])).trans hs

private lemma sparseQ_step_small {B ell : ℝ} (hB : 2 ≤ B) (hs : B ≤ Real.exp (0.001*ell))
    (hell : 10000 ≤ ell) : 5 * Real.exp (-0.003*ell) < (2 * B ^ 2)⁻¹ := by
  have hp : 0 < 2 * B ^ 2 := by positivity
  rw [← one_div,lt_div_iff₀ hp]
  have h10 : 10 < Real.exp (0.001*ell) := by linarith only [hell,Real.add_one_le_exp (0.001*ell)]
  calc 5 * Real.exp (-0.003*ell) * (2 * B ^ 2)
      ≤ 5 * Real.exp (-0.003*ell) * (2 * Real.exp (0.001*ell)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) hs 2) zero_le_two) (by positivity)
    _ = 10 * Real.exp (-(0.001*ell)) := by
      rw [sq,← Real.exp_add,show -(0.001*ell) = -0.003*ell + (0.001*ell + 0.001*ell) by ring,
        Real.exp_add (-0.003*ell)]
      ring
    _ < 1 := by rw [Real.exp_neg,← div_eq_mul_inv]; exact (div_lt_one (Real.exp_pos _)).mpr h10

/-- The full Q side fits a scale-`m` window with `m = 8 * B * D`. For the
transfer to date `i`, a lower bound on the interval height is the lesser of
`x` and `(x + h i - 2*B)/2`, by the inner and outer shape estimates. This
keeps the maximum transfer below `exp (x + 1.001 * ell)`, even at the peak. -/
theorem eventually_sparseQDisk {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
    {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
    {D_exc : Set ℝ} {M_idx r c : ℕ} {ω : T.Ω}
    (hω : GoodTwoPeakOmega T D_exc M_idx ω) (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ {M₀ C₁ : ℝ}, LiftRules F (ks (T.sub n)) M₀ C₁ →
      ∃ Φ, SparseQDisk F (ks (T.sub n)) (T.mainOrb n r c ω) (T.extQ_x n r c ω)
        (T.x_off n ω) (T.b_edge n ω - T.x_off n ω) K Φ := by
  obtain ⟨B,_,n₀,hB,_,hlaw⟩ := hω.array_laws
  obtain ⟨A,hA,htr⟩ := transferMat_height_bound
    (by linarith only [hB] : (1:ℝ) ≤ 2*B) hB (le_refl 1)
  let γ := 1 / (256000 * B)
  have hγ : 0 < γ := by unfold γ; positivity
  have hmt := hω.D_top.const_mul_atTop (show 0 < 8*B by linarith only [hB])
  refine ⟨8 * (A * (2+B)^A * Real.exp (3*B)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n₀,hω.D_top.eventually (eventually_ge_atTop B),
    (goodOmega_x_off_top hω).2.eventually (eventually_ge_atTop 10000),
    hmt.eventually (sparseQ_thresholds (A := A) hB hγ)] with n hn hDB hel ht
  intro M₀ C₁ R
  let k := ks (T.sub n)
  let x := T.x_off n ω
  let ell := T.b_edge n ω - x
  let D := T.D_band n ω
  let m := 8 * B * D
  let p := T.extP_x n r c ω
  let o := T.extQ_x n r c ω
  let J := T.dateQ n r c ω
  let orb := T.mainOrb n r c ω
  let h := T.mainH n r c ω
  let e := T.mainVec n r c ω
  let H := fun i => x + h i
  let d := fun i => min ((i-p).natAbs : ℝ) ((i-o).natAbs : ℝ)
  let I := Set.Icc (min 0 o) (max 0 o)
  have hL := hlaw n hn
  have hcell := hL.cell r hr c hc
  have hcons := hcell.consistent
  have hord' := hcell.order
  have hQ := hcell.heightQ
  have ho := hcell.outerQ_height
  have hsb := hcell.step_bounds
  have hsh := hcell.outerQ_shape
  have hin := hcell.inwardQ
  have hend := hcell.outer_ends
  have hdisk := hcell.outerQ_disks
  have hord : (p < 0 ∧ 0 < J ∧ J < o) ∨ (o < J ∧ J < 0 ∧ 0 < p) := by
    dsimp only [p,o,J]
    split at hord'
    · exact .inl (by omega)
    · exact .inr (by omega)
  have hD : 1 ≤ D := hL.band_lower
  have hx : 0 ≤ x := by
    have hx' : 1/32 * D ≤ x := hL.width.trans (min_le_left _ _)
    linarith only [hx',hD]
  have hde : D / 32 ≤ ell := by
    have hl := hL.width.trans (min_le_right _ _)
    dsimp only [D,ell,x]
    linarith only [hl]
  have hbe : x + ell < 2 * D := by simpa [ell] using hL.edge_upper
  have hBm : 8 * D ≤ m := by unfold m; nlinarith only [hD,hB]
  have hB' : B ≤ D := hDB
  have hm : B ≤ m := by linarith only [hBm,hB',hD]
  have hmγ : γ * m ≤ 0.001*ell := by
    have h : γ * m = D / 32000 := by
      have hB0 : 0 < B := by linarith only [hB]
      unfold γ m
      field_simp
      ring
    rw [h]; linarith only [hde]
  have he : 10000 ≤ ell := hel
  have hn0 : 0 ≤ ell := by linarith only [he]
  have hlow (i : ℤ) (hi : i ∈ I) : d i ^ (4/5:ℝ) / B - B ≤ H i := by
    obtain ⟨ha,hb⟩ := hi
    apply hend i <;> rcases hord with hor|hor <;> omega
  have hnonneg (i : ℤ) : 0 ≤ d i := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlo (i : ℤ) (hi : i ∈ I) : -B ≤ H i := by
    have hp : 0 ≤ d i ^ (4/5:ℝ) / B := div_nonneg (Real.rpow_nonneg (hnonneg i) _) (by linarith)
    linarith only [hlow i hi,hp]
  have hshape (i : ℤ) (hi : i ∈ I) : h i ≤ h J + B ∧
      ∀ j : ℤ, min J i ≤ j → j ≤ max J i → H i ≤ T.lam * H j + B := by
    obtain ⟨ha,hb⟩ := hi
    exact hsh i (by omega) (by omega)
  have hhi (i : ℤ) (hi : i ∈ I) : H i ≤ x + (x+ell) + 2*B := by
    have hq : |h J - (x+ell)| ≤ D⁻¹ := by simpa [ell] using hQ
    unfold H
    linarith only [(abs_le.mp hq).2,inv_le_one_of_one_le₀ hD,hB,(hshape i hi).1]
  have hdist (i : ℤ) (hi : i ∈ I) : d i ≤ m ^ (5/4:ℝ) := by
    have hu : d i ^ (4/5:ℝ) / B ≤ 8*D := by
      linarith only [hlow i hi,hhi i hi,hB',hbe,hn0,hD]
    have hrp : d i ^ (4/5:ℝ) ≤ m := by
      have hv := (div_le_iff₀ (by linarith only [hB] : 0 < B)).mp hu
      unfold m; linarith only [hv]
    have hv := Real.rpow_le_rpow (Real.rpow_nonneg (hnonneg i) _) hrp (by norm_num : (0:ℝ) ≤ 5/4)
    rwa [← Real.rpow_mul (hnonneg i),show (4/5:ℝ)*(5/4)=1 by norm_num, Real.rpow_one] at hv
  obtain ⟨hpow,hwin,hstep,hpoly⟩ := ht
  have hdist0 : (0-o).natAbs ≤ 2 * ⌈m ^ (5/4:ℝ)⌉₊ + 1 := by
    refine qSide_dist_le_two_K (oP' := p) ?_ ?_
    · rcases hord with h|h
      · left; omega
      · right; omega
    intro i ha hb
    have hi : i ∈ I := ⟨by omega,by omega⟩
    have hv := (hdist i hi).trans (Nat.le_ceil _)
    dsimp only [d] at hv
    exact_mod_cast hv
  have hsb' (i : ℤ) : (F.sec k).stepBound (orb i) ≤ B * (2 + d i) ^ B := (hsb i).1
  -- Use the same height-frame constant on each prefix, in either temporal order.
  have htm (i : ℤ) (hi : i ∈ I) (u : ℝ)
      (hu : ∀ j ∈ Set.Icc (min 0 i) (max 0 i), u ≤ H j) :
      eucOpNorm (transferMat (F.sec k).returnDeriv orb 0 i) ≤
        A * (2 + |u|) ^ A * Real.exp (x + H i - 2*u) := by
    have h0 : H 0 = x := by simp [H,h,hcons.1]
    conv_rhs => rw [← h0]
    refine htr (F.sec k).returnDeriv orb H e p o (min 0 i) (max 0 i) u min_le_max ?_ ?_ ?_ hu
      0 ⟨min_le_left _ _,le_max_left _ _⟩ i ⟨min_le_right _ _,le_max_right _ _⟩
    · intro j _
      refine ⟨(hcons.2 j).2.2.2.1,(hcons.2 j).2.2.2.2.1,?_⟩
      rw [show H (j+1) - H j = h (j+1) - h j by unfold H; ring]
      exact (hcons.2 j).2.2.2.2.2.1
    · intro j _
      have ha := (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons j).trans
        (mul_le_mul_of_nonneg_left (hsb' j) zero_le_two)
      rw [← mul_assoc] at ha
      exact ha.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith only [hnonneg j] : 1 ≤ 2+d j) (by linarith only [hB])) (by positivity))
    · intro j hj
      rw [one_mul]
      exact hlow j ⟨by have := hi.1; have := hj.1; omega,by have := hi.2; have := hj.2; omega⟩
  refine exists_sparseQDisk (x := x) R hcons hdisk hm
    (by linarith only [hpow,hmγ,hn0]) hn0 ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : (i-o).natAbs ≤ 2 * ⌈m ^ (5/4:ℝ)⌉₊ + 1 := by
      obtain ⟨ha,hb⟩ := hi
      omega
    have hc' : ((i-o).natAbs : ℝ) ≤ 2 * (⌈m ^ (5/4:ℝ)⌉₊ : ℝ) + 1 := by exact_mod_cast hi'
    have hm0 : 0 ≤ m := by linarith only [hm,hB]
    have hw : (1:ℝ) ≤ ((M_idx+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos M_idx
    refine le_trans ?_ (le_mul_of_one_le_left (Real.rpow_nonneg hm0 _) hw)
    have hl : 2 * (m ^ (5/4:ℝ) + 1) + 1 ≤ m ^ (4/3:ℝ) := hwin
    linarith only [hc',hl,Nat.ceil_lt_add_one (Real.rpow_nonneg hm0 (5/4))]
  · intro i hi
    apply sparseQ_step_small (hcons.2 i).2.2.2.2.2.2.1 _ he
    refine (hsb' i).trans (le_trans ?_ (hstep.trans (Real.exp_le_exp.mpr hmγ)))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hnonneg i])
      (add_le_add le_rfl (hdist i hi)) (by linarith only [hB])) (by linarith only [hB])
  · intro i hi
    let u := min x ((H i - 2*B)/2)
    have hu (j : ℤ) (hj : j ∈ Set.Icc (min 0 i) (max 0 i)) : u ≤ H j := by
      by_cases hinj : min 0 J ≤ j ∧ j ≤ max 0 J
      · exact (min_le_left _ _).trans (le_add_of_nonneg_right (hin j hinj.1 hinj.2).1)
      have hj' : j ∈ I := ⟨by have := hi.1; have := hj.1; omega,by have := hi.2; have := hj.2; omega⟩
      obtain ⟨ha,hb⟩ := hj
      have hlam := (hshape i hi).2 j (by omega) (by omega)
      have h1 := mul_le_mul_of_nonneg_right T.lam_lt_two.le
        (show 0 ≤ H j + B by linarith only [hlo j hj'])
      have h2 := mul_le_mul_of_nonneg_right T.lam_ge_one (by linarith only [hB] : 0 ≤ B)
      exact (min_le_right _ _).trans (by linarith only [h1,hlam,h2])
    have hub : 2 + |u| ≤ m := by
      have h1 : -2*B ≤ u := le_min (by linarith only [hB,hx]) (by linarith only [hlo i hi,hB])
      have h2 : u ≤ x := min_le_left _ _
      rw [add_comm,← le_sub_iff_add_le,abs_le]
      constructor <;> linarith only [h1,h2,hbe,hn0,hB',hD,hBm]
    have hup : x + H i - 2*u ≤ x + ell + 2*B := by
      unfold u
      rcases le_total x ((H i - 2*B)/2) with hl|hl
      · rw [min_eq_left hl]; linarith only [hhi i hi]
      · rw [min_eq_right hl]; linarith only [hn0]
    refine (htm i hi u hu).trans ?_
    have hv : A * m ^ A * Real.exp (2*B) ≤ Real.exp (0.001*ell) :=
      hpoly.trans (Real.exp_le_exp.mpr hmγ)
    calc A * (2+|u|)^A * Real.exp (x + H i - 2*u)
        ≤ A * m^A * Real.exp (x + ell + 2*B) := mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hub (by linarith only [hA]))
            (by linarith only [hA])) (Real.exp_le_exp.mpr hup) (Real.exp_pos _).le
              (mul_nonneg (by linarith only [hA]) (Real.rpow_nonneg (by linarith only [hm,hB]) _))
      _ = A * m^A * Real.exp (2*B) * Real.exp (x + ell) := by
          rw [mul_assoc _ (Real.exp (2*B)),← Real.exp_add,add_comm (2*B)]
      _ ≤ Real.exp (0.001*ell) * Real.exp (x + ell) := mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
      _ = Real.exp (x + 1.001*ell) := by rw [← Real.exp_add]; congr 1; ring
  · -- At the endpoint the fixed lower bound removes the polynomial loss.
    have hext := htm o ⟨min_le_right _ _,le_max_right _ _⟩ (-B) hlo
    rw [abs_neg,abs_of_pos (by linarith only [hB] : 0 < B)] at hext
    refine hext.trans ?_
    rw [mul_assoc _ (Real.exp (3*B)),← Real.exp_add]
    have hHo : H o ≤ B := by
      change |h o + x| ≤ B at ho
      unfold H
      linarith only [(abs_le.mp ho).2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hHo])) (by positivity)

end

end SmallParameterStandardMap.R22.Step6
