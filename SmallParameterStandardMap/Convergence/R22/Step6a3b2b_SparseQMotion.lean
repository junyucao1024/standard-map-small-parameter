module

public import SmallParameterStandardMap.Convergence.R22.Step6a3a_OutwardComparison
public import SmallParameterStandardMap.Convergence.R22.Step6a3b1a_SparsePDefs
public import SmallParameterStandardMap.Convergence.R22.Step6a3b2a_SparseQDisk
public import SmallParameterStandardMap.Convergence.R22.Step6a3d2_QPeakScalar

@[expose] public section

/-!
# R22 Step 6a3b2b. The Q vector of the sparse test

Evaluate the actual entry's line on the displacement at its Q exterior, then
use the adjugate to transport the line back to the valley. All tiny comparisons
use this same exterior. The outward record on the tiny orbit is already
available there, and the bounded date difference controls the height factor.
-/

namespace SmallParameterStandardMap.R22.Step6

open Set Metric Real Filter
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3
open scoped Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
  {T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ}
  {D_exc : Set ℝ} {M_idx r c n : ℕ} {ω : T.Ω}

def sparseLQ (hω : GoodTwoPeakOmega T D_exc M_idx ω) (n r c : ℕ)
    (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (Z : ℂ → ℂ × ℂ) (t : ℂ) : ℂ × ℂ :=
  let o := T.extQ_x n r c ω
  (Real.exp (-T.x_off n ω) : ℂ) • clm2C_adj (fderiv ℂ (Φ o) (Z t))
    (mainLineC hω false r c n (Φ o (Z t)))

/-- Analytic Q motion with the real lift and transfer at every tiny argument. -/
structure SparseQMotionAt (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (n r c : ℕ) (Z : ℂ → ℂ × ℂ) (K : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) : Prop where
  disk : SparseQDisk F (ks (T.sub n)) (T.mainOrb n r c ω) (T.extQ_x n r c ω)
    (T.x_off n ω) (T.b_edge n ω - T.x_off n ω) K Φ
  diff : DifferentiableOn ℂ (sparseLQ hω n r c Φ Z)
    (ball (0 : ℂ) (Real.exp (-1.01*(T.b_edge n ω - T.x_off n ω))))
  bound : ∀ t ∈ ball (0 : ℂ) (Real.exp (-1.01*(T.b_edge n ω - T.x_off n ω))),
    norm2C (sparseLQ hω n r c Φ Z t) ≤ K
  zero : sparseLQ hω n r c Φ Z 0 =
    (Real.exp (-T.x_off n ω - T.mainH n r c ω (T.extQ_x n r c ω)) : ℂ) •
      ofReal2 (T.mainVec n r c ω 0)
  tiny_exterior : ∀ l : Fin 216,
    let k := ks (T.sub n)
    let x := T.x_off n ω
    let o := T.extQ_x n r c ω
    let τ := T.tinyParam n r c l ω
    let orb := T.tinyOrbP n r c l ω
    ∃ ζ : ℝ × ℝ,
      Φ o (Z τ) = ofReal2 ζ ∧
      LiftMatch F k (T.mainOrb n r c ω o) (orb o) (ofReal2 ζ) 0 ∧
      norm2 ζ ≤ Real.exp (0.01 * (T.b_edge n ω - x)) * |τ| ∧
      (∀ w, fderiv ℂ (Φ o) (Z τ) w = matAppComplex (transferMat (F.sec k).returnDeriv orb 0 o) w) ∧
      sparseLQ hω n r c Φ Z τ = (Real.exp (-x) : ℂ) • ofReal2
        (matApp (transferMat (F.sec k).returnDeriv orb o 0) (mainLine hω false r c n ζ))
  tiny : ∀ l : Fin 216,
    let x := T.x_off n ω
    let τ := T.tinyParam n r c l ω
    ‖Step3.det2C (sparseLQ hω n r c Φ Z τ) (ofReal2 (T.tinyVecP n r c l ω 0))‖ ≤
      Real.exp (-2*x - 0.005*(T.b_edge n ω - x)) * |τ|

lemma SparseQDisk.mono {k x ell K K' : ℝ} {o : ℤ} {orb : ℤ → Torus}
    {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} (S : SparseQDisk F k orb o x ell K Φ) (h : K ≤ K') :
    SparseQDisk F k orb o x ell K' Φ :=
  { S with
    bound := fun ζ hζ => (S.bound ζ hζ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (norm2C_nonneg _))
    adj := fun ζ hζ w => (S.adj ζ hζ w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (norm2C_nonneg _)) }

private lemma sparseQ_line_bound (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    {A : ℝ} (hA : 1 ≤ A) (he : norm2 (T.mainVec n r c ω (T.extQ_x n r c ω)) = 1)
    (hform : ∀ v, ‖mainFormC hω false r c n v‖ ≤ A * norm2C v)
    {u : ℂ × ℂ} (hu : norm2C u ≤ 1) : norm2C (mainLineC hω false r c n u) ≤ 1+A := by
  let v := T.mainVec n r c ω (T.extQ_x n r c ω)
  have hrot : norm2 (rot90 v) = norm2 v := by simp [norm2,normSq2,rot90,add_comm]
  change norm2 v = 1 at he
  change norm2C (ofReal2 v + mainFormC hω false r c n u • ofReal2 (rot90 v)) ≤ 1+A
  apply (norm2C_add_le _ _).trans
  rw [norm2C_smul,norm2C_ofReal2,norm2C_ofReal2,hrot,he,mul_one]
  exact add_le_add le_rfl ((hform u).trans (mul_le_of_le_one_right (by linarith only [hA]) hu))

private lemma sparseQ_displacement {k x ell K : ℝ} {orb : ℤ → Torus} {o : ℤ}
    {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} (S : SparseQDisk F k orb o x ell K Φ)
    (hell : 0 ≤ ell) (hK' : K ≤ Real.exp (0.009*ell))
    {z : ℂ × ℂ} {t : ℂ} (ht : ‖t‖ < Real.exp (-1.01*ell))
    (hz : norm2C z ≤ Real.exp (-x + 0.001*ell) * ‖t‖) :
    z ∈ sparseQU x ell ∧ norm2C (Φ o z) ≤ Real.exp (0.01*ell) * ‖t‖ ∧ norm2C (Φ o z) ≤ 1 := by
  have hu : z ∈ sparseQU x ell := by
    refine (hz.trans_lt (mul_lt_mul_of_pos_left ht (Real.exp_pos _))).trans_le ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hell])
  have hb : norm2C (Φ o z) ≤ Real.exp (0.01*ell)*‖t‖ := by
    refine (S.bound z hu).trans ?_
    calc K * Real.exp x * norm2C z
        ≤ Real.exp (0.009 * ell) * Real.exp x * (Real.exp (-x + 0.001*ell) * ‖t‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hK' (Real.exp_pos _).le) hz
            (norm2C_nonneg _) (by positivity)
      _ = Real.exp (0.01*ell) * ‖t‖ := by
          rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
          congr 2
          ring
  refine ⟨hu,hb,hb.trans ((mul_le_mul_of_nonneg_left ht.le (Real.exp_pos _).le).trans ?_)⟩
  rw [← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by linarith only [hell])

/-! ### The common exterior comparison for both P and Q -/

/-- A bounded change of exterior date costs a constant in height. -/
lemma sparse_tiny_height {k B x : ℝ} {o o' : ℤ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (ho : IsConsistentSectionOrbit F k orb h e) (hB : 1 ≤ B)
    (hd : |o' - o| ≤ (⌈B⌉₊ : ℤ)) (he : |h o' + x| ≤ B)
    (hs : ∀ i, (F.sec k).stepBound (orb i) ≤ B * (2 + ((i-o').natAbs : ℝ)) ^ B) :
    h o + x ≤ B + (⌈B⌉₊ : ℝ) * Real.log (4 * (B * (2 + (⌈B⌉₊ : ℝ)) ^ B)) := by
  have hb := height_shift_bounded_steps ho
    (one_le_mul_of_one_le_of_one_le hB
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) ⌈B⌉₊] : 1 ≤ 2 + (⌈B⌉₊ : ℝ))
        (by linarith : 0 ≤ B))) hd (fun i ha hb => by
          have hi : (i-o').natAbs ≤ ⌈B⌉₊ := by have := abs_le.mp hd; omega
          exact (hs i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (add_le_add le_rfl (Nat.cast_le.mpr hi)) (by linarith only [hB])) (by linarith only [hB])))
  linarith only [(abs_le.mp hb).1,(abs_le.mp he).2]

/-- Transport the outward line estimate back to the valley. The determinant
gets one factor from the test normalization and one from the marked height. -/
lemma sparse_tiny_det {k x ell τ : ℝ} {o : ℤ} {u : ℝ × ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (ho : IsConsistentSectionOrbit F k orb h e)
    (hh : h o + x ≤ 0.005*ell) (hd : |det2 u (e o)| ≤ Real.exp (-0.01*ell)*|τ|) :
    ‖Step3.det2C ((Real.exp (-x) : ℂ) • ofReal2
        (matApp (transferMat (F.sec k).returnDeriv orb o 0) u)) (ofReal2 (e 0))‖ ≤
      Real.exp (-2*x - 0.005*ell) * |τ| := by
  have h0 : e 0 = Real.exp (h o) • matApp (transferMat (F.sec k).returnDeriv orb o 0) (e o) := by
    rw [transferMat_e_eq ho,ho.1,smul_smul,← Real.exp_add,zero_sub,add_neg_cancel,
      Real.exp_zero,one_smul]
  rw [Step3.det2C_smul_left,Step3.det2C_ofReal2,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),h0,det2_smul_right,
    det2_matApp,transferMat_det (fun i => (ho.2 i).2.2.2.1),one_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hh])) (abs_nonneg _)

/-- The same outward comparison applies at the original exterior on either
side. Only `sparse_tiny_height` needs the tiny orbit's own crossing date. -/
theorem eventually_sparse_tiny_det (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (isP : Bool) (hr : r ≤ M_idx) (hc : c ≤ M_idx) :
    ∀ᶠ n in atTop, ∀ {M₀ C₁ : ℝ}, LiftRules F (ks (T.sub n)) M₀ C₁ →
      ∀ (l : Fin 216) (ζ : ℝ × ℝ),
        let k := ks (T.sub n)
        let x := T.x_off n ω
        let o := mainExterior T ω isP r c n
        let τ := T.tinyParam n r c l ω
        let orb := T.tinyOrbP n r c l ω
        LiftMatch F k (T.mainOrb n r c ω o) (orb o) (ofReal2 ζ) 0 →
        norm2 ζ ≤ Real.exp (0.01 * (T.b_edge n ω - x)) * |τ| →
        ‖Step3.det2C ((Real.exp (-x) : ℂ) • ofReal2
            (matApp (transferMat (F.sec k).returnDeriv orb o 0) (mainLine hω isP r c n ζ)))
          (ofReal2 (T.tinyVecP n r c l ω 0))‖ ≤
          Real.exp (-2*x - 0.005*(T.b_edge n ω - x)) * |τ| := by
  have hw := hω.array_laws.choose_spec
  generalize hBdef : hω.array_laws.choose = B at hw
  obtain ⟨_,n₀,hB,_,hlaw⟩ := hw
  let H := B + (⌈B⌉₊ : ℝ) * Real.log (4 * (B * (2 + (⌈B⌉₊ : ℝ)) ^ B))
  have ht := (goodOmega_x_off_top hω).2
  filter_upwards [eventually_ge_atTop n₀,mainStop_spec hω isP hr hc,
    ht.eventually (eventually_outward_comparison (F := F) hB),
    ht.eventually (eventually_ge_atTop (200*H))] with n hn hs hout hlarge
  rw [hBdef] at hs
  intro M₀ C₁ R l ζ k x o τ orb hm hz
  have hcell := (hlaw n hn).cell r hr c hc
  have ho := hcell.consistent
  have htiny := hcell.tiny
  have hsmall := htiny l
  have ho' := hsmall.consistent
  have hlo := hsmall.param_lower
  have hhi := hsmall.param_upper
  have hdP := hsmall.outerP_index
  have hdQ := hsmall.outerQ_index
  have heP := hsmall.outerP_height
  have heQ := hsmall.outerQ_height
  have hsb := hsmall.step_bound
  have hp := hsmall.mainRecordP
  have hq := hsmall.mainRecordQ
  have hrec : IsOutwardRecordAt F k orb (T.tinyVecP n r c l ω o) o (mainOutward T isP)
      (T.b_edge n ω - x) B := by cases isP <;> [exact hq; exact hp]
  have hnB : 0 ≤ B := zero_le_one.trans hB
  have hh : T.tinyH n r c l ω o + x ≤ H := by
    cases isP
    · apply sparse_tiny_height ho' hB hdQ heQ
      intro i
      exact (hsb i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (add_nonneg zero_le_two (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (add_le_add le_rfl (min_le_right _ _)) hnB) hnB)
    · apply sparse_tiny_height ho' hB hdP heP
      intro i
      exact (hsb i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (add_nonneg zero_le_two (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (add_le_add le_rfl (min_le_left _ _)) hnB) hnB)
  have hH : H ≤ 0.005*(T.b_edge n ω - x) := by
    change 200*H ≤ T.b_edge n ω - x at hlarge
    linarith only [hlarge]
  exact sparse_tiny_det ho' (hh.trans hH) (hout R ho ho' hs hrec hm hz hlo hhi)

/-- The row displacement reaches the original Q exterior throughout the sparse
disk. Both the vector bound and the tiny tests are uniform in the choice of
the row realization. -/
theorem eventually_sparseQMotion (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (hr : r ≤ M_idx) (hc : c ≤ M_idx) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ {M₀ C₁ : ℝ}, LiftRules F (ks (T.sub n)) M₀ C₁ →
      ∀ Z, SparseValleyAt T ω n r c R Z → ∃ Φ, SparseQMotionAt hω n r c Z K Φ := by
  obtain ⟨K,hK,hdisk⟩ := eventually_sparseQDisk hω hr hc
  obtain ⟨A,hA,hform⟩ := mainForm_bounds hω false hr hc
  obtain ⟨_,_,n₀,_,_,hlaw⟩ := hω.array_laws
  have ht := (goodOmega_x_off_top hω).2
  have hrho := Real.tendsto_exp_atBot.comp
    (ht.const_mul_atTop_of_neg (by norm_num : (-1.01:ℝ) < 0))
  have hsmall := (Real.tendsto_exp_atTop.comp
    (ht.const_mul_atTop (by norm_num : (0:ℝ) < 0.009))).eventually (eventually_ge_atTop K)
  refine ⟨K*(1+A),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n₀,hdisk,hform,eventually_sparse_tiny_det hω false hr hc,
    ht.eventually (eventually_ge_atTop 1),hrho.eventually (gt_mem_nhds hR),hsmall]
    with n hn hd hf htiny hel hR' hK'
  intro M₀ C₁ rules Z hZ
  obtain ⟨Φ,S⟩ := hd rules
  let k := ks (T.sub n)
  let x := T.x_off n ω
  let ell := T.b_edge n ω - x
  let o := T.extQ_x n r c ω
  let U := ball (0:ℂ) (Real.exp (-1.01*ell))
  have hell : 1 ≤ ell := hel
  have hsub : U ⊆ ball (0:ℂ) R := ball_subset_ball (le_of_lt hR')
  have hpos (t : ℂ) (ht : t ∈ U) : Z t ∈ sparseQU x ell ∧
      norm2C (Φ o (Z t)) ≤ Real.exp (0.01*ell)*‖t‖ ∧ norm2C (Φ o (Z t)) ≤ 1 :=
    sparseQ_displacement S (zero_le_one.trans hell) hK' (mem_ball_zero_iff.mp ht) (hZ.bound t (hsub ht))
  have ho : o ∈ Set.Icc (min 0 o) (max 0 o) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hcell := (hlaw n hn).cell r hr c hc
  have hcons := hcell.consistent
  have hcomp := hcell.tiny
  have hext (l : Fin 216) :
      let τ := T.tinyParam n r c l ω
      let orb := T.tinyOrbP n r c l ω
      ∃ ζ : ℝ × ℝ,
        Φ o (Z τ) = ofReal2 ζ ∧ LiftMatch F k (T.mainOrb n r c ω o) (orb o) (ofReal2 ζ) 0 ∧
        norm2 ζ ≤ Real.exp (0.01*ell)*|τ| ∧
        (∀ w, fderiv ℂ (Φ o) (Z τ) w = matAppComplex (transferMat (F.sec k).returnDeriv orb 0 o) w) ∧
        sparseLQ hω n r c Φ Z τ = (Real.exp (-x) : ℂ) • ofReal2
          (matApp (transferMat (F.sec k).returnDeriv orb o 0) (mainLine hω false r c n ζ)) := by
    intro τ orb
    have hτ : (τ : ℂ) ∈ U := by
      rw [show U = ball (0:ℂ) (Real.exp (-1.01*ell)) by rfl,mem_ball_zero_iff,
        Complex.norm_real,Real.norm_eq_abs]
      refine (hcomp l).param_upper.trans_lt (Real.exp_lt_exp.mpr ?_)
      change -1.6*ell < -1.01*ell
      linarith only [hell]
    obtain ⟨hr,hm⟩ := hZ.tiny l
    have ht := hpos _ hτ
    obtain ⟨hreal,hlift,hfd⟩ := S.match_real rules hcons (hcomp l).consistent ht.1 (hZ.real _ hr) hm
    let ζ := rePair (Φ o (Z τ))
    have hζ : Φ o (Z τ) = ofReal2 ζ := hreal.coe.symm
    refine ⟨ζ,hζ,by rw [← hζ]; exact hlift,?_,hfd,?_⟩
    · rw [← norm2C_ofReal2,← hζ]
      simpa only [Complex.norm_real,Real.norm_eq_abs] using ht.2.1
    · have hdet : ∀ i, ((F.sec k).returnDeriv (orb i)).det = 1 :=
        fun i => ((hcomp l).consistent.2 i).2.2.2.1
      dsimp only [sparseLQ]
      rw [hζ,mainLineC_ofReal,qAdj_mat hfd,adj2_eq_inv_of_det_one (transferMat_det hdet _ _),
        transferMat_inv hdet,matAppComplex_ofReal2]
  have hle : K ≤ K*(1+A) := le_mul_of_one_le_right hK.le (by linarith only [hA])
  refine ⟨Φ,S.mono hle,?_,?_,?_,hext,?_⟩
  · have hΦ := S.diff o ho
    have hv := qDiff_adj (isOpen_sparseQU x ell) hΦ
      ((differentiable_mainLineC hω false r c n).comp_differentiableOn hΦ)
    exact (hv.comp (hZ.diff.mono hsub) (fun t ht => (hpos t ht).1)).const_smul (Real.exp (-x) : ℂ)
  · intro t htu
    have hp := hpos t htu
    have hline := sparseQ_line_bound hω hA (hcons.2 o).2.2.2.2.1 hf.2 hp.2.2
    dsimp only [sparseLQ]
    rw [norm2C_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (S.adj _ hp.1 _) (Real.exp_pos _).le).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hline hK.le)
    rw [← mul_assoc,mul_left_comm (Real.exp _) K,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  · have hd : ∀ i, ((F.sec k).returnDeriv (T.mainOrb n r c ω i)).det = 1 :=
      fun i => (hcons.2 i).2.2.2.1
    dsimp only [sparseLQ]
    rw [hZ.zero,S.zero o ho,mainLineC_zero,qAdj_mat S.fd_zero,
      adj2_eq_inv_of_det_one (transferMat_det hd _ _),transferMat_inv hd]
    simp only [mainExterior,Bool.false_eq_true,↓reduceIte]
    rw [matAppComplex_ofReal2,transferMat_e_eq hcons,hcons.1,zero_sub,sub_eq_add_neg,Real.exp_add]
    ext <;> simp [ofReal2,mul_assoc]
  · intro l
    obtain ⟨ζ,_,hm,hζ,_,heq⟩ := hext l
    dsimp only
    rw [heq]
    exact htiny rules l ζ hm hζ

namespace SparseQMotionAt

variable {hω : GoodTwoPeakOmega T D_exc M_idx ω} {Z : ℂ → ℂ × ℂ} {K : ℝ}
  {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} (S : SparseQMotionAt hω n r c Z K Φ)

include S

/-- Restriction to the smaller disk used for the initial segment estimate. -/
lemma diff_105 (hell : 0 ≤ T.b_edge n ω - T.x_off n ω) :
    DifferentiableOn ℂ (sparseLQ hω n r c Φ Z)
      (ball (0:ℂ) (Real.exp (-1.05 * (T.b_edge n ω - T.x_off n ω)))) :=
  S.diff.mono (ball_subset_ball (Real.exp_le_exp.mpr (by linarith only [hell])))

lemma bound_105 (hell : 0 ≤ T.b_edge n ω - T.x_off n ω) :
    ∀ t ∈ ball (0:ℂ) (Real.exp (-1.05 * (T.b_edge n ω - T.x_off n ω))),
      norm2C (sparseLQ hω n r c Φ Z t) ≤ K :=
  fun t ht => S.bound t (ball_subset_ball (Real.exp_le_exp.mpr (by linarith only [hell])) ht)

end SparseQMotionAt

end

end SmallParameterStandardMap.R22.Step6
