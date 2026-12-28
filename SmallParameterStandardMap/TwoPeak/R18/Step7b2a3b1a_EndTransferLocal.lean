module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a3a2_StageGermMap

@[expose] public section

/-!
# `R18` Step 7b2a3b1a: Complex Chain-Rule Factorization & Local `stageLocalTransfer` Agreement

1. `matProdC` and algebraic/real-part/transfer-matrix compatibility lemmas (`matProdC_add`,
   `matProdC_map_re`, `matProdC_cMatOfReal_eq_transferMat`, `cLinMat_fderiv_germFwd_im_zero`).
2. `holo_seg_jacobian_eq_matProdC`: exact chain-rule factorization of `DΨ` along any holomorphic
   `sectionLiftStep` continuation on `[a, b]` anchored at `a` or `b`.
3. `arm_canonical_prop_and_matProdC`: canonical arm propagation `P_can` whose composed matrix
   (or its adjugate inverse on a decreasing arm) equals the exact `matProdC` of step Jacobians
   along `glueArmZ P t`.
4. `stageLocalTransfer_eq_matProdC`: given any continuous-at-0 holomorphic/real-preserving sequence
   `Z_full t i` satisfying the `sectionLiftStep` recursion from `t • X₀` at `p`, proves that
   `matProdR (fun i => germDerivReal SD (orb i) (localDispAt ... t i)) j` agrees with
   `(matProdC (fun i => cLinMat (fderiv ℂ (SD.germFwd (orb i)) (Z_full (t : ℂ) i))) j).map Complex.re`
   for all sufficiently small real `t`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Complex Matrix Products & Chain Rule Along `SD.germFwd` -/

/-- Forward product of `n` complex `2 × 2` matrices: `M (n - 1) * ... * M 0`. -/
def matProdC (M : ℕ → Matrix (Fin 2) (Fin 2) ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => M n * matProdC M n

lemma matProdC_add (M : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℕ) :
    matProdC M (a + b) = matProdC (fun r => M (a + r)) b * matProdC M a := by
  induction b with
  | zero => simp [matProdC]
  | succ r ih => rw [← Nat.add_assoc, matProdC, matProdC, ih, Matrix.mul_assoc]

lemma matProdC_congr {M₁ M₂ : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {n : ℕ}
    (h : ∀ r < n, M₁ r = M₂ r) : matProdC M₁ n = matProdC M₂ n := by
  induction n with
  | zero => rfl
  | succ r ih =>
    simp only [matProdC]
    rw [h r (Nat.lt_succ_self r), ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

lemma matProdC_map_re {M : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {n : ℕ}
    (hreal : ∀ r < n, ∀ p q : Fin 2, (M r p q).im = 0) :
    (matProdC M n).map Complex.re = matProdR (fun r => (M r).map Complex.re) n ∧
    ∀ p q : Fin 2, (matProdC M n p q).im = 0 := by
  induction n with
  | zero =>
    refine ⟨?_, fun p q => by fin_cases p <;> fin_cases q <;> simp [matProdC]⟩
    ext p q; fin_cases p <;> fin_cases q <;> simp [matProdC, matProdR]
  | succ r ih =>
    obtain ⟨hre_r, him_r⟩ := ih (fun k hk => hreal k (Nat.lt_succ_of_lt hk))
    have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
        (∀ p q, (A p q).im = 0) → (∀ p q, (B p q).im = 0) →
        (A * B).map Complex.re = A.map Complex.re * B.map Complex.re ∧
        ∀ p q, ((A * B) p q).im = 0 := fun A B hA hB => by
      refine ⟨?_, fun p q => ?_⟩
      · ext p q
        simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re,
          Complex.mul_re, hA, hB, mul_zero, sub_zero]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_im, Complex.mul_im,
          hA, hB, mul_zero, zero_mul, add_zero]
    have hstep := hmul (M r) (matProdC M r) (hreal r (Nat.lt_succ_self r)) him_r
    simp only [matProdC, matProdR]
    exact ⟨by rw [hstep.1, hre_r], hstep.2⟩

lemma matProdC_cMatOfReal_eq_transferMat (DR : Torus → Matrix (Fin 2) (Fin 2) ℝ)
    (orb : ℤ → Torus) (n : ℕ) :
    matProdC (fun i => cMatOfReal (DR (orb (i : ℤ)))) n =
      cMatOfReal (transferMat DR orb 0 (n : ℤ)) := by
  have htr : ∀ k : ℕ, transferMat DR orb 0 (k : ℤ) = forwardTransfer DR orb 0 k := fun k => by
    simp [transferMat]
  rw [htr n]
  induction n with
  | zero => ext p q; fin_cases p <;> fin_cases q <;> simp [matProdC, forwardTransfer, cMatOfReal]
  | succ r ih =>
    rw [matProdC, ih, forwardTransfer, cMatOfReal_mul_end, zero_add]

lemma cLinMat_fderiv_germFwd_im_zero {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {z : Torus} (hz : z ∈ F.goodCarrier k_s) {u : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2) (p q : Fin 2) :
    (cLinMat (fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ))) p q).im = 0 := by
  obtain ⟨_, hdf, _, _, _, _, _, hreal_g, _, _, _⟩ := SD.germ_spec hz
  have hu_c : ((u.1 : ℂ), (u.2 : ℂ)) ∈ cBall ((F.sec k_s).stepBound z)⁻¹ := by
    change ‖(u.1 : ℂ)‖ ^ 2 + ‖(u.2 : ℂ)‖ ^ 2 < _
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu
  have hda := (hdf.differentiableAt ((isOpen_cBall _).mem_nhds hu_c)).hasFDerivAt.restrictScalars ℝ
  have him_dir : ∀ v : ℝ × ℝ,
      (fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))).1.im = 0 ∧
      (fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))).2.im = 0 := fun v => by
    have hline : HasDerivAt (fun s : ℝ => (((u.1 + s * v.1 : ℝ) : ℂ), ((u.2 + s * v.2 : ℝ) : ℂ)))
        ((v.1 : ℂ), (v.2 : ℂ)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => ((u.1 + s * v.1 : ℝ) : ℂ)) (v.1 : ℂ) 0 := by
        simpa only [Function.comp_def, id_eq, one_mul, Complex.ofRealCLM_apply] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (((hasDerivAt_id 0).mul_const v.1).const_add u.1)
      have h2 : HasDerivAt (fun s : ℝ => ((u.2 + s * v.2 : ℝ) : ℂ)) (v.2 : ℂ) 0 := by
        simpa only [Function.comp_def, id_eq, one_mul, Complex.ofRealCLM_apply] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (((hasDerivAt_id 0).mul_const v.2).const_add u.2)
      exact h1.prodMk h2
    have h0 : (((u.1 + 0 * v.1 : ℝ) : ℂ), ((u.2 + 0 * v.2 : ℝ) : ℂ)) = ((u.1 : ℂ), (u.2 : ℂ)) := by simp
    have hda' := h0 ▸ hda
    have hcompC : HasDerivAt (fun s : ℝ => SD.germFwd z (((u.1 + s * v.1 : ℝ) : ℂ), ((u.2 + s * v.2 : ℝ) : ℂ)))
        (fderiv ℂ (SD.germFwd z) ((u.1 : ℂ), (u.2 : ℂ)) ((v.1 : ℂ), (v.2 : ℂ))) 0 :=
      (hda'.comp_hasDerivAt 0 hline).congr_deriv (by rw [h0]; rfl)
    have him1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hcompC)
    have him2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hcompC)
    have hopen : IsOpen { s : ℝ | (u.1 + s * v.1) ^ 2 + (u.2 + s * v.2) ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2 } :=
      isOpen_lt (((continuous_const.add (continuous_id.mul continuous_const)).pow 2).add
        ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)) continuous_const
    have hev1 : (fun s : ℝ => (SD.germFwd z (((u.1 + s * v.1 : ℝ) : ℂ), ((u.2 + s * v.2 : ℝ) : ℂ))).1.im) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (by simpa using hu)] with s hs
      have hsc : (((u.1 + s * v.1 : ℝ) : ℂ), ((u.2 + s * v.2 : ℝ) : ℂ)) ∈ cBall ((F.sec k_s).stepBound z)⁻¹ := by
        change ‖((u.1 + s * v.1 : ℝ) : ℂ)‖ ^ 2 + ‖((u.2 + s * v.2 : ℝ) : ℂ)‖ ^ 2 < _
        simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hs
      exact (hreal_g _ _ hsc).1
    have hev2 : (fun s : ℝ => (SD.germFwd z (((u.1 + s * v.1 : ℝ) : ℂ), ((u.2 + s * v.2 : ℝ) : ℂ))).2.im) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (by simpa using hu)] with s hs
      have hsc : (((u.1 + s * v.1 : ℝ) : ℂ), ((u.2 + s * v.2 : ℝ) : ℂ)) ∈ cBall ((F.sec k_s).stepBound z)⁻¹ := by
        change ‖((u.1 + s * v.1 : ℝ) : ℂ)‖ ^ 2 + ‖((u.2 + s * v.2 : ℝ) : ℂ)‖ ^ 2 < _
        simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hs
      exact (hreal_g _ _ hsc).2.1
    exact ⟨him1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev1),
      him2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev2)⟩
  fin_cases p <;> fin_cases q <;> simp only [cLinMat, Matrix.of_apply]
  · simpa using (him_dir (1, 0)).1
  · simpa using (him_dir (0, 1)).1
  · simpa using (him_dir (1, 0)).2
  · simpa using (him_dir (0, 1)).2

/-- Exact chain-rule factorization of the holomorphic Jacobian `DΨ` along a segment `[a, b]`
anchored at `s₀ ∈ {a, b}`. -/
lemma holo_seg_jacobian_eq_matProdC {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {orb : ℤ → Torus} {a b_end s₀ : ℕ} (hab : a ≤ b_end)
    (horb : ∀ i : ℤ, (a : ℤ) ≤ i → i ≤ (b_end : ℤ) → orb i ∈ F.goodCarrier k_s)
    {rad : ℝ} {Ψ : ℤ → ℂ × ℂ → ℂ × ℂ} {DΨ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨa : ∀ ζ ∈ cBall rad, Ψ (s₀ : ℤ) ζ = ζ)
    (hΨdiff : ∀ i ∈ Finset.Icc (a : ℤ) (b_end : ℤ), DifferentiableOn ℂ (Ψ i) (cBall rad))
    (hΨjac : ∀ i ∈ Finset.Icc (a : ℤ) (b_end : ℤ), ∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ,
      fderiv ℂ (Ψ i) ζ w = cMatApp (DΨ i ζ) w)
    (hΨstep : ∀ i : ℤ, (a : ℤ) ≤ i → i < (b_end : ℤ) → ∀ ζ ∈ cBall rad,
      ‖(Ψ i ζ).1‖ ^ 2 + ‖(Ψ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (orb i))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k_s (orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Ψ i ζ).1, w₀ + (Ψ i ζ).2)
      Ψ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2))
    {ζ : ℂ × ℂ} (hζ : ζ ∈ cBall rad) :
    (s₀ = a → DΨ (b_end : ℤ) ζ =
      matProdC (fun r => cLinMat (fderiv ℂ (SD.germFwd (orb ((a + r : ℕ) : ℤ))) (Ψ ((a + r : ℕ) : ℤ) ζ)))
        (b_end - a)) ∧
    (s₀ = b_end → (DΨ (a : ℤ) ζ).det = 1 → cMatInv (DΨ (a : ℤ) ζ) =
      matProdC (fun r => cLinMat (fderiv ℂ (SD.germFwd (orb ((a + r : ℕ) : ℤ))) (Ψ ((a + r : ℕ) : ℤ) ζ)))
        (b_end - a)) := by
  have hstep_jac : ∀ i : ℤ, (a : ℤ) ≤ i → i < (b_end : ℤ) →
      DΨ (i + 1) ζ = cLinMat (fderiv ℂ (SD.germFwd (orb i)) (Ψ i ζ)) * DΨ i ζ := fun i hi1 hi2 => by
    have hzi := horb i hi1 hi2.le
    have hmem_i : i ∈ Finset.Icc (a : ℤ) (b_end : ℤ) := Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩
    have hmem_s : i + 1 ∈ Finset.Icc (a : ℤ) (b_end : ℤ) := Finset.mem_Icc.mpr ⟨by omega, hi2⟩
    have hev : Ψ (i + 1) =ᶠ[𝓝 ζ] fun w => SD.germFwd (orb i) (Ψ i w) := by
      filter_upwards [(isOpen_cBall rad).mem_nhds hζ] with w hw
      have hst := hΨstep i hi1 hi2 w hw
      have hw_c : Ψ i w ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ := hst.1
      rw [hst.2, (SD.germ_spec hzi).2.2.2.1 _ hw_c]
    have hd_i := (hΨdiff i hmem_i).differentiableAt ((isOpen_cBall rad).mem_nhds hζ)
    have hd_g := (SD.germ_spec hzi).2.1.differentiableAt ((isOpen_cBall _).mem_nhds (hΨstep i hi1 hi2 ζ hζ).1)
    have hfd : fderiv ℂ (Ψ (i + 1)) ζ = (fderiv ℂ (SD.germFwd (orb i)) (Ψ i ζ)).comp (fderiv ℂ (Ψ i) ζ) := by
      rw [hev.fderiv_eq]
      exact (hd_g.hasFDerivAt.comp ζ hd_i.hasFDerivAt).fderiv
    have hvec : ∀ w : ℂ × ℂ, cMatApp (DΨ (i + 1) ζ) w =
        cMatApp (cLinMat (fderiv ℂ (SD.germFwd (orb i)) (Ψ i ζ)) * DΨ i ζ) w := fun w => by
      rw [← hΨjac (i + 1) hmem_s ζ hζ w, hfd, ContinuousLinearMap.comp_apply, hΨjac i hmem_i ζ hζ w, cMatApp_mul]
      set v := cMatApp (DΨ i ζ) w
      have hv_split : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      conv_lhs => rw [hv_split]
      rw [map_add, map_smul, map_smul]
      ext <;> simp [cMatApp, cLinMat] <;> ring
    have h0 := hvec (1, 0); have h1 := hvec (0, 1)
    ext p q; fin_cases p <;> fin_cases q
    · simpa [cMatApp] using congrArg Prod.fst h0
    · simpa [cMatApp] using congrArg Prod.fst h1
    · simpa [cMatApp] using congrArg Prod.snd h0
    · simpa [cMatApp] using congrArg Prod.snd h1
  have hind : ∀ n : ℕ, a + n ≤ b_end →
      DΨ ((a + n : ℕ) : ℤ) ζ =
        matProdC (fun r => cLinMat (fderiv ℂ (SD.germFwd (orb ((a + r : ℕ) : ℤ))) (Ψ ((a + r : ℕ) : ℤ) ζ))) n *
          DΨ (a : ℤ) ζ := fun n => by
    induction n with
    | zero => intro _; simp [matProdC]
    | succ r ih =>
      intro hr
      have hcast : ((a + (r + 1) : ℕ) : ℤ) = ((a + r : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hcast, hstep_jac ((a + r : ℕ) : ℤ) (by exact_mod_cast Nat.le_add_right a r) (by omega),
        ih (by omega), matProdC, Matrix.mul_assoc]
  have hD_id : ∀ hmem : (s₀ : ℤ) ∈ Finset.Icc (a : ℤ) (b_end : ℤ), DΨ (s₀ : ℤ) ζ = 1 := fun hmem => by
    have hev : Ψ (s₀ : ℤ) =ᶠ[𝓝 ζ] fun x => x := Filter.eventually_of_mem ((isOpen_cBall rad).mem_nhds hζ) hΨa
    have hfd : fderiv ℂ (Ψ (s₀ : ℤ)) ζ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      rw [hev.fderiv_eq, fderiv_fun_id]
    have h0 := hΨjac (s₀ : ℤ) hmem ζ hζ (1, 0); rw [hfd] at h0
    have h1 := hΨjac (s₀ : ℤ) hmem ζ hζ (0, 1); rw [hfd] at h1
    ext p q; fin_cases p <;> fin_cases q
    · simpa [cMatApp] using (congrArg Prod.fst h0).symm
    · simpa [cMatApp] using (congrArg Prod.fst h1).symm
    · simpa [cMatApp] using (congrArg Prod.snd h0).symm
    · simpa [cMatApp] using (congrArg Prod.snd h1).symm
  have hba := hind (b_end - a) (by omega)
  rw [Nat.add_sub_of_le hab] at hba
  refine ⟨fun hsa => ?_, fun hsb hdet => ?_⟩
  · have hDa : DΨ (a : ℤ) ζ = 1 := by
      rw [← hsa]; exact hD_id (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hba, hDa, Matrix.mul_one]
  · have hDb : DΨ (b_end : ℤ) ζ = 1 := by
      rw [← hsb]; exact hD_id (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hDb] at hba
    have := congrArg (fun M => M * cMatInv (DΨ (a : ℤ) ζ)) hba
    simpa only [Matrix.one_mul, Matrix.mul_assoc, mul_cMatInv hdet, Matrix.mul_one] using this

/-! ## 2. Canonical Arm `matProdC` Factorization & Local Real Agreement -/

/-- Canonical arm propagation `P_can` whose composed matrix (or its adjugate inverse on a decreasing
arm) equals the exact `matProdC` of step Jacobians along `glueArmZ P t`. -/
theorem arm_canonical_prop_and_matProdC {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {ctx : ArmBlockCtx SD} {ch : ArmBlockCtx.LargeBlockChain ctx}
    (h0_nn : 0 ≤ ctx.Δ ctx.p) (P : ArmBlockCtx.LargeBlockPropData ch) :
    ∃ P_can : ArmBlockCtx.LargeBlockPropData ch,
      P_can.Z_bdry = P.Z_bdry ∧
      P_can.Z_blk = P.Z_blk ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)),
        (∀ k : Fin ch.K, ch.b k.castSucc ≤ ch.b k.succ) →
          armComposeMat (fun k => P_can.M_blk k t) =
            matProdC (fun r => cLinMat (fderiv ℂ (SD.germFwd (ctx.orb ((ctx.p + r : ℕ) : ℤ)))
              (glueArmZ P t ((ctx.p + r : ℕ) : ℤ)))) (ch.b (Fin.last ch.K) - ctx.p)) ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)),
        (∀ k : Fin ch.K, ch.b k.succ ≤ ch.b k.castSucc) →
          cMatInv (armComposeMat (fun k => P_can.M_blk k t)) =
            matProdC (fun r => cLinMat (fderiv ℂ (SD.germFwd (ctx.orb ((ch.b (Fin.last ch.K) + r : ℕ) : ℤ)))
              (glueArmZ P t ((ch.b (Fin.last ch.K) + r : ℕ) : ℤ)))) (ctx.p - ch.b (Fin.last ch.K))) := by
  classical
  let S (k : Fin ch.K) : BlockDiskSync P k := (exists_blockDisk_for_prop h0_nn P k).some
  let M_can (k : Fin ch.K) (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
    (S k).DΦ (ch.b k.succ : ℤ) (P.Z_bdry k.castSucc t)
  have hZprev_diff : ∀ k : Fin ch.K, DifferentiableOn ℂ (P.Z_bdry k.castSucc)
      (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc)))) := fun k => by
    by_cases hk0 : k.val = 0
    · have : k.castSucc = 0 := Fin.ext (by simp [hk0])
      rw [this, show P.Z_bdry 0 = fun t : ℂ => t • ctx.X₀_c ctx.p from funext P.Z_zero_eq]
      exact (differentiable_id.smul_const _).differentiableOn
    · have hle : ctx.Δ (ch.b k.castSucc) ≤ ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩) :=
        ch.depth_antitone (show (⟨k.castSucc.val - 1, by omega⟩ : Fin (ch.K + 1)) ≤ k.castSucc by
          change k.castSucc.val - 1 ≤ k.castSucc.val; omega)
      have hsub : ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) ⊆
          ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b ⟨k.castSucc.val - 1, by omega⟩))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ctx.ε_pos.le))
      exact (P.Z_bdry_diff k.castSucc).mono (by simpa only [Fin.val_castSucc, hk0, ↓reduceDIte] using hsub)
  have hmem_seg : ∀ k : Fin ch.K, (ch.b k.succ : ℤ) ∈ Finset.Icc
      ((min (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) ((max (ch.b k.castSucc) (ch.b k.succ) : ℕ) : ℤ) := fun k =>
    Finset.mem_Icc.mpr ⟨by exact_mod_cast min_le_right _ _, by exact_mod_cast le_max_right _ _⟩
  have hM_diff : ∀ (k : Fin ch.K) (p q : Fin 2),
      DifferentiableOn ℂ (fun t => M_can k t p q) (ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc)))) := fun k p q =>
    (holo_jacobian_entries ((S k).hΦreg _ (hmem_seg k)).2.1 ((S k).hΦreg _ (hmem_seg k)).2.2.2 p q).comp
      (hZprev_diff k) (fun t ht => (S k).hZprev_mem t ht)
  have hM_det : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
      (M_can k t).det = 1 := fun k t ht =>
    (S k).hDΦ_det1 _ (hmem_seg k) _ ((S k).hZprev_mem t ht)
  have hM_deriv : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
      deriv (P.Z_bdry k.succ) t = cMatApp (M_can k t) (deriv (P.Z_bdry k.castSucc) t) := fun k t ht => by
    have hev : P.Z_bdry k.succ =ᶠ[𝓝 t] fun s => (S k).Φ (ch.b k.succ : ℤ) (P.Z_bdry k.castSucc s) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => by
        rw [← P.Z_blk_end k s hs, (S k).hZ_sync (ch.b k.succ) ⟨min_le_right _ _, le_max_right _ _⟩ s hs]
    have hda := (hZprev_diff k).differentiableAt (isOpen_ball.mem_nhds ht)
    have hdg := ((S k).hΦreg _ (hmem_seg k)).2.1.differentiableAt ((isOpen_cBall _).mem_nhds ((S k).hZprev_mem t ht))
    rw [hev.deriv_eq]
    change deriv ((S k).Φ (ch.b k.succ : ℤ) ∘ P.Z_bdry k.castSucc) t = _
    rw [(hdg.hasFDerivAt.comp_hasDerivAt t hda.hasDerivAt).deriv]
    exact ((S k).hΦreg _ (hmem_seg k)).2.2.2 _ ((S k).hZprev_mem t ht) _
  have hM_entry : ∀ (k : Fin ch.K), ∀ t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))),
      ∀ p q : Fin 2, ‖M_can k t p q‖ ≤ 2 * Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) := fun k t ht p q => by
    have hd := (S k).hΦder _ (hmem_seg k) _ ((S k).hZprev_mem t ht) p q
    have hT_le : eucOpNorm (ctx.T (ch.b k.castSucc) (ch.b k.succ)) ≤
        Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) :=
      ch.block_norm k (ch.b k.succ) ⟨min_le_right _ _, le_max_right _ _⟩
    have hrat1 : Real.exp ((ctx.Δ (ch.b k.castSucc)) ^ (9 / 10 : ℝ)) * (S k).M_max *
        cNorm (P.Z_bdry k.castSucc t) ≤ 1 := by
      have hm_pos : 0 < ctx.Δ (ch.b k.castSucc) := by linarith [ctx.M_cut_ge_two, ch.depth_ge_cut k]
      have hexp1 : Real.exp (-10 * ctx.ε * ctx.Δ (ch.b k.castSucc)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ctx.ε_pos])
      exact ((S k).hratio t ht).trans (by linarith)
    have hdiff_le : ‖M_can k t p q - ((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ ≤
        Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) :=
      hd.trans ((mul_le_of_le_one_right (norm_nonneg _) hrat1).trans hT_le)
    have hT_ent : ‖((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ ≤
        Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (ArmBlockCtx.abs_entry_le_eucOpNorm _ p q).trans hT_le
    calc ‖M_can k t p q‖ = ‖(M_can k t p q - ((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)) +
            ((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ := by abel_nf
      _ ≤ ‖M_can k t p q - ((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ +
            ‖((ctx.T (ch.b k.castSucc) (ch.b k.succ) p q : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * Real.exp ((1 - ctx.κ) * ctx.Δ (ch.b k.castSucc)) := by linarith
  let P_can : ArmBlockCtx.LargeBlockPropData ch := {
    Z_bdry := P.Z_bdry, Z_blk := P.Z_blk, M_blk := M_can, err := P.err,
    Z_zero_eq := P.Z_zero_eq, Z_bdry_zero := P.Z_bdry_zero, Z_bdry_real := P.Z_bdry_real,
    Z_bdry_diff := P.Z_bdry_diff, Z_blk_diff := P.Z_blk_diff, Z_blk_start := P.Z_blk_start,
    Z_blk_end := P.Z_blk_end, Z_blk_real := P.Z_blk_real, Z_blk_step := P.Z_blk_step,
    M_blk_diff := hM_diff, M_blk_det := hM_det, M_blk_deriv := hM_deriv, M_blk_entry_le := hM_entry,
    err_le := P.err_le, telescope_eq := P.telescope_eq, Z_bdry_err_le := P.Z_bdry_err_le,
    Z_bdry_le := P.Z_bdry_le, Z_blk_le := P.Z_blk_le, X_blk_le := P.X_blk_le, X_bdry_err_le := P.X_bdry_err_le
  }
  refine ⟨P_can, rfl, rfl, fun t ht hinc => ?_, fun t ht hdec => ?_⟩
  · have hsp := glueArmZ_spec P ht
    have hblk : ∀ k : Fin ch.K, M_can k t =
        matProdC (fun r => cLinMat (fderiv ℂ (SD.germFwd (ctx.orb ((ch.b k.castSucc + r : ℕ) : ℤ)))
          (glueArmZ P t ((ch.b k.castSucc + r : ℕ) : ℤ)))) (ch.b k.succ - ch.b k.castSucc) := fun k => by
      have ht_k : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le)) ht
      have hle := hinc k
      have hfac := (holo_seg_jacobian_eq_matProdC SD hle (fun i _ _ => (ctx.hcons.2 i).1) (S k).hΦa
        (fun i hi => ((S k).hΦreg i (by simpa only [min_eq_left hle, max_eq_right hle] using hi)).2.1)
        (fun i hi => ((S k).hΦreg i (by simpa only [min_eq_left hle, max_eq_right hle] using hi)).2.2.2)
        (fun i hi1 hi2 => (S k).hΦstep i (by simpa only [min_eq_left hle] using hi1) (by simpa only [max_eq_right hle] using hi2))
        ((S k).hZprev_mem t ht_k)).1 rfl
      rw [show M_can k t = (S k).DΦ (ch.b k.succ : ℤ) (P.Z_bdry k.castSucc t) from rfl, hfac]
      refine matProdC_congr fun r hr => ?_
      have hin : inSeg (ch.b k.castSucc) (ch.b k.succ) (ch.b k.castSucc + r) :=
        ⟨by rw [min_eq_left hle]; omega, by rw [max_eq_right hle]; omega⟩
      rw [hsp.1 k _ hin, (S k).hZ_sync _ hin t ht_k]
    have hcomp : ∀ (n : ℕ) (hn : n ≤ ch.K),
        armComposeMat (fun k : Fin n => M_can ⟨k.val, by omega⟩ t) =
          matProdC (fun r => cLinMat (fderiv ℂ (SD.germFwd (ctx.orb ((ctx.p + r : ℕ) : ℤ)))
            (glueArmZ P t ((ctx.p + r : ℕ) : ℤ)))) (ch.b ⟨n, by omega⟩ - ctx.p) := fun n => by
      induction n with
      | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (ch.K + 1)) = 0 from rfl, ch.b_zero, Nat.sub_self]; rfl
      | succ m ih =>
        intro hm; dsimp only [armComposeMat]
        have hlast_eq : (⟨(Fin.last m).val, by omega⟩ : Fin ch.K) = ⟨m, by omega⟩ := Fin.ext rfl
        have hcast_eq : (fun k : Fin m => M_can ⟨k.castSucc.val, by omega⟩ t) =
            fun k : Fin m => M_can ⟨k.val, by omega⟩ t := rfl
        rw [hlast_eq, hcast_eq, hblk ⟨m, by omega⟩, ih (by omega)]
        have hp_le : ctx.p ≤ ch.b ⟨m, by omega⟩ := by
          have hfin : ∀ n : ℕ, ∀ h : n < ch.K + 1, ch.b 0 ≤ ch.b ⟨n, h⟩ := fun n => by
            induction n with
            | zero => intro _; exact le_rfl
            | succ k ihk => intro hk; exact (ihk (by omega)).trans (hinc ⟨k, by omega⟩)
          simpa only [ch.b_zero] using hfin m (by omega)
        have hstep_le : ch.b ⟨m, by omega⟩ ≤ ch.b ⟨m + 1, by omega⟩ := hinc ⟨m, by omega⟩
        have hsum : ch.b ⟨m + 1, by omega⟩ - ctx.p = (ch.b ⟨m, by omega⟩ - ctx.p) + (ch.b ⟨m + 1, by omega⟩ - ch.b ⟨m, by omega⟩) := by omega
        rw [hsum, matProdC_add]
        congr 1; refine matProdC_congr fun r _ => ?_
        have hidx : ctx.p + (ch.b ⟨m, by omega⟩ - ctx.p + r) = ch.b ⟨m, by omega⟩ + r := by omega
        rw [hidx]; rfl
    simpa only [Fin.last] using hcomp ch.K le_rfl
  · have hsp := glueArmZ_spec P ht
    have hblk : ∀ k : Fin ch.K, cMatInv (M_can k t) =
        matProdC (fun r => cLinMat (fderiv ℂ (SD.germFwd (ctx.orb ((ch.b k.succ + r : ℕ) : ℤ)))
          (glueArmZ P t ((ch.b k.succ + r : ℕ) : ℤ)))) (ch.b k.castSucc - ch.b k.succ) := fun k => by
      have ht_k : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) :=
        ball_subset_ball (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le)) ht
      have hle := hdec k
      have hfac := (holo_seg_jacobian_eq_matProdC SD hle (fun i _ _ => (ctx.hcons.2 i).1) (S k).hΦa
        (fun i hi => ((S k).hΦreg i (by simpa only [min_eq_right hle, max_eq_left hle] using hi)).2.1)
        (fun i hi => ((S k).hΦreg i (by simpa only [min_eq_right hle, max_eq_left hle] using hi)).2.2.2)
        (fun i hi1 hi2 => (S k).hΦstep i (by simpa only [min_eq_right hle] using hi1) (by simpa only [max_eq_left hle] using hi2))
        ((S k).hZprev_mem t ht_k)).2 rfl (hM_det k t ht_k)
      rw [show M_can k t = (S k).DΦ (ch.b k.succ : ℤ) (P.Z_bdry k.castSucc t) from rfl, hfac]
      refine matProdC_congr fun r hr => ?_
      have hin : inSeg (ch.b k.castSucc) (ch.b k.succ) (ch.b k.succ + r) :=
        ⟨by rw [min_eq_right hle]; omega, by rw [max_eq_left hle]; omega⟩
      rw [hsp.1 k _ hin, (S k).hZ_sync _ hin t ht_k]
    have hcMatInv_mul : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → B.det = 1 →
        cMatInv (A * B) = cMatInv B * cMatInv A := fun A B hA hB => by
      have hAB : (A * B).det = 1 := by rw [Matrix.det_mul, hA, hB, mul_one]
      have h1 : (A * B) * (cMatInv B * cMatInv A) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, mul_cMatInv hB, Matrix.one_mul, mul_cMatInv hA]
      calc cMatInv (A * B) = cMatInv (A * B) * ((A * B) * (cMatInv B * cMatInv A)) := by rw [h1, Matrix.mul_one]
        _ = (cMatInv (A * B) * (A * B)) * (cMatInv B * cMatInv A) := (Matrix.mul_assoc _ _ _).symm
        _ = cMatInv B * cMatInv A := by rw [cMatInv_mul hAB, Matrix.one_mul]
    have hdet_comp : ∀ (n : ℕ) (hn : n ≤ ch.K),
        (armComposeMat (fun k : Fin n => M_can ⟨k.val, by omega⟩ t)).det = 1 := fun n => by
      induction n with
      | zero => intro _; simp [armComposeMat]
      | succ m ih =>
        intro hm; dsimp only [armComposeMat]
        have hlast_eq : (⟨(Fin.last m).val, by omega⟩ : Fin ch.K) = ⟨m, by omega⟩ := Fin.ext rfl
        have hcast_eq : (fun k : Fin m => M_can ⟨k.castSucc.val, by omega⟩ t) =
            fun k : Fin m => M_can ⟨k.val, by omega⟩ t := rfl
        rw [hlast_eq, hcast_eq, Matrix.det_mul, ih (by omega), mul_one]
        exact hM_det ⟨m, by omega⟩ t (ball_subset_ball (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (ch.depth_ge_cut ⟨m, by omega⟩) ctx.ε_pos.le)) ht)
    have hcomp : ∀ (n : ℕ) (hn : n ≤ ch.K),
        cMatInv (armComposeMat (fun k : Fin n => M_can ⟨k.val, by omega⟩ t)) =
          matProdC (fun r => cLinMat (fderiv ℂ (SD.germFwd (ctx.orb ((ch.b ⟨n, by omega⟩ + r : ℕ) : ℤ)))
            (glueArmZ P t ((ch.b ⟨n, by omega⟩ + r : ℕ) : ℤ)))) (ctx.p - ch.b ⟨n, by omega⟩) := fun n => by
      induction n with
      | zero =>
        intro _; rw [show (⟨0, by omega⟩ : Fin (ch.K + 1)) = 0 from rfl, ch.b_zero, Nat.sub_self]
        ext p q; fin_cases p <;> fin_cases q <;> simp [armComposeMat, cMatInv, matProdC]
      | succ m ih =>
        intro hm; dsimp only [armComposeMat]
        have hlast_eq : (⟨(Fin.last m).val, by omega⟩ : Fin ch.K) = ⟨m, by omega⟩ := Fin.ext rfl
        have hcast_eq : (fun k : Fin m => M_can ⟨k.castSucc.val, by omega⟩ t) =
            fun k : Fin m => M_can ⟨k.val, by omega⟩ t := rfl
        have hdm := hM_det ⟨m, by omega⟩ t (ball_subset_ball (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (ch.depth_ge_cut ⟨m, by omega⟩) ctx.ε_pos.le)) ht)
        rw [hlast_eq, hcast_eq, hcMatInv_mul _ _ hdm (hdet_comp m (by omega)), ih (by omega), hblk ⟨m, by omega⟩]
        have hp_ge : ch.b ⟨m, by omega⟩ ≤ ctx.p := by
          have hfin : ∀ n : ℕ, ∀ h : n < ch.K + 1, ch.b ⟨n, h⟩ ≤ ch.b 0 := fun n => by
            induction n with
            | zero => intro _; exact le_rfl
            | succ k ihk => intro hk; exact (hdec ⟨k, by omega⟩).trans (ihk (by omega))
          simpa only [ch.b_zero] using hfin m (by omega)
        have hstep_ge : ch.b ⟨m + 1, by omega⟩ ≤ ch.b ⟨m, by omega⟩ := hdec ⟨m, by omega⟩
        have hsum : ctx.p - ch.b ⟨m + 1, by omega⟩ = (ch.b ⟨m, by omega⟩ - ch.b ⟨m + 1, by omega⟩) + (ctx.p - ch.b ⟨m, by omega⟩) := by omega
        rw [hsum, matProdC_add]
        congr 1; refine matProdC_congr fun r _ => ?_
        have hidx : ch.b ⟨m + 1, by omega⟩ + (ch.b ⟨m, by omega⟩ - ch.b ⟨m + 1, by omega⟩ + r) = ch.b ⟨m, by omega⟩ + r := by omega
        rw [hidx]
    simpa only [Fin.last] using hcomp ch.K le_rfl

/-- Local real agreement: if `Z_full t i` is continuous at `0` with `Z_full 0 i = (0, 0)`,
real-valued on real `t`, satisfies `Z_full t p = t • X₀` and the `sectionLiftStep` recursion on
`[0, j)`, then for all sufficiently small real `|t| < r_loc`, `localDispAt` matches `Z_full` and
`matProdR` of `germDerivReal` matches `(matProdC ...).map Complex.re`. -/
lemma stageLocalTransfer_eq_matProdC {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {orb : ℤ → Torus} {j p_idx : ℕ} (hpj : p_idx ≤ j) (X₀ : ℝ × ℝ)
    (horb : ∀ i : ℤ, 0 ≤ i → i ≤ (j : ℤ) → orb i ∈ F.goodCarrier k_s)
    {r_end : ℝ} (hr_end : 0 < r_end) (Z_full : ℂ → ℤ → ℂ × ℂ)
    (hZ_cont : ∀ i : ℕ, i ≤ j → ContinuousAt (fun t : ℂ => Z_full t (i : ℤ)) 0)
    (hZ_zero : ∀ i : ℕ, i ≤ j → Z_full 0 (i : ℤ) = (0, 0))
    (hZ_real : ∀ t : ℝ, |t| < r_end → ∀ i : ℕ, i ≤ j →
      (Z_full (t : ℂ) (i : ℤ)).1.im = 0 ∧ (Z_full (t : ℂ) (i : ℤ)).2.im = 0)
    (hZ_seed : ∀ t : ℝ, |t| < r_end →
      Z_full (t : ℂ) (p_idx : ℤ) = (((t • X₀).1 : ℂ), ((t • X₀).2 : ℂ)))
    (hZ_step : ∀ t : ℝ, |t| < r_end → ∀ i : ℕ, i < j →
      ‖(Z_full (t : ℂ) (i : ℤ)).1‖ ^ 2 + ‖(Z_full (t : ℂ) (i : ℤ)).2‖ ^ 2 <
        ((F.sec k_s).stepBound (orb (i : ℤ)))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k_s (orb (i : ℤ)) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (orb (i : ℤ)) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (orb (i : ℤ))
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z_full (t : ℂ) (i : ℤ)).1, w₀ + (Z_full (t : ℂ) (i : ℤ)).2)
      Z_full (t : ℂ) ((i : ℤ) + 1) = (shifted.1 - base.1, shifted.2 - base.2)) :
    ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_end ∧
      ∀ t : ℝ, |t| < r_loc →
        matProdR (fun i => germDerivReal SD (orb (i : ℤ)) (localDispAt SD orb p_idx X₀ t i)) j =
          (matProdC (fun i => cLinMat (fderiv ℂ (SD.germFwd (orb (i : ℤ))) (Z_full (t : ℂ) (i : ℤ)))) j).map Complex.re := by
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < r_end ∧
      ∀ i ∈ Finset.range (j + 1),
        norm2 ((Z_full (t : ℂ) (i : ℤ)).1.re, (Z_full (t : ℂ) (i : ℤ)).2.re) ≤
          (1024 * ((F.sec k_s).stepBound (orb (i : ℤ))) ^ 4)⁻¹ ∧
        (i > 0 → norm2 ((Z_full (t : ℂ) (i : ℤ)).1.re, (Z_full (t : ℂ) (i : ℤ)).2.re) ≤
          (1024 * ((F.sec k_s).stepBound (orb ((i - 1 : ℕ) : ℤ))) ^ 4)⁻¹) := by
    refine Filter.Eventually.and (by
      have h := (continuous_abs.continuousAt (x := (0 : ℝ))).eventually (Iio_mem_nhds (by simpa using hr_end))
      exact h) ((Filter.eventually_all_finset (Finset.range (j + 1))).mpr fun i hi => ?_)
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hBi : 2 ≤ (F.sec k_s).stepBound (orb (i : ℤ)) := (SD.germ_spec (horb (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hij))).1
    have hcontR : ContinuousAt (fun t : ℝ => norm2 ((Z_full (t : ℂ) (i : ℤ)).1.re, (Z_full (t : ℂ) (i : ℤ)).2.re)) 0 := by
      have h1 : ContinuousAt (fun t : ℝ => Z_full (t : ℂ) (i : ℤ)) 0 :=
        ContinuousAt.comp (g := fun t : ℂ => Z_full t (i : ℤ)) (f := Complex.ofReal)
          (by simpa using hZ_cont i hij) Complex.continuous_ofReal.continuousAt
      have h2 : Continuous (fun w : ℂ × ℂ => norm2 (w.1.re, w.2.re)) :=
        Real.continuous_sqrt.comp (((Complex.continuous_re.comp continuous_fst).pow 2).add
          ((Complex.continuous_re.comp continuous_snd).pow 2))
      exact h2.continuousAt.comp h1
    have hval0 : norm2 ((Z_full ((0 : ℝ) : ℂ) (i : ℤ)).1.re, (Z_full ((0 : ℝ) : ℂ) (i : ℤ)).2.re) = 0 := by
      rw [Complex.ofReal_zero, hZ_zero i hij]; simp [norm2, normSq2]
    have h1 := hcontR.eventually (Iic_mem_nhds (show norm2 ((Z_full ((0 : ℝ) : ℂ) (i : ℤ)).1.re, (Z_full ((0 : ℝ) : ℂ) (i : ℤ)).2.re) <
      (1024 * ((F.sec k_s).stepBound (orb (i : ℤ))) ^ 4)⁻¹ by rw [hval0]; positivity))
    by_cases hi0 : i = 0
    · filter_upwards [h1] with t ht; exact ⟨ht, fun h => absurd hi0 (by omega)⟩
    · have hBm : 2 ≤ (F.sec k_s).stepBound (orb ((i - 1 : ℕ) : ℤ)) :=
        (SD.germ_spec (horb ((i - 1 : ℕ) : ℤ) (Int.natCast_nonneg _) (by omega))).1
      have h2 := hcontR.eventually (Iic_mem_nhds (show norm2 ((Z_full ((0 : ℝ) : ℂ) (i : ℤ)).1.re, (Z_full ((0 : ℝ) : ℂ) (i : ℤ)).2.re) <
        (1024 * ((F.sec k_s).stepBound (orb ((i - 1 : ℕ) : ℤ))) ^ 4)⁻¹ by rw [hval0]; positivity))
      filter_upwards [h1, h2] with t ht1 ht2; exact ⟨ht1, fun _ => ht2⟩
  obtain ⟨r_loc, hr_loc, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min r_loc r_end, lt_min hr_loc hr_end, min_le_right _ _, fun t ht => ?_⟩
  have ht_r : |t| < r_loc := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_e : |t| < r_end := lt_of_lt_of_le ht (min_le_right _ _)
  have hinfo := (hball (by simpa [Real.dist_eq] using ht_r)).2
  let Zr (i : ℕ) : ℝ × ℝ := ((Z_full (t : ℂ) (i : ℤ)).1.re, (Z_full (t : ℂ) (i : ℤ)).2.re)
  have hZc : ∀ i : ℕ, i ≤ j → (((Zr i).1 : ℂ), ((Zr i).2 : ℂ)) = Z_full (t : ℂ) (i : ℤ) := fun i hij => by
    have hre := hZ_real t ht_e i hij
    ext <;> simp [Zr, Complex.ext_iff, hre.1, hre.2]
  have hZ_sq : ∀ i : ℕ, i ≤ j → (Zr i).1 ^ 2 + (Zr i).2 ^ 2 < ((F.sec k_s).stepBound (orb (i : ℤ)))⁻¹ ^ 2 := fun i hij => by
    have hBi : 2 ≤ (F.sec k_s).stepBound (orb (i : ℤ)) := (SD.germ_spec (horb (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hij))).1
    have hle := (hinfo i (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))).1
    have hlt : Real.sqrt (normSq2 (Zr i)) < ((F.sec k_s).stepBound (orb (i : ℤ)))⁻¹ :=
      hle.trans_lt (inv_strictAnti₀ (by linarith) (by nlinarith [sq_nonneg ((F.sec k_s).stepBound (orb (i : ℤ))), show 4 ≤ ((F.sec k_s).stepBound (orb (i : ℤ))) ^ 2 by nlinarith]))
    have h0 := Real.sq_sqrt (show 0 ≤ normSq2 (Zr i) by unfold normSq2; positivity)
    have hnn : 0 ≤ Real.sqrt (normSq2 (Zr i)) := Real.sqrt_nonneg _
    change normSq2 (Zr i) < _; rw [← h0]; nlinarith
  have hZ_germ : ∀ i : ℕ, i < j → germFwdReal SD (orb (i : ℤ)) (Zr i) = Zr (i + 1) := fun i hij => by
    have hzi := horb (i : ℤ) (Int.natCast_nonneg i) (by omega)
    have hst := hZ_step t ht_e i hij
    rw [germFwdReal_eq_germFwd SD hzi (hZ_sq i hij.le), hZc i hij.le,
      (SD.germ_spec hzi).2.2.2.1 _ hst.1, ← hst.2]
    simp [Zr, Nat.cast_add, Nat.cast_one]
  have hfwd : ∀ r : ℕ, p_idx + r ≤ j → fwdDisp SD orb p_idx X₀ t r = Zr (p_idx + r) := fun r => by
    induction r with
    | zero =>
      intro _; simp only [fwdDisp, add_zero]
      have hs := hZ_seed t ht_e
      ext <;> simp [Zr, hs]
    | succ r ih =>
      intro hr; simp only [fwdDisp]
      rw [ih (by omega), show (p_idx : ℤ) + (r : ℤ) = ((p_idx + r : ℕ) : ℤ) by push_cast; ring,
        hZ_germ (p_idx + r) (by omega), Nat.add_assoc]
  have hbwd : ∀ r : ℕ, r ≤ p_idx → bwdDisp SD orb p_idx X₀ t r = Zr (p_idx - r) := fun r => by
    induction r with
    | zero =>
      intro _; simp only [bwdDisp, Nat.sub_zero]
      have hs := hZ_seed t ht_e
      ext <;> simp [Zr, hs]
    | succ r ih =>
      intro hr; simp only [bwdDisp]
      rw [ih (by omega)]
      have hidx : (p_idx : ℤ) - ((r + 1 : ℕ) : ℤ) = ((p_idx - (r + 1) : ℕ) : ℤ) := by omega
      have hidx1 : p_idx - r = (p_idx - (r + 1)) + 1 := by omega
      rw [hidx]
      have hz := horb ((p_idx - (r + 1) : ℕ) : ℤ) (Int.natCast_nonneg _) (by omega)
      have hBi : 2 ≤ (F.sec k_s).stepBound (orb ((p_idx - (r + 1) : ℕ) : ℤ)) := (SD.germ_spec hz).1
      have hw_bd : norm2 (Zr (p_idx - r)) ≤ (1024 * ((F.sec k_s).stepBound (orb ((p_idx - (r + 1) : ℕ) : ℤ))) ^ 4)⁻¹ := by
        have h2 := (hinfo (p_idx - r) (Finset.mem_range.mpr (by omega))).2 (by omega)
        rwa [show p_idx - r - 1 = p_idx - (r + 1) by omega] at h2
      rw [germInvReal_eq_germInv SD hz hw_bd, hZc (p_idx - r) (by omega)]
      have hst := hZ_step t ht_e (p_idx - (r + 1)) (by omega)
      have hsmall_prev : Z_full (t : ℂ) ((p_idx - (r + 1) : ℕ) : ℤ) ∈ cBall (2 * ((F.sec k_s).stepBound (orb ((p_idx - (r + 1) : ℕ) : ℤ))) ^ 2)⁻¹ := by
        rw [← hZc (p_idx - (r + 1)) (by omega), mem_cBall_iff (by positivity)]
        have hcn : cNorm ((Zr (p_idx - (r + 1))).1, (Zr (p_idx - (r + 1))).2) = norm2 (Zr (p_idx - (r + 1))) := by
          unfold cNorm cNormSq norm2 normSq2; simp [sq_abs]
        rw [hcn]
        exact (hinfo (p_idx - (r + 1)) (Finset.mem_range.mpr (by omega))).1.trans_lt
          (inv_strictAnti₀ (by positivity) (by nlinarith [sq_nonneg ((F.sec k_s).stepBound (orb ((p_idx - (r + 1) : ℕ) : ℤ))), show 4 ≤ ((F.sec k_s).stepBound (orb ((p_idx - (r + 1) : ℕ) : ℤ))) ^ 2 by nlinarith]))
      have hstep_g : Z_full (t : ℂ) ((p_idx - r : ℕ) : ℤ) = SD.germFwd (orb ((p_idx - (r + 1) : ℕ) : ℤ)) (Z_full (t : ℂ) ((p_idx - (r + 1) : ℕ) : ℤ)) := by
        rw [show ((p_idx - r : ℕ) : ℤ) = ((p_idx - (r + 1) : ℕ) : ℤ) + 1 by omega,
          (SD.germ_spec hz).2.2.2.1 _ hst.1, hst.2]
      rw [hstep_g, ((SD.germ_spec hz).2.2.2.2.2.2.1 _ hsmall_prev).2.1]
  have hdisp : ∀ i : ℕ, i ≤ j → localDispAt SD orb p_idx X₀ t i = Zr i := fun i hij => by
    unfold localDispAt; split_ifs with hpi
    · rw [hfwd (i - p_idx) (by omega), Nat.add_sub_of_le hpi]
    · rw [hbwd (p_idx - i) (by omega), show p_idx - (p_idx - i) = i by omega]
  have hrealM : ∀ i < j, ∀ a b : Fin 2,
      (cLinMat (fderiv ℂ (SD.germFwd (orb (i : ℤ))) (Z_full (t : ℂ) (i : ℤ))) a b).im = 0 := fun i hij a b => by
    rw [← hZc i hij.le]
    exact cLinMat_fderiv_germFwd_im_zero SD (horb (i : ℤ) (Int.natCast_nonneg i) (by omega)) (hZ_sq i hij.le) a b
  rw [(matProdC_map_re hrealM).1]
  have hcongrR : ∀ n : ℕ, n ≤ j →
      matProdR (fun i => germDerivReal SD (orb (i : ℤ)) (localDispAt SD orb p_idx X₀ t i)) n =
      matProdR (fun i => (cLinMat (fderiv ℂ (SD.germFwd (orb (i : ℤ))) (Z_full (t : ℂ) (i : ℤ)))).map Complex.re) n := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr; simp only [matProdR]
      rw [ih (by omega), hdisp r (by omega), germDerivReal_eq_fderiv SD (horb (r : ℤ) (Int.natCast_nonneg r) (by omega)) (hZ_sq r (by omega)), hZc r (by omega)]
  exact hcongrR j le_rfl

end

end SmallParameterStandardMap.TwoPeak.R18
