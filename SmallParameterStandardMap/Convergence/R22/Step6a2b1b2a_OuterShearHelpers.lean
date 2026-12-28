module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b1b1_ShearCocycleHelpers
public import SmallParameterStandardMap.Convergence.R22.Step3a2b2_ShearFullConvergence

@[expose] public section

/-!
# R22 Step 6a2b1b2a: Forward Chain CLM, Arm Matching & Analytic Helpers (`R22` L111–115)

Modular helper library for `Step6a2b1b2b` and `Step6a2b1b2c`:
1. `forwardChainCLM` and its splitting, uniqueness (`clm2C_eq_of_left_inv`), deep-block/subchain
   and terminal `outStep` relations.
2. `out_u_arm_eq_u_ext`: identity-theorem matching of `DeepArmMotionOutput.u_arm` with `u_ext`.
3. `terminal_outStep_isFrameShearC` and `deriv_u_ext_zero_ne_zero_eventually`.
4. `eucCompC_on_deep_boundary_of_out`, `taylorRemZero_real_and_vanish`,
   `taylorRemZero_sub_finset_sum`, `exp_four_d_eventually`, `tailErr_tendsto_zero`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Forward Step-Derivative Chain & Uniqueness Helpers -/

/-- Exact forward step-derivative chain along `u_ext` between inward indices `k_dst ≤ k_src`:
- for `inwardFwd = true` (`o_ext + k_dst ≤ o_ext + k_src`), composes inward `k_dst → k_src`;
- for `inwardFwd = false` (`o_ext - k_src ≤ o_ext - k_dst`), composes outward `k_src → k_dst`. -/
def forwardChainCLM {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (o_ext : ℤ) (inwardFwd : Bool) (u_ext : ℕ → ℂ → ℂ × ℂ) (k_dst k_src : ℕ) (w : ℂ) :
    (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  if inwardFwd then
    blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext true (k_dst + s))))
      (u_ext (k_dst + s) w)) (k_src - k_dst)
  else
    blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext false (k_src - s))))
      (u_ext (k_src - s) w)) (k_src - k_dst)

lemma blockCompCLM_add (L : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (m n : ℕ) :
    blockCompCLM L (m + n) = (blockCompCLM (fun s => L (m + s)) n).comp (blockCompCLM L m) := by
  induction n with
  | zero => simp [blockCompCLM]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, blockCompCLM, blockCompCLM, ih,
      ContinuousLinearMap.comp_assoc]

lemma forwardChainCLM_split {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
    (o_ext : ℤ) (inwardFwd : Bool) (u_ext : ℕ → ℂ → ℂ × ℂ)
    {k₀ k₁ k₂ : ℕ} (h01 : k₀ ≤ k₁) (h12 : k₁ ≤ k₂) (w : ℂ) :
    if inwardFwd then
      forwardChainCLM F k orb o_ext true u_ext k₀ k₂ w =
        (forwardChainCLM F k orb o_ext true u_ext k₁ k₂ w).comp
          (forwardChainCLM F k orb o_ext true u_ext k₀ k₁ w)
    else
      forwardChainCLM F k orb o_ext false u_ext k₀ k₂ w =
        (forwardChainCLM F k orb o_ext false u_ext k₀ k₁ w).comp
          (forwardChainCLM F k orb o_ext false u_ext k₁ k₂ w) := by
  cases inwardFwd
  · simp only [Bool.false_eq_true, ↓reduceIte, forwardChainCLM]
    have hsub : k₂ - k₀ = (k₂ - k₁) + (k₁ - k₀) := by omega
    rw [hsub, blockCompCLM_add]
    congr 1; refine congrArg (fun f => blockCompCLM f (k₁ - k₀)) (funext fun s => ?_)
    have hidx : k₂ - (k₂ - k₁ + s) = k₁ - s := by omega
    rw [hidx]
  · simp only [↓reduceIte, forwardChainCLM]
    have hsub : k₂ - k₀ = (k₁ - k₀) + (k₂ - k₁) := by omega
    rw [hsub, blockCompCLM_add]
    congr 1; refine congrArg (fun f => blockCompCLM f (k₂ - k₁)) (funext fun s => ?_)
    have hidx : k₀ + (k₁ - k₀ + s) = k₁ + s := by omega
    rw [hidx]

lemma clm2C_eq_of_left_inv {A L₁ L₂ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (h1 : A.comp L₁ = ContinuousLinearMap.id ℂ (ℂ × ℂ))
    (h2 : A.comp L₂ = ContinuousLinearMap.id ℂ (ℂ × ℂ)) : L₁ = L₂ := by
  have hd_ne : (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 ≠ 0 := by
    have hdet := det2C_clm_apply A (L₁ (1, 0)) (L₁ (0, 1))
    have ha1 : A (L₁ (1, 0)) = (1, 0) := by simpa using congrArg (fun f => f (1, 0)) h1
    have ha2 : A (L₁ (0, 1)) = (0, 1) := by simpa using congrArg (fun f => f (0, 1)) h1
    rw [ha1, ha2] at hdet
    have h10 : Step3.det2C ((1 : ℂ), (0 : ℂ)) ((0 : ℂ), (1 : ℂ)) = 1 := by unfold Step3.det2C; ring
    rw [h10] at hdet
    intro h0; rw [h0, zero_mul] at hdet; exact one_ne_zero hdet
  refine ContinuousLinearMap.ext fun v => ?_
  have hdiff : A (L₁ v - L₂ v) = (0, 0) := by
    rw [map_sub]
    have h1v := congrArg (fun f => f v) h1
    have h2v := congrArg (fun f => f v) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1v h2v
    rw [h1v, h2v, sub_self]; rfl
  have hd1 := det2C_clm_apply A (L₁ v - L₂ v) (0, 1)
  have hd2 := det2C_clm_apply A (1, 0) (L₁ v - L₂ v)
  rw [hdiff] at hd1 hd2
  have hz1 : Step3.det2C ((0 : ℂ), (0 : ℂ)) (A (0, 1)) = 0 := by unfold Step3.det2C; ring
  have hz2 : Step3.det2C (A (1, 0)) ((0 : ℂ), (0 : ℂ)) = 0 := by unfold Step3.det2C; ring
  rw [hz1] at hd1; rw [hz2] at hd2
  have hfst : (L₁ v - L₂ v).1 = 0 := by
    have h : Step3.det2C (L₁ v - L₂ v) (0, 1) = (L₁ v - L₂ v).1 := by unfold Step3.det2C; ring
    rw [h] at hd1; exact (mul_eq_zero.mp hd1.symm).resolve_left hd_ne
  have hsnd : (L₁ v - L₂ v).2 = 0 := by
    have h : Step3.det2C (1, 0) (L₁ v - L₂ v) = (L₁ v - L₂ v).2 := by unfold Step3.det2C; ring
    rw [h] at hd2; exact (mul_eq_zero.mp hd2.symm).resolve_left hd_ne
  exact sub_eq_zero.mp (Prod.ext hfst hsnd)

/-- Matches `out.u_arm` with `u_ext` on `ball 0 R_arm` for every deep index `j ∈ [K_last, armLen]`. -/
lemma out_u_arm_eq_u_ext {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {o_ext : ℤ} {goNeg : Bool} {armLen splitIdx : ℕ}
    {v_J : ℝ × ℝ} {d_J κ C_tr C_adj M_cut R_arm : ℝ} (hκ : 0 < κ) (hR : 0 < R_arm)
    (out : DeepArmMotionOutput F k orb H (inwardDate o_ext goNeg armLen) goNeg armLen splitIdx
      v_J d_J κ C_tr C_adj M_cut)
    (hnum : 0 < out.numBlocks)
    (hH_nn : 0 ≤ H (inwardDate o_ext goNeg (armLen - out.idx (Fin.last out.numBlocks))))
    (hR_le : R_arm ≤ Real.exp (4 * κ * H (inwardDate o_ext goNeg (armLen - out.idx (Fin.last out.numBlocks)))))
    {u_ext : ℕ → ℂ → ℂ × ℂ}
    (hstep_inj : ∀ t : ℤ, ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ,
      ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 → ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
      centeredSectionLiftStep F k (orb t) ζ₁ = centeredSectionLiftStep F k (orb t) ζ₂ → ζ₁ = ζ₂)
    (hu_peak : ∀ t ∈ ball (0 : ℂ) R_arm,
      u_ext armLen t = t • ofReal2 (centralVel (F.sec k).returnDeriv orb H
        (inwardDate o_ext goNeg armLen) v_J d_J (inwardDate o_ext goNeg armLen)))
    (hu_diff : ∀ j ≤ armLen, DifferentiableOn ℂ (u_ext j) (ball (0 : ℂ) R_arm) ∧ u_ext j 0 = (0, 0))
    (hu_rec : ∀ j < armLen, ∀ w ∈ ball (0 : ℂ) R_arm,
      if goNeg then
        centeredSectionLiftStep F k (orb (inwardDate o_ext true j)) (u_ext j w) = u_ext (j + 1) w
      else
        u_ext j w = centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1))) (u_ext (j + 1) w)) :
    ∀ j, armLen - out.idx (Fin.last out.numBlocks) ≤ j → j ≤ armLen →
      ∀ w ∈ ball (0 : ℂ) R_arm, out.u_arm (inwardDate o_ext goNeg j) w = u_ext j w := by
  set K_last := armLen - out.idx (Fin.last out.numBlocks)
  set o' := inwardDate o_ext goNeg K_last
  set L' := out.idx (Fin.last out.numBlocks)
  have hL'_le : L' ≤ armLen := out.idx_le (Fin.last out.numBlocks)
  have hshift : ∀ m : ℕ, inwardDate o' goNeg m = inwardDate o_ext goNeg (K_last + m) := fun m => by
    cases goNeg <;> simp only [o', inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hnat : ∀ m : ℕ, (inwardDate o_ext goNeg m - o_ext).natAbs = m := fun m => by
    cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hR_in_r : ∀ r : Fin out.numBlocks,
      ball (0 : ℂ) R_arm ⊆ ball (0 : ℂ) (Real.exp (8 * κ * H (if goNeg then
        inwardDate o_ext goNeg armLen - (out.idx r.castSucc : ℤ)
        else inwardDate o_ext goNeg armLen + (out.idx r.castSucc : ℤ)))) := fun r => by
    have hHr := out.boundary_running_min (Fin.last out.numBlocks) (out.idx r.castSucc)
      (out.idx_strictMono.monotone (Fin.le_last _))
    rw [inwardDate_from_peak o_ext goNeg hL'_le] at hHr
    exact ball_subset_ball (hR_le.trans (Real.exp_le_exp.mpr (by nlinarith)))
  have hmem_blk : ∀ (m : ℕ), m ≤ L' → ∃ r : Fin out.numBlocks,
      inwardDate o' goNeg m ∈ Finset.Icc
        (min (if goNeg then inwardDate o_ext goNeg armLen - (out.idx r.castSucc : ℤ)
              else inwardDate o_ext goNeg armLen + (out.idx r.castSucc : ℤ))
             (if goNeg then inwardDate o_ext goNeg armLen - (out.idx r.succ : ℤ)
              else inwardDate o_ext goNeg armLen + (out.idx r.succ : ℤ)))
        (max (if goNeg then inwardDate o_ext goNeg armLen - (out.idx r.castSucc : ℤ)
              else inwardDate o_ext goNeg armLen + (out.idx r.castSucc : ℤ))
             (if goNeg then inwardDate o_ext goNeg armLen - (out.idx r.succ : ℤ)
              else inwardDate o_ext goNeg armLen + (out.idx r.succ : ℤ))) := fun m hm => by
    obtain ⟨r, hr1, hr2⟩ := exists_covering_block out.idx_zero out.idx_strictMono (show L' - m ≤ L' by omega) hnum
    refine ⟨r, Finset.mem_Icc.mpr ?_⟩
    rw [hshift m]
    cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega
  have heq := eqOn_ball_of_arm_recurrence F (k := k) (orb := orb) (o_ext := o') (inwardFwd := goNeg)
    (armLen := L') hR (f := out.u_arm) (g := fun t w => u_ext (t - o_ext).natAbs w)
    (fun j _ => hstep_inj _)
    (fun w hw => by
      rw [hshift L', show K_last + L' = armLen by omega, hnat armLen, out.u_arm_peak, hu_peak w hw])
    (fun m hm => by
      obtain ⟨r, hr⟩ := hmem_blk m hm
      exact ((out.block_bounds r).1 _ hr).2.1.mono (hR_in_r r))
    (fun m hm => by
      rw [hshift m, hnat (K_last + m)]; exact (hu_diff (K_last + m) (by omega)).1)
    (fun m hm => by
      obtain ⟨r, hr⟩ := hmem_blk m hm; exact ((out.block_bounds r).1 _ hr).1)
    (fun m hm => by
      rw [hshift m, hnat (K_last + m)]; exact (hu_diff (K_last + m) (by omega)).2)
    (fun m hm w hw => by
      obtain ⟨r', hr'1, hr'2⟩ := exists_covering_block out.idx_zero out.idx_strictMono (show L' - (m + 1) ≤ L' by omega) hnum
      have hidx_step : ∃ r₀ : Fin out.numBlocks, out.idx r₀.castSucc ≤ L' - (m + 1) ∧ L' - m ≤ out.idx r₀.succ := by
        by_cases hlt : L' - (m + 1) < out.idx r'.succ
        · exact ⟨r', hr'1, by omega⟩
        · have heq' : L' - (m + 1) = out.idx r'.succ := by omega
          have hr_lt : r'.val + 1 < out.numBlocks := by
            by_contra hge
            have hlast : r'.succ = Fin.last out.numBlocks := Fin.ext (by simp; omega)
            rw [hlast] at heq'; omega
          refine ⟨⟨r'.val + 1, hr_lt⟩, ?_, ?_⟩
          · change out.idx r'.succ ≤ L' - (m + 1); omega
          · have hsm : out.idx r'.succ < out.idx ⟨r'.val + 1 + 1, by omega⟩ :=
              out.idx_strictMono (show r'.succ < ⟨r'.val + 1 + 1, by omega⟩ from Nat.lt_succ_self _)
            change L' - m ≤ out.idx ⟨r'.val + 1 + 1, by omega⟩; omega
      obtain ⟨r₀, h1, h2⟩ := hidx_step
      have hstep := (out.block_bounds r₀).2
      have hw' := hR_in_r r₀ hw
      by_cases hg : goNeg = true
      · simp only [hg, ↓reduceIte]
        have hstep' := hstep (inwardDate o' true m) (by
          simp only [hg, ↓reduceIte, o', inwardDate]; omega)
          (by simp only [hg, ↓reduceIte, o', inwardDate]; omega) w (by simpa [hg] using hw')
        have hi1 : inwardDate o' true m + 1 = inwardDate o' true (m + 1) := by simp [inwardDate]; omega
        rw [hi1] at hstep'; exact hstep'.2.symm
      · have hgf : goNeg = false := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]
        have hstep' := hstep (inwardDate o' false (m + 1)) (by
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, o', inwardDate]; omega)
          (by simp only [hgf, Bool.false_eq_true, ↓reduceIte, o', inwardDate]; omega) w (by simpa [hgf] using hw')
        have hi1 : inwardDate o' false (m + 1) + 1 = inwardDate o' false m := by simp [inwardDate]; omega
        rw [hi1] at hstep'; exact hstep'.2)
    (fun m hm w hw => by
      have h := hu_rec (K_last + m) (by omega) w hw
      by_cases hg : goNeg = true
      · simp only [hg, ↓reduceIte] at h ⊢
        have h1 : inwardDate o' true m = inwardDate o_ext true (K_last + m) := by simpa [hg] using hshift m
        have h2 : inwardDate o' true (m + 1) = inwardDate o_ext true (K_last + m + 1) := by simpa [hg, Nat.add_assoc] using hshift (m + 1)
        have hn1 : (inwardDate o_ext true (K_last + m) - o_ext).natAbs = K_last + m := by simpa [hg] using hnat (K_last + m)
        have hn2 : (inwardDate o_ext true (K_last + m + 1) - o_ext).natAbs = K_last + m + 1 := by simpa [hg] using hnat (K_last + m + 1)
        rw [h1, h2, hn1, hn2]; exact h
      · have hgf : goNeg = false := Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have h1 : inwardDate o' false m = inwardDate o_ext false (K_last + m) := by simpa [hgf] using hshift m
        have h2 : inwardDate o' false (m + 1) = inwardDate o_ext false (K_last + m + 1) := by simpa [hgf, Nat.add_assoc] using hshift (m + 1)
        have hn1 : (inwardDate o_ext false (K_last + m) - o_ext).natAbs = K_last + m := by simpa [hgf] using hnat (K_last + m)
        have hn2 : (inwardDate o_ext false (K_last + m + 1) - o_ext).natAbs = K_last + m + 1 := by simpa [hgf] using hnat (K_last + m + 1)
        rw [h1, h2, hn1, hn2]; exact h)
  intro j hj1 hj2 w hw
  have h := heq (j - K_last) (by omega) w hw
  rw [hshift (j - K_last), show K_last + (j - K_last) = j by omega, hnat j] at h
  exact h

/-- Single-block relation between `fderiv ℂ (Φ u_next) (u_ext k_src w)` and `forwardChainCLM`. -/
lemma block_forwardChain_rel {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {o_ext : ℤ} {inwardFwd : Bool} {k_dst k_src : ℕ} (hk : k_dst ≤ k_src)
    {rad : ℝ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {u_ext : ℕ → ℂ → ℂ × ℂ} {w : ℂ}
    (hgerm : ∀ i : ℤ, ∃ germFwd : ℂ × ℂ → ℂ × ℂ,
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb i) ζ))
    (hΦ_id : ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 →
      Φ (inwardDate o_ext inwardFwd k_src) ζ = ζ)
    (hΦ_diff : ∀ i ∈ Finset.Icc (min (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst))
        (max (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst)),
      DifferentiableOn ℂ (Φ i) { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (hΦ_step : ∀ i : ℤ,
      min (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst) ≤ i →
      i < max (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst) →
      ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 →
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ))
    (hu_in : ‖(u_ext k_src w).1‖ ^ 2 + ‖(u_ext k_src w).2‖ ^ 2 < rad ^ 2)
    (hΦ_eq : ∀ j : ℕ, k_dst ≤ j → j ≤ k_src →
      Φ (inwardDate o_ext inwardFwd j) (u_ext k_src w) = u_ext j w) :
    if inwardFwd then
      (forwardChainCLM F k orb o_ext true u_ext k_dst k_src w).comp
        (fderiv ℂ (Φ (inwardDate o_ext true k_dst)) (u_ext k_src w)) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ)
    else
      fderiv ℂ (Φ (inwardDate o_ext false k_dst)) (u_ext k_src w) =
        forwardChainCLM F k orb o_ext false u_ext k_dst k_src w := by
  set U_disk : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
  have hU_open : IsOpen U_disk :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  set ζ₀ := u_ext k_src w
  have hζ₀_nhds : U_disk ∈ 𝓝 ζ₀ := hU_open.mem_nhds hu_in
  have hmem_Icc : ∀ m, k_dst ≤ m → m ≤ k_src →
      inwardDate o_ext inwardFwd m ∈
        Finset.Icc (min (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst))
          (max (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst)) := fun m h1 h2 => by
    rw [Finset.mem_Icc]; cases inwardFwd <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hfd_step : ∀ (i : ℤ) (j : ℕ),
      min (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst) ≤ i →
      i < max (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst) →
      k_dst ≤ j → j ≤ k_src → i = inwardDate o_ext inwardFwd j →
      (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (u_ext j w)).comp (fderiv ℂ (Φ i) ζ₀) =
        fderiv ℂ (Φ (i + 1)) ζ₀ := by
    intro i j hi1 hi2 hj1 hj2 hij
    obtain ⟨gF, hgF_d, hgF_eq⟩ := hgerm i
    set U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 }
    have hUr_open : IsOpen U_r :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have hΦi_in : Φ i ζ₀ ∈ U_r := (hΦ_step i hi1 hi2 ζ₀ hu_in).1
    have hΦi_eq : Φ i ζ₀ = u_ext j w := hij ▸ hΦ_eq j hj1 hj2
    have hF_da : DifferentiableAt ℂ (centeredSectionLiftStep F k (orb i)) (u_ext j w) :=
      (hgF_d.differentiableAt (hUr_open.mem_nhds (hΦi_eq ▸ hΦi_in))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUr_open.mem_nhds (hΦi_eq ▸ hΦi_in)) fun ζ hζ => (hgF_eq ζ hζ).symm)
    have hΦi_da : DifferentiableAt ℂ (Φ i) ζ₀ :=
      (hΦ_diff i (hij ▸ hmem_Icc j hj1 hj2)).differentiableAt hζ₀_nhds
    have hfd := (hΦi_eq ▸ hF_da.hasFDerivAt).comp ζ₀ hΦi_da.hasFDerivAt
    have hev : (fun ζ => centeredSectionLiftStep F k (orb i) (Φ i ζ)) =ᶠ[𝓝 ζ₀] Φ (i + 1) :=
      Filter.eventually_of_mem hζ₀_nhds fun ζ hζ => (hΦ_step i hi1 hi2 ζ hζ).2.symm
    have hres := (hfd.congr_of_eventuallyEq hev.symm).fderiv.symm
    rwa [hΦi_eq] at hres
  have hfd_id : fderiv ℂ (Φ (inwardDate o_ext inwardFwd k_src)) ζ₀ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
    have hev : Φ (inwardDate o_ext inwardFwd k_src) =ᶠ[𝓝 ζ₀] id :=
      Filter.eventually_of_mem hζ₀_nhds fun ζ hζ => hΦ_id ζ hζ
    rw [hev.fderiv_eq, fderiv_id]
  cases inwardFwd
  · simp only [Bool.false_eq_true, ↓reduceIte, forwardChainCLM]
    have hind : ∀ s ≤ k_src - k_dst,
        fderiv ℂ (Φ (inwardDate o_ext false (k_src - s))) ζ₀ =
          blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext false (k_src - r))))
            (u_ext (k_src - r) w)) s := by
      intro s; induction s with
      | zero => intro _; simpa [blockCompCLM] using hfd_id
      | succ s ih =>
        intro hs
        rw [blockCompCLM, ← ih (by omega)]
        have hi_eq : inwardDate o_ext false (k_src - s) + 1 = inwardDate o_ext false (k_src - (s + 1)) := by
          simp [inwardDate]; omega
        rw [← hi_eq]
        exact (hfd_step (inwardDate o_ext false (k_src - s)) (k_src - s)
          (by simp [inwardDate]; omega) (by simp [inwardDate]; omega) (by omega) (by omega) rfl).symm
    have h := hind (k_src - k_dst) le_rfl
    rwa [Nat.sub_sub_self hk] at h
  · simp only [↓reduceIte, forwardChainCLM]
    have hind : ∀ s ≤ k_src - k_dst,
        (blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext true (k_dst + r))))
          (u_ext (k_dst + r) w)) s).comp (fderiv ℂ (Φ (inwardDate o_ext true k_dst)) ζ₀) =
          fderiv ℂ (Φ (inwardDate o_ext true (k_dst + s))) ζ₀ := by
      intro s; induction s with
      | zero => intro _; simp [blockCompCLM]
      | succ s ih =>
        intro hs
        rw [blockCompCLM, ContinuousLinearMap.comp_assoc, ih (by omega)]
        have hi_eq : inwardDate o_ext true (k_dst + s) + 1 = inwardDate o_ext true (k_dst + (s + 1)) := by
          simp [inwardDate]; omega
        rw [← hi_eq]
        exact hfd_step (inwardDate o_ext true (k_dst + s)) (k_dst + s)
          (by simp only [inwardDate, ↓reduceIte]; omega) (by simp only [inwardDate, ↓reduceIte]; omega) (by omega) (by omega) rfl
    have h := hind (k_src - k_dst) le_rfl
    rw [Nat.add_sub_of_le hk, hfd_id] at h
    exact h

/-- Composes `block_forwardChain_rel` across a multi-block deep subchain `[s₁, s₂]`. -/
lemma subchain_forwardChain_rel {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {o_ext : ℤ} {inwardFwd : Bool} {armLen : ℕ} {idx : ℕ → ℕ}
    (hidx_mono : ∀ r₁ r₂, r₁ ≤ r₂ → idx r₁ ≤ idx r₂) (hidx_le : ∀ r, idx r ≤ armLen)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {L_blk : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    {u_ext : ℕ → ℂ → ℂ × ℂ} {w : ℂ}
    (hblk : ∀ r < s₂ - s₁,
      if inwardFwd then
        (forwardChainCLM F k orb o_ext true u_ext (armLen - idx (s₁ + r + 1)) (armLen - idx (s₁ + r)) w).comp
          (L_blk r) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_blk r = forwardChainCLM F k orb o_ext false u_ext (armLen - idx (s₁ + r + 1)) (armLen - idx (s₁ + r)) w) :
    if inwardFwd then
      (forwardChainCLM F k orb o_ext true u_ext (armLen - idx s₂) (armLen - idx s₁) w).comp
        (blockCompCLM L_blk (s₂ - s₁)) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
    else
      blockCompCLM L_blk (s₂ - s₁) =
        forwardChainCLM F k orb o_ext false u_ext (armLen - idx s₂) (armLen - idx s₁) w := by
  have _ := hidx_le
  have hind : ∀ m ≤ s₂ - s₁,
      if inwardFwd then
        (forwardChainCLM F k orb o_ext true u_ext (armLen - idx (s₁ + m)) (armLen - idx s₁) w).comp
          (blockCompCLM L_blk m) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        blockCompCLM L_blk m =
          forwardChainCLM F k orb o_ext false u_ext (armLen - idx (s₁ + m)) (armLen - idx s₁) w := by
    intro m; induction m with
    | zero => intro _; cases inwardFwd <;> simp [blockCompCLM, forwardChainCLM]
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hr := hblk m (by omega)
      have h01 : armLen - idx (s₁ + m + 1) ≤ armLen - idx (s₁ + m) :=
        Nat.sub_le_sub_left (hidx_mono _ _ (by omega)) armLen
      have h12 : armLen - idx (s₁ + m) ≤ armLen - idx s₁ :=
        Nat.sub_le_sub_left (hidx_mono _ _ (by omega)) armLen
      have hsp := forwardChainCLM_split F k orb o_ext inwardFwd u_ext h01 h12 w
      cases inwardFwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hih hr hsp ⊢
      · rw [blockCompCLM, show s₁ + (m + 1) = s₁ + m + 1 by omega, hsp, hr, hih]
      · rw [blockCompCLM, show s₁ + (m + 1) = s₁ + m + 1 by omega, hsp, ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc (forwardChainCLM F k orb o_ext true u_ext _ _ w) (L_blk m),
          hr, ContinuousLinearMap.id_comp, hih]
  have h := hind (s₂ - s₁) le_rfl
  rwa [Nat.add_sub_of_le hs] at h

/-- Terminal outward step composition satisfies the exact `forwardChainCLM` identity on `[0, K]`. -/
lemma terminal_forwardChain_rel {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {o_ext : ℤ} {inwardFwd : Bool} {K : ℕ}
    {outStep : ℕ → ℂ × ℂ → ℂ × ℂ} {u_ext : ℕ → ℂ → ℂ × ℂ} {w : ℂ}
    (hF_da : ∀ j < K, inwardFwd = true →
      DifferentiableAt ℂ (centeredSectionLiftStep F k (orb (inwardDate o_ext true j))) (u_ext j w))
    (hout : ∀ j < K,
      outStep j (u_ext (j + 1) w) = u_ext j w ∧
      DifferentiableAt ℂ (outStep j) (u_ext (j + 1) w) ∧
      ∀ᶠ ζ in 𝓝 (u_ext (j + 1) w),
        if inwardFwd then
          centeredSectionLiftStep F k (orb (inwardDate o_ext true j)) (outStep j ζ) = ζ
        else
          outStep j ζ = centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1))) ζ) :
    if inwardFwd then
      (forwardChainCLM F k orb o_ext true u_ext 0 K w).comp
        (blockCompCLM (fun s => fderiv ℂ (outStep (K - 1 - s)) (u_ext (K - s) w)) K) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ)
    else
      blockCompCLM (fun s => fderiv ℂ (outStep (K - 1 - s)) (u_ext (K - s) w)) K =
        forwardChainCLM F k orb o_ext false u_ext 0 K w := by
  have hind : ∀ s ≤ K,
      if inwardFwd then
        (forwardChainCLM F k orb o_ext true u_ext (K - s) K w).comp
          (blockCompCLM (fun r => fderiv ℂ (outStep (K - 1 - r)) (u_ext (K - r) w)) s) =
          ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        blockCompCLM (fun r => fderiv ℂ (outStep (K - 1 - r)) (u_ext (K - r) w)) s =
          forwardChainCLM F k orb o_ext false u_ext (K - s) K w := by
    intro s; induction s with
    | zero => intro _; cases inwardFwd <;> simp [blockCompCLM, forwardChainCLM]
    | succ s ih =>
      intro hs
      have hih := ih (by omega)
      set j := K - 1 - s
      have hj_lt : j < K := by omega
      have hj1 : j + 1 = K - s := by omega
      have hj0 : j = K - (s + 1) := by omega
      obtain ⟨hout_val, hout_da, hout_ev⟩ := hout j hj_lt
      rw [hj1] at hout_val hout_da hout_ev
      have hsp := forwardChainCLM_split F k orb o_ext inwardFwd u_ext
        (show K - (s + 1) ≤ K - s by omega) (show K - s ≤ K by omega) w
      cases inwardFwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hih hout_ev hsp ⊢
      · rw [blockCompCLM, hsp, ← hih]
        have hstep_eq : fderiv ℂ (outStep j) (u_ext (K - s) w) =
            forwardChainCLM F k orb o_ext false u_ext (K - (s + 1)) (K - s) w := by
          have h1 : K - s - (K - (s + 1)) = 1 := by omega
          simp only [forwardChainCLM, Bool.false_eq_true, ↓reduceIte, h1, blockCompCLM,
            ContinuousLinearMap.comp_id, Nat.sub_zero]
          exact Filter.EventuallyEq.fderiv_eq (hout_ev.mono fun _ h => h)
        rw [hstep_eq]
      · rw [blockCompCLM, hsp, ContinuousLinearMap.comp_assoc]
        have hstep_inv : (forwardChainCLM F k orb o_ext true u_ext (K - (s + 1)) (K - s) w).comp
            (fderiv ℂ (outStep j) (u_ext (K - s) w)) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
          have h1 : K - s - j = 1 := by omega
          unfold forwardChainCLM
          simp only [↓reduceIte, ← hj0, h1, blockCompCLM, ContinuousLinearMap.comp_id, add_zero]
          have hFda := hF_da j hj_lt rfl
          have hfd := (hout_val ▸ hFda.hasFDerivAt).comp (u_ext (K - s) w) hout_da.hasFDerivAt
          have hev : (fun ζ => centeredSectionLiftStep F k (orb (inwardDate o_ext true j)) (outStep j ζ)) =ᶠ[𝓝 (u_ext (K - s) w)] id :=
            hout_ev.mono fun _ h => h
          have hres := (hfd.congr_of_eventuallyEq hev.symm).fderiv.symm
          rw [fderiv_id, hout_val] at hres; exact hres
        rw [← ContinuousLinearMap.comp_assoc (forwardChainCLM F k orb o_ext true u_ext (K - (s + 1)) (K - s) w),
          hstep_inv, ContinuousLinearMap.id_comp, hih]
  have h := hind K le_rfl
  rwa [Nat.sub_self] at h

/-- Composes one-step terminal outward `IsFrameShearC` along `j = K - 1, ..., 0`. -/
lemma terminal_outStep_isFrameShearC {K : ℕ} {outStep : ℕ → ℂ × ℂ → ℂ × ℂ}
    {u_ext : ℕ → ℂ → ℂ × ℂ} {U_step : ℕ → ℂ → ℂ} {w : ℂ}
    (hstep : ∀ j < K,
      IsFrameShearC (fderiv ℂ (outStep j) (u_ext (j + 1) w))
        (eucCompC (deriv (u_ext (j + 1)) w)) (deriv (u_ext (j + 1)) w)
        (eucCompC (deriv (u_ext j) w)) (deriv (u_ext j) w) (-U_step j w)) :
    IsFrameShearC (blockCompCLM (fun s => fderiv ℂ (outStep (K - 1 - s)) (u_ext (K - s) w)) K)
      (eucCompC (deriv (u_ext K) w)) (deriv (u_ext K) w)
      (eucCompC (deriv (u_ext 0) w)) (deriv (u_ext 0) w)
      (-∑ j ∈ Finset.range K, U_step j w) := by
  have hind : ∀ s ≤ K,
      IsFrameShearC (blockCompCLM (fun r' => fderiv ℂ (outStep (K - 1 - r')) (u_ext (K - r') w)) s)
        (eucCompC (deriv (u_ext K) w)) (deriv (u_ext K) w)
        (eucCompC (deriv (u_ext (K - s)) w)) (deriv (u_ext (K - s)) w)
        (∑ r' ∈ Finset.range s, (-U_step (K - 1 - r') w)) := by
    intro s; induction s with
    | zero => intro _; simp [blockCompCLM, IsFrameShearC]
    | succ s ih =>
      intro hs
      rw [blockCompCLM, Finset.sum_range_succ]
      have hst := hstep (K - 1 - s) (by omega)
      rw [show K - 1 - s + 1 = K - s by omega] at hst
      have hcomp := (ih (by omega)).comp hst
      have hidx : K - 1 - s = K - (s + 1) := by omega
      rwa [hidx] at hcomp ⊢
  have h := hind K le_rfl
  rw [Nat.sub_self, Finset.sum_neg_distrib] at h
  have hrev : ∑ r' ∈ Finset.range K, U_step (K - 1 - r') w = ∑ j ∈ Finset.range K, U_step j w :=
    Finset.sum_nbij' (fun r' => K - 1 - r') (fun j => K - 1 - j)
      (fun r' hr' => Finset.mem_range.mpr (by rw [Finset.mem_range] at hr'; omega))
      (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun r' hr' => by rw [Finset.mem_range] at hr'; omega)
      (fun j hj => by rw [Finset.mem_range] at hj; omega)
      (fun _ _ => rfl)
  rwa [hrev] at h

/-- Eventually `deriv (u_ext n 0) w ≠ (0, 0)` on a strip `openBox R r_vel` around `[-R, R]`. -/
lemma deriv_u_ext_zero_ne_zero_eventually {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (EA : ExteriorArmSeq F)
    {u_ext : ℕ → ℕ → ℂ → ℂ × ℂ} {u_canon : ℕ → ℂ → ℂ × ℂ}
    (hcanon_diff : ∀ j, Differentiable ℂ (u_canon j))
    (hcanon_real : ∀ j (t : ℝ),
      let B_in := inwardFrame EA.S.s₀ EA.S.inwardFwd
      let z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
      u_canon j (t : ℂ) =
        ofReal2 (matApp B_in (EA.C_canon.Γ j t - scheduleLiftIter EA.A EA.d (EA.i_sched.val : ℤ) j z_lift)))
    {R : ℝ} (hR : 0 < R)
    (hunif0 : TendstoUniformlyOn (fun n => deriv (u_ext n 0)) (deriv (u_canon 0)) atTop (closedBall (0 : ℂ) (R + 1))) :
    ∃ r_vel : ℝ, 0 < r_vel ∧ r_vel ≤ 1 / 2 ∧
      ∀ᶠ n in atTop, ∀ w ∈ openBox R r_vel, deriv (u_ext n 0) w ≠ (0, 0) := by
  have hcont : Continuous (deriv (u_canon 0)) :=
    continuousOn_univ.mp (((hcanon_diff 0).differentiableOn.deriv isOpen_univ).continuousOn)
  have hne_real : ∀ t ∈ Icc (-R) R, 0 < ‖deriv (u_canon 0) (t : ℂ)‖ := fun t _ =>
    norm_pos_iff.mpr (deriv_u_canon_ne_zero EA hcanon_diff hcanon_real 0 t).2
  have hcp : IsCompact (Icc (-R) R) := isCompact_Icc
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hcp.exists_isMinOn ⟨0, by linarith, by linarith⟩
    (continuous_norm.comp (hcont.comp Complex.continuous_ofReal)).continuousOn
  set c_vel := ‖deriv (u_canon 0) (t₀ : ℂ)‖
  have hc_pos : 0 < c_vel := hne_real t₀ ht₀_mem
  have huc : UniformContinuousOn (deriv (u_canon 0)) (closedBall (0 : ℂ) (R + 1)) :=
    (isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (c_vel / 4) (by positivity)
  set r_vel := min (1 / 2) (δ / 3)
  have hr_pos : 0 < r_vel := lt_min (by norm_num) (by positivity)
  have hr_le2 : r_vel ≤ 1 / 2 := min_le_left _ _
  refine ⟨r_vel, hr_pos, hr_le2, ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif0) (c_vel / 4) (by positivity)] with n hn w hw
  have hw_cb : w ∈ closedBall (0 : ℂ) (R + 1) := ball_subset_closedBall (openBox_subset_ball hr_le2 hw)
  set t_cl : ℝ := max (-R) (min R w.re)
  have ht_mem : t_cl ∈ Icc (-R) R := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have ht_cb : (t_cl : ℂ) ∈ closedBall (0 : ℂ) (R + 1) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have : |t_cl| ≤ R := abs_le.mpr ht_mem
    linarith
  have hdist_wt : dist w (t_cl : ℂ) < δ := by
    rw [dist_eq_norm]
    have hre_diff : |w.re - t_cl| ≤ r_vel := by
      dsimp only [t_cl]
      rcases le_total w.re (-R) with h1 | h1
      · have h2 : min R w.re = w.re := min_eq_right (by linarith)
        rw [h2, max_eq_left h1, abs_le]; constructor <;> linarith [abs_le.mp hw.1.le]
      · rcases le_total w.re R with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact hr_pos.le
        · rw [min_eq_left h2, max_eq_right (by linarith : -R ≤ R), abs_le]
          constructor <;> linarith [abs_le.mp hw.1.le]
    calc ‖w - (t_cl : ℂ)‖ ≤ |(w - (t_cl : ℂ)).re| + |(w - (t_cl : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |w.re - t_cl| + |w.im| := by simp
      _ < r_vel + r_vel := add_lt_add_of_le_of_lt hre_diff hw.2
      _ ≤ 2 * (δ / 3) := by linarith [min_le_right (1 / 2 : ℝ) (δ / 3)]
      _ < δ := by linarith
  have h1 := hδ w hw_cb (t_cl : ℂ) ht_cb hdist_wt
  have h2 := hn w hw_cb
  rw [dist_eq_norm] at h1 h2
  have hmin : c_vel ≤ ‖deriv (u_canon 0) (t_cl : ℂ)‖ := ht₀_min ht_mem
  have htri1 := norm_sub_norm_le (deriv (u_canon 0) (t_cl : ℂ)) (deriv (u_canon 0) w)
  rw [norm_sub_rev] at htri1
  have htri2 := norm_sub_norm_le (deriv (u_canon 0) w) (deriv (u_ext n 0) w)
  have hpos : 0 < ‖deriv (u_ext n 0) w‖ := by linarith
  exact norm_pos_iff.mp hpos

/-! ## 2. Analytic & Asymptotic Helpers -/

lemma eucCompC_on_deep_boundary_of_out {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {h_base H : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {J_peak : ℤ} {goNeg : Bool} {armLen splitIdx : ℕ}
    {v_J : ℝ × ℝ} {κ C_tr C_adj M_cut : ℝ} (hκ : 0 < κ)
    (hcons : IsConsistentSectionOrbit F k orb h_base e)
    (hoff : ∃ c_off : ℝ, ∀ t : ℤ, H t = h_base t + c_off)
    (hdJ : 0 < det2 (e J_peak) v_J)
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J (det2 (e J_peak) v_J) κ C_tr C_adj M_cut)
    (s : Fin (out.numBlocks + 1))
    (hm_large : Real.log 8 / (15 * κ) ≤ H (if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ))) :
    let u_s := if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ)
    let m_s := H u_s
    DifferentiableOn ℂ (fun t => eucCompC (deriv (out.u_arm u_s) t)) (ball (0 : ℂ) (Real.exp (4 * κ * m_s))) ∧
    (∀ x : ℝ, |x| < Real.exp (4 * κ * m_s) →
      (eucCompC (deriv (out.u_arm u_s) x)).1.im = 0 ∧ (eucCompC (deriv (out.u_arm u_s) x)).2.im = 0) ∧
    (∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * m_s)),
      Step3.det2C (eucCompC (deriv (out.u_arm u_s) t)) (deriv (out.u_arm u_s) t) = 1 ∧
      norm2C (eucCompC (deriv (out.u_arm u_s) t)) ≤ 4 * Real.exp m_s) := by
  intro u_s m_s
  have hbd := out.boundary_bounds s
  have hms_pos : 0 < m_s := lt_of_lt_of_le (div_pos (Real.log_pos (by norm_num)) (by positivity)) hm_large
  have hsub : ball (0 : ℂ) (Real.exp (4 * κ * m_s)) ⊆ ball (0 : ℂ) (Real.exp (8 * κ * m_s)) :=
    ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith))
  have hV_diff : DifferentiableOn ℂ (deriv (out.u_arm u_s)) (ball (0 : ℂ) (Real.exp (4 * κ * m_s))) :=
    (hbd.2.1.deriv isOpen_ball).mono hsub
  have hV_real : ∀ x : ℝ, |x| < Real.exp (4 * κ * m_s) →
      (deriv (out.u_arm u_s) (x : ℂ)).1.im = 0 ∧ (deriv (out.u_arm u_s) (x : ℂ)).2.im = 0 := fun x hx => by
    have hx_in : (x : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * m_s)) :=
      hsub (by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx)
    have hdC := (hbd.2.1.differentiableAt (isOpen_ball.mem_nhds hx_in)).hasDerivAt
    have hdR : HasDerivAt (fun r : ℝ => out.u_arm u_s (r : ℂ)) (deriv (out.u_arm u_s) (x : ℂ)) x := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
      have hcomp := hdC.comp_tendsto (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp))
      refine (hcomp.congr' (Eventually.of_forall fun h => by dsimp only [u_s]; simp [Complex.coe_smul])
        (Eventually.of_forall fun _ => rfl)).trans_isBigO ?_
      rw [Asymptotics.isBigO_iff]; exact ⟨1, Eventually.of_forall fun h => by simp [Complex.norm_real]⟩
    have him1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hdR)
    have him2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hdR)
    have hev_x : ∀ᶠ r in 𝓝 x, |r| < Real.exp (8 * κ * m_s) :=
      continuous_abs.continuousAt.eventually (Iio_mem_nhds (lt_of_lt_of_le hx (Real.exp_le_exp.mpr (by nlinarith))))
    exact ⟨(((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hev_x.mono fun r hr => (hbd.2.2.1 r hr).1)).unique him1).symm,
      (((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hev_x.mono fun r hr => (hbd.2.2.1 r hr).2)).unique him2).symm⟩
  have hV₀_lb : Real.exp (-m_s) ≤ norm2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J (det2 (e J_peak) v_J) u_s) :=
    norm2_centralVel_ge (fun t => (hcons.2 t).2.2.2.1)
      (fun t => by
        obtain ⟨c_off, hc⟩ := hoff
        have h1 := (hcons.2 t).2.2.2.2.2.1
        rwa [show h_base (t + 1) - h_base t = H (t + 1) - H t by rw [hc, hc]; ring] at h1)
      rfl hdJ.ne' u_s (hcons.2 u_s).2.2.2.2.1
  have hexp_18 : Real.exp (-15 * κ * m_s) ≤ 1 / 8 := by
    have h1 : Real.log 8 ≤ 15 * κ * m_s := by
      have hdiv := (div_le_iff₀ (show 0 < 15 * κ by positivity)).mp hm_large
      linarith
    rw [show (-15 * κ * m_s : ℝ) = -(15 * κ * m_s) by ring, Real.exp_neg,
      show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by simpa [Real.exp_log (by norm_num : (0 : ℝ) < 8)] using Real.exp_le_exp.mpr h1)
  have hclose : ∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * m_s)),
      norm2C (deriv (out.u_arm u_s) t - ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J (det2 (e J_peak) v_J) u_s)) ≤
        (1 / 8) * Real.exp (-m_s) := fun t ht => by
    calc norm2C (deriv (out.u_arm u_s) t - _)
        ≤ Real.exp (-m_s - 15 * κ * m_s) := hbd.2.2.2.2 t (ball_subset_closedBall ht)
      _ = Real.exp (-15 * κ * m_s) * Real.exp (-m_s) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 8) * Real.exp (-m_s) := mul_le_mul_of_nonneg_right hexp_18 (Real.exp_pos _).le
  have hres := eucCompC_deep_boundary_bounds (Real.exp_pos _) hV₀_lb hV_diff hV_real hclose
  exact ⟨hres.1, hres.2.1, fun t ht => ⟨(hres.2.2 t ht).2.1, (hres.2.2 t ht).2.2⟩⟩

lemma taylorRemZero_real_and_vanish {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {U : ℂ → ℂ} (hdiff : DifferentiableOn ℂ U (openBox R r))
    (hreal : ∀ x : ℝ, |x| < R + r → (U x).im = 0) (q : ℕ) :
    DifferentiableOn ℂ (taylorRemZero U q) (openBox R r) ∧
    (∀ x : ℝ, |x| < R + r → (taylorRemZero U q x).im = 0) ∧
    (∀ k ≤ q, iteratedDslope (taylorRemZero U q) k 0 = 0) := by
  have h0 : (0 : ℂ) ∈ openBox R r := zero_mem_openBox hR hr
  have hdiff_rem := differentiableOn_taylorRemZero (isOpen_openBox R r) h0 hdiff q
  have hball_sub : closedBall (0 : ℂ) (r / 2) ⊆ openBox R r := fun w hw => by
    have hle : ‖w‖ ≤ r / 2 := by simpa [mem_closedBall, dist_zero_right] using hw
    exact ⟨(Complex.abs_re_le_norm w).trans_lt (by linarith), (Complex.abs_im_le_norm w).trans_lt (by linarith)⟩
  have hcoeff_im : ∀ k : ℕ, (iteratedDslope U k 0).im = 0 := fun k => by
    simpa using iteratedDslope_real_im_zero (isOpen_openBox R r) (half_pos hr) hball_sub hdiff
      (fun x hx => hreal x (by linarith)) k 0 (by simp [(half_pos hr).le])
  refine ⟨hdiff_rem, fun x hx => ?_, fun k hk => ?_⟩
  · unfold taylorRemZero taylorPolyZero
    rw [Complex.sub_im, hreal x hx, Complex.im_sum]
    have hz : ∀ j ∈ Finset.range (q + 1), (iteratedDslope U j 0 * (x : ℂ) ^ j).im = 0 := fun j _ => by
      rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, hcoeff_im j]; ring
    rw [Finset.sum_eq_zero hz, sub_zero]
  · unfold taylorRemZero taylorPolyZero
    have hpoly_diff : DifferentiableOn ℂ (fun w => ∑ j ∈ Finset.range (q + 1), iteratedDslope U j 0 * w ^ j) (openBox R r) :=
      DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul (differentiableOn_id.pow j)
    rw [iteratedDslope_sub (isOpen_openBox R r) h0 hdiff hpoly_diff k 0]
    have hfin : (fun w => ∑ j ∈ Finset.range (q + 1), iteratedDslope U j 0 * w ^ j) =
        fun w => ∑ j : Fin (q + 1), iteratedDslope U j.val 0 * w ^ j.val :=
      funext fun w => (Fin.sum_univ_eq_sum_range (fun j => iteratedDslope U j 0 * w ^ j) (q + 1)).symm
    rw [hfin, iteratedDslope_poly_zero (fun j : Fin (q + 1) => iteratedDslope U j.val 0) ⟨k, Nat.lt_succ_of_le hk⟩, sub_self]

lemma taylorRemZero_sub_finset_sum {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {s : Finset ℕ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ j ∈ s, DifferentiableOn ℂ (f j) Ω) (hg : DifferentiableOn ℂ g Ω) (q : ℕ) (z : ℂ) :
    taylorRemZero (fun w => (∑ j ∈ s, f j w) - g w) q z =
      (∑ j ∈ s, taylorRemZero (f j) q z) - taylorRemZero g q z := by
  have hfs : DifferentiableOn ℂ (fun w => ∑ j ∈ s, f j w) Ω := DifferentiableOn.fun_sum hf
  unfold taylorRemZero taylorPolyZero
  simp_rw [iteratedDslope_sub hΩ h0 hfs hg, iteratedDslope_finset_sum hΩ h0 s f hf, sub_mul, Finset.sum_mul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  ring

lemma exp_four_d_eventually (C₀ C₁ C_B : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      C₀ + C₁ * (2 + x / 100 + C_B) ^ 2 * Real.exp (3 * (x / 100 + C_B)) ≤ Real.exp (4 * (x / 100)) := by
  have hlim : Tendsto (fun x : ℝ =>
      (C₀ + C₁ * (2 + x / 100 + C_B) ^ 2 * Real.exp (3 * (x / 100 + C_B))) / Real.exp (4 * (x / 100)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => C₀ * Real.exp (-(4 * (x / 100)))) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 100) tendsto_id)).const_mul C₀
      simp only [mul_zero] at h0
      exact h0.congr fun x => by simp only [Function.comp_apply, id_eq]; congr 2; ring
    have h2 : Tendsto (fun d : ℝ => (2 + d + C_B) ^ 2 * Real.exp (-d)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hshift := hsq.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := 2 + C_B)))
      have hmul := hshift.const_mul (Real.exp (2 + C_B))
      simp only [mul_zero] at hmul
      refine hmul.congr fun d => ?_
      simp only [Function.comp_apply, id_eq]
      have hexp : Real.exp (2 + C_B) * Real.exp (-(d + (2 + C_B))) = Real.exp (-d) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq' : (d + (2 + C_B)) ^ 2 = (2 + d + C_B) ^ 2 := by ring
      rw [hsq', mul_left_comm, hexp]
    have h2' : Tendsto (fun x : ℝ => (C₁ * Real.exp (3 * C_B)) * ((2 + x / 100 + C_B) ^ 2 * Real.exp (-(x / 100))))
        atTop (𝓝 0) := by
      simpa using (h2.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 100))).const_mul (C₁ * Real.exp (3 * C_B))
    have hadd := h1.add h2'; simp only [add_zero] at hadd
    refine hadd.congr fun x => ?_
    rw [add_div, div_eq_mul_inv C₀, div_eq_mul_inv _ (Real.exp (4 * (x / 100))), ← Real.exp_neg]
    congr 1
    rw [show 3 * (x / 100 + C_B) = 3 * C_B + 3 * (x / 100) by ring, Real.exp_add]
    have hexp : Real.exp (3 * (x / 100)) * Real.exp (-(4 * (x / 100))) = Real.exp (-(x / 100)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination C₁ * (2 + x / 100 + C_B) ^ 2 * Real.exp (3 * C_B) * hexp.symm
  filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one)] with x hx
  exact ((div_lt_one (Real.exp_pos _)).mp hx).le

lemma tailErr_tendsto_zero {C_tail α R_fac : ℝ} (hα : 0 < α) {M_seq : ℕ → ℝ}
    (hM_top : Tendsto M_seq atTop atTop) :
    Tendsto (fun L : ℕ => 4 * C_tail * (2 + M_seq L) ^ 2 * R_fac * Real.exp (-α * M_seq L)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (2 + u) ^ 2 * Real.exp (-α * u)) atTop (𝓝 0) := by
    have hsq := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hcomp := hsq.comp (Tendsto.const_mul_atTop hα (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hscale := hcomp.const_mul (Real.exp (2 * α) / α ^ 2)
    simp only [mul_zero] at hscale
    refine hscale.congr fun u => ?_
    simp only [Function.comp_apply, id_eq]
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
    have hexp : Real.exp (2 * α) * Real.exp (-(α * (u + 2))) = Real.exp (-α * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have halg : Real.exp (2 * α) / α ^ 2 * ((α * (u + 2)) ^ 2 * Real.exp (-(α * (u + 2)))) =
        (2 + u) ^ 2 * (Real.exp (2 * α) * Real.exp (-(α * (u + 2)))) := by
      field_simp [hα2]; ring
    rw [halg, hexp]
  have h2 := (h1.comp hM_top).const_mul (4 * C_tail * R_fac)
  simp only [mul_zero] at h2
  exact h2.congr fun L => by simp only [Function.comp_apply]; ring

end

end SmallParameterStandardMap.R22.Step6
