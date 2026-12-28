module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b1a2_DeepArmShearChain

@[expose] public section

/-!
# R22 Step 6a2b1b1: Moving-Frame Shear Cocycle & Cutoff Splitting Helpers (`R22` L111–115)

Provides the clean algebraic and analytic building blocks for `Step6a2b1b2_AnchorOuterShear`:
1. `clm2C_left_cancel_of_det_one`: left-cancellation for `SL₂(ℂ)` continuous linear maps on `ℂ × ℂ`.
2. `fderiv_block_eq_comp_outStep` & `block_shear_eq_neg_sum_outStep`: identifies the `fderiv` and
   moving-frame shear of any deep-block transfer `Φ_seq` with the composition of one-step outward
   maps `outStep j` and negated sum `-∑ j ∈ Ico k_dst k_src, U_step j`.
3. `block_map_agrees_with_u_arm_all`: extends `block_map_agrees_with_u_arm` to every intermediate
   integer date `i ∈ [min u_r u_next, max u_r u_next]`.
4. `anchor_curveShearSeries_analytic_summable`: summability and global real-analyticity of
   `curveShearSeries` from `RegularProfilesProp`.
5. `exists_split_boundary_at_height`: locates the deepest block boundary `s_L ∈ [s_a, Fin.last]`
   above an arbitrary height cutoff `M_L`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. `SL₂(ℂ)` Left Cancellation & Block-vs-Step `fderiv` Cocycle -/

/-- If `L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)` has unit complex determinant `det2C (L (1, 0)) (L (0, 1)) = 1`,
then `L` is injective, hence left-cancellative on compositions. -/
lemma clm2C_left_cancel_of_det_one {L A B : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hdet : Step3.det2C (L (1, 0)) (L (0, 1)) = 1) (heq : L.comp A = L.comp B) : A = B := by
  have hinj : ∀ v : ℂ × ℂ, L v = (0, 0) → v = (0, 0) := fun v hv => by
    have hv_exp : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      have : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul]
    rw [hv_exp] at hv
    have h1 : v.1 = 0 := by
      have h := congrArg (fun w => Step3.det2C w (L (0, 1))) hv
      unfold Step3.det2C at h hdet
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_mul, sub_self] at h
      linear_combination h - v.1 * hdet
    have h2 : v.2 = 0 := by
      have h := congrArg (fun w => Step3.det2C (L (1, 0)) w) hv
      unfold Step3.det2C at h hdet
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, sub_self] at h
      linear_combination h - v.2 * hdet
    exact Prod.ext h1 h2
  apply ContinuousLinearMap.ext; intro v
  have h0 : L (A v - B v) = (0, 0) := by
    rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, heq, sub_self]; rfl
  exact sub_eq_zero.mp (hinj _ h0)

/-- Agreement of a block transfer chain `Φ` with `u_arm` at EVERY intermediate integer date
`i ∈ [min u_r u_next, max u_r u_next]`. -/
lemma block_map_agrees_with_u_arm_all {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {u_r u_next : ℤ} {R rad : ℝ} (hR : 0 < R)
    {u_arm : ℤ → ℂ → ℂ × ℂ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ}
    (hstep_inj : ∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next →
      ∃ r₂ > 0, ∀ ζ₁ ζ₂ : ℂ × ℂ, ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < r₂ ^ 2 →
        ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < r₂ ^ 2 →
        centeredSectionLiftStep F k (orb i) ζ₁ = centeredSectionLiftStep F k (orb i) ζ₂ → ζ₁ = ζ₂)
    (hΦ_id : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → Φ u_r ζ = ζ)
    (hΦ_diff : ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
      DifferentiableOn ℂ (Φ i) { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (hΦ_0 : ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), Φ i (0, 0) = (0, 0))
    (hΦ_step : ∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 →
      Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ))
    (hu_diff : ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), DifferentiableOn ℂ (u_arm i) (ball (0 : ℂ) R))
    (hu_0 : ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), u_arm i 0 = (0, 0))
    (hu_in : ∀ t ∈ ball (0 : ℂ) R, ‖(u_arm u_r t).1‖ ^ 2 + ‖(u_arm u_r t).2‖ ^ 2 < rad ^ 2)
    (hu_step : ∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ t ∈ ball (0 : ℂ) R,
      u_arm (i + 1) t = centeredSectionLiftStep F k (orb i) (u_arm i t)) :
    ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), ∀ t ∈ ball (0 : ℂ) R, Φ i (u_arm u_r t) = u_arm i t := by
  intro i hi
  have hi_cc := Finset.mem_Icc.mp hi
  have hsub : Finset.Icc (min u_r i) (max u_r i) ⊆ Finset.Icc (min u_r u_next) (max u_r u_next) := by
    intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  exact block_map_agrees_with_u_arm hR rfl rfl
    (fun j h1 h2 => hstep_inj j (by omega) (by omega)) hΦ_id
    (fun j hj => hΦ_diff j (hsub hj)) (fun j hj => hΦ_0 j (hsub hj))
    (fun j h1 h2 => hΦ_step j (by omega) (by omega))
    (fun j hj => hu_diff j (hsub hj)) (fun j hj => hu_0 j (hsub hj)) hu_in
    (fun j h1 h2 => hu_step j (by omega) (by omega))

/-- **Block-vs-step derivative cocycle identity:** on any deep block from inward index `k_src` to
`k_dst` (`k_dst ≤ k_src`), `fderiv ℂ (Φ u_next) (u_ext k_src w)` equals the step-by-step
composition `blockCompCLM` of `fderiv ℂ (outStep j) (u_ext (j + 1) w)` for `j ∈ [k_dst, k_src)`. -/
lemma fderiv_block_eq_comp_outStep {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {o_ext : ℤ} {inwardFwd : Bool} {k_dst k_src : ℕ} (hk : k_dst ≤ k_src)
    {rad : ℝ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {u_ext : ℕ → ℂ → ℂ × ℂ} {outStep : ℕ → ℂ × ℂ → ℂ × ℂ} {w : ℂ}
    (hgerm : ∀ i : ℤ, ∃ germFwd : ℂ × ℂ → ℂ × ℂ,
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb i) ζ) ∧
      (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1))
    (hΦ_id : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → Φ (inwardDate o_ext inwardFwd k_src) ζ = ζ)
    (hΦ_diff : ∀ i ∈ Finset.Icc (min (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst))
        (max (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst)),
      DifferentiableOn ℂ (Φ i) { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (hΦ_step : ∀ i : ℤ, min (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst) ≤ i →
      i < max (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst) →
      ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 →
        ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ))
    (hu_in : ‖(u_ext k_src w).1‖ ^ 2 + ‖(u_ext k_src w).2‖ ^ 2 < rad ^ 2)
    (hΦ_eq : ∀ j, k_dst ≤ j → j ≤ k_src → Φ (inwardDate o_ext inwardFwd j) (u_ext k_src w) = u_ext j w)
    (hout : ∀ j, k_dst ≤ j → j < k_src →
      outStep j (u_ext (j + 1) w) = u_ext j w ∧
      DifferentiableAt ℂ (outStep j) (u_ext (j + 1) w) ∧
      (∀ᶠ ζ in 𝓝 (u_ext (j + 1) w),
        if inwardFwd then
          centeredSectionLiftStep F k (orb (inwardDate o_ext true j)) (outStep j ζ) = ζ
        else
          outStep j ζ = centeredSectionLiftStep F k (orb (inwardDate o_ext false (j + 1))) ζ)) :
    fderiv ℂ (Φ (inwardDate o_ext inwardFwd k_dst)) (u_ext k_src w) =
      blockCompCLM (fun s => fderiv ℂ (outStep (k_src - 1 - s)) (u_ext (k_src - s) w)) (k_src - k_dst) := by
  set U_disk : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
  have hU_open : IsOpen U_disk :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  set ζ₀ := u_ext k_src w
  have hζ₀_nhds : U_disk ∈ 𝓝 ζ₀ := hU_open.mem_nhds hu_in
  have hind : ∀ s : ℕ, s ≤ k_src - k_dst →
      fderiv ℂ (Φ (inwardDate o_ext inwardFwd (k_src - s))) ζ₀ =
        blockCompCLM (fun r => fderiv ℂ (outStep (k_src - 1 - r)) (u_ext (k_src - r) w)) s := by
    intro s; induction s with
    | zero =>
      intro _; simp only [Nat.sub_zero, blockCompCLM]
      have hev : Φ (inwardDate o_ext inwardFwd k_src) =ᶠ[𝓝 ζ₀] id :=
        Filter.eventually_of_mem hζ₀_nhds hΦ_id
      rw [hev.fderiv_eq, fderiv_id]
    | succ s ih =>
      intro hs
      set j := k_src - 1 - s
      have hj_lo : k_dst ≤ j := by omega
      have hj_hi : j < k_src := by omega
      have hj1 : j + 1 = k_src - s := by omega
      have hj0 : j = k_src - (s + 1) := by omega
      have hih := ih (by omega)
      rw [blockCompCLM, ← hih, ← hj0]
      obtain ⟨hout_val, hout_da, hout_ev⟩ := hout j hj_lo hj_hi
      rw [hj1] at hout_val hout_da hout_ev
      have hmem_Icc : ∀ m, k_dst ≤ m → m ≤ k_src →
          inwardDate o_ext inwardFwd m ∈
            Finset.Icc (min (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst))
              (max (inwardDate o_ext inwardFwd k_src) (inwardDate o_ext inwardFwd k_dst)) := fun m hm1 hm2 => by
        rw [Finset.mem_Icc]; cases inwardFwd <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega
      rcases Bool.eq_false_or_eq_true inwardFwd with hf | hf
      · subst hf
        set i := inwardDate o_ext true j
        have hi1 : i + 1 = inwardDate o_ext true (k_src - s) := by dsimp [i, inwardDate]; omega
        have hi_lt : min (inwardDate o_ext true k_src) (inwardDate o_ext true k_dst) ≤ i ∧
            i < max (inwardDate o_ext true k_src) (inwardDate o_ext true k_dst) := by
          dsimp [i, inwardDate]; omega
        obtain ⟨gF, hgF_d, hgF_eq, hgF_det⟩ := hgerm i
        set U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 }
        have hUr_open : IsOpen U_r :=
          isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
            ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
        have hΦi_in : Φ i ζ₀ ∈ U_r := (hΦ_step i hi_lt.1 hi_lt.2 ζ₀ hu_in).1
        have hΦi_eq_j : Φ i ζ₀ = u_ext j w := hΦ_eq j hj_lo hj_hi.le
        have hΦi1_eq : Φ (i + 1) ζ₀ = u_ext (k_src - s) w := by rw [hi1]; exact hΦ_eq (k_src - s) (by omega) (by omega)
        have hF_da : DifferentiableAt ℂ (centeredSectionLiftStep F k (orb i)) (u_ext j w) := by
          have hda := hgF_d.differentiableAt (hUr_open.mem_nhds (hΦi_eq_j ▸ hΦi_in))
          exact hda.congr_of_eventuallyEq (Filter.eventually_of_mem (hUr_open.mem_nhds (hΦi_eq_j ▸ hΦi_in)) fun ζ hζ => (hgF_eq ζ hζ).symm)
        have hF_det : Step3.det2C (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (u_ext j w) (1, 0))
            (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (u_ext j w) (0, 1)) = 1 := by
          have hev_F : centeredSectionLiftStep F k (orb i) =ᶠ[𝓝 (u_ext j w)] gF :=
            Filter.eventually_of_mem (hUr_open.mem_nhds (hΦi_eq_j ▸ hΦi_in)) fun ζ hζ => (hgF_eq ζ hζ).symm
          have h1 := hgF_det (u_ext j w) (hΦi_eq_j ▸ hΦi_in)
          unfold cJacDet at h1; unfold Step3.det2C; rw [hev_F.fderiv_eq]; linear_combination h1
        have hΦi_da : DifferentiableAt ℂ (Φ i) ζ₀ := (hΦ_diff i (hmem_Icc j hj_lo hj_hi.le)).differentiableAt hζ₀_nhds
        have hcomp1 : (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (u_ext j w)).comp (fderiv ℂ (Φ i) ζ₀) =
            fderiv ℂ (Φ (i + 1)) ζ₀ := by
          have hfd := (hΦi_eq_j ▸ hF_da.hasFDerivAt).comp ζ₀ hΦi_da.hasFDerivAt
          have hev : (fun ζ => centeredSectionLiftStep F k (orb i) (Φ i ζ)) =ᶠ[𝓝 ζ₀] Φ (i + 1) :=
            Filter.eventually_of_mem hζ₀_nhds fun ζ hζ => (hΦ_step i hi_lt.1 hi_lt.2 ζ hζ).2.symm
          have := (hfd.congr_of_eventuallyEq hev.symm).fderiv.symm
          rwa [hΦi_eq_j] at this
        have hcomp2 : (fderiv ℂ (centeredSectionLiftStep F k (orb i)) (u_ext j w)).comp
            (fderiv ℂ (outStep j) (u_ext (k_src - s) w)) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
          have hfd := (hout_val ▸ hF_da.hasFDerivAt).comp (u_ext (k_src - s) w) hout_da.hasFDerivAt
          have hev : (fun ζ => centeredSectionLiftStep F k (orb i) (outStep j ζ)) =ᶠ[𝓝 (u_ext (k_src - s) w)] id := by
            filter_upwards [hout_ev] with ζ hζ; simpa only [↓reduceIte, id_eq] using hζ
          have := (hfd.congr_of_eventuallyEq hev.symm).fderiv.symm
          rw [fderiv_id, hout_val] at this; exact this
        refine clm2C_left_cancel_of_det_one hF_det ?_
        rw [← ContinuousLinearMap.comp_assoc, hcomp2, ContinuousLinearMap.id_comp, hcomp1, hi1]
      · subst hf
        set i := inwardDate o_ext false (k_src - s)
        have hi1 : i + 1 = inwardDate o_ext false j := by dsimp [i, inwardDate]; omega
        have hi_lt : min (inwardDate o_ext false k_src) (inwardDate o_ext false k_dst) ≤ i ∧
            i < max (inwardDate o_ext false k_src) (inwardDate o_ext false k_dst) := by
          dsimp [i, inwardDate]; omega
        have hΦi_eq : Φ i ζ₀ = u_ext (k_src - s) w := hΦ_eq (k_src - s) (by omega) (by omega)
        have hΦi_da : DifferentiableAt ℂ (Φ i) ζ₀ := (hΦ_diff i (hmem_Icc (k_src - s) (by omega) (by omega))).differentiableAt hζ₀_nhds
        have hev_step : Φ (i + 1) =ᶠ[𝓝 ζ₀] fun ζ => outStep j (Φ i ζ) := by
          have hcont : ContinuousAt (Φ i) ζ₀ := hΦi_da.continuousAt
          have hout_ev' : ∀ᶠ η in 𝓝 (Φ i ζ₀), outStep j η = centeredSectionLiftStep F k (orb i) η := by
            rw [hΦi_eq]
            filter_upwards [hout_ev] with η hη
            simp only [Bool.false_eq_true, ↓reduceIte] at hη; exact hη
          filter_upwards [hζ₀_nhds, hcont.eventually hout_ev'] with ζ hζ hη
          rw [(hΦ_step i hi_lt.1 hi_lt.2 ζ hζ).2, hη]
        have hfd := (hΦi_eq ▸ hout_da.hasFDerivAt).comp ζ₀ hΦi_da.hasFDerivAt
        have := (hfd.congr_of_eventuallyEq hev_step).fderiv
        rw [← hi1, this, hΦi_eq]
  have h := hind (k_src - k_dst) le_rfl
  rwa [Nat.sub_sub_self hk] at h

/-- **Block shear = negated sum of one-step inward shears:** immediate consequence of
`fderiv_block_eq_comp_outStep` and `IsFrameShearC` uniqueness. -/
lemma block_shear_eq_neg_sum_outStep {k_dst k_src : ℕ} (hk : k_dst ≤ k_src)
    {L_blk : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {L_step : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    {D V : ℕ → ℂ × ℂ} {U_blk : ℂ} {U_step : ℕ → ℂ}
    (hL : L_blk = blockCompCLM (fun s => L_step (k_src - 1 - s)) (k_src - k_dst))
    (hdet_dst : Step3.det2C (D k_dst) (V k_dst) = 1)
    (hsh_blk : IsFrameShearC L_blk (D k_src) (V k_src) (D k_dst) (V k_dst) U_blk)
    (hsh_step : ∀ j, k_dst ≤ j → j < k_src → IsFrameShearC (L_step j) (D (j + 1)) (V (j + 1)) (D j) (V j) (-U_step j)) :
    U_blk = -∑ j ∈ Finset.Ico k_dst k_src, U_step j := by
  have hind : ∀ s, s ≤ k_src - k_dst →
      IsFrameShearC (blockCompCLM (fun r => L_step (k_src - 1 - r)) s) (D k_src) (V k_src)
        (D (k_src - s)) (V (k_src - s)) (∑ r ∈ Finset.range s, (-U_step (k_src - 1 - r))) := by
    intro s; induction s with
    | zero => intro _; simp [blockCompCLM, IsFrameShearC]
    | succ s ih =>
      intro hs
      rw [blockCompCLM, Finset.sum_range_succ]
      have h1 := ih (by omega)
      have hstep := hsh_step (k_src - 1 - s) (by omega) (by omega)
      rw [show k_src - 1 - s + 1 = k_src - s by omega] at hstep
      have h2 := h1.comp hstep
      have hidx : k_src - 1 - s = k_src - (s + 1) := by omega
      rwa [hidx] at h2 ⊢
  have hcomp := hind (k_src - k_dst) le_rfl
  rw [Nat.sub_sub_self hk, ← hL] at hcomp
  have hU_eq : U_blk = ∑ r ∈ Finset.range (k_src - k_dst), (-U_step (k_src - 1 - r)) := by
    have h1 := congrArg (fun w => Step3.det2C (D k_dst) w) (hsh_blk.2.symm.trans hcomp.2)
    have hdet_self : Step3.det2C (D k_dst) (D k_dst) = 0 := by unfold Step3.det2C; ring
    have hdet_add : ∀ c : ℂ, Step3.det2C (D k_dst) (D k_dst + c • V k_dst) = c := fun c => by
      unfold Step3.det2C at hdet_dst ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination c * hdet_dst
    rwa [hdet_add, hdet_add] at h1
  rw [hU_eq, Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_nbij' (fun r => k_src - 1 - r) (fun j => k_src - 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
  · intro r hr; rw [Finset.mem_range] at hr; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; omega
  · intro _ _; rfl

/-! ## 2. `curveShearSeries` Analyticity & Cutoff Boundary Splitting -/

/-- Global real-analyticity and termwise summability of `curveShearSeries` for any `ExteriorArmSeq`. -/
lemma anchor_curveShearSeries_analytic_summable {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} (hR23 : RegularProfilesProp)
    (EA : ExteriorArmSeq F) (hA_pos : 0 < EA.A) :
    (∀ t : ℝ, Summable (fun j : ℕ =>
      curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j t -
        tay4 (curveShearStep (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon j) t)) ∧
    AnalyticOnNhd ℝ (curveShearSeries (inwardFrame EA.S.s₀ EA.S.inwardFwd) EA.C_canon) univ := by
  set B := inwardFrame EA.S.s₀ EA.S.inwardFwd
  set z_lift := if EA.S.inwardFwd then (EA.S.q₀, EA.S.p₀) else matApp reversalFrame (EA.S.q₀, EA.S.p₀)
  have hB_det : B.det ≠ 0 := inwardFrame_det_ne_zero EA.S.hs₀ EA.S.inwardFwd
  obtain ⟨⟨C₀, hC₀_sum, hC₀_ana⟩, hC_uniq, _, _⟩ :=
    (hR23.1 EA.d EA.A B hA_pos hB_det).1 (EA.i_sched, radianLiftProj z_lift) z_lift EA.E_ang EA.Y_ang EA.χ
      rfl EA.hreg EA.hbr
  have hC_eq : ∀ i, EA.C_canon.Γ i = C₀.Γ i := fun i => funext (hC_uniq EA.C_canon C₀ i)
  have hstep_eq : ∀ i, curveShearStep B EA.C_canon i = curveShearStep B C₀ i := fun i =>
    funext fun s => by simp only [curveShearStep, curveCompSeq, hC_eq]
  have hser_eq : curveShearSeries B EA.C_canon = curveShearSeries B C₀ :=
    funext fun s => by simp only [curveShearSeries, hstep_eq]
  exact ⟨fun t => by
    change Summable (fun j => curveShearStep B EA.C_canon j t - tay4 (curveShearStep B EA.C_canon j) t)
    simp only [hstep_eq]; exact (hC₀_sum t).2,
    by change AnalyticOnNhd ℝ (curveShearSeries B EA.C_canon) univ; rwa [hser_eq]⟩

/-- Given a `DeepArmMotionOutput` with `H (u s_a) ≥ M_L` and `M_L ≥ M_half`, locates the deepest
boundary `s_L ∈ [s_a, Fin.last]` with `H (u s_L) ≥ M_L`, obeying `H (u s_L) ≤ max M_cut (2 * M_L)`. -/
lemma exists_split_boundary_at_height {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {J_peak : ℤ} {goNeg : Bool} {armLen splitIdx : ℕ} {v_J : ℝ × ℝ} {d_J κ C_tr C_adj M_cut : ℝ}
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J d_J κ C_tr C_adj M_cut)
    (s_a : Fin (out.numBlocks + 1)) {M_L : ℝ}
    (hhalf : ∀ m : ℝ, M_L ≤ m → m / 2 ≤ m - 2 - C_adj * Real.log (2 + m))
    (hsa_ge : M_L ≤ H (if goNeg then J_peak - (out.idx s_a : ℤ) else J_peak + (out.idx s_a : ℤ)))
    (hlast_le : H (if goNeg then J_peak - (out.idx (Fin.last out.numBlocks) : ℤ)
      else J_peak + (out.idx (Fin.last out.numBlocks) : ℤ)) ≤ M_cut) :
    ∃ s_L : Fin (out.numBlocks + 1),
      s_a.val ≤ s_L.val ∧
      M_L ≤ H (if goNeg then J_peak - (out.idx s_L : ℤ) else J_peak + (out.idx s_L : ℤ)) ∧
      H (if goNeg then J_peak - (out.idx s_L : ℤ) else J_peak + (out.idx s_L : ℤ)) ≤ max M_cut (2 * M_L) := by
  let u (s : Fin (out.numBlocks + 1)) : ℤ := if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ)
  let S : Finset (Fin (out.numBlocks + 1)) := Finset.univ.filter fun s => M_L ≤ H (u s)
  have hSne : S.Nonempty := ⟨s_a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa_ge⟩⟩
  let s_L := S.max' hSne
  have hsL_ge : M_L ≤ H (u s_L) := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hsa_le : s_a.val ≤ s_L.val := Finset.le_max' S s_a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa_ge⟩)
  refine ⟨s_L, hsa_le, hsL_ge, ?_⟩
  by_cases hlast : s_L.val = out.numBlocks
  · have heq : s_L = Fin.last out.numBlocks := Fin.ext hlast
    rw [heq]; exact hlast_le.trans (le_max_left _ _)
  · let br : Fin out.numBlocks := ⟨s_L.val, by omega⟩
    have hbr_cast : br.castSucc = s_L := Fin.ext rfl
    have hsucc_lt : H (u br.succ) < M_L := by
      by_contra hge; push Not at hge
      have hmem : br.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle : br.succ ≤ s_L := Finset.le_max' S br.succ hmem
      have : s_L.val + 1 ≤ s_L.val := hle
      omega
    have hdrop := (out.boundary_drop br).1
    rw [hbr_cast] at hdrop
    have hh := hhalf (H (u s_L)) hsL_ge
    exact (by linarith : H (u s_L) ≤ 2 * M_L).trans (le_max_right _ _)

end

end SmallParameterStandardMap.R22.Step6
