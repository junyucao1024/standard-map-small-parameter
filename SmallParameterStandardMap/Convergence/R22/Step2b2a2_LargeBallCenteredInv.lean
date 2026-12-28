module

public import SmallParameterStandardMap.Convergence.R22.Step2b2a1_LimitingStepConj

@[expose] public section

/-!
# R22 Step 2b2a2: Polydisk Cauchy Bounds & Large-Ball Holomorphic Inverse (`R22` L99)

Proves `polydisk_fderiv_norm_le` and `exists_largeBall_centeredInv` via polydisk Cauchy
estimates, Banach contraction on `g_lim ∘ f_n`, and direct `HasFDerivAt` differentiation.
-/

namespace SmallParameterStandardMap.R22.Step2b2

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical ENNReal NNReal

noncomputable section

/-! ## 2. Large-Ball Holomorphic Inverse via Polydisk Cauchy + Banach Contraction -/

/-- Complex `2 × 2` Jacobian determinant of `f : ℂ × ℂ → ℂ × ℂ` at `ζ`. -/
def cJacDet (f : ℂ × ℂ → ℂ × ℂ) (ζ : ℂ × ℂ) : ℂ :=
  (fderiv ℂ f ζ (1, 0)).1 * (fderiv ℂ f ζ (0, 1)).2 -
    (fderiv ℂ f ζ (0, 1)).1 * (fderiv ℂ f ζ (1, 0)).2

/-- Polydisk Cauchy first-derivative bound on `ℂ × ℂ`: if `h` is holomorphic on `ball 0 (R + 1)`
and `‖h ζ‖ ≤ ε` on `closedBall 0 (R + 1)` (max norm), then `‖fderiv ℂ h ζ‖ ≤ 4 * ε` on
`closedBall 0 R`. -/
lemma polydisk_fderiv_norm_le {h : ℂ × ℂ → ℂ × ℂ} {R ε : ℝ} (_hR : 0 < R) (hε : 0 ≤ ε)
    (hdiff : DifferentiableOn ℂ h (ball ((0 : ℂ), (0 : ℂ)) (R + 1)))
    (hbd : ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R + 1), ‖h ζ‖ ≤ ε)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R) :
    ‖fderiv ℂ h ζ‖ ≤ 4 * ε := by
  have hζ_le : ‖ζ.1‖ ≤ R ∧ ‖ζ.2‖ ≤ R := by
    rw [mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right] at hζ
    exact max_le_iff.mp hζ
  have hζ_in : ζ ∈ ball ((0 : ℂ), (0 : ℂ)) (R + 1) := by
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt (by linarith) (by linarith)
  have hda : DifferentiableAt ℂ h ζ := hdiff.differentiableAt (isOpen_ball.mem_nhds hζ_in)
  have hpart : ∀ (dir : ℂ × ℂ), ‖dir‖ = 1 → ‖fderiv ℂ h ζ dir‖ ≤ 2 * ε := fun dir hdir => by
    have hdir_le : ‖dir.1‖ ≤ 1 ∧ ‖dir.2‖ ≤ 1 := by
      rw [Prod.norm_def] at hdir; exact max_le_iff.mp hdir.le
    let φ : ℂ → ℂ × ℂ := fun w => h (ζ.1 + w * dir.1, ζ.2 + w * dir.2)
    have hφ_sub : ∀ w ∈ ball (0 : ℂ) 1, (ζ.1 + w * dir.1, ζ.2 + w * dir.2) ∈ ball ((0 : ℂ), (0 : ℂ)) (R + 1) :=
      fun w hw => by
        rw [mem_ball, dist_zero_right] at hw
        rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
        refine max_lt ?_ ?_
        · calc ‖ζ.1 + w * dir.1‖ ≤ ‖ζ.1‖ + ‖w‖ * ‖dir.1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
            _ ≤ R + ‖w‖ * 1 := add_le_add hζ_le.1 (mul_le_mul_of_nonneg_left hdir_le.1 (norm_nonneg w))
            _ < R + 1 := by linarith
        · calc ‖ζ.2 + w * dir.2‖ ≤ ‖ζ.2‖ + ‖w‖ * ‖dir.2‖ := (norm_add_le _ _).trans (by rw [norm_mul])
            _ ≤ R + ‖w‖ * 1 := add_le_add hζ_le.2 (mul_le_mul_of_nonneg_left hdir_le.2 (norm_nonneg w))
            _ < R + 1 := by linarith
    have hφ_cb : ∀ w ∈ closedBall (0 : ℂ) (1 / 2), (ζ.1 + w * dir.1, ζ.2 + w * dir.2) ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R + 1) :=
      fun w hw => by
        rw [mem_closedBall, dist_zero_right] at hw
        rw [mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right]
        refine max_le ?_ ?_
        · calc ‖ζ.1 + w * dir.1‖ ≤ ‖ζ.1‖ + ‖w‖ * ‖dir.1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
            _ ≤ R + (1 / 2) * 1 := add_le_add hζ_le.1 (mul_le_mul hw hdir_le.1 (norm_nonneg _) (by norm_num))
            _ ≤ R + 1 := by linarith
        · calc ‖ζ.2 + w * dir.2‖ ≤ ‖ζ.2‖ + ‖w‖ * ‖dir.2‖ := (norm_add_le _ _).trans (by rw [norm_mul])
            _ ≤ R + (1 / 2) * 1 := add_le_add hζ_le.2 (mul_le_mul hw hdir_le.2 (norm_nonneg _) (by norm_num))
            _ ≤ R + 1 := by linarith
    have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) :=
      hdiff.comp (((differentiable_const ζ.1).add (differentiable_id.mul_const dir.1)).prodMk
        ((differentiable_const ζ.2).add (differentiable_id.mul_const dir.2))).differentiableOn hφ_sub
    have hlin : HasDerivAt (fun w : ℂ => (ζ.1 + w * dir.1, ζ.2 + w * dir.2)) dir 0 := by
      have h1 : HasDerivAt (fun w : ℂ => ζ.1 + w * dir.1) dir.1 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const dir.1).const_add ζ.1
      have h2 : HasDerivAt (fun w : ℂ => ζ.2 + w * dir.2) dir.2 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const dir.2).const_add ζ.2
      exact h1.prodMk h2
    have h0eq : (ζ.1 + (0 : ℂ) * dir.1, ζ.2 + (0 : ℂ) * dir.2) = ζ := by ext <;> simp
    have hφ_d0 : HasDerivAt φ (fderiv ℂ h ζ dir) 0 := by
      have := (h0eq.symm ▸ hda.hasFDerivAt).comp_hasDerivAt 0 hlin
      simpa only [Function.comp_def, h0eq] using this
    have hc1 : ‖(fderiv ℂ h ζ dir).1‖ ≤ 2 * ε := by
      have hd1 : deriv (fun w => (φ w).1) 0 = (fderiv ℂ h ζ dir).1 :=
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hφ_d0).deriv
      have hb := norm_deriv_le_of_closedBall (Ω := ball 0 1) isOpen_ball (R₁ := 0) (R₂ := 1 / 2)
        (B := ε) le_rfl (by norm_num) hε (closedBall_subset_ball (by norm_num))
        (differentiable_fst.comp_differentiableOn hφ_diff)
        (fun w hw => (le_max_left _ _).trans ((Prod.norm_def (φ w)).symm ▸ hbd _ (hφ_cb w hw)))
        (0 : ℂ) (mem_closedBall_self le_rfl)
      change ‖deriv (fun w => (φ w).1) 0‖ ≤ ε / (1 / 2 - 0) at hb
      rw [hd1] at hb; linarith [show ε / (1 / 2 - 0) = 2 * ε by ring]
    have hc2 : ‖(fderiv ℂ h ζ dir).2‖ ≤ 2 * ε := by
      have hd2 : deriv (fun w => (φ w).2) 0 = (fderiv ℂ h ζ dir).2 :=
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hφ_d0).deriv
      have hb := norm_deriv_le_of_closedBall (Ω := ball 0 1) isOpen_ball (R₁ := 0) (R₂ := 1 / 2)
        (B := ε) le_rfl (by norm_num) hε (closedBall_subset_ball (by norm_num))
        (differentiable_snd.comp_differentiableOn hφ_diff)
        (fun w hw => (le_max_right _ _).trans ((Prod.norm_def (φ w)).symm ▸ hbd _ (hφ_cb w hw)))
        (0 : ℂ) (mem_closedBall_self le_rfl)
      change ‖deriv (fun w => (φ w).2) 0‖ ≤ ε / (1 / 2 - 0) at hb
      rw [hd2] at hb; linarith [show ε / (1 / 2 - 0) = 2 * ε by ring]
    rw [Prod.norm_def]; exact max_le hc1 hc2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  have hv1 : ‖v.1‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hv2 : ‖v.2‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  calc ‖v.1 • fderiv ℂ h ζ (1, 0) + v.2 • fderiv ℂ h ζ (0, 1)‖
      ≤ ‖v.1‖ * ‖fderiv ℂ h ζ (1, 0)‖ + ‖v.2‖ * ‖fderiv ℂ h ζ (0, 1)‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
    _ ≤ ‖v‖ * (2 * ε) + ‖v‖ * (2 * ε) :=
        add_le_add (mul_le_mul hv1 (hpart (1, 0) (by simp [Prod.norm_def])) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hv2 (hpart (0, 1) (by simp [Prod.norm_def])) (norm_nonneg _) (norm_nonneg _))
    _ = 4 * ε * ‖v‖ := by ring

/-- Invertibility of `L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)` when `‖L - id‖ ≤ 1 / 4`. -/
private lemma exists_left_inv_of_near_id {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hL : ‖L - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ 1 / 4) :
    ∃ M : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), M.comp L = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  let a := (L (1, 0)).1; let b := (L (0, 1)).1
  let c := (L (1, 0)).2; let d := (L (0, 1)).2
  have h10 : ‖L (1, 0) - (1, 0)‖ ≤ 1 / 4 := by
    have h1 := ContinuousLinearMap.le_opNorm (L - ContinuousLinearMap.id ℂ (ℂ × ℂ)) ((1 : ℂ), (0 : ℂ))
    have hn : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
    rw [hn, mul_one] at h1
    exact h1.trans hL
  have h01 : ‖L (0, 1) - (0, 1)‖ ≤ 1 / 4 := by
    have h1 := ContinuousLinearMap.le_opNorm (L - ContinuousLinearMap.id ℂ (ℂ × ℂ)) ((0 : ℂ), (1 : ℂ))
    have hn : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
    rw [hn, mul_one] at h1
    exact h1.trans hL
  have ha : ‖a - 1‖ ≤ 1 / 4 := (le_max_left _ _).trans ((Prod.norm_def (L (1, 0) - (1, 0))).symm ▸ h10)
  have hc : ‖c‖ ≤ 1 / 4 := by
    have h := (le_max_right _ _).trans ((Prod.norm_def (L (1, 0) - (1, 0))).symm ▸ h10)
    simpa [c] using h
  have hb : ‖b‖ ≤ 1 / 4 := by
    have h := (le_max_left _ _).trans ((Prod.norm_def (L (0, 1) - (0, 1))).symm ▸ h01)
    simpa [b] using h
  have hd : ‖d - 1‖ ≤ 1 / 4 := (le_max_right _ _).trans ((Prod.norm_def (L (0, 1) - (0, 1))).symm ▸ h01)
  have hdet_ne : a * d - b * c ≠ 0 := by
    intro h0
    have hdiff : ‖(a * d - b * c) - 1‖ < 1 := by
      have hrew : (a * d - b * c) - 1 = (a - 1) * (d - 1) + (a - 1) + (d - 1) - b * c := by ring
      rw [hrew]
      calc ‖(a - 1) * (d - 1) + (a - 1) + (d - 1) - b * c‖
          ≤ ‖(a - 1) * (d - 1) + (a - 1) + (d - 1)‖ + ‖b * c‖ := norm_sub_le _ _
        _ ≤ ‖(a - 1) * (d - 1)‖ + ‖a - 1‖ + ‖d - 1‖ + ‖b * c‖ := by
            linarith [norm_add_le ((a - 1) * (d - 1) + (a - 1)) (d - 1),
              norm_add_le ((a - 1) * (d - 1)) (a - 1)]
        _ = ‖a - 1‖ * ‖d - 1‖ + ‖a - 1‖ + ‖d - 1‖ + ‖b‖ * ‖c‖ := by rw [norm_mul, norm_mul]
        _ ≤ (1 / 4) * (1 / 4) + 1 / 4 + 1 / 4 + (1 / 4) * (1 / 4) := by nlinarith [norm_nonneg (a - 1), norm_nonneg (d - 1), norm_nonneg b, norm_nonneg c]
        _ < 1 := by norm_num
    rw [h0, zero_sub, norm_neg, norm_one] at hdiff; exact lt_irrefl 1 hdiff
  let Δ := a * d - b * c
  let M : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    ((Δ⁻¹ * d) • ContinuousLinearMap.fst ℂ ℂ ℂ - (Δ⁻¹ * b) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((-(Δ⁻¹ * c)) • ContinuousLinearMap.fst ℂ ℂ ℂ + (Δ⁻¹ * a) • ContinuousLinearMap.snd ℂ ℂ ℂ)
  refine ⟨M, ContinuousLinearMap.ext fun v => ?_⟩
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  have hLv : L v = (v.1 * a + v.2 * b, v.1 * c + v.2 * d) := by
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    exact Prod.ext (by simp [a, b]) (by simp [c, d])
  refine Prod.ext ?_ ?_
  · rw [ContinuousLinearMap.comp_apply, hLv]
    change (Δ⁻¹ * d) * (v.1 * a + v.2 * b) - (Δ⁻¹ * b) * (v.1 * c + v.2 * d) = v.1
    dsimp [Δ]; field_simp [hdet_ne]; ring
  · rw [ContinuousLinearMap.comp_apply, hLv]
    change -(Δ⁻¹ * c) * (v.1 * a + v.2 * b) + (Δ⁻¹ * a) * (v.1 * c + v.2 * d) = v.2
    dsimp [Δ]; field_simp [hdet_ne]; ring

/-- Single-stage holomorphic near-identity inversion on `ball (0, 0) R₁`. -/
private lemma near_id_holo_inv {H : ℂ × ℂ → ℂ × ℂ} {R₁ : ℝ} (hR₁ : 1 ≤ R₁)
    (hdiff : DifferentiableOn ℂ H (ball ((0 : ℂ), (0 : ℂ)) (R₁ + 3)))
    (hval : ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2), ‖H ζ - ζ‖ ≤ 1 / 16)
    (hder : ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2),
      ‖fderiv ℂ (fun ξ => H ξ - ξ) ζ‖ ≤ 1 / 8)
    (hreal : ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2) →
      (H ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (H ((u : ℂ), (v : ℂ))).2.im = 0) :
    ∃ K : ℂ × ℂ → ℂ × ℂ,
      DifferentiableOn ℂ K (ball ((0 : ℂ), (0 : ℂ)) (R₁ + 1)) ∧
      (∀ w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1),
        K w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2) ∧ H (K w) = w ∧
        ‖K w - w‖ ≤ ‖H (K w) - K w‖) ∧
      (∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2),
        H ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1) → K (H ζ) = ζ) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1) →
        (K ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (K ((u : ℂ), (v : ℂ))).2.im = 0) := by
  let S : Set (ℂ × ℂ) := closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2)
  have hS_conv : Convex ℝ S := convex_closedBall _ _
  have hS_comp : IsComplete S := isClosed_closedBall.isComplete
  have hS_lip : ∀ ζ₁ ∈ S, ∀ ζ₂ ∈ S, ‖(H ζ₁ - ζ₁) - (H ζ₂ - ζ₂)‖ ≤ (1 / 8 : ℝ) * ‖ζ₁ - ζ₂‖ := by
    intro ζ₁ h₁ ζ₂ h₂
    have hfd_w : ∀ ζ ∈ S,
        HasFDerivWithinAt (fun ξ => H ξ - ξ) ((fderiv ℂ (fun ξ => H ξ - ξ) ζ).restrictScalars ℝ) S ζ :=
      fun ζ hζ => by
        have hζ_b : ζ ∈ ball ((0 : ℂ), (0 : ℂ)) (R₁ + 3) :=
          closedBall_subset_ball (by linarith) hζ
        have hd := (hdiff.sub differentiableOn_id).differentiableAt (isOpen_ball.mem_nhds hζ_b)
        exact (hd.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hbd_w : ∀ ζ ∈ S, ‖(fderiv ℂ (fun ξ => H ξ - ξ) ζ).restrictScalars ℝ‖ ≤ 1 / 8 := fun ζ hζ =>
      (ContinuousLinearMap.norm_restrictScalars _).le.trans (hder ζ hζ)
    exact hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd_w hbd_w h₂ h₁
  have hex_fp : ∀ w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1),
      ∃ ζ ∈ S, H ζ = w ∧ ∀ ζ' ∈ S, H ζ' = w → ζ' = ζ := by
    intro w hw
    have hw_norm : ‖w‖ ≤ R₁ + 1 := by
      simpa [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, mem_closedBall, dist_zero_right] using hw
    let T : S → S := fun x =>
      ⟨w - (H x.val - x.val), by
        show dist (w - (H x.val - x.val)) (0 : ℂ × ℂ) ≤ R₁ + 2
        rw [dist_zero_right]
        calc ‖w - (H x.val - x.val)‖ ≤ ‖w‖ + ‖H x.val - x.val‖ := norm_sub_le _ _
          _ ≤ (R₁ + 1) + 1 / 16 := add_le_add hw_norm (hval x.val x.2)
          _ ≤ R₁ + 2 := by linarith⟩
    have hT_contr : ContractingWith (⟨1 / 8, by norm_num⟩ : ℝ≥0) T := by
      refine ⟨show (1 / 8 : ℝ) < 1 by norm_num, ?_⟩
      intro x y
      change edist (T x) (T y) ≤ ((1 / 8 : ℝ≥0) : ℝ≥0∞) * edist x y
      rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      have hsub : (w - (H x.val - x.val)) - (w - (H y.val - y.val)) = -((H x.val - x.val) - (H y.val - y.val)) := by
        abel
      dsimp [T]; rw [hsub, norm_neg]
      have h1 := hS_lip x.val x.2 y.val y.2
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by simpa using h1)
    have hne : Nonempty S := ⟨⟨0, mem_closedBall_self (by linarith)⟩⟩
    have : CompleteSpace S := hS_comp.completeSpace_coe
    let fp := hT_contr.fixedPoint T
    have hfp_eq : T fp = fp := hT_contr.fixedPoint_isFixedPt
    have hH_fp : H fp.val = w := by
      have h1 : w - (H fp.val - fp.val) = fp.val := congrArg Subtype.val hfp_eq
      exact eq_of_sub_eq_zero (by linear_combination -h1)
    refine ⟨fp.val, fp.2, hH_fp, fun ζ' hζ' hH' => ?_⟩
    have hfix' : Function.IsFixedPt T ⟨ζ', hζ'⟩ := Subtype.ext (by
      change w - (H ζ' - ζ') = ζ'; rw [hH']; abel)
    exact congrArg Subtype.val (hT_contr.fixedPoint_unique hfix')
  let K : ℂ × ℂ → ℂ × ℂ := fun w =>
    if h : w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1) then (hex_fp w h).choose else 0
  have hK_spec : ∀ w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1),
      K w ∈ S ∧ H (K w) = w ∧ ∀ ζ' ∈ S, H ζ' = w → ζ' = K w := fun w hw => by
    simp only [K, hw, ↓reduceDIte]; exact (hex_fp w hw).choose_spec
  have hK_lip : ∀ w₁ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1),
      ∀ w₂ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1), ‖K w₁ - K w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
    intro w₁ h₁ w₂ h₂
    have hs1 := hK_spec w₁ h₁; have hs2 := hK_spec w₂ h₂
    have hrew : K w₁ - K w₂ = (w₁ - w₂) - ((H (K w₁) - K w₁) - (H (K w₂) - K w₂)) := by
      rw [hs1.2.1, hs2.2.1]; abel
    have hle : ‖K w₁ - K w₂‖ ≤ ‖w₁ - w₂‖ + (1 / 8 : ℝ) * ‖K w₁ - K w₂‖ := by
      calc ‖K w₁ - K w₂‖ ≤ ‖w₁ - w₂‖ + ‖(H (K w₁) - K w₁) - (H (K w₂) - K w₂)‖ := by
            rw [hrew]; exact norm_sub_le _ _
        _ ≤ ‖w₁ - w₂‖ + (1 / 8 : ℝ) * ‖K w₁ - K w₂‖ :=
            add_le_add le_rfl (hS_lip _ hs1.1 _ hs2.1)
    linarith [norm_nonneg (w₁ - w₂)]
  have hK_diff : DifferentiableOn ℂ K (ball ((0 : ℂ), (0 : ℂ)) (R₁ + 1)) := by
    intro w₀ hw₀
    have hw₀_cb : w₀ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1) := ball_subset_closedBall hw₀
    have hK0 := hK_spec w₀ hw₀_cb
    have hζ₀_b : K w₀ ∈ ball ((0 : ℂ), (0 : ℂ)) (R₁ + 3) := closedBall_subset_ball (by linarith) hK0.1
    have hdH : HasFDerivAt H (fderiv ℂ H (K w₀)) (K w₀) :=
      (hdiff.differentiableAt (isOpen_ball.mem_nhds hζ₀_b)).hasFDerivAt
    have hd_sub : fderiv ℂ (fun ξ => H ξ - ξ) (K w₀) =
        fderiv ℂ H (K w₀) - ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
      (hdH.sub (hasFDerivAt_id (K w₀))).fderiv
    obtain ⟨M, hML⟩ := exists_left_inv_of_near_id (by
      rw [← hd_sub]; exact (hder (K w₀) hK0.1).trans (by norm_num))
    have hK_fderiv : HasFDerivAt K M w₀ := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hH_o := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdH)
      have hK_cont : Tendsto (fun h => K (w₀ + h) - K w₀) (𝓝 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds_nhds]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball w₀ hw₀
        refine ⟨min δ (ε / 2), lt_min hδ_pos (half_pos hε), fun h hh => ?_⟩
        rw [dist_zero_right] at hh ⊢
        have hw_in : w₀ + h ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1) :=
          ball_subset_closedBall (hδ_sub (by simpa [mem_ball, dist_eq_norm] using lt_of_lt_of_le hh (min_le_left _ _)))
        have hlip := hK_lip (w₀ + h) hw_in w₀ hw₀_cb
        rw [add_sub_cancel_left] at hlip
        exact lt_of_le_of_lt hlip (by linarith [lt_of_lt_of_le hh (min_le_right _ _)])
      have hcomp_o : (fun h => H (K w₀ + (K (w₀ + h) - K w₀)) - H (K w₀) -
            fderiv ℂ H (K w₀) (K (w₀ + h) - K w₀)) =o[𝓝 0] (fun h => K (w₀ + h) - K w₀) :=
        hH_o.comp_tendsto hK_cont
      have hbigO : (fun h => K (w₀ + h) - K w₀) =O[𝓝 0] (fun h => h) := by
        rw [Asymptotics.isBigO_iff]
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball w₀ hw₀
        refine ⟨2, Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun h hh => ?_⟩
        have hw_in : w₀ + h ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1) :=
          ball_subset_closedBall (hδ_sub (by simpa [mem_ball, dist_eq_norm] using hh))
        simpa [add_sub_cancel_left] using hK_lip (w₀ + h) hw_in w₀ hw₀_cb
      have hM_o := (M.isBigO_comp _ (𝓝 0)).trans_isLittleO (hcomp_o.trans_isBigO hbigO)
      refine hM_o.neg_left.congr' ?_ (Filter.Eventually.of_forall fun _ => rfl)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball w₀ hw₀
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun h hh => ?_
      have hw_in : w₀ + h ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1) :=
        ball_subset_closedBall (hδ_sub (by simpa [mem_ball, dist_eq_norm] using hh))
      have hHw : H (K (w₀ + h)) = w₀ + h := (hK_spec (w₀ + h) hw_in).2.1
      have h1 : K w₀ + (K (w₀ + h) - K w₀) = K (w₀ + h) := by abel
      dsimp only [Function.comp_apply]
      rw [h1, hHw, hK0.2.1, add_sub_cancel_left, map_sub]
      have hML_app : M (fderiv ℂ H (K w₀) (K (w₀ + h) - K w₀)) = K (w₀ + h) - K w₀ := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => T (K (w₀ + h) - K w₀)) hML
      rw [hML_app]; abel
    exact hK_fderiv.differentiableAt.differentiableWithinAt
  refine ⟨K, hK_diff, fun w hw => ⟨(hK_spec w hw).1, (hK_spec w hw).2.1, ?_⟩,
    fun ζ hζ hHζ => (hK_spec (H ζ) hHζ).2.2 ζ hζ rfl |>.symm, fun u v huv => ?_⟩
  · rw [(hK_spec w hw).2.1, norm_sub_rev]
  · -- Real-valuedness by uniqueness of fixed point on the real slice `S_ℝ ⊆ S`
    let S_re : Set (ℂ × ℂ) := { ζ ∈ S | ζ.1.im = 0 ∧ ζ.2.im = 0 }
    have hSre_closed : IsClosed S_re :=
      isClosed_closedBall.inter
        ((isClosed_eq (Complex.continuous_im.comp continuous_fst) continuous_const).inter
         (isClosed_eq (Complex.continuous_im.comp continuous_snd) continuous_const))
    have : CompleteSpace S_re := hSre_closed.isComplete.completeSpace_coe
    let w : ℂ × ℂ := ((u : ℂ), (v : ℂ))
    have hw_norm : ‖w‖ ≤ R₁ + 1 := by
      simpa [w, show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, mem_closedBall, dist_zero_right] using huv
    let T_re : S_re → S_re := fun x =>
      ⟨w - (H x.val - x.val), ⟨by
        show dist (w - (H x.val - x.val)) (0 : ℂ × ℂ) ≤ R₁ + 2
        rw [dist_zero_right]
        calc ‖w - (H x.val - x.val)‖ ≤ ‖w‖ + ‖H x.val - x.val‖ := norm_sub_le _ _
          _ ≤ (R₁ + 1) + 1 / 16 := add_le_add hw_norm (hval x.val x.2.1)
          _ ≤ R₁ + 2 := by linarith, by
        have hx_eq : x.val = ((x.val.1.re : ℂ), (x.val.2.re : ℂ)) :=
          Prod.ext (Complex.ext rfl x.2.2.1) (Complex.ext rfl x.2.2.2)
        have hHx := hreal x.val.1.re x.val.2.re (hx_eq ▸ x.2.1)
        rw [← hx_eq] at hHx
        exact ⟨by simp [w, hHx.1, x.2.2.1], by simp [w, hHx.2, x.2.2.2]⟩⟩⟩
    have hTre_contr : ContractingWith (⟨1 / 8, by norm_num⟩ : ℝ≥0) T_re := by
      refine ⟨show (1 / 8 : ℝ) < 1 by norm_num, fun x y => ?_⟩
      change edist (T_re x) (T_re y) ≤ ((1 / 8 : ℝ≥0) : ℝ≥0∞) * edist x y
      rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      have hsub : (w - (H x.val - x.val)) - (w - (H y.val - y.val)) =
          -((H x.val - x.val) - (H y.val - y.val)) := by abel
      dsimp [T_re]; rw [hsub, norm_neg, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by simpa using hS_lip x.val x.2.1 y.val y.2.1)
    have hne : Nonempty S_re := ⟨⟨0, mem_closedBall_self (by linarith), rfl, rfl⟩⟩
    let fp := hTre_contr.fixedPoint T_re
    have hH_fp : H fp.val = w := by
      have h1 : w - (H fp.val - fp.val) = fp.val := congrArg Subtype.val hTre_contr.fixedPoint_isFixedPt
      exact eq_of_sub_eq_zero (by linear_combination -h1)
    have hEq : fp.val = K w := (hK_spec w huv).2.2 fp.val fp.2.1 hH_fp
    rw [← hEq]; exact fp.2.2

/-- **Large-ball holomorphic inverse (`R22` L99):**
given `f_n → f_∞` uniformly on every compact ball with `f_n` eventually holomorphic and `cJacDet = 1`
on every ball, and entire biholomorphism `(f_∞, g_∞)` preserving `ℝ × ℝ`, constructs a large-ball
holomorphic inverse `centeredInv n` on `ball 0 R` converging uniformly to `g_∞`. -/
theorem exists_largeBall_centeredInv
    {f : ℕ → ℂ × ℂ → ℂ × ℂ} {f_lim g_lim : ℂ × ℂ → ℂ × ℂ}
    (hg_diff : Differentiable ℂ g_lim)
    (hleft : ∀ ζ, g_lim (f_lim ζ) = ζ) (hright : ∀ ζ, f_lim (g_lim ζ) = ζ)
    (hg_real : ∀ u v : ℝ, (g_lim ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (g_lim ((u : ℂ), (v : ℂ))).2.im = 0)
    (hf_diff : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball ((0 : ℂ), (0 : ℂ)) R))
    (hf_det : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R, cJacDet (f n) ζ = 1)
    (hf_unif : ∀ R : ℝ, 0 < R → TendstoUniformlyOn f f_lim atTop (closedBall ((0 : ℂ), (0 : ℂ)) R))
    (hf_real : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, ∀ u v : ℝ,
      ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R →
      (f n ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (f n ((u : ℂ), (v : ℂ))).2.im = 0)
    (R R_dom : ℝ) (_hR : 0 < R) :
    ∃ centeredInv : ℕ → ℂ × ℂ → ℂ × ℂ,
      (∀ᶠ n in atTop, DifferentiableOn ℂ (centeredInv n) (ball ((0 : ℂ), (0 : ℂ)) R)) ∧
      TendstoUniformlyOn centeredInv g_lim atTop (closedBall ((0 : ℂ), (0 : ℂ)) R) ∧
      (∀ᶠ n in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R, f n (centeredInv n ζ) = ζ) ∧
      (∀ᶠ n in atTop, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_dom,
        f n ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R → centeredInv n (f n ζ) = ζ) ∧
      (∀ᶠ n in atTop, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R →
        (centeredInv n ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (centeredInv n ((u : ℂ), (v : ℂ))).2.im = 0) ∧
      (∀ᶠ n in atTop, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R, cJacDet (centeredInv n) ζ = 1) := by
  -- Choose `R₁ ≥ max R_dom 1` so `g_lim (closedBall 0 R) ⊆ ball 0 (R₁ + 1)`
  obtain ⟨M_g, hMg⟩ := (isCompact_closedBall ((0 : ℂ), (0 : ℂ)) R).exists_bound_of_continuousOn
    hg_diff.continuous.continuousOn
  let R₁ : ℝ := max (max R_dom 1) (M_g + 1)
  have hR₁_ge1 : 1 ≤ R₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hR_dom_le : R_dom ≤ R₁ + 2 := by
    have : R_dom ≤ R₁ := (le_max_left _ _).trans (le_max_left _ _); linarith
  have hg_maps : ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R, g_lim ζ ∈ ball ((0 : ℂ), (0 : ℂ)) (R₁ + 1) :=
    fun ζ hζ => by
      show dist (g_lim ζ) (0 : ℂ × ℂ) < R₁ + 1
      rw [dist_zero_right]
      have h1 : ‖g_lim ζ‖ ≤ M_g := hMg ζ hζ
      have h2 : M_g + 1 ≤ R₁ := le_max_right _ _
      linarith
  let H : ℕ → ℂ × ℂ → ℂ × ℂ := fun n ζ => g_lim (f n ζ)
  have hH_unif : TendstoUniformlyOn H id atTop (closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 3)) := by
    obtain ⟨M_f, hMf⟩ := (isCompact_closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 3)).exists_bound_of_continuousOn
      ((hf_unif (R₁ + 3) (by linarith)).continuousOn
        ((hf_diff (R₁ + 4) (by linarith)).mono fun n hn =>
          hn.continuousOn.mono (closedBall_subset_ball (by linarith))).frequently)
    have hg_uc : UniformContinuousOn g_lim (closedBall ((0 : ℂ), (0 : ℂ)) (M_f + 1)) :=
      (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hg_diff.continuous.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hg_uc ε hε
    have hf_ev := (Metric.tendstoUniformlyOn_iff.mp (hf_unif (R₁ + 3) (by linarith)))
      (min δ 1) (lt_min hδ_pos zero_lt_one)
    exact hf_ev.mono fun n hn ζ hζ => by
      have hdist := hn ζ hζ
      have hf_in : f n ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (M_f + 1) := by
        show dist (f n ζ) (0 : ℂ × ℂ) ≤ M_f + 1
        rw [dist_zero_right]
        have h1 : ‖f_lim ζ‖ ≤ M_f := hMf ζ hζ
        have h2 : ‖f n ζ - f_lim ζ‖ < 1 := by
          rw [← dist_eq_norm, dist_comm]; exact lt_of_lt_of_le hdist (min_le_right _ _)
        calc ‖f n ζ‖ = ‖(f n ζ - f_lim ζ) + f_lim ζ‖ := by abel_nf
          _ ≤ ‖f n ζ - f_lim ζ‖ + ‖f_lim ζ‖ := norm_add_le _ _
          _ ≤ M_f + 1 := by linarith
      have hfl_in : f_lim ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (M_f + 1) := by
        show dist (f_lim ζ) (0 : ℂ × ℂ) ≤ M_f + 1
        rw [dist_zero_right]; linarith [hMf ζ hζ]
      simpa [H, hleft ζ] using hδ (f_lim ζ) hfl_in (f n ζ) hf_in (lt_of_lt_of_le hdist (min_le_left _ _))
  have hH_ev_inv : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (H n) (ball ((0 : ℂ), (0 : ℂ)) (R₁ + 3)) ∧
      (∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2), ‖H n ζ - ζ‖ ≤ 1 / 16) ∧
      (∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2), ‖fderiv ℂ (fun ξ => H n ξ - ξ) ζ‖ ≤ 1 / 8) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2) →
        (H n ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (H n ((u : ℂ), (v : ℂ))).2.im = 0) := by
    have h1 := (Metric.tendstoUniformlyOn_iff.mp hH_unif) (1 / 32) (by norm_num)
    filter_upwards [hf_diff (R₁ + 3) (by linarith), hf_real (R₁ + 2) (by linarith), h1] with n hdn hrn h32
    have hHd : DifferentiableOn ℂ (H n) (ball ((0 : ℂ), (0 : ℂ)) (R₁ + 3)) :=
      hg_diff.comp_differentiableOn hdn
    have hH32 : ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 3), ‖H n ζ - ζ‖ ≤ 1 / 32 := fun ζ hζ => by
      have := h32 ζ hζ; rw [dist_comm, dist_eq_norm] at this; exact this.le
    refine ⟨hHd, fun ζ hζ => (hH32 ζ (closedBall_subset_closedBall (by linarith) hζ)).trans (by norm_num),
      fun ζ hζ => (polydisk_fderiv_norm_le (R := R₁ + 2) (ε := 1 / 32) (by linarith) (by norm_num)
        (by rw [show R₁ + 2 + 1 = R₁ + 3 by ring]; exact hHd.sub differentiableOn_id)
        (by rw [show R₁ + 2 + 1 = R₁ + 3 by ring]; exact hH32) hζ).trans (by norm_num),
      fun u v huv => ?_⟩
    have hf_r := hrn u v huv
    have hfeq : f n ((u : ℂ), (v : ℂ)) = (((f n ((u : ℂ), (v : ℂ))).1.re : ℂ), ((f n ((u : ℂ), (v : ℂ))).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hf_r.1) (Complex.ext rfl hf_r.2)
    dsimp [H]; rw [hfeq]; exact hg_real _ _
  let P_good (n : ℕ) : Prop :=
    DifferentiableOn ℂ (H n) (ball ((0 : ℂ), (0 : ℂ)) (R₁ + 3)) ∧
    (∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2), ‖H n ζ - ζ‖ ≤ 1 / 16) ∧
    (∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2), ‖fderiv ℂ (fun ξ => H n ξ - ξ) ζ‖ ≤ 1 / 8) ∧
    (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2) →
      (H n ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (H n ((u : ℂ), (v : ℂ))).2.im = 0)
  let K_of : ℕ → ℂ × ℂ → ℂ × ℂ := fun n =>
    if h : P_good n then (near_id_holo_inv hR₁_ge1 h.1 h.2.1 h.2.2.1 h.2.2.2).choose else id
  let centeredInv : ℕ → ℂ × ℂ → ℂ × ℂ := fun n ζ => K_of n (g_lim ζ)
  have hK_ev : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (K_of n) (ball ((0 : ℂ), (0 : ℂ)) (R₁ + 1)) ∧
      (∀ w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1),
        K_of n w ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2) ∧ H n (K_of n w) = w ∧
        ‖K_of n w - w‖ ≤ ‖H n (K_of n w) - K_of n w‖) ∧
      (∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 2),
        H n ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1) → K_of n (H n ζ) = ζ) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) (R₁ + 1) →
        (K_of n ((u : ℂ), (v : ℂ))).1.im = 0 ∧ (K_of n ((u : ℂ), (v : ℂ))).2.im = 0) :=
    hH_ev_inv.mono fun n (hn : P_good n) => by
      have hK_eq : K_of n = (near_id_holo_inv hR₁_ge1 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).choose := by
        simp only [K_of, hn, ↓reduceDIte]
      rw [hK_eq]
      exact (near_id_holo_inv hR₁_ge1 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).choose_spec
  have hg_inj : Function.Injective g_lim := Function.LeftInverse.injective hright
  refine ⟨centeredInv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hK_ev.mono fun n hn => hn.1.comp hg_diff.differentiableOn fun ζ hζ =>
      hg_maps ζ (ball_subset_closedBall hζ)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hH_eps := (Metric.tendstoUniformlyOn_iff.mp hH_unif) ε hε
    filter_upwards [hK_ev, hH_eps] with n hn heps ζ hζ
    have hw := ball_subset_closedBall (hg_maps ζ hζ)
    have hsp := hn.2.1 (g_lim ζ) hw
    have hdist := heps (K_of n (g_lim ζ)) (closedBall_subset_closedBall (by linarith) hsp.1)
    rw [dist_comm, dist_eq_norm] at hdist ⊢
    exact lt_of_le_of_lt hsp.2.2 hdist
  · exact hK_ev.mono fun n hn ζ hζ =>
      hg_inj (hn.2.1 (g_lim ζ) (ball_subset_closedBall (hg_maps ζ hζ))).2.1
  · exact hK_ev.mono fun n hn ζ hζ hfζ =>
      hn.2.2.1 ζ (closedBall_subset_closedBall hR_dom_le hζ)
        (ball_subset_closedBall (hg_maps (f n ζ) hfζ))
  · exact hK_ev.mono fun n hn u v huv => by
      have hgr := hg_real u v
      have hgeq : g_lim ((u : ℂ), (v : ℂ)) =
          (((g_lim ((u : ℂ), (v : ℂ))).1.re : ℂ), ((g_lim ((u : ℂ), (v : ℂ))).2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl hgr.1) (Complex.ext rfl hgr.2)
      dsimp [centeredInv]; rw [hgeq]
      exact hn.2.2.2 _ _ (hgeq ▸ ball_subset_closedBall (hg_maps _ huv))
  · filter_upwards [hK_ev, hf_diff (R₁ + 3) (by linarith), hf_det (R₁ + 3) (by linarith)] with n hn hfd hdet ζ hζ
    have hc_diff : DifferentiableOn ℂ (centeredInv n) (ball ((0 : ℂ), (0 : ℂ)) R) :=
      hn.1.comp hg_diff.differentiableOn fun ξ hξ => hg_maps ξ (ball_subset_closedBall hξ)
    have hci_mem : centeredInv n ζ ∈ ball ((0 : ℂ), (0 : ℂ)) (R₁ + 3) :=
      closedBall_subset_ball (by linarith) (hn.2.1 (g_lim ζ) (ball_subset_closedBall (hg_maps ζ (ball_subset_closedBall hζ)))).1
    have hda_c : HasFDerivAt (centeredInv n) (fderiv ℂ (centeredInv n) ζ) ζ :=
      (hc_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasFDerivAt
    have hda_f : HasFDerivAt (f n) (fderiv ℂ (f n) (centeredInv n ζ)) (centeredInv n ζ) :=
      (hfd.differentiableAt (isOpen_ball.mem_nhds hci_mem)).hasFDerivAt
    have hcomp_eq : (f n ∘ centeredInv n) =ᶠ[𝓝 ζ] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun ξ hξ =>
        hg_inj (hn.2.1 (g_lim ξ) (ball_subset_closedBall (hg_maps ξ (ball_subset_closedBall hξ)))).2.1
    have hcomp_fd : (fderiv ℂ (f n) (centeredInv n ζ)).comp (fderiv ℂ (centeredInv n) ζ) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have h1 := (hda_f.comp ζ hda_c).congr_of_eventuallyEq hcomp_eq.symm
      exact h1.unique (hasFDerivAt_id ζ)
    -- Product of `2 × 2` Jacobian determinants equals `det(id) = 1`
    have hdet_mul : cJacDet (f n) (centeredInv n ζ) * cJacDet (centeredInv n) ζ = 1 := by
      let Df := fderiv ℂ (f n) (centeredInv n ζ)
      let Dc := fderiv ℂ (centeredInv n) ζ
      have he1 : Df (Dc (1, 0)) = (1, 0) :=
        congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => T (1, 0)) hcomp_fd
      have he2 : Df (Dc (0, 1)) = (0, 1) :=
        congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => T (0, 1)) hcomp_fd
      have hdecomp : ∀ w : ℂ × ℂ, Df w = w.1 • Df (1, 0) + w.2 • Df (0, 1) := fun w => by
        conv_lhs => rw [show w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) by ext <;> simp]
        rw [map_add, map_smul, map_smul]
      rw [hdecomp (Dc (1, 0))] at he1
      rw [hdecomp (Dc (0, 1))] at he2
      have h11 := congrArg Prod.fst he1; have h21 := congrArg Prod.snd he1
      have h12 := congrArg Prod.fst he2; have h22 := congrArg Prod.snd he2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h11 h21 h12 h22
      dsimp only [cJacDet, Df, Dc]
      calc ((Df (1, 0)).1 * (Df (0, 1)).2 - (Df (0, 1)).1 * (Df (1, 0)).2) *
              ((Dc (1, 0)).1 * (Dc (0, 1)).2 - (Dc (0, 1)).1 * (Dc (1, 0)).2)
          = ((Dc (1, 0)).1 * (Df (1, 0)).1 + (Dc (1, 0)).2 * (Df (0, 1)).1) *
              ((Dc (0, 1)).1 * (Df (1, 0)).2 + (Dc (0, 1)).2 * (Df (0, 1)).2) -
            ((Dc (0, 1)).1 * (Df (1, 0)).1 + (Dc (0, 1)).2 * (Df (0, 1)).1) *
              ((Dc (1, 0)).1 * (Df (1, 0)).2 + (Dc (1, 0)).2 * (Df (0, 1)).2) := by ring
        _ = 1 * 1 - 0 * 0 := by rw [h11, h22, h12, h21]
        _ = 1 := by ring
    rw [hdet (centeredInv n ζ) hci_mem, one_mul] at hdet_mul
    exact hdet_mul


end

end SmallParameterStandardMap.R22.Step2b2
