module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2b1_DetIdAndTorusAvg
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# `R02` Stage 2c2c1: Uniform Holomorphic Inverse Theorems and Involution Rigidity

1. Proves uniform 1D and 2D holomorphic inverse function theorems (`holo_inv_1d`, `holo_inv_2d`)
   via Banach contraction on closed balls, preserving realness on `ℝ` / `ℝ²` and explicit
   Jacobian inverse formulas.
2. Proves `holo_involution_eq_id`: any holomorphic involution `f` on `ball (0 : ℂ) R` with
   `f 0 = 0` and `deriv f 0 = 1` satisfies `f z = z` identically.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Uniform 1D and 2D holomorphic inverse function theorems -/

/-- Uniform 1D holomorphic inverse function theorem on `ball (0 : ℂ) (R / 4)` when `f(0) = 0`
and `‖f'(z) - 1‖ ≤ 1 / 2` on `ball (0 : ℂ) R`. -/
theorem holo_inv_1d {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hf0 : f 0 = 0)
    (hderiv_bd : ∀ z ∈ ball (0 : ℂ) R, ‖deriv f z - 1‖ ≤ 1 / 2) :
    ∃ g : ℂ → ℂ,
      (∀ w ∈ closedBall (0 : ℂ) (R / 4), g w ∈ closedBall (0 : ℂ) (R / 2) ∧ ‖g w‖ ≤ 2 * ‖w‖ ∧ f (g w) = w) ∧
      (∀ z ∈ closedBall (0 : ℂ) (R / 8), g (f z) = z) ∧
      (∀ w₁ ∈ closedBall (0 : ℂ) (R / 4), ∀ w₂ ∈ closedBall (0 : ℂ) (R / 4),
        ‖g w₁ - g w₂‖ ≤ 2 * ‖w₁ - w₂‖) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) (R / 4)) ∧
      (∀ w ∈ ball (0 : ℂ) (R / 4), deriv g w = (deriv f (g w))⁻¹) ∧
      g 0 = 0 ∧
      ((∀ x : ℝ, |x| < R → (f (x : ℂ)).im = 0) →
        ∀ x : ℝ, |x| ≤ R / 4 → (g (x : ℂ)).im = 0) := by
  let h : ℂ → ℂ := fun z => f z - z
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) R) := hf_diff.sub differentiableOn_id
  have hh_lip : ∀ z₁ ∈ closedBall (0 : ℂ) (R / 2), ∀ z₂ ∈ closedBall (0 : ℂ) (R / 2),
      ‖h z₁ - h z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball (0 : ℂ) R := closedBall_subset_ball (by linarith)
    have hfd_bd : ∀ z ∈ ball (0 : ℂ) R, ‖fderivWithin ℂ h (ball 0 R) z‖ ≤ 1 / 2 := by
      intro z hz
      have hfd_at : HasFDerivAt h (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z - 1)) z :=
        ((hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub (hasDerivAt_id z)).hasFDerivAt
      rw [hfd_at.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn z hz),
        ContinuousLinearMap.norm_toSpanSingleton]
      exact hderiv_bd z hz
    exact (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_fderivWithin_le
      hh_diff hfd_bd (hsub hz₂) (hsub hz₁)
  have hh0 : h 0 = 0 := by simp [h, hf0]
  have hh_norm : ∀ z ∈ closedBall (0 : ℂ) (R / 2), ‖h z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := fun z hz => by
    simpa [hh0] using hh_lip z hz 0 (Metric.mem_closedBall_self (by positivity))
  let B := closedBall (0 : ℂ) (R / 2)
  have hex_fp : ∀ w ∈ closedBall (0 : ℂ) (R / 4),
      ∃ z ∈ B, z = w - h z ∧ ∀ z' ∈ B, z' = w - h z' → z' = z := by
    intro w hw
    have hw_le : ‖w‖ ≤ R / 4 := mem_closedBall_zero_iff.mp hw
    let Tw : B → B := fun z =>
      ⟨w - h z.1, by
        rw [mem_closedBall_zero_iff]
        have h1 := norm_sub_le w (h z.1)
        have h2 := hh_norm z.1 z.2
        have h3 : ‖z.1‖ ≤ R / 2 := mem_closedBall_zero_iff.mp z.2
        linarith⟩
    have hcontr : ContractingWith (1 / 2 : NNReal) Tw := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖(w - h a.1) - (w - h b.1)‖ ≤ ((1 / 2 : NNReal) : ℝ) * ‖a.1 - b.1‖
      rw [show ((1 / 2 : NNReal) : ℝ) = (1 / 2 : ℝ) by norm_num,
        show (w - h a.1) - (w - h b.1) = -(h a.1 - h b.1) by ring, norm_neg]
      exact hh_lip a.1 a.2 b.1 b.2
    have : CompleteSpace B := isClosed_closedBall.completeSpace_coe
    have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
    let zfp := hcontr.fixedPoint Tw
    refine ⟨zfp.1, zfp.2, (congrArg Subtype.val hcontr.fixedPoint_isFixedPt).symm, fun z' hz' heq' => ?_⟩
    exact congrArg Subtype.val (hcontr.fixedPoint_unique (Subtype.ext heq'.symm : Function.IsFixedPt Tw ⟨z', hz'⟩))
  classical
  let g : ℂ → ℂ := fun w => if hw : w ∈ closedBall (0 : ℂ) (R / 4) then (hex_fp w hw).choose else 0
  have hg_spec : ∀ w ∈ closedBall (0 : ℂ) (R / 4),
      g w ∈ B ∧ g w = w - h (g w) ∧ ∀ z' ∈ B, z' = w - h z' → z' = g w := fun w hw => by
    simp only [g, hw, ↓reduceDIte]; exact (hex_fp w hw).choose_spec
  have hg_inv : ∀ w ∈ closedBall (0 : ℂ) (R / 4), f (g w) = w := fun w hw => by
    have heq := (hg_spec w hw).2.1; dsimp only [h] at heq; linear_combination heq
  have hg_lip : ∀ w₁ ∈ closedBall (0 : ℂ) (R / 4), ∀ w₂ ∈ closedBall (0 : ℂ) (R / 4),
      ‖g w₁ - g w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have h1 := (hg_spec w₁ hw₁).2.1
    have h2 := (hg_spec w₂ hw₂).2.1
    have hdiff : g w₁ - g w₂ = (w₁ - w₂) - (h (g w₁) - h (g w₂)) := by linear_combination h1 - h2
    have htri := norm_sub_le (w₁ - w₂) (h (g w₁) - h (g w₂))
    rw [← hdiff] at htri
    have hhl := hh_lip (g w₁) (hg_spec w₁ hw₁).1 (g w₂) (hg_spec w₂ hw₂).1
    linarith
  have hg0 : g 0 = 0 := by
    have h0B : (0 : ℂ) ∈ B := Metric.mem_closedBall_self (by positivity)
    exact ((hg_spec 0 (Metric.mem_closedBall_self (by positivity))).2.2 0 h0B (by simp [hh0])).symm
  have hg_norm : ∀ w ∈ closedBall (0 : ℂ) (R / 4), ‖g w‖ ≤ 2 * ‖w‖ := fun w hw => by
    simpa [hg0] using hg_lip w hw 0 (Metric.mem_closedBall_self (by positivity))
  have hg_left : ∀ z ∈ closedBall (0 : ℂ) (R / 8), g (f z) = z := by
    intro z hz
    have hzB : z ∈ B := closedBall_subset_closedBall (by linarith) hz
    have hfz : f z ∈ closedBall (0 : ℂ) (R / 4) := by
      rw [mem_closedBall_zero_iff]
      have h1 : f z = z + h z := by dsimp [h]; ring
      have htri := norm_add_le z (h z)
      have hz8 : ‖z‖ ≤ R / 8 := mem_closedBall_zero_iff.mp hz
      have hhz := hh_norm z hzB
      rw [h1]; linarith
    exact ((hg_spec (f z) hfz).2.2 z hzB (by dsimp [h]; ring)).symm
  have hg_deriv : ∀ w ∈ ball (0 : ℂ) (R / 4), HasDerivAt g (deriv f (g w))⁻¹ w := by
    intro w hw
    have hw_c : w ∈ closedBall (0 : ℂ) (R / 4) := ball_subset_closedBall hw
    have hgw_b : g w ∈ ball (0 : ℂ) R := closedBall_subset_ball (by linarith) (hg_spec w hw_c).1
    have hfd := (hf_diff.differentiableAt (isOpen_ball.mem_nhds hgw_b)).hasDerivAt
    set d := deriv f (g w)
    have hd_ge : 1 / 2 ≤ ‖d‖ := by
      have h1 := hderiv_bd (g w) hgw_b
      have htri := norm_add_le d (1 - d)
      rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
      linarith
    have hd_ne : d ≠ 0 := fun h0 => by rw [h0, norm_zero] at hd_ge; linarith
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hfd_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hfd)
      (show (0 : ℝ) < ε / 4 by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hfd_o
    have hw_lt : ‖w‖ < R / 4 := mem_ball_zero_iff.mp hw
    set δ' : ℝ := min (R / 4 - ‖w‖) (δ / 2)
    have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
    filter_upwards [Metric.ball_mem_nhds w hδ'_pos] with w' hw'
    have hdist : ‖w' - w‖ < δ' := by simpa [mem_ball, dist_eq_norm] using hw'
    have hw'_c : w' ∈ closedBall (0 : ℂ) (R / 4) := by
      rw [mem_closedBall_zero_iff]
      have h1 := norm_add_le w (w' - w); rw [add_sub_cancel] at h1
      have h2 : ‖w' - w‖ < R / 4 - ‖w‖ := hdist.trans_le (min_le_left _ _)
      linarith
    have hgw_diff : ‖g w' - g w‖ ≤ 2 * ‖w' - w‖ := hg_lip w' hw'_c w hw_c
    have hgw_dist : dist (g w') (g w) < δ := by
      rw [dist_eq_norm]; linarith [hdist.trans_le (min_le_right _ _)]
    have hrem := hδ hgw_dist
    rw [hg_inv w' hw'_c, hg_inv w hw_c, smul_eq_mul] at hrem
    rw [smul_eq_mul]
    have halg : g w' - g w - (w' - w) * d⁻¹ = -d⁻¹ * ((w' - w) - (g w' - g w) * d) := by
      field_simp [hd_ne]; ring
    rw [halg, norm_mul, norm_neg, norm_inv]
    have hinv_le : ‖d‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    calc ‖d‖⁻¹ * ‖w' - w - (g w' - g w) * d‖
        ≤ 2 * (ε / 4 * ‖g w' - g w‖) := mul_le_mul hinv_le hrem (norm_nonneg _) (by norm_num)
      _ ≤ 2 * (ε / 4 * (2 * ‖w' - w‖)) := by gcongr
      _ = ε * ‖w' - w‖ := by ring
  refine ⟨g, fun w hw => ⟨(hg_spec w hw).1, hg_norm w hw, hg_inv w hw⟩, hg_left, hg_lip,
    fun w hw => (hg_deriv w hw).differentiableAt.differentiableWithinAt,
    fun w hw => (hg_deriv w hw).deriv, hg0, ?_⟩
  intro hreal x hx
  -- Real contraction on `closedBall (0 : ℝ) (R / 2)` yields a real fixed point, equal to `g x` by uniqueness
  let Br := closedBall (0 : ℝ) (R / 2)
  have hreal_h : ∀ t : ℝ, t ∈ Br → h (t : ℂ) = ((h (t : ℂ)).re : ℂ) := fun t ht => by
    have ht_lt : |t| < R := lt_of_le_of_lt (by simpa [Br, mem_closedBall_zero_iff, Real.norm_eq_abs] using ht) (by linarith)
    exact Complex.ext rfl (by simp [h, hreal t ht_lt])
  let Tx : Br → Br := fun t =>
    ⟨x - (h (t.1 : ℂ)).re, by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have htB : (t.1 : ℂ) ∈ B := by
        rw [mem_closedBall_zero_iff, Complex.norm_real]; exact mem_closedBall_zero_iff.mp t.2
      have h1 := abs_sub x (h (t.1 : ℂ)).re
      have h2 := (Complex.abs_re_le_norm (h (t.1 : ℂ))).trans (hh_norm _ htB)
      have h3 : ‖(t.1 : ℂ)‖ ≤ R / 2 := mem_closedBall_zero_iff.mp htB
      linarith⟩
  have hcontr_r : ContractingWith (1 / 2 : NNReal) Tx := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have haB : (a.1 : ℂ) ∈ B := by
      rw [mem_closedBall_zero_iff, Complex.norm_real]; exact mem_closedBall_zero_iff.mp a.2
    have hbB : (b.1 : ℂ) ∈ B := by
      rw [mem_closedBall_zero_iff, Complex.norm_real]; exact mem_closedBall_zero_iff.mp b.2
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    change |(x - (h (a.1 : ℂ)).re) - (x - (h (b.1 : ℂ)).re)| ≤ ((1 / 2 : NNReal) : ℝ) * |a.1 - b.1|
    rw [show ((1 / 2 : NNReal) : ℝ) = (1 / 2 : ℝ) by norm_num,
      show (x - (h (a.1 : ℂ)).re) - (x - (h (b.1 : ℂ)).re) = -((h (a.1 : ℂ) - h (b.1 : ℂ)).re) by simp, abs_neg]
    calc |(h (a.1 : ℂ) - h (b.1 : ℂ)).re| ≤ ‖h (a.1 : ℂ) - h (b.1 : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ (1 / 2 : ℝ) * ‖(a.1 : ℂ) - (b.1 : ℂ)‖ := hh_lip _ haB _ hbB
      _ = (1 / 2 : ℝ) * |a.1 - b.1| := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have : CompleteSpace Br := isClosed_closedBall.completeSpace_coe
  have : Nonempty Br := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
  let tfp := hcontr_r.fixedPoint Tx
  have htfp_eq : tfp.1 = x - (h (tfp.1 : ℂ)).re := (congrArg Subtype.val hcontr_r.fixedPoint_isFixedPt).symm
  have htfp_B : (tfp.1 : ℂ) ∈ B := by
    rw [mem_closedBall_zero_iff, Complex.norm_real]; exact mem_closedBall_zero_iff.mp tfp.2
  have htfp_c : (tfp.1 : ℂ) = (x : ℂ) - h (tfp.1 : ℂ) := by
    rw [hreal_h tfp.1 tfp.2, ← Complex.ofReal_sub, ← htfp_eq]
  have hx_c : (x : ℂ) ∈ closedBall (0 : ℂ) (R / 4) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx
  have heq_g : (tfp.1 : ℂ) = g (x : ℂ) := (hg_spec (x : ℂ) hx_c).2.2 _ htfp_B htfp_c
  rw [← heq_g, Complex.ofReal_im]

/-- Uniform 2D holomorphic inverse function theorem on `ball (0 : ℂ × ℂ) (R / 4)` when `F(0) = 0`
and `‖DF(z) - I‖ ≤ 1 / 2` on `ball (0 : ℂ × ℂ) R`. -/
theorem holo_inv_2d {R : ℝ} (hR : 0 < R) {F : ℂ × ℂ → ℂ × ℂ}
    (hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ × ℂ) R)) (hF0 : F (0, 0) = (0, 0))
    (hderiv_bd : ∀ z ∈ ball (0 : ℂ × ℂ) R,
      ‖fderiv ℂ F z - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ 1 / 2) :
    ∃ G : ℂ × ℂ → ℂ × ℂ,
      (∀ w ∈ closedBall (0 : ℂ × ℂ) (R / 4), G w ∈ closedBall (0 : ℂ × ℂ) (R / 2) ∧ ‖G w‖ ≤ 2 * ‖w‖ ∧ F (G w) = w) ∧
      (∀ z ∈ closedBall (0 : ℂ × ℂ) (R / 8), G (F z) = z) ∧
      (∀ w₁ ∈ closedBall (0 : ℂ × ℂ) (R / 4), ∀ w₂ ∈ closedBall (0 : ℂ × ℂ) (R / 4),
        ‖G w₁ - G w₂‖ ≤ 2 * ‖w₁ - w₂‖) ∧
      DifferentiableOn ℂ G (ball (0 : ℂ × ℂ) (R / 4)) ∧
      (∀ w ∈ ball (0 : ℂ × ℂ) (R / 4), jacMat F (G w) * jacMat G w = 1) ∧
      G (0, 0) = (0, 0) ∧
      ((∀ x y : ℝ, |x| < R → |y| < R → (F (x, y)).1.im = 0 ∧ (F (x, y)).2.im = 0) →
        ∀ x y : ℝ, |x| ≤ R / 4 → |y| ≤ R / 4 → (G (x, y)).1.im = 0 ∧ (G (x, y)).2.im = 0) := by
  let H : ℂ × ℂ → ℂ × ℂ := fun z => F z - z
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ × ℂ) R) := hF_diff.sub differentiableOn_id
  have hH_lip : ∀ z₁ ∈ closedBall (0 : ℂ × ℂ) (R / 2), ∀ z₂ ∈ closedBall (0 : ℂ × ℂ) (R / 2),
      ‖H z₁ - H z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hsub : closedBall (0 : ℂ × ℂ) (R / 2) ⊆ ball (0 : ℂ × ℂ) R := closedBall_subset_ball (by linarith)
    have hfd_bd : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖fderivWithin ℂ H (ball 0 R) z‖ ≤ 1 / 2 := by
      intro z hz
      have hfd_at : HasFDerivAt H (fderiv ℂ F z - ContinuousLinearMap.id ℂ (ℂ × ℂ)) z :=
        (hF_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt.sub (hasFDerivAt_id z)
      rw [hfd_at.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn z hz)]
      exact hderiv_bd z hz
    exact (convex_ball (0 : ℂ × ℂ) R).norm_image_sub_le_of_norm_fderivWithin_le
      hH_diff hfd_bd (hsub hz₂) (hsub hz₁)
  have hH0 : H 0 = 0 := by simp [H, Prod.zero_eq_mk, hF0]
  have hH_norm : ∀ z ∈ closedBall (0 : ℂ × ℂ) (R / 2), ‖H z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := fun z hz => by
    simpa [hH0] using hH_lip z hz 0 (Metric.mem_closedBall_self (by positivity))
  let B := closedBall (0 : ℂ × ℂ) (R / 2)
  have hex_fp : ∀ w ∈ closedBall (0 : ℂ × ℂ) (R / 4),
      ∃ z ∈ B, z = w - H z ∧ ∀ z' ∈ B, z' = w - H z' → z' = z := by
    intro w hw
    have hw_le : ‖w‖ ≤ R / 4 := mem_closedBall_zero_iff.mp hw
    let Tw : B → B := fun z =>
      ⟨w - H z.1, by
        rw [mem_closedBall_zero_iff]
        have h1 := norm_sub_le w (H z.1)
        have h2 := hH_norm z.1 z.2
        have h3 : ‖z.1‖ ≤ R / 2 := mem_closedBall_zero_iff.mp z.2
        linarith⟩
    have hcontr : ContractingWith (1 / 2 : NNReal) Tw := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖(w - H a.1) - (w - H b.1)‖ ≤ ((1 / 2 : NNReal) : ℝ) * ‖a.1 - b.1‖
      rw [show ((1 / 2 : NNReal) : ℝ) = (1 / 2 : ℝ) by norm_num,
        show (w - H a.1) - (w - H b.1) = -(H a.1 - H b.1) by abel, norm_neg]
      exact hH_lip a.1 a.2 b.1 b.2
    have : CompleteSpace B := isClosed_closedBall.completeSpace_coe
    have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
    let zfp := hcontr.fixedPoint Tw
    refine ⟨zfp.1, zfp.2, (congrArg Subtype.val hcontr.fixedPoint_isFixedPt).symm, fun z' hz' heq' => ?_⟩
    exact congrArg Subtype.val (hcontr.fixedPoint_unique (Subtype.ext heq'.symm : Function.IsFixedPt Tw ⟨z', hz'⟩))
  classical
  let G : ℂ × ℂ → ℂ × ℂ := fun w => if hw : w ∈ closedBall (0 : ℂ × ℂ) (R / 4) then (hex_fp w hw).choose else (0, 0)
  have hG_spec : ∀ w ∈ closedBall (0 : ℂ × ℂ) (R / 4),
      G w ∈ B ∧ G w = w - H (G w) ∧ ∀ z' ∈ B, z' = w - H z' → z' = G w := fun w hw => by
    simp only [G, hw, ↓reduceDIte]; exact (hex_fp w hw).choose_spec
  have hG_inv : ∀ w ∈ closedBall (0 : ℂ × ℂ) (R / 4), F (G w) = w := fun w hw => by
    have heq := (hG_spec w hw).2.1
    dsimp only [H] at heq
    have hsub : G w - (w - (F (G w) - G w)) = 0 := sub_eq_zero.mpr heq
    have hrew : G w - (w - (F (G w) - G w)) = F (G w) - w := by abel
    rw [hrew] at hsub
    exact sub_eq_zero.mp hsub
  have hG_lip : ∀ w₁ ∈ closedBall (0 : ℂ × ℂ) (R / 4), ∀ w₂ ∈ closedBall (0 : ℂ × ℂ) (R / 4),
      ‖G w₁ - G w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have h1 := (hG_spec w₁ hw₁).2.1
    have h2 := (hG_spec w₂ hw₂).2.1
    have hdiff : G w₁ - G w₂ = (w₁ - w₂) - (H (G w₁) - H (G w₂)) := by
      conv_lhs => rw [h1, h2]
      abel
    have htri := norm_sub_le (w₁ - w₂) (H (G w₁) - H (G w₂))
    rw [← hdiff] at htri
    have hhl := hH_lip (G w₁) (hG_spec w₁ hw₁).1 (G w₂) (hG_spec w₂ hw₂).1
    linarith
  have hG0 : G 0 = 0 := by
    have h0B : (0 : ℂ × ℂ) ∈ B := Metric.mem_closedBall_self (by positivity)
    exact ((hG_spec 0 (Metric.mem_closedBall_self (by positivity))).2.2 0 h0B (by simp [hH0])).symm
  have hG_norm : ∀ w ∈ closedBall (0 : ℂ × ℂ) (R / 4), ‖G w‖ ≤ 2 * ‖w‖ := fun w hw => by
    simpa [hG0] using hG_lip w hw 0 (Metric.mem_closedBall_self (by positivity))
  have hG_left : ∀ z ∈ closedBall (0 : ℂ × ℂ) (R / 8), G (F z) = z := by
    intro z hz
    have hzB : z ∈ B := closedBall_subset_closedBall (by linarith) hz
    have hFz : F z ∈ closedBall (0 : ℂ × ℂ) (R / 4) := by
      rw [mem_closedBall_zero_iff]
      have h1 : F z = z + H z := by dsimp [H]; abel
      have htri := norm_add_le z (H z)
      have hz8 : ‖z‖ ≤ R / 8 := mem_closedBall_zero_iff.mp hz
      have hHz := hH_norm z hzB
      rw [h1]; linarith
    exact ((hG_spec (F z) hFz).2.2 z hzB (by dsimp [H]; abel)).symm
  -- Fréchet differentiability of `G` via Neumann series inverse of `fderiv ℂ F (G w)`
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ × ℂ) (R / 4)) := by
    intro w hw
    have hw_c : w ∈ closedBall (0 : ℂ × ℂ) (R / 4) := ball_subset_closedBall hw
    have hGw_b : G w ∈ ball (0 : ℂ × ℂ) R := closedBall_subset_ball (by linarith) (hG_spec w hw_c).1
    have hFd := (hF_diff.differentiableAt (isOpen_ball.mem_nhds hGw_b)).hasFDerivAt
    set L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fderiv ℂ F (G w)
    have hL_bd : ‖(1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) - L‖ ≤ 1 / 2 := by
      rw [norm_sub_rev]; exact hderiv_bd (G w) hGw_b
    let uL : ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))ˣ := Units.oneSub (1 - L) (by linarith)
    have huL_val : (uL : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = L := by
      simp only [uL, Units.val_oneSub, sub_sub_cancel]
    let Linv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := ↑(uL⁻¹)
    have hLinv_L : Linv.comp L = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have h := uL.inv_mul; rw [huL_val] at h; exact h
    have hL_Linv : L.comp Linv = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have h := uL.mul_inv; rw [huL_val] at h; exact h
    have hLinv_bd : ‖Linv‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have hLv : L (Linv v) = v := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => T v) hL_Linv
      have hadd := norm_add_le v ((1 - L) (Linv v))
      have hrew : v + ((1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) - L) (Linv v) = Linv v := by
        simp only [sub_apply, one_apply_eq_self, hLv]; abel
      rw [hrew] at hadd
      have hop := (((1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) - L).le_opNorm (Linv v)).trans
        (mul_le_mul_of_nonneg_right hL_bd (norm_nonneg _))
      linarith
    have hGd : HasFDerivAt G Linv w := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hFd_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hFd)
        (show (0 : ℝ) < ε / 4 by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hFd_o
      have hw_lt : ‖w‖ < R / 4 := mem_ball_zero_iff.mp hw
      set δ' : ℝ := min (R / 4 - ‖w‖) (δ / 2)
      have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
      filter_upwards [Metric.ball_mem_nhds w hδ'_pos] with w' hw'
      have hdist : ‖w' - w‖ < δ' := by simpa [mem_ball, dist_eq_norm] using hw'
      have hw'_c : w' ∈ closedBall (0 : ℂ × ℂ) (R / 4) := by
        rw [mem_closedBall_zero_iff]
        have h1 := norm_add_le w (w' - w); rw [add_sub_cancel] at h1
        linarith [hdist.trans_le (min_le_left _ _)]
      have hGw_diff : ‖G w' - G w‖ ≤ 2 * ‖w' - w‖ := hG_lip w' hw'_c w hw_c
      have hGw_dist : dist (G w') (G w) < δ := by
        rw [dist_eq_norm]; linarith [hdist.trans_le (min_le_right _ _)]
      have hrem := hδ hGw_dist
      rw [hG_inv w' hw'_c, hG_inv w hw_c] at hrem
      have halg : G w' - G w - Linv (w' - w) = -Linv ((w' - w) - L (G w' - G w)) := by
        have h1 : Linv (L (G w' - G w)) = G w' - G w := by
          simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T (G w' - G w)) hLinv_L
        conv_rhs => rw [map_sub, h1]
        abel
      rw [halg, norm_neg]
      calc ‖Linv (w' - w - L (G w' - G w))‖ ≤ ‖Linv‖ * ‖w' - w - L (G w' - G w)‖ := Linv.le_opNorm _
        _ ≤ 2 * (ε / 4 * ‖G w' - G w‖) := mul_le_mul hLinv_bd hrem (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (ε / 4 * (2 * ‖w' - w‖)) := by gcongr
        _ = ε * ‖w' - w‖ := by ring
    exact hGd.differentiableAt.differentiableWithinAt
  have hjac_mul : ∀ w ∈ ball (0 : ℂ × ℂ) (R / 4), jacMat F (G w) * jacMat G w = 1 := by
    intro w hw
    have hGw_b : G w ∈ ball (0 : ℂ × ℂ) R := closedBall_subset_ball (by linarith) (hG_spec w (ball_subset_closedBall hw)).1
    have hFat := hF_diff.differentiableAt (isOpen_ball.mem_nhds hGw_b)
    have hGat := hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)
    rw [← jacMat_comp (g := F) (f := G) hFat hGat]
    have hev : (F ∘ G) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
      exact hG_inv w' (ball_subset_closedBall hw')
    rw [jacMat_congr_nhds hev]
    exact jacMat_eq_of_hasFDerivAt (hasFDerivAt_id w) (by simp) (by simp)
  refine ⟨G, fun w hw => ⟨(hG_spec w hw).1, hG_norm w hw, hG_inv w hw⟩, hG_left, hG_lip, hG_diff, hjac_mul,
    by simpa [Prod.zero_eq_mk] using hG0, ?_⟩
  intro hreal x y hx hy
  let Br := closedBall (0 : ℝ × ℝ) (R / 2)
  have hreal_H : ∀ p : ℝ × ℝ, p ∈ Br →
      H ((p.1 : ℂ), (p.2 : ℂ)) = (((H (p.1, p.2)).1.re : ℂ), ((H (p.1, p.2)).2.re : ℂ)) := fun p hp => by
    have hp_le : ‖p‖ ≤ R / 2 := mem_closedBall_zero_iff.mp hp
    have h1 : |p.1| < R := lt_of_le_of_lt ((le_max_left _ _).trans hp_le) (by linarith)
    have h2 : |p.2| < R := lt_of_le_of_lt ((le_max_right _ _).trans hp_le) (by linarith)
    have hr := hreal p.1 p.2 h1 h2
    exact Prod.ext (Complex.ext rfl (by simp [H, hr.1])) (Complex.ext rfl (by simp [H, hr.2]))
  let Txy : Br → Br := fun p =>
    ⟨(x - (H (p.1.1, p.1.2)).1.re, y - (H (p.1.1, p.1.2)).2.re), by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hpB : ((p.1.1 : ℂ), (p.1.2 : ℂ)) ∈ B := by
        rw [mem_closedBall_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real]
        exact mem_closedBall_zero_iff.mp p.2
      have hHle := hH_norm _ hpB
      have hp_le : ‖((p.1.1 : ℂ), (p.1.2 : ℂ))‖ ≤ R / 2 := mem_closedBall_zero_iff.mp hpB
      have h1 : |(H (p.1.1, p.1.2)).1.re| ≤ ‖H (p.1.1, p.1.2)‖ :=
        (Complex.abs_re_le_norm _).trans (le_max_left _ _)
      have h2 : |(H (p.1.1, p.1.2)).2.re| ≤ ‖H (p.1.1, p.1.2)‖ :=
        (Complex.abs_re_le_norm _).trans (le_max_right _ _)
      exact max_le (by linarith [abs_sub x (H (p.1.1, p.1.2)).1.re]) (by linarith [abs_sub y (H (p.1.1, p.1.2)).2.re])⟩
  have hcontr_r : ContractingWith (1 / 2 : NNReal) Txy := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have haB : ((a.1.1 : ℂ), (a.1.2 : ℂ)) ∈ B := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real]
      exact mem_closedBall_zero_iff.mp a.2
    have hbB : ((b.1.1 : ℂ), (b.1.2 : ℂ)) ∈ B := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real]
      exact mem_closedBall_zero_iff.mp b.2
    have hnorm_ab : ‖((a.1.1 : ℂ), (a.1.2 : ℂ)) - ((b.1.1 : ℂ), (b.1.2 : ℂ))‖ = ‖a.1 - b.1‖ := by
      simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, ← Complex.ofReal_sub, Complex.norm_real]
    have hlip := hH_lip _ haB _ hbB
    rw [hnorm_ab] at hlip
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change max |(x - (H (a.1.1, a.1.2)).1.re) - (x - (H (b.1.1, b.1.2)).1.re)|
        |(y - (H (a.1.1, a.1.2)).2.re) - (y - (H (b.1.1, b.1.2)).2.re)| ≤ ((1 / 2 : NNReal) : ℝ) * ‖a.1 - b.1‖
    rw [show ((1 / 2 : NNReal) : ℝ) = (1 / 2 : ℝ) by norm_num]
    refine max_le ?_ ?_
    · rw [show (x - (H (a.1.1, a.1.2)).1.re) - (x - (H (b.1.1, b.1.2)).1.re) =
          -((H (a.1.1, a.1.2) - H (b.1.1, b.1.2)).1.re) by simp, abs_neg]
      exact ((Complex.abs_re_le_norm _).trans (le_max_left _ _)).trans hlip
    · rw [show (y - (H (a.1.1, a.1.2)).2.re) - (y - (H (b.1.1, b.1.2)).2.re) =
          -((H (a.1.1, a.1.2) - H (b.1.1, b.1.2)).2.re) by simp, abs_neg]
      exact ((Complex.abs_re_le_norm _).trans (le_max_right _ _)).trans hlip
  have : CompleteSpace Br := isClosed_closedBall.completeSpace_coe
  have : Nonempty Br := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
  let pfp := hcontr_r.fixedPoint Txy
  have hpfp_eq := (congrArg Subtype.val hcontr_r.fixedPoint_isFixedPt).symm
  have hpfp_B : ((pfp.1.1 : ℂ), (pfp.1.2 : ℂ)) ∈ B := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real]
    exact mem_closedBall_zero_iff.mp pfp.2
  have hpfp_c : ((pfp.1.1 : ℂ), (pfp.1.2 : ℂ)) = ((x : ℂ), (y : ℂ)) - H ((pfp.1.1 : ℂ), (pfp.1.2 : ℂ)) := by
    rw [hreal_H pfp.1 pfp.2]
    have h1 : pfp.1.1 = x - (H (pfp.1.1, pfp.1.2)).1.re := congrArg Prod.fst hpfp_eq
    have h2 : pfp.1.2 = y - (H (pfp.1.1, pfp.1.2)).2.re := congrArg Prod.snd hpfp_eq
    ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub]
    · rw [← Complex.ofReal_sub, ← h1]
    · rw [← Complex.ofReal_sub, ← h2]
  have hxy_c : ((x : ℂ), (y : ℂ)) ∈ closedBall (0 : ℂ × ℂ) (R / 4) := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hx hy
  have heq_G : ((pfp.1.1 : ℂ), (pfp.1.2 : ℂ)) = G (x, y) := (hG_spec _ hxy_c).2.2 _ hpfp_B hpfp_c
  rw [← heq_G]; exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩

/-! ## 2. Holomorphic involutions tangent to the identity are the identity -/

/-- Any holomorphic involution `f` on `ball (0 : ℂ) R` with `f 0 = 0` and `deriv f 0 = 1`
satisfies `f z = z` on `ball (0 : ℂ) R`. -/
lemma holo_involution_eq_id {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hf0 : f 0 = 0) (hfd0 : deriv f 0 = 1)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℂ), f (f z) = z) :
    ∀ z ∈ ball (0 : ℂ) R, f z = z := by
  let g : ℂ → ℂ := fun z => f z - z
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R) := hf_diff.sub differentiableOn_id
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := hg_diff.analyticOnNhd isOpen_ball
  have hg0 : g 0 = 0 := by simp [g, hf0]
  -- Bound `g` on compact `closedBall 0 (3 * R / 4)` to apply `taylor2_spec` to `(u, v) ↦ g u`
  obtain ⟨M, hM_bd⟩ := (isCompact_closedBall (0 : ℂ) (3 * R / 4)).exists_bound_of_continuousOn
    (hg_diff.continuousOn.mono (closedBall_subset_ball (by linarith)))
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  let g2 : ℂ × ℂ → ℂ := fun z => g z.1
  have ht := taylor2_spec (f := g2) (R₀ := 3 * R / 4) (R₁ := R / 2) (R := R / 4) (M := M₀)
    (by positivity) (by linarith) (by linarith) hM₀_nn
    (fun _ _ => hg_diff.mono (ball_subset_ball (by linarith)))
    (fun u hu => differentiableOn_const (g u))
    (fun u hu _ _ => (hM_bd u (ball_subset_closedBall hu)).trans (le_max_left _ _))
  let c : ℕ → ℂ := fun n => taylor2 g2 (n, 0)
  have hc_sum : Summable (fun n : ℕ => ‖c n‖ * (R / 4) ^ n) := by
    have hcomp := ht.2.1.comp_injective (fun a b (h : (a, 0) = (b, 0)) => (Prod.mk.inj h).1)
    convert hcomp using 1; funext n; simp [c]
  have hg_eq_tsum : ∀ z : ℂ, ‖z‖ ≤ R / 4 → g z = ∑' n : ℕ, c n * z ^ n := by
    intro z hz
    have h1 := (ht.2.2.2 hz (by simp; positivity : ‖(0 : ℂ)‖ ≤ R / 4)).symm
    change g z = s2Eval (taylor2 g2) z 0 at h1
    rw [h1]; unfold s2Eval
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.2 = 0}) (fun p hp => by
      by_contra hne; simp only [Set.mem_ofPred_eq] at hne
      exact hp (by dsimp only; simp [zero_pow hne]))]
    let e : ℕ ≃ {p : ℕ × ℕ | p.2 = 0} :=
      { toFun := fun k => ⟨(k, 0), rfl⟩
        invFun := fun x => x.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext rfl hab.symm) }
    rw [← e.tsum_eq]; congr 1; funext n; simp [e, c]
  have hc_all_zero : ∀ n : ℕ, c n = 0 := by
    by_contra hne; push Not at hne
    let m : ℕ := Nat.find hne
    have hm_ne : c m ≠ 0 := Nat.find_spec hne
    have hm_min : ∀ k < m, c k = 0 := fun k hk => by
      by_contra hck; exact Nat.find_min hne hk hck
    have hc0 : c 0 = 0 := by
      have h0 := hg_eq_tsum 0 (by simp; positivity)
      rw [hg0, tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])] at h0
      simpa using h0.symm
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0] at hm_ne; exact hm_ne hc0
    -- Show `g z / z ^ m → c m` as `z → 0` in `𝓝[≠] 0`
    have hlead : Tendsto (fun z : ℂ => g z / z ^ m) (𝓝[≠] (0 : ℂ)) (𝓝 (c m)) := by
      set S : ℝ := ∑' n : ℕ, ‖c n‖ * (R / 4) ^ n
      have hbd : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ‖g z / z ^ m - c m‖ ≤ (S / (R / 4) ^ (m + 1)) * ‖z‖ := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < R / 4)),
          self_mem_nhdsWithin] with z hz hz0
        have hz_le : ‖z‖ ≤ R / 4 := (mem_ball_zero_iff.mp hz).le
        have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz0
        have hsum_z : Summable (fun n : ℕ => c n * z ^ n) :=
          Summable.of_norm_bounded hc_sum fun n => by
            rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_le n) (norm_nonneg _)
        have hsplit : g z - c m * z ^ m = ∑' n : ℕ, (if m + 1 ≤ n then c n * z ^ n else 0) := by
          rw [hg_eq_tsum z hz_le]
          have hfin : c m * z ^ m = ∑' n : ℕ, (if n = m then c n * z ^ n else 0) := by
            rw [tsum_eq_single m (fun n hn => by simp [hn])]; simp
          have hs1 : Summable (fun n : ℕ => if n = m then c n * z ^ n else 0) :=
            summable_of_ne_finset_zero (s := {m}) fun n hn => by simp [Finset.mem_singleton.not.mp hn]
          have hs2 : Summable (fun n : ℕ => if m + 1 ≤ n then c n * z ^ n else 0) :=
            Summable.of_norm_bounded hsum_z.norm fun n => by
              split_ifs
              · exact le_rfl
              · rw [norm_zero]; exact norm_nonneg _
          have hadd := hs1.tsum_add hs2
          have hpt : (fun n : ℕ => (if n = m then c n * z ^ n else 0) + (if m + 1 ≤ n then c n * z ^ n else 0)) =
              fun n : ℕ => c n * z ^ n := by
            funext n
            by_cases hlt : n < m
            · have h1 : n ≠ m := by omega
              have h2 : ¬ (m + 1 ≤ n) := by omega
              simp [h1, h2, hm_min n hlt]
            · by_cases heq : n = m
              · subst heq; simp
              · have hge : m + 1 ≤ n := by omega
                simp [heq, hge]
          rw [hpt] at hadd; rw [hadd, ← hfin]; ring
        have hdiv : g z / z ^ m - c m = (g z - c m * z ^ m) / z ^ m := by field_simp [hzm_ne]
        rw [hdiv, norm_div, norm_pow, hsplit]
        have hs_tail : Summable (fun n : ℕ => if m + 1 ≤ n then c n * z ^ n else 0) :=
          Summable.of_norm_bounded hsum_z.norm fun n => by
            split_ifs
            · exact le_rfl
            · rw [norm_zero]; exact norm_nonneg _
        have hterm_le : ∀ n : ℕ, ‖if m + 1 ≤ n then c n * z ^ n else 0‖ ≤
            (‖z‖ ^ (m + 1) / (R / 4) ^ (m + 1)) * (‖c n‖ * (R / 4) ^ n) := fun n => by
          split_ifs with hge
          · rw [norm_mul, norm_pow]
            have hrat : (‖z‖ / (R / 4)) ^ n ≤ (‖z‖ / (R / 4)) ^ (m + 1) :=
              pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr hz_le) hge
            have hpow : ‖z‖ ^ n = (‖z‖ / (R / 4)) ^ n * (R / 4) ^ n := by
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (by positivity))]
            rw [hpow]
            calc ‖c n‖ * ((‖z‖ / (R / 4)) ^ n * (R / 4) ^ n)
                = (‖z‖ / (R / 4)) ^ n * (‖c n‖ * (R / 4) ^ n) := by ring
              _ ≤ (‖z‖ / (R / 4)) ^ (m + 1) * (‖c n‖ * (R / 4) ^ n) :=
                  mul_le_mul_of_nonneg_right hrat (by positivity)
              _ = (‖z‖ ^ (m + 1) / (R / 4) ^ (m + 1)) * (‖c n‖ * (R / 4) ^ n) := by rw [div_pow]
          · rw [norm_zero]; positivity
        have hts : ‖∑' n : ℕ, (if m + 1 ≤ n then c n * z ^ n else 0)‖ ≤
            (‖z‖ ^ (m + 1) / (R / 4) ^ (m + 1)) * S := by
          calc _ ≤ ∑' n, ‖if m + 1 ≤ n then c n * z ^ n else 0‖ := norm_tsum_le_tsum_norm hs_tail.norm
            _ ≤ ∑' n, (‖z‖ ^ (m + 1) / (R / 4) ^ (m + 1)) * (‖c n‖ * (R / 4) ^ n) :=
                hs_tail.norm.tsum_le_tsum hterm_le (hc_sum.mul_left _)
            _ = (‖z‖ ^ (m + 1) / (R / 4) ^ (m + 1)) * S := by rw [tsum_mul_left]
        have hzm_pos : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.mpr hz0) m
        rw [div_le_iff₀ hzm_pos]
        calc ‖∑' n : ℕ, (if m + 1 ≤ n then c n * z ^ n else 0)‖
            ≤ (‖z‖ ^ (m + 1) / (R / 4) ^ (m + 1)) * S := hts
          _ = (S / (R / 4) ^ (m + 1)) * ‖z‖ * ‖z‖ ^ m := by rw [pow_succ]; ring
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hbd, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
        (by positivity : (0 : ℝ) < ε / (S / (R / 4) ^ (m + 1) + 1)))] with z hzb hze
      rw [dist_eq_norm]
      have hS_nn : 0 ≤ S / (R / 4) ^ (m + 1) := div_nonneg (tsum_nonneg fun _ => by positivity) (by positivity)
      have hz_lt : ‖z‖ < ε / (S / (R / 4) ^ (m + 1) + 1) := mem_ball_zero_iff.mp hze
      have h1 : ‖z‖ * (S / (R / 4) ^ (m + 1) + 1) < ε := (lt_div_iff₀ (by linarith)).mp hz_lt
      nlinarith [norm_nonneg z]
    -- `f z / z → 1` as `z → 0` in `𝓝[≠] 0`, hence `f z` tends to `𝓝[≠] 0`
    have hf_ratio : Tendsto (fun z : ℂ => f z / z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have hsl := hasDerivAt_iff_tendsto_slope_zero.mp
        ((hf_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).hasDerivAt)
      rw [hfd0] at hsl
      simpa [hf0, div_eq_inv_mul] using hsl
    have hf_punct : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt f 0 := (hf_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).continuousAt
        simpa [hf0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hf_ratio.eventually_ne one_ne_zero, self_mem_nhdsWithin] with z hfz hz0
        intro h0; rw [h0, zero_div] at hfz; exact hfz rfl
    have hcomp_lead : Tendsto (fun z : ℂ => g z / z ^ m + (g (f z) / (f z) ^ m) * (f z / z) ^ m)
        (𝓝[≠] (0 : ℂ)) (𝓝 (c m + c m * 1 ^ m)) :=
      hlead.add ((hlead.comp hf_punct).mul (hf_ratio.pow m))
    have hev_zero : (fun z : ℂ => g z / z ^ m + (g (f z) / (f z) ^ m) * (f z / z) ^ m) =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
      filter_upwards [nhdsWithin_le_nhds hinv, hf_punct.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with z hz hfz hz0
      have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz0
      have hfzm_ne : f z ^ m ≠ 0 := pow_ne_zero m hfz
      change g z / z ^ m + (g (f z) / (f z) ^ m) * (f z / z) ^ m = 0
      rw [div_pow]
      have hcancel : g (f z) / f z ^ m * (f z ^ m / z ^ m) = g (f z) / z ^ m := by field_simp [hfzm_ne, hzm_ne]
      rw [hcancel, ← add_div, show g z + g (f z) = f (f z) - z by dsimp [g]; ring, hz, sub_self, zero_div]
    have h2cm : c m + c m * 1 ^ m = 0 :=
      tendsto_nhds_unique (hcomp_lead.congr' hev_zero) tendsto_const_nhds
    simp only [one_pow, mul_one] at h2cm
    have hcm0 : c m = 0 := by
      have : (2 : ℂ) * c m = 0 := by linear_combination h2cm
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact hm_ne hcm0
  have hg_ev0 : g =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < R / 4)] with z hz
    rw [hg_eq_tsum z (mem_ball_zero_iff.mp hz).le]
    simp [hc_all_zero]
  intro z hz
  exact sub_eq_zero.mp (hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball
    (Metric.mem_ball_self hR) hg_ev0 hz)

end SmallParameterStandardMap.ReturnGeom.R02
