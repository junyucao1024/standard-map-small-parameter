module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2a2_MoserEval

@[expose] public section

/-!
# `R02` Stage 2c2b1: Jacobian Determinant Identity and Torus Averages

1. Proves `jacMat_moserSigma_det_one`: the Moser normal form map `σ_h(u, v) = (e^{h A(uv)} u, e^{-h A(uv)} v)`
   is holomorphic with `det Dσ_h ≡ 1`.
2. Derives the Jacobian determinant identity `moser_det_identity` relating `J(u, v) - J(σ_h(u, v))`
   to `B(uv)` and `B'(uv)` on `ball 0 r₁`.
3. Proves the two torus-average formulas `circle_avg_s2Eval_sub_scale` and `circle_avg_h1_derivs`
   over `(e^{it} w, e^{-it} ρ)` (`t ∈ [0, 2π]`).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. `det Dσ_h = 1` and the Jacobian determinant identity -/

private lemma hasFDerivAt_prod_mul (z : ℂ × ℂ) :
    HasFDerivAt (fun w : ℂ × ℂ => w.1 * w.2)
      (z.2 • ContinuousLinearMap.fst ℂ ℂ ℂ + z.1 • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
  have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := z)).mul (hasFDerivAt_snd (𝕜 := ℂ) (p := z))
  have heq : z.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + z.2 • ContinuousLinearMap.fst ℂ ℂ ℂ =
      z.2 • ContinuousLinearMap.fst ℂ ℂ ℂ + z.1 • ContinuousLinearMap.snd ℂ ℂ ℂ := add_comm _ _
  rw [← heq]
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

/-- The Moser hyperbolic normal form map `σ_h` is holomorphic with unit Jacobian determinant on `ball 0 r`. -/
lemma jacMat_moserSigma_det_one {r h : ℝ} (hr : 0 < r) {zA : ℕ × ℕ → ℂ}
    (hzA : HasS2Norm r zA) (hiA : IsISeries zA) {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) r) :
    DifferentiableAt ℂ (moserSigma h zA) z ∧ (jacMat (moserSigma h zA) z).det = 1 := by
  have hz_lt : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hz
  have h1 : ‖z.1‖ < r := (le_max_left _ _).trans_lt hz_lt
  have h2 : ‖z.2‖ < r := (le_max_right _ _).trans_lt hz_lt
  have hprod_mem : z.1 * z.2 ∈ ball (0 : ℂ) (r ^ 2) := by
    rw [mem_ball_zero_iff, norm_mul, sq]; exact mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
  have hA_diff : DifferentiableAt ℂ (moserA zA) (z.1 * z.2) :=
    ((differentiableOn_const (1 : ℂ)).add (iSeries1D_spec hr hzA hiA).1).differentiableAt
      (isOpen_ball.mem_nhds hprod_mem)
  set a' : ℂ := deriv (moserA zA) (z.1 * z.2)
  set lam : ℂ := Complex.exp ((h : ℂ) * moserA zA (z.1 * z.2))
  set lami : ℂ := Complex.exp (-((h : ℂ) * moserA zA (z.1 * z.2)))
  have hlam_prod : lam * lami = 1 := by
    dsimp [lam, lami]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hA_comp : HasFDerivAt (fun w : ℂ × ℂ => (h : ℂ) * moserA zA (w.1 * w.2))
      (((h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       ((h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
    have hcomp := (hA_diff.hasDerivAt.const_mul (h : ℂ)).hasFDerivAt.comp z (hasFDerivAt_prod_mul z)
    have heq : ContinuousLinearMap.toSpanSingleton ℂ ((h : ℂ) * deriv (moserA zA) (z.1 * z.2)) ∘SL
        (z.2 • ContinuousLinearMap.fst ℂ ℂ ℂ + z.1 • ContinuousLinearMap.snd ℂ ℂ ℂ) =
        ((h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ((h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, a']
      ring
    rw [heq] at hcomp; exact hcomp
  have hexp_pos : HasFDerivAt (fun w : ℂ × ℂ => Complex.exp ((h : ℂ) * moserA zA (w.1 * w.2)))
      ((lam * (h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (lam * (h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
    have hcomp := (Complex.hasDerivAt_exp _).hasFDerivAt.comp z hA_comp
    have heq : ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((h : ℂ) * moserA zA (z.1 * z.2))) ∘SL
        (((h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
         ((h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) =
        (lam * (h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (lam * (h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, lam]
      ring
    rw [heq] at hcomp; exact hcomp
  have hexp_neg : HasFDerivAt (fun w : ℂ × ℂ => Complex.exp (-((h : ℂ) * moserA zA (w.1 * w.2))))
      ((-lami * (h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (-lami * (h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
    have hcomp := (Complex.hasDerivAt_exp _).hasFDerivAt.comp z hA_comp.neg
    change HasFDerivAt (fun w : ℂ × ℂ => Complex.exp (-((h : ℂ) * moserA zA (w.1 * w.2))))
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (-((h : ℂ) * moserA zA (z.1 * z.2)))) ∘SL
        (-(((h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
           ((h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ))) z at hcomp
    have heq : ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (-((h : ℂ) * moserA zA (z.1 * z.2)))) ∘SL
        (-(((h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
           ((h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ)) =
        (-lami * (h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (-lami * (h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        add_apply, smul_apply, neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, lami]
      ring
    rw [heq] at hcomp; exact hcomp
  have hf1 : HasFDerivAt (fun w : ℂ × ℂ => (moserSigma h zA w).1)
      ((lam * (1 + (h : ℂ) * a' * z.1 * z.2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (lam * (h : ℂ) * a' * z.1 ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
    have hm := hexp_pos.mul (hasFDerivAt_fst (𝕜 := ℂ) (p := z))
    have heq : lam • ContinuousLinearMap.fst ℂ ℂ ℂ +
        z.1 • ((lam * (h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
               (lam * (h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) =
        (lam * (1 + (h : ℂ) * a' * z.1 * z.2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (lam * (h : ℂ) * a' * z.1 ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    change HasFDerivAt (fun w : ℂ × ℂ => Complex.exp ((h : ℂ) * moserA zA (w.1 * w.2)) * w.1) _ z
    rw [← heq]; exact hm
  have hf2 : HasFDerivAt (fun w : ℂ × ℂ => (moserSigma h zA w).2)
      ((-lami * (h : ℂ) * a' * z.2 ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (lami * (1 - (h : ℂ) * a' * z.1 * z.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
    have hm := hexp_neg.mul (hasFDerivAt_snd (𝕜 := ℂ) (p := z))
    have heq : lami • ContinuousLinearMap.snd ℂ ℂ ℂ +
        z.2 • ((-lami * (h : ℂ) * a' * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
               (-lami * (h : ℂ) * a' * z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) =
        (-lami * (h : ℂ) * a' * z.2 ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (lami * (1 - (h : ℂ) * a' * z.1 * z.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    change HasFDerivAt (fun w : ℂ × ℂ => Complex.exp (-((h : ℂ) * moserA zA (w.1 * w.2))) * w.2) _ z
    rw [← heq]; exact hm
  have hfull : HasFDerivAt (moserSigma h zA) _ z :=
    (hf1.prodMk hf2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hjac := jacMat_eq_of_hasFDerivAt (M := !![lam * (1 + (h : ℂ) * a' * z.1 * z.2), lam * (h : ℂ) * a' * z.1 ^ 2;
      -lami * (h : ℂ) * a' * z.2 ^ 2, lami * (1 - (h : ℂ) * a' * z.1 * z.2)]) hfull
    (by simp [smul_eq_mul]) (by simp [smul_eq_mul])
  refine ⟨hfull.differentiableAt, ?_⟩
  rw [hjac, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hlam_prod

/-- Jacobian determinant identity on `ball 0 r₁` relating `J(z) - J(σ_h(z))` to `B(uv)` and `B'(uv)`. -/
lemma moser_det_identity {K r r₁ : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁) (hr₁_le : r₁ ≤ r / 4)
    {U₁ U₂ zA : ℕ × ℕ → ℂ} {B : ℂ → ℂ}
    (hU1 : HasS2Norm r U₁) (hU2 : HasS2Norm r U₂) (hzA : HasS2Norm r zA) (hiA : IsISeries zA)
    (hB_diff : DifferentiableOn ℂ B (ball (0 : ℂ) (r ^ 2)))
    (hconj_diff : DifferentiableOn ℂ (saddleConjugated K) (ball (0 : ℂ × ℂ) (1 / 5)))
    (hconj_det : ∀ w ∈ ball (0 : ℂ × ℂ) (1 / 5), (jacMat (saddleConjugated K) w).det = 1)
    (heval : ∀ z ∈ ball (0 : ℂ × ℂ) r₁,
      ‖(moserPhi U₁ U₂ z).1‖ ≤ 1 / 12 ∧ ‖(moserPhi U₁ U₂ z).2‖ ≤ 1 / 12 ∧
      ‖(moserSigma (Splitting.R01.hSaddle K) zA z).1‖ ≤ r / 2 ∧
      ‖(moserSigma (Splitting.R01.hSaddle K) zA z).2‖ ≤ r / 2 ∧
      (saddleConjugated K (moserPhi U₁ U₂ z)).1 = (moserPhi U₁ U₂ (moserSigma (Splitting.R01.hSaddle K) zA z)).1 ∧
      (saddleConjugated K (moserPhi U₁ U₂ z)).2 =
        (moserPhi U₁ U₂ (moserSigma (Splitting.R01.hSaddle K) zA z)).2 + z.2 * B (z.1 * z.2))
    {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) r₁) :
    let h := Splitting.R01.hSaddle K
    let Φ := moserPhi U₁ U₂
    let σ := moserSigma h zA
    let h1 : ℂ × ℂ → ℂ := fun w => (Φ (σ w)).1
    (jacMat Φ z).det - (jacMat Φ (σ z)).det =
      fderiv ℂ h1 z (1, 0) * (B (z.1 * z.2) + z.1 * z.2 * deriv B (z.1 * z.2)) -
      fderiv ℂ h1 z (0, 1) * (z.2 ^ 2 * deriv B (z.1 * z.2)) := by
  intro h Φ σ h1
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ × ℂ) r) :=
    (differentiableOn_fst.add (s2Eval_differentiableOn hr hU1)).prodMk
      (differentiableOn_snd.add (s2Eval_differentiableOn hr hU2))
  have hz_r : z ∈ ball (0 : ℂ × ℂ) r := ball_subset_ball (by linarith) hz
  have hΦ_at : DifferentiableAt ℂ Φ z := hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hz_r)
  have hΦz_mem : Φ z ∈ ball (0 : ℂ × ℂ) (1 / 5) := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt ((heval z hz).1.trans_lt (by norm_num)) ((heval z hz).2.1.trans_lt (by norm_num))
  have hF_at : DifferentiableAt ℂ (saddleConjugated K) (Φ z) :=
    hconj_diff.differentiableAt (isOpen_ball.mem_nhds hΦz_mem)
  have hσ_at := jacMat_moserSigma_det_one (h := h) hr hzA hiA hz_r
  have hσz_mem : σ z ∈ ball (0 : ℂ × ℂ) r := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt ((heval z hz).2.2.1.trans_lt (by linarith)) ((heval z hz).2.2.2.1.trans_lt (by linarith))
  have hΦσ_at : DifferentiableAt ℂ Φ (σ z) := hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hσz_mem)
  have hprod_mem : z.1 * z.2 ∈ ball (0 : ℂ) (r ^ 2) := by
    have hz_lt : ‖z‖ < r := by simpa [mem_ball_zero_iff] using hz_r
    rw [mem_ball_zero_iff, norm_mul, sq]
    exact mul_lt_mul'' ((le_max_left _ _).trans_lt hz_lt) ((le_max_right _ _).trans_lt hz_lt) (norm_nonneg _) (norm_nonneg _)
  have hB_at : DifferentiableAt ℂ B (z.1 * z.2) := hB_diff.differentiableAt (isOpen_ball.mem_nhds hprod_mem)
  let G : ℂ × ℂ → ℂ := fun w => w.2 * B (w.1 * w.2)
  have hG_fderiv : HasFDerivAt G
      ((z.2 ^ 2 * deriv B (z.1 * z.2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (B (z.1 * z.2) + z.1 * z.2 * deriv B (z.1 * z.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
    have hBc := hB_at.hasDerivAt.hasFDerivAt.comp z (hasFDerivAt_prod_mul z)
    have hm := (hasFDerivAt_snd (𝕜 := ℂ) (p := z)).mul hBc
    have heq : z.2 • (ContinuousLinearMap.toSpanSingleton ℂ (deriv B (z.1 * z.2)) ∘SL
          (z.2 • ContinuousLinearMap.fst ℂ ℂ ℂ + z.1 • ContinuousLinearMap.snd ℂ ℂ ℂ)) +
        B (z.1 * z.2) • ContinuousLinearMap.snd ℂ ℂ ℂ =
        (z.2 ^ 2 * deriv B (z.1 * z.2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (B (z.1 * z.2) + z.1 * z.2 * deriv B (z.1 * z.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [← heq]; exact hm
  let H2 : ℂ × ℂ → ℂ := fun w => (Φ (σ w)).2
  have hcomp_at : DifferentiableAt ℂ (Φ ∘ σ) z := DifferentiableAt.comp (g := Φ) (f := σ) z hΦσ_at hσ_at.1
  have hh1_at : DifferentiableAt ℂ h1 z := differentiableAt_fst.comp z hcomp_at
  have hH2_at : DifferentiableAt ℂ H2 z := differentiableAt_snd.comp z hcomp_at
  have heq_nhds : (saddleConjugated K ∘ Φ) =ᶠ[𝓝 z] (fun w => (h1 w, H2 w + G w)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact Prod.ext (heval w hw).2.2.2.2.1 (heval w hw).2.2.2.2.2
  have hjac_eq := jacMat_congr_nhds heq_nhds
  rw [jacMat_comp (g := saddleConjugated K) (f := Φ) hF_at hΦ_at] at hjac_eq
  have hdet_lhs : (jacMat (saddleConjugated K) (Φ z) * jacMat Φ z).det = (jacMat Φ z).det := by
    rw [Matrix.det_mul, hconj_det (Φ z) hΦz_mem, one_mul]
  have hrhs_fderiv : HasFDerivAt (fun w => (h1 w, H2 w + G w))
      ((fderiv ℂ h1 z).prod (fderiv ℂ H2 z +
        ((z.2 ^ 2 * deriv B (z.1 * z.2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
         (B (z.1 * z.2) + z.1 * z.2 * deriv B (z.1 * z.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ))) z :=
    (hh1_at.hasFDerivAt.prodMk (hH2_at.hasFDerivAt.add hG_fderiv)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hcomp_fderiv : HasFDerivAt (Φ ∘ σ) ((fderiv ℂ h1 z).prod (fderiv ℂ H2 z)) z :=
    (hh1_at.hasFDerivAt.prodMk hH2_at.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hdet_comp : (jacMat (Φ ∘ σ) z).det = (jacMat Φ (σ z)).det := by
    rw [jacMat_comp (g := Φ) (f := σ) hΦσ_at hσ_at.1, Matrix.det_mul, hσ_at.2, mul_one]
  have hjac_rhs : jacMat (fun w => (h1 w, H2 w + G w)) z =
      !![fderiv ℂ h1 z (1, 0), fderiv ℂ h1 z (0, 1);
         fderiv ℂ H2 z (1, 0) + z.2 ^ 2 * deriv B (z.1 * z.2),
         fderiv ℂ H2 z (0, 1) + (B (z.1 * z.2) + z.1 * z.2 * deriv B (z.1 * z.2))] :=
    jacMat_eq_of_hasFDerivAt hrhs_fderiv (by simp [smul_eq_mul]) (by simp [smul_eq_mul])
  have hjac_comp : jacMat (Φ ∘ σ) z =
      !![fderiv ℂ h1 z (1, 0), fderiv ℂ h1 z (0, 1); fderiv ℂ H2 z (1, 0), fderiv ℂ H2 z (0, 1)] :=
    jacMat_eq_of_hasFDerivAt hcomp_fderiv (by simp) (by simp)
  have hdet_eq := congrArg Matrix.det hjac_eq
  rw [hdet_lhs, hjac_rhs] at hdet_eq
  conv_rhs at hdet_eq => rw [Matrix.det_fin_two]
  rw [← hdet_comp, hjac_comp]
  conv_lhs => arg 2; rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet_eq ⊢
  linear_combination hdet_eq

/-! ## 2. Torus integration formulas -/

lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hk_ne : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))
      have h2 := ((Complex.hasDerivAt_exp _).comp t h1).div_const (Complex.I * (k : ℂ))
      simpa [mul_div_cancel_right₀ _ hk_ne] using h2
    have hcont : Continuous (fun s : ℝ => Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have hrew : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2pi]; simp

lemma norm_exp_I_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma norm_exp_neg_I_real (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma circle_avg_s2Eval_sub_scale {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    {c : ℕ × ℕ → ℂ} (hc : HasS2Norm R c) {lam w : ℂ} (hlam : lam ≠ 0)
    (hw : ‖w‖ ≤ ρ) (hlam_u : ‖lam‖ * ρ ≤ R) (hlam_v : ‖lam⁻¹‖ * ρ ≤ R) (hρR : ρ ≤ R) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (s2Eval c (Complex.exp (Complex.I * (t : ℂ)) * w) (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) -
       s2Eval c (lam * (Complex.exp (Complex.I * (t : ℂ)) * w))
         (lam⁻¹ * (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)))) = 0 := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [intervalIntegral.integral_of_le h2pi_nn]
  let term : ℕ × ℕ → ℝ → ℂ := fun p t =>
    c p * (1 - lam ^ ((p.1 : ℤ) - (p.2 : ℤ))) * w ^ p.1 * (ρ : ℂ) ^ p.2 *
      Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (t : ℂ))
  have hpt : ∀ t : ℝ,
      s2Eval c (Complex.exp (Complex.I * (t : ℂ)) * w) (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) -
      s2Eval c (lam * (Complex.exp (Complex.I * (t : ℂ)) * w))
        (lam⁻¹ * (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ))) = ∑' p : ℕ × ℕ, term p t := fun t => by
    have h1 : ‖Complex.exp (Complex.I * (t : ℂ)) * w‖ ≤ R := by
      rw [norm_mul, norm_exp_I_real, one_mul]; linarith
    have h2 : ‖Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)‖ ≤ R := by
      rw [norm_mul, norm_exp_neg_I_real, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]; exact hρR
    have h3 : ‖lam * (Complex.exp (Complex.I * (t : ℂ)) * w)‖ ≤ R := by
      rw [norm_mul, norm_mul, norm_exp_I_real, one_mul]
      exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans hlam_u
    have h4 : ‖lam⁻¹ * (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ))‖ ≤ R := by
      rw [norm_mul, norm_mul, norm_exp_neg_I_real, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact hlam_v
    unfold s2Eval
    rw [← (summable_s2Eval hR.le hc h1 h2).tsum_sub (summable_s2Eval hR.le hc h3 h4)]
    congr 1; funext ⟨m, n⟩
    dsimp only [term]
    have hexp_mn : Complex.exp (Complex.I * (t : ℂ)) ^ m * Complex.exp (-Complex.I * (t : ℂ)) ^ n =
        Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hlam_mn : lam ^ m * (lam⁻¹) ^ n = lam ^ ((m : ℤ) - (n : ℤ)) := by
      rw [inv_pow, ← zpow_natCast lam m, ← zpow_natCast lam n, ← zpow_neg, ← zpow_add₀ hlam, ← sub_eq_add_neg]
    calc c (m, n) * (Complex.exp (Complex.I * (t : ℂ)) * w) ^ m * (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) ^ n -
          c (m, n) * (lam * (Complex.exp (Complex.I * (t : ℂ)) * w)) ^ m *
            (lam⁻¹ * (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ))) ^ n
        = c (m, n) * (1 - lam ^ m * (lam⁻¹) ^ n) * w ^ m * (ρ : ℂ) ^ n *
            (Complex.exp (Complex.I * (t : ℂ)) ^ m * Complex.exp (-Complex.I * (t : ℂ)) ^ n) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
      _ = _ := by rw [hexp_mn, hlam_mn]
  simp_rw [hpt]
  have hint_p : ∀ p : ℕ × ℕ, Integrable (term p) (volume.restrict (Ioc 0 (2 * Real.pi))) := fun p =>
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm_le : ∀ p : ℕ × ℕ, ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖term p t‖ ≤
      (2 * Real.pi) * (2 * (‖c p‖ * R ^ (p.1 + p.2))) := fun ⟨m, n⟩ => by
    have hbd_t : ∀ t : ℝ, ‖term (m, n) t‖ ≤ 2 * (‖c (m, n)‖ * R ^ (m + n)) := fun t => by
      dsimp only [term]
      have hexp1 : ‖Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [norm_mul, hexp1, mul_one, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      have hpow1 : ‖w‖ ^ m * ρ ^ n ≤ R ^ (m + n) := by
        rw [pow_add]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw.trans hρR) m)
          (pow_le_pow_left₀ hρ.le hρR n) (by positivity) (by positivity)
      have hpow2 : ‖lam ^ ((m : ℤ) - (n : ℤ))‖ * (‖w‖ ^ m * ρ ^ n) ≤ R ^ (m + n) := by
        rw [norm_zpow, sub_eq_add_neg, zpow_add₀ (norm_ne_zero_iff.mpr hlam), zpow_neg,
          zpow_natCast, zpow_natCast, ← inv_pow, ← norm_inv]
        calc ‖lam‖ ^ m * ‖lam⁻¹‖ ^ n * (‖w‖ ^ m * ρ ^ n)
            = (‖lam‖ * ‖w‖) ^ m * (‖lam⁻¹‖ * ρ) ^ n := by rw [mul_pow, mul_pow]; ring
          _ ≤ R ^ m * R ^ n := mul_le_mul
              (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans hlam_u) m)
              (pow_le_pow_left₀ (by positivity) hlam_v n) (by positivity) (by positivity)
          _ = R ^ (m + n) := (pow_add R m n).symm
      have htri := norm_sub_le (1 : ℂ) (lam ^ ((m : ℤ) - (n : ℤ)))
      rw [norm_one] at htri
      calc ‖c (m, n)‖ * ‖1 - lam ^ ((m : ℤ) - (n : ℤ))‖ * ‖w‖ ^ m * ρ ^ n
          = ‖c (m, n)‖ * (‖1 - lam ^ ((m : ℤ) - (n : ℤ))‖ * (‖w‖ ^ m * ρ ^ n)) := by ring
        _ ≤ ‖c (m, n)‖ * ((1 + ‖lam ^ ((m : ℤ) - (n : ℤ))‖) * (‖w‖ ^ m * ρ ^ n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htri (by positivity)) (norm_nonneg _)
        _ = ‖c (m, n)‖ * (‖w‖ ^ m * ρ ^ n + ‖lam ^ ((m : ℤ) - (n : ℤ))‖ * (‖w‖ ^ m * ρ ^ n)) := by ring
        _ ≤ ‖c (m, n)‖ * (R ^ (m + n) + R ^ (m + n)) :=
            mul_le_mul_of_nonneg_left (add_le_add hpow1 hpow2) (norm_nonneg _)
        _ = 2 * (‖c (m, n)‖ * R ^ (m + n)) := by ring
    calc ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖term (m, n) t‖
        ≤ ∫ _t in Ioc (0 : ℝ) (2 * Real.pi), (2 * (‖c (m, n)‖ * R ^ (m + n))) :=
          MeasureTheory.setIntegral_mono_on (hint_p (m, n)).norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc (fun t _ => hbd_t t)
      _ = (2 * Real.pi) * (2 * (‖c (m, n)‖ * R ^ (m + n))) := by
          rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h2pi_nn, smul_eq_mul]
  have hsum_int : Summable (fun p : ℕ × ℕ => ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖term p t‖) :=
    Summable.of_nonneg_of_le (fun p => MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
      hnorm_le ((hc.mul_left 2).mul_left (2 * Real.pi))
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_p hsum_int]
  have hzero : ∀ p : ℕ × ℕ, ∫ t in Ioc (0 : ℝ) (2 * Real.pi), term p t = 0 := fun ⟨m, n⟩ => by
    rw [← intervalIntegral.integral_of_le h2pi_nn]
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    split_ifs with hmn
    · rw [hmn, zpow_zero, sub_self, mul_zero, zero_mul, zero_mul, zero_mul]
    · rw [mul_zero]
  simp_rw [hzero, tsum_zero]

lemma circle_avg_h1_derivs {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ < R)
    {d : ℕ × ℕ → ℂ} (hd : HasS2Norm R d) {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) :
    let H : ℂ → ℂ := fun z => ∑' k : ℕ, d (k + 1, k) * (ρ : ℂ) ^ k * z ^ (k + 1)
    let H' : ℂ → ℂ := fun z => ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * d (k + 1, k) * (ρ : ℂ) ^ k * z ^ k
    HasDerivAt H (H' w) w ∧
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2)
        (Complex.exp (Complex.I * (t : ℂ)) * w, Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) (1, 0) =
      (2 * Real.pi : ℂ) * H' w ∧
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) ^ 2 *
        fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2)
          (Complex.exp (Complex.I * (t : ℂ)) * w, Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) (0, 1) =
      (2 * Real.pi : ℂ) * ((ρ : ℂ) * w * H' w - (ρ : ℂ) * H w) := by
  intro H H'
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hw_lt : ‖w‖ < ρ := mem_ball_zero_iff.mp hw
  let d1 : ℕ × ℕ → ℂ := s2Group 1 d
  have hd1 : HasS2Norm R d1 := hasS2Norm_group hR.le hd 1
  have hH_eq : ∀ z : ℂ, H z = s2Eval d1 z (ρ : ℂ) := fun z => by
    unfold H s2Eval d1 s2Group
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = 1}) (fun p hp => by
      by_contra hne; simp only [Set.mem_ofPred_eq] at hne
      exact hp (by dsimp only; simp only [hne, ↓reduceIte, zero_mul]))]
    let e : ℕ ≃ {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = 1} :=
      { toFun := fun k => ⟨(k + 1, k), by change ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1; push_cast; ring⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext (by dsimp only; simp only [Set.mem_ofPred_eq] at hab; omega) rfl) }
    rw [← e.tsum_eq]; congr 1; funext k; simp [e]; ring
  have hH'_eq : ∀ z : ℂ, H' z = ∑' p : ℕ × ℕ, (p.1 : ℂ) * d1 p * z ^ (p.1 - 1) * (ρ : ℂ) ^ p.2 := fun z => by
    unfold H' d1 s2Group
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = 1}) (fun p hp => by
      by_contra hne; simp only [Set.mem_ofPred_eq] at hne
      exact hp (by dsimp only; simp only [hne, ↓reduceIte, mul_zero, zero_mul]))]
    let e : ℕ ≃ {p : ℕ × ℕ | (p.1 : ℤ) - (p.2 : ℤ) = 1} :=
      { toFun := fun k => ⟨(k + 1, k), by change ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1; push_cast; ring⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext (by dsimp only; simp only [Set.mem_ofPred_eq] at hab; omega) rfl) }
    rw [← e.tsum_eq]; congr 1; funext k; simp [e]; ring
  have hH_deriv : HasDerivAt H (H' w) w := by
    have hpt : (w, (ρ : ℂ)) ∈ ball (0 : ℂ × ℂ) R := by
      rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact max_lt (hw_lt.trans hρR) hρR
    have hfd := s2Eval_hasFDerivAt hR hd1 hpt
    have hcomp := hfd.comp_hasDerivAt (f := fun z : ℂ => (z, (ρ : ℂ))) w
      ((hasDerivAt_id' w).prodMk (hasDerivAt_const w (ρ : ℂ)))
    have hfun : (fun z : ℂ => s2Eval d1 z (ρ : ℂ)) = H := funext fun z => (hH_eq z).symm
    have hval : ((∑' p, (p.1 : ℂ) * d1 p * w ^ (p.1 - 1) * (ρ : ℂ) ^ p.2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (∑' p, (p.2 : ℂ) * d1 p * w ^ p.1 * (ρ : ℂ) ^ (p.2 - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (1, 0) = H' w := by
      simp [hH'_eq w]
    rw [hval] at hcomp
    simpa [Function.comp_def, hfun] using hcomp
  have hsum_deg1 : Summable (fun p : ℕ × ℕ => ((p.1 + p.2 : ℕ) : ℝ) * ‖d p‖ * ρ ^ (p.1 + p.2)) := by
    have hq_pos : 0 < 1 - ρ / R := by rw [sub_pos, div_lt_one hR]; exact hρR
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) (hd.mul_left (1 / (1 - ρ / R)))
    have hpow : ρ ^ (p.1 + p.2) = (ρ / R) ^ (p.1 + p.2) * R ^ (p.1 + p.2) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
    have hlin : ((p.1 + p.2 : ℕ) : ℝ) * (ρ / R) ^ (p.1 + p.2) ≤ 1 / (1 - ρ / R) := by
      cases hn : p.1 + p.2 with
      | zero => simp; exact (div_le_one hR).mpr hρR.le
      | succ n =>
        have hgeo : ∑ j ∈ Finset.range (n + 1), (ρ / R) ^ j ≤ 1 / (1 - ρ / R) := by
          rw [geom_sum_eq ((div_lt_one hR).mpr hρR).ne]
          have hrew : ((ρ / R) ^ (n + 1) - 1) / (ρ / R - 1) = (1 - (ρ / R) ^ (n + 1)) / (1 - ρ / R) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          rw [hrew]; exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ ρ / R) (n + 1)]) hq_pos.le
        have hterm : ((n + 1 : ℕ) : ℝ) * (ρ / R) ^ (n + 1) ≤ ∑ j ∈ Finset.range (n + 1), (ρ / R) ^ j := by
          calc _ = ∑ _j ∈ Finset.range (n + 1), (ρ / R) ^ (n + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ Finset.range (n + 1), (ρ / R) ^ j := Finset.sum_le_sum fun j hj =>
                pow_le_pow_of_le_one (by positivity) ((div_le_one hR).mpr hρR.le) (Nat.le_of_lt (Finset.mem_range.mp hj))
        exact hterm.trans hgeo
    rw [hpow]
    calc ((p.1 + p.2 : ℕ) : ℝ) * ‖d p‖ * ((ρ / R) ^ (p.1 + p.2) * R ^ (p.1 + p.2))
        = (((p.1 + p.2 : ℕ) : ℝ) * (ρ / R) ^ (p.1 + p.2)) * (‖d p‖ * R ^ (p.1 + p.2)) := by ring
      _ ≤ (1 / (1 - ρ / R)) * (‖d p‖ * R ^ (p.1 + p.2)) := mul_le_mul_of_nonneg_right hlin (by positivity)
  have hpt_mem : ∀ t : ℝ, (Complex.exp (Complex.I * (t : ℂ)) * w, Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) ∈
      ball (0 : ℂ × ℂ) R := fun t => by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_mul, norm_mul, norm_exp_I_real, norm_exp_neg_I_real,
      one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact max_lt (hw_lt.trans hρR) hρR
  refine ⟨hH_deriv, ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le h2pi_nn]
    let term : ℕ × ℕ → ℝ → ℂ := fun p t =>
      (p.1 : ℂ) * d p * w ^ (p.1 - 1) * (ρ : ℂ) ^ p.2 *
        Complex.exp (Complex.I * ((((p.1 - 1 : ℕ) : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (t : ℂ))
    have hpt : ∀ t : ℝ, fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2)
        (Complex.exp (Complex.I * (t : ℂ)) * w, Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) (1, 0) =
        ∑' p : ℕ × ℕ, term p t := fun t => by
      rw [(s2Eval_hasFDerivAt hR hd (hpt_mem t)).fderiv]; simp only [add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero, add_zero]
      congr 1; funext ⟨m, n⟩
      dsimp only [term]
      have hexp : Complex.exp (Complex.I * (t : ℂ)) ^ (m - 1) * Complex.exp (-Complex.I * (t : ℂ)) ^ n =
          Complex.exp (Complex.I * ((((m - 1 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, ← hexp]; ring
    simp_rw [hpt]
    have hint_p : ∀ p : ℕ × ℕ, Integrable (term p) (volume.restrict (Ioc 0 (2 * Real.pi))) := fun p =>
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnorm_le : ∀ p : ℕ × ℕ, ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖term p t‖ ≤
        (2 * Real.pi) * (ρ⁻¹ * (((p.1 + p.2 : ℕ) : ℝ) * ‖d p‖ * ρ ^ (p.1 + p.2))) := fun ⟨m, n⟩ => by
      have hbd_t : ∀ t : ℝ, ‖term (m, n) t‖ ≤ ρ⁻¹ * (((m + n : ℕ) : ℝ) * ‖d (m, n)‖ * ρ ^ (m + n)) := fun t => by
        cases m with
        | zero => simp [term]; positivity
        | succ m' =>
          dsimp only [term]
          have hexp1 : ‖Complex.exp (Complex.I * ((((m' + 1 - 1 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp [Complex.mul_re]
          rw [norm_mul, hexp1, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, Nat.add_sub_cancel]
          have hpow : ‖w‖ ^ m' * ρ ^ n ≤ ρ⁻¹ * ρ ^ (m' + 1 + n) := by
            rw [show m' + 1 + n = (m' + n) + 1 by omega, pow_succ, mul_comm (ρ ^ (m' + n)) ρ,
              ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul, pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw_lt.le m') (by positivity)
          have hle : ((m' + 1 : ℕ) : ℝ) ≤ ((m' + 1 + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right (m' + 1) n
          calc ((m' + 1 : ℕ) : ℝ) * ‖d (m' + 1, n)‖ * ‖w‖ ^ m' * ρ ^ n
              = ((m' + 1 : ℕ) : ℝ) * ‖d (m' + 1, n)‖ * (‖w‖ ^ m' * ρ ^ n) := by ring
            _ ≤ ((m' + 1 + n : ℕ) : ℝ) * ‖d (m' + 1, n)‖ * (ρ⁻¹ * ρ ^ (m' + 1 + n)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hpow (by positivity) (by positivity)
            _ = ρ⁻¹ * (((m' + 1 + n : ℕ) : ℝ) * ‖d (m' + 1, n)‖ * ρ ^ (m' + 1 + n)) := by ring
      calc ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖term (m, n) t‖
          ≤ ∫ _t in Ioc (0 : ℝ) (2 * Real.pi), (ρ⁻¹ * (((m + n : ℕ) : ℝ) * ‖d (m, n)‖ * ρ ^ (m + n))) :=
            MeasureTheory.setIntegral_mono_on (hint_p (m, n)).norm
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc (fun t _ => hbd_t t)
        _ = (2 * Real.pi) * (ρ⁻¹ * (((m + n : ℕ) : ℝ) * ‖d (m, n)‖ * ρ ^ (m + n))) := by
            rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h2pi_nn, smul_eq_mul]
    have hsum_int : Summable (fun p : ℕ × ℕ => ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖term p t‖) :=
      Summable.of_nonneg_of_le (fun p => MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
        hnorm_le ((hsum_deg1.mul_left ρ⁻¹).mul_left (2 * Real.pi))
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_p hsum_int]
    have hval_p : ∀ p : ℕ × ℕ, ∫ t in Ioc (0 : ℝ) (2 * Real.pi), term p t =
        if p.1 = p.2 + 1 then (2 * Real.pi : ℂ) * ((p.1 : ℂ) * d p * w ^ (p.1 - 1) * (ρ : ℂ) ^ p.2) else 0 := fun ⟨m, n⟩ => by
      rw [← intervalIntegral.integral_of_le h2pi_nn]
      dsimp only [term]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      cases m with
      | zero => simp
      | succ m' =>
        by_cases hmn : m' = n
        · subst hmn; simp; ring
        · have hne : (((m' + 1 - 1 : ℕ) : ℤ) - (n : ℤ)) ≠ 0 := by omega
          have hmn' : m' + 1 ≠ n + 1 := by omega
          simp only [hne, hmn', ↓reduceIte, mul_zero]
    simp_rw [hval_p]
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.1 = p.2 + 1}) (fun p hp => by
      by_contra hne; simp only [Set.mem_ofPred_eq] at hne; exact hp (by dsimp only; simp only [hne, ↓reduceIte]))]
    let e : ℕ ≃ {p : ℕ × ℕ | p.1 = p.2 + 1} :=
      { toFun := fun k => ⟨(k + 1, k), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext (by dsimp only; simp only [Set.mem_ofPred_eq] at hab; omega) rfl) }
    rw [← e.tsum_eq]; simp only [e, Equiv.coe_fn_mk, ↓reduceIte, Nat.add_sub_cancel]
    rw [tsum_mul_left]; congr 1; dsimp only [H']; congr 1; funext k; ring
  · rw [intervalIntegral.integral_of_le h2pi_nn]
    let term : ℕ × ℕ → ℝ → ℂ := fun p t =>
      (p.2 : ℂ) * d p * w ^ p.1 * (ρ : ℂ) ^ (p.2 + 1) *
        Complex.exp (Complex.I * (((p.1 : ℤ) - ((p.2 + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))
    have hpt : ∀ t : ℝ, (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) ^ 2 *
        fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2)
          (Complex.exp (Complex.I * (t : ℂ)) * w, Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ)) (0, 1) =
        ∑' p : ℕ × ℕ, term p t := fun t => by
      rw [(s2Eval_hasFDerivAt hR hd (hpt_mem t)).fderiv]; simp only [add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero, zero_add]
      rw [← tsum_mul_left]; congr 1; funext ⟨m, n⟩
      dsimp only [term]
      cases n with
      | zero => simp
      | succ n' =>
        have hexp : Complex.exp (Complex.I * (t : ℂ)) ^ m * Complex.exp (-Complex.I * (t : ℂ)) ^ (n' + 2) =
            Complex.exp (Complex.I * (((m : ℤ) - ((n' + 1 + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [Nat.add_sub_cancel, mul_pow, mul_pow, mul_pow, ← hexp]
        have hpow_e : Complex.exp (-Complex.I * (t : ℂ)) ^ 2 * Complex.exp (-Complex.I * (t : ℂ)) ^ n' =
            Complex.exp (-Complex.I * (t : ℂ)) ^ (n' + 2) := by rw [← pow_add, add_comm]
        have hpow_r : (ρ : ℂ) ^ 2 * (ρ : ℂ) ^ n' = (ρ : ℂ) ^ (n' + 2) := by rw [← pow_add, add_comm]
        calc (Complex.exp (-Complex.I * (t : ℂ)) ^ 2 * (ρ : ℂ) ^ 2) *
              (((n' + 1 : ℕ) : ℂ) * d (m, n' + 1) * (Complex.exp (Complex.I * (t : ℂ)) ^ m * w ^ m) *
                (Complex.exp (-Complex.I * (t : ℂ)) ^ n' * (ρ : ℂ) ^ n'))
            = ((n' + 1 : ℕ) : ℂ) * d (m, n' + 1) * w ^ m * ((ρ : ℂ) ^ 2 * (ρ : ℂ) ^ n') *
                (Complex.exp (Complex.I * (t : ℂ)) ^ m *
                  (Complex.exp (-Complex.I * (t : ℂ)) ^ 2 * Complex.exp (-Complex.I * (t : ℂ)) ^ n')) := by ring
          _ = _ := by rw [hpow_e, hpow_r]
    simp_rw [hpt]
    have hint_p : ∀ p : ℕ × ℕ, Integrable (term p) (volume.restrict (Ioc 0 (2 * Real.pi))) := fun p =>
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnorm_le : ∀ p : ℕ × ℕ, ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖term p t‖ ≤
        (2 * Real.pi) * (ρ * (((p.1 + p.2 : ℕ) : ℝ) * ‖d p‖ * ρ ^ (p.1 + p.2))) := fun ⟨m, n⟩ => by
      have hbd_t : ∀ t : ℝ, ‖term (m, n) t‖ ≤ ρ * (((m + n : ℕ) : ℝ) * ‖d (m, n)‖ * ρ ^ (m + n)) := fun t => by
        dsimp only [term]
        have hexp1 : ‖Complex.exp (Complex.I * (((m : ℤ) - ((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp [Complex.mul_re]
        rw [norm_mul, hexp1, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
        have hpow : ‖w‖ ^ m * ρ ^ (n + 1) ≤ ρ * ρ ^ (m + n) := by
          rw [pow_succ, pow_add, show ρ * (ρ ^ m * ρ ^ n) = ρ ^ m * (ρ ^ n * ρ) by ring]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw_lt.le m) (by positivity)
        have hle : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n m
        calc (n : ℝ) * ‖d (m, n)‖ * ‖w‖ ^ m * ρ ^ (n + 1)
            = (n : ℝ) * ‖d (m, n)‖ * (‖w‖ ^ m * ρ ^ (n + 1)) := by ring
          _ ≤ ((m + n : ℕ) : ℝ) * ‖d (m, n)‖ * (ρ * ρ ^ (m + n)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hpow (by positivity) (by positivity)
          _ = ρ * (((m + n : ℕ) : ℝ) * ‖d (m, n)‖ * ρ ^ (m + n)) := by ring
      calc ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖term (m, n) t‖
          ≤ ∫ _t in Ioc (0 : ℝ) (2 * Real.pi), (ρ * (((m + n : ℕ) : ℝ) * ‖d (m, n)‖ * ρ ^ (m + n))) :=
            MeasureTheory.setIntegral_mono_on (hint_p (m, n)).norm
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc (fun t _ => hbd_t t)
        _ = (2 * Real.pi) * (ρ * (((m + n : ℕ) : ℝ) * ‖d (m, n)‖ * ρ ^ (m + n))) := by
            rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h2pi_nn, smul_eq_mul]
    have hsum_int : Summable (fun p : ℕ × ℕ => ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖term p t‖) :=
      Summable.of_nonneg_of_le (fun p => MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
        hnorm_le ((hsum_deg1.mul_left ρ).mul_left (2 * Real.pi))
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_p hsum_int]
    have hval_p : ∀ p : ℕ × ℕ, ∫ t in Ioc (0 : ℝ) (2 * Real.pi), term p t =
        if p.1 = p.2 + 1 then (2 * Real.pi : ℂ) * ((p.2 : ℂ) * d p * w ^ p.1 * (ρ : ℂ) ^ (p.2 + 1)) else 0 := fun ⟨m, n⟩ => by
      rw [← intervalIntegral.integral_of_le h2pi_nn]
      dsimp only [term]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      by_cases hmn : m = n + 1
      · subst hmn; simp; ring
      · have hne : ((m : ℤ) - ((n + 1 : ℕ) : ℤ)) ≠ 0 := by omega
        simp only [hne, hmn, ↓reduceIte, mul_zero]
    simp_rw [hval_p]
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ × ℕ | p.1 = p.2 + 1}) (fun p hp => by
      by_contra hne; simp only [Set.mem_ofPred_eq] at hne; exact hp (by dsimp only; simp only [hne, ↓reduceIte]))]
    let e : ℕ ≃ {p : ℕ × ℕ | p.1 = p.2 + 1} :=
      { toFun := fun k => ⟨(k + 1, k), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext (by dsimp only; simp only [Set.mem_ofPred_eq] at hab; omega) rfl) }
    rw [← e.tsum_eq]; simp only [e, Equiv.coe_fn_mk, ↓reduceIte]
    rw [tsum_mul_left]
    congr 1
    have hsum_H : Summable (fun k : ℕ => d (k + 1, k) * (ρ : ℂ) ^ k * w ^ (k + 1)) := by
      refine Summable.of_norm_bounded (hsum_deg1.comp_injective
        (fun a b (h : (a + 1, a) = (b + 1, b)) => (Prod.mk.inj h).2)) fun k => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      have hge1 : (1 : ℝ) ≤ ((k + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1 + k)
      have hpow : ρ ^ k * ‖w‖ ^ (k + 1) ≤ ρ ^ (k + 1 + k) := by
        rw [show k + 1 + k = k + (k + 1) by omega, pow_add ρ k (k + 1)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_lt.le _) (by positivity)
      calc ‖d (k + 1, k)‖ * ρ ^ k * ‖w‖ ^ (k + 1) = 1 * ‖d (k + 1, k)‖ * (ρ ^ k * ‖w‖ ^ (k + 1)) := by ring
        _ ≤ ((k + 1 + k : ℕ) : ℝ) * ‖d (k + 1, k)‖ * ρ ^ (k + 1 + k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hge1 (norm_nonneg _)) hpow (by positivity) (by positivity)
    have hsum_H' : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * d (k + 1, k) * (ρ : ℂ) ^ k * w ^ k) := by
      refine Summable.of_norm_bounded ((hsum_deg1.comp_injective
        (fun a b (h : (a + 1, a) = (b + 1, b)) => (Prod.mk.inj h).2)).mul_left ρ⁻¹) fun k => ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right (k + 1) k
      have hpow : ρ ^ k * ‖w‖ ^ k ≤ ρ⁻¹ * ρ ^ (k + 1 + k) := by
        rw [show k + 1 + k = (k + k) + 1 by omega, pow_succ, mul_comm (ρ ^ (k + k)) ρ,
          ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_lt.le k) (by positivity)
      calc ((k + 1 : ℕ) : ℝ) * ‖d (k + 1, k)‖ * ρ ^ k * ‖w‖ ^ k
          = ((k + 1 : ℕ) : ℝ) * ‖d (k + 1, k)‖ * (ρ ^ k * ‖w‖ ^ k) := by ring
        _ ≤ ((k + 1 + k : ℕ) : ℝ) * ‖d (k + 1, k)‖ * (ρ⁻¹ * ρ ^ (k + 1 + k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hpow (by positivity) (by positivity)
        _ = ρ⁻¹ * (((k + 1 + k : ℕ) : ℝ) * ‖d (k + 1, k)‖ * ρ ^ (k + 1 + k)) := by ring
    dsimp only [H, H']
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum_H'.mul_left ((ρ : ℂ) * w)).tsum_sub (hsum_H.mul_left (ρ : ℂ))]
    congr 1; funext k; push_cast; rw [pow_succ, pow_succ]; ring

end SmallParameterStandardMap.ReturnGeom.R02
