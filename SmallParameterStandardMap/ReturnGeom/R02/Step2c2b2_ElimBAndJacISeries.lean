module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2b1_DetIdAndTorusAvg
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# `R02` Stage 2c2b2: Elimination of `B ≡ 0` and `det DΦ = J₀(uv)`

1. Proves `moser_jac_taylor`: explicit power series representation of `J(z) = det DΦ(z)` on
   `ball (0 : ℂ × ℂ) (r / 2)` via `s2Eval_partials_spec` and `taylor2_spec`, with `J(0, 0) = 1`.
2. Proves `moser_elim_B`: integrating `moser_det_identity` over the torus `(e^{it} w, e^{-it} ρ)`
   gives `d/dw (H(w) B(ρ w)) = 0` with `H(0) = 0, H'(0) = e^h ≠ 0`, whence `B ≡ 0` on `ball 0 (r^2)`.
3. Proves `moser_jac_isISeries`: from `J(z) = J(σ_h(z))`, strong induction on total degree using
   ray limits `t → 0⁺` shows `IsISeries (taylor2 J (5 * r / 8))`, so `det DΦ(u, v) = J₀(u * v)`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Explicit Taylor expansion of `J(z) = det DΦ(z)` -/

lemma moser_jac_taylor {r : ℝ} (hr : 0 < r) {U₁ U₂ : ℕ × ℕ → ℂ}
    (hU1 : HasS2Norm r U₁) (hU2 : HasS2Norm r U₂)
    (hoU1 : HasOrderGe 2 U₁) (hoU2 : HasOrderGe 2 U₂) :
    let Φ := moserPhi U₁ U₂
    let J : ℂ × ℂ → ℂ := fun z => (jacMat Φ z).det
    let cJ := taylor2 J
    (∀ z ∈ ball (0 : ℂ × ℂ) r,
      J z = (1 + s2Eval (s2DerivU U₁) z.1 z.2) * (1 + s2Eval (s2DerivV U₂) z.1 z.2) -
        s2Eval (s2DerivV U₁) z.1 z.2 * s2Eval (s2DerivU U₂) z.1 z.2) ∧
    DifferentiableOn ℂ J (ball (0 : ℂ × ℂ) (3 * r / 4)) ∧
    HasS2Norm (r / 2) cJ ∧
    (∀ {u v : ℂ}, ‖u‖ ≤ r / 2 → ‖v‖ ≤ r / 2 → s2Eval cJ u v = J (u, v)) ∧
    cJ (0, 0) = 1 ∧
    (IsRealS2 U₁ → IsRealS2 U₂ → IsRealS2 cJ) := by
  intro Φ J cJ
  have hJ_eq_s2 : ∀ z ∈ ball (0 : ℂ × ℂ) r,
      J z = (1 + s2Eval (s2DerivU U₁) z.1 z.2) * (1 + s2Eval (s2DerivV U₂) z.1 z.2) -
        s2Eval (s2DerivV U₁) z.1 z.2 * s2Eval (s2DerivU U₂) z.1 z.2 := fun z hz => by
    have hfd1 := (hasFDerivAt_fst (𝕜 := ℂ) (p := z)).add (s2Eval_hasFDerivAt hr hU1 hz)
    have hfd2 := (hasFDerivAt_snd (𝕜 := ℂ) (p := z)).add (s2Eval_hasFDerivAt hr hU2 hz)
    have hfd : HasFDerivAt Φ _ z := (hfd1.prodMk hfd2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hp1 := s2Eval_partials_spec hr hU1
    have hp2 := s2Eval_partials_spec hr hU2
    have hjac : jacMat Φ z = !![1 + s2Eval (s2DerivU U₁) z.1 z.2, s2Eval (s2DerivV U₁) z.1 z.2;
        s2Eval (s2DerivU U₂) z.1 z.2, 1 + s2Eval (s2DerivV U₂) z.1 z.2] := by
      refine jacMat_eq_of_hasFDerivAt hfd ?_ ?_
      · ext
        · simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
            smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
          rw [← hp1.1 z hz, (s2Eval_hasFDerivAt hr hU1 hz).fderiv]
          simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            smul_eq_mul, mul_one, mul_zero, add_zero]
        · simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
            smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← hp2.1 z hz, (s2Eval_hasFDerivAt hr hU2 hz).fderiv]
          simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            smul_eq_mul, mul_one, mul_zero, add_zero]
      · ext
        · simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
            smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← hp1.2.1 z hz, (s2Eval_hasFDerivAt hr hU1 hz).fderiv]
          simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            smul_eq_mul, mul_one, mul_zero, zero_add]
        · simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
            smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_add,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← hp2.2.1 z hz, (s2Eval_hasFDerivAt hr hU2 hz).fderiv]
          simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            smul_eq_mul, mul_one, mul_zero, zero_add]
    dsimp only [J]; rw [hjac, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  set rJ : ℝ := 3 * r / 4
  have hrJ_pos : 0 < rJ := by dsimp [rJ]; positivity
  have hrJ_lt : rJ < r := by dsimp [rJ]; linarith
  have hdU1 := hasS2Norm_derivU hrJ_pos hrJ_lt hU1
  have hdV1 := hasS2Norm_derivV hrJ_pos hrJ_lt hU1
  have hdU2 := hasS2Norm_derivU hrJ_pos hrJ_lt hU2
  have hdV2 := hasS2Norm_derivV hrJ_pos hrJ_lt hU2
  have hJ_diff : DifferentiableOn ℂ J (ball (0 : ℂ × ℂ) rJ) := by
    have hRHS : DifferentiableOn ℂ (fun z : ℂ × ℂ =>
        (1 + s2Eval (s2DerivU U₁) z.1 z.2) * (1 + s2Eval (s2DerivV U₂) z.1 z.2) -
        s2Eval (s2DerivV U₁) z.1 z.2 * s2Eval (s2DerivU U₂) z.1 z.2) (ball 0 rJ) :=
      (((differentiableOn_const _).add (s2Eval_differentiableOn hrJ_pos hdU1)).mul
        ((differentiableOn_const _).add (s2Eval_differentiableOn hrJ_pos hdV2))).sub
        ((s2Eval_differentiableOn hrJ_pos hdV1).mul (s2Eval_differentiableOn hrJ_pos hdU2))
    exact hRHS.congr fun z hz => hJ_eq_s2 z (ball_subset_ball hrJ_lt.le hz)
  set MJ : ℝ := (1 + s2Norm rJ (s2DerivU U₁)) * (1 + s2Norm rJ (s2DerivV U₂)) +
    s2Norm rJ (s2DerivV U₁) * s2Norm rJ (s2DerivU U₂) + 1
  have hJ_bd : ∀ z ∈ ball (0 : ℂ × ℂ) rJ, ‖J z‖ ≤ MJ := fun z hz => by
    have hz_lt : ‖z‖ < rJ := mem_ball_zero_iff.mp hz
    have h1 : ‖z.1‖ ≤ rJ := ((le_max_left _ _).trans_lt hz_lt).le
    have h2 : ‖z.2‖ ≤ rJ := ((le_max_right _ _).trans_lt hz_lt).le
    rw [hJ_eq_s2 z (ball_subset_ball hrJ_lt.le hz)]
    have b1 := norm_s2Eval_le hrJ_pos.le hdU1 h1 h2
    have b2 := norm_s2Eval_le hrJ_pos.le hdV2 h1 h2
    have b3 := norm_s2Eval_le hrJ_pos.le hdV1 h1 h2
    have b4 := norm_s2Eval_le hrJ_pos.le hdU2 h1 h2
    have htri := norm_sub_le ((1 + s2Eval (s2DerivU U₁) z.1 z.2) * (1 + s2Eval (s2DerivV U₂) z.1 z.2))
      (s2Eval (s2DerivV U₁) z.1 z.2 * s2Eval (s2DerivU U₂) z.1 z.2)
    rw [norm_mul, norm_mul] at htri
    have ha : ‖1 + s2Eval (s2DerivU U₁) z.1 z.2‖ ≤ 1 + s2Norm rJ (s2DerivU U₁) := by
      have := norm_add_le (1 : ℂ) (s2Eval (s2DerivU U₁) z.1 z.2); rw [norm_one] at this; linarith
    have hb : ‖1 + s2Eval (s2DerivV U₂) z.1 z.2‖ ≤ 1 + s2Norm rJ (s2DerivV U₂) := by
      have := norm_add_le (1 : ℂ) (s2Eval (s2DerivV U₂) z.1 z.2); rw [norm_one] at this; linarith
    have hm1 := mul_le_mul ha hb (norm_nonneg _) (by linarith [s2Norm_nonneg hrJ_pos.le (s2DerivU U₁)])
    have hm2 := mul_le_mul b3 b4 (norm_nonneg _) (s2Norm_nonneg hrJ_pos.le _)
    dsimp [MJ]; linarith
  have hMJ_nn : 0 ≤ MJ := by
    dsimp [MJ]
    have h1 := s2Norm_nonneg hrJ_pos.le (s2DerivU U₁)
    have h2 := s2Norm_nonneg hrJ_pos.le (s2DerivV U₂)
    have h3 := s2Norm_nonneg hrJ_pos.le (s2DerivV U₁)
    have h4 := s2Norm_nonneg hrJ_pos.le (s2DerivU U₂)
    nlinarith
  have ht_J := taylor2_spec (f := J) (R₀ := rJ) (R₁ := 5 * r / 8) (R := r / 2) (M := MJ)
    (by positivity) (by linarith) (by dsimp [rJ]; linarith) hMJ_nn
    (fun v hv => hJ_diff.comp (differentiableOn_id.prodMk (differentiableOn_const v))
      (fun u hu => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu => hJ_diff.comp ((differentiableOn_const u).prodMk differentiableOn_id)
      (fun v hv => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu v hv => hJ_bd (u, v) (by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
  have hs2_at_zero : ∀ c : ℕ × ℕ → ℂ, s2Eval c 0 0 = c (0, 0) := fun c => by
    unfold s2Eval
    rw [tsum_eq_single (0, 0) (fun p hp => by
      rcases p with ⟨m, n⟩; by_cases hm : m = 0
      · subst hm; have hn : n ≠ 0 := fun hn => hp (Prod.ext rfl hn)
        simp [zero_pow hn]
      · simp [zero_pow hm])]
    simp
  have hcJ0 : cJ (0, 0) = 1 := by
    have h0 := ht_J.2.2.2 (u := 0) (v := 0) (by simp; positivity) (by simp; positivity)
    rw [hs2_at_zero, hJ_eq_s2 (0, 0) (Metric.mem_ball_self hr), hs2_at_zero, hs2_at_zero,
      hs2_at_zero, hs2_at_zero] at h0
    simp only [s2DerivU, s2DerivV, hoU1 (1, 0) (by norm_num), hoU1 (0, 1) (by norm_num),
      hoU2 (1, 0) (by norm_num), hoU2 (0, 1) (by norm_num), mul_zero, add_zero, mul_one, sub_zero] at h0
    exact h0
  refine ⟨hJ_eq_s2, hJ_diff, ht_J.2.1, ht_J.2.2.2, hcJ0, fun hr1 hr2 => ?_⟩
  refine taylor2_isReal (f := J) (R₀ := rJ) (M := MJ) hrJ_pos hMJ_nn
    (fun v hv => hJ_diff.comp (differentiableOn_id.prodMk (differentiableOn_const v))
      (fun u hu => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu => hJ_diff.comp ((differentiableOn_const u).prodMk differentiableOn_id)
      (fun v hv => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu v hv => hJ_bd (u, v) (by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun x y hx hy => ?_)
  have hxy : ((x : ℂ), (y : ℂ)) ∈ ball (0 : ℂ × ℂ) r := by
    rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (hx.trans hrJ_lt) (hy.trans hrJ_lt)
  rw [hJ_eq_s2 _ hxy]
  have hs_im : ∀ {c : ℕ × ℕ → ℂ}, HasS2Norm rJ c → IsRealS2 c → (s2Eval c (x : ℂ) (y : ℂ)).im = 0 := by
    intro c hc hrc
    have hs := summable_s2Eval hrJ_pos.le hc (u := (x : ℂ)) (v := (y : ℂ))
      (by simpa [Complex.norm_real] using hx.le) (by simpa [Complex.norm_real] using hy.le)
    have him := Complex.imCLM.map_tsum hs
    change (∑' p : ℕ × ℕ, c p * (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2).im = 0
    rw [← Complex.imCLM_apply, him]
    have h0 : ∀ p : ℕ × ℕ, Complex.imCLM (c p * (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2) = 0 := fun p => by
      change (c p * (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2).im = 0
      have hxy_r : (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2 = ((x ^ p.1 * y ^ p.2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [mul_assoc, hxy_r, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
        hrc p, zero_mul, add_zero]
    simp_rw [h0, tsum_zero]
  have hrdU1 : IsRealS2 (s2DerivU U₁) := fun p => by dsimp [s2DerivU]; simp [Complex.mul_im, hr1 _]
  have hrdV1 : IsRealS2 (s2DerivV U₁) := fun p => by dsimp [s2DerivV]; simp [Complex.mul_im, hr1 _]
  have hrdU2 : IsRealS2 (s2DerivU U₂) := fun p => by dsimp [s2DerivU]; simp [Complex.mul_im, hr2 _]
  have hrdV2 : IsRealS2 (s2DerivV U₂) := fun p => by dsimp [s2DerivV]; simp [Complex.mul_im, hr2 _]
  simp [Complex.sub_im, Complex.mul_im, Complex.add_im, hs_im hdU1 hrdU1, hs_im hdV1 hrdV1,
    hs_im hdU2 hrdU2, hs_im hdV2 hrdV2]

/-! ## 2. Elimination of the `l = -1` discrepancy `B ≡ 0` -/

/-- Elimination of the `l = -1` discrepancy: `moserB ≡ 0` on `ball (0 : ℂ) (r ^ 2)`. -/
theorem moser_elim_B {K r : ℝ} (hr : 0 < r) (hr48 : r ≤ 1 / 48)
    (hh0 : 0 < Splitting.R01.hSaddle K) (hh1 : Splitting.R01.hSaddle K ≤ 1 / 2)
    {U₁ U₂ zA : ℕ × ℕ → ℂ} {B : ℂ → ℂ}
    (hU1 : HasS2Norm r U₁) (hU2 : HasS2Norm r U₂) (hzA : HasS2Norm r zA)
    (hoU1 : HasOrderGe 2 U₁) (hoU2 : HasOrderGe 2 U₂)
    (hiA : IsISeries zA) (hA0 : zA (0, 0) = 0)
    (hsum : s2Norm r U₁ + s2Norm r U₂ ≤ r ^ ((3 : ℝ) / 2))
    (hleA : s2Norm r zA ≤ 1 / 8)
    (hB_diff : DifferentiableOn ℂ B (ball (0 : ℂ) (r ^ 2))) (hB0 : B 0 = 0)
    (hconj_diff : DifferentiableOn ℂ (saddleConjugated K) (ball (0 : ℂ × ℂ) (1 / 5)))
    (hconj_det : ∀ w ∈ ball (0 : ℂ × ℂ) (1 / 5), (jacMat (saddleConjugated K) w).det = 1)
    (heval : ∀ z ∈ ball (0 : ℂ × ℂ) (min (r / 4) (r ^ 2 / 80)),
      ‖(moserPhi U₁ U₂ z).1‖ ≤ 1 / 12 ∧ ‖(moserPhi U₁ U₂ z).2‖ ≤ 1 / 12 ∧
      ‖(moserSigma (Splitting.R01.hSaddle K) zA z).1‖ ≤ r / 2 ∧
      ‖(moserSigma (Splitting.R01.hSaddle K) zA z).2‖ ≤ r / 2 ∧
      (saddleConjugated K (moserPhi U₁ U₂ z)).1 = (moserPhi U₁ U₂ (moserSigma (Splitting.R01.hSaddle K) zA z)).1 ∧
      (saddleConjugated K (moserPhi U₁ U₂ z)).2 =
        (moserPhi U₁ U₂ (moserSigma (Splitting.R01.hSaddle K) zA z)).2 + z.2 * B (z.1 * z.2)) :
    ∀ I ∈ ball (0 : ℂ) (r ^ 2), B I = 0 := by
  set h := Splitting.R01.hSaddle K
  set r₁ : ℝ := min (r / 4) (r ^ 2 / 80)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁_le : r₁ ≤ r / 4 := min_le_left _ _
  set Φ := moserPhi U₁ U₂
  set σ := moserSigma h zA
  set h1 : ℂ × ℂ → ℂ := fun z => (Φ (σ z)).1
  set J : ℂ × ℂ → ℂ := fun z => (jacMat Φ z).det
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ × ℂ) r) :=
    (differentiableOn_fst.add (s2Eval_differentiableOn hr hU1)).prodMk
      (differentiableOn_snd.add (s2Eval_differentiableOn hr hU2))
  have hh1_diff : DifferentiableOn ℂ h1 (ball (0 : ℂ × ℂ) r₁) := fun z hz => by
    have hz_r : z ∈ ball (0 : ℂ × ℂ) r := ball_subset_ball (by linarith) hz
    have hσ_at := (jacMat_moserSigma_det_one (h := h) hr hzA hiA hz_r).1
    have hσz_mem : σ z ∈ ball (0 : ℂ × ℂ) r := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt ((heval z hz).2.2.1.trans_lt (by linarith)) ((heval z hz).2.2.2.1.trans_lt (by linarith))
    exact (differentiableAt_fst.comp z ((hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hσz_mem)).comp z hσ_at)).differentiableWithinAt
  have hh1_bd : ∀ z ∈ ball (0 : ℂ × ℂ) r₁, ‖h1 z‖ ≤ 1 := fun z hz => by
    have h1' := (heval z hz).2.2.1
    have h2' := (heval z hz).2.2.2.1
    have hU1_le : s2Norm r U₁ ≤ r / 2 := by
      have hr32 : r ^ ((3 : ℝ) / 2) ≤ r / 2 := by
        rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hr, Real.rpow_one, ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt r ≤ 1 / 2 := by
          calc Real.sqrt r ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by linarith)
            _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        nlinarith
      linarith [s2Norm_nonneg hr.le U₂]
    have htri := norm_add_le (σ z).1 (s2Eval U₁ (σ z).1 (σ z).2)
    have hu_ev := (norm_s2Eval_le hr.le hU1 (u := (σ z).1) (v := (σ z).2) (by linarith) (by linarith)).trans hU1_le
    change ‖(σ z).1 + s2Eval U₁ (σ z).1 (σ z).2‖ ≤ 1
    linarith
  have ht_h1 := taylor2_spec (f := h1) (R₀ := r₁) (R₁ := 3 * r₁ / 4) (R := r₁ / 2) (M := 1)
    (by positivity) (by linarith) (by linarith) (by norm_num)
    (fun v hv => hh1_diff.comp (differentiableOn_id.prodMk (differentiableOn_const v))
      (fun u hu => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu => hh1_diff.comp ((differentiableOn_const u).prodMk differentiableOn_id)
      (fun v hv => by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
    (fun u hu v hv => hh1_bd (u, v) (by rw [mem_ball_zero_iff] at hu hv ⊢; exact max_lt hu hv))
  have ht_J := moser_jac_taylor hr hU1 hU2 hoU1 hoU2
  set ρ : ℝ := r₁ / 4
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < r₁ / 2 := by dsimp [ρ]; linarith
  have hρ_r2 : ρ ≤ r / 2 := by dsimp [ρ]; linarith
  set d := taylor2 h1
  set cJ := taylor2 J
  let H : ℂ → ℂ := fun z => ∑' k : ℕ, d (k + 1, k) * (ρ : ℂ) ^ k * z ^ (k + 1)
  let H' : ℂ → ℂ := fun z => ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * d (k + 1, k) * (ρ : ℂ) ^ k * z ^ k
  have hHB_deriv_zero : ∀ w ∈ ball (0 : ℂ) ρ,
      HasDerivAt (fun z : ℂ => H z * B ((ρ : ℂ) * z)) 0 w := by
    intro w hw
    have hw_lt : ‖w‖ < ρ := mem_ball_zero_iff.mp hw
    have hρw_mem : (ρ : ℂ) * w ∈ ball (0 : ℂ) (r ^ 2) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, sq]
      exact mul_lt_mul'' (by linarith : ρ < r) (hw_lt.trans (by linarith : ρ < r)) hρ_pos.le (norm_nonneg _)
    have hB_at : DifferentiableAt ℂ B ((ρ : ℂ) * w) := hB_diff.differentiableAt (isOpen_ball.mem_nhds hρw_mem)
    have havg_h1 := circle_avg_h1_derivs (R := r₁ / 2) (ρ := ρ) (by positivity) hρ_pos hρ_lt ht_h1.2.1 hw
    have hprod_deriv : HasDerivAt (fun z : ℂ => H z * B ((ρ : ℂ) * z))
        (H' w * B ((ρ : ℂ) * w) + H w * (deriv B ((ρ : ℂ) * w) * (ρ : ℂ))) w :=
      havg_h1.1.mul (hB_at.hasDerivAt.comp w ((hasDerivAt_id' w).const_mul (ρ : ℂ) |>.congr_deriv (mul_one _)))
    set lam : ℂ := Complex.exp ((h : ℂ) * moserA zA ((ρ : ℂ) * w))
    have hlam_ne : lam ≠ 0 := Complex.exp_ne_zero _
    obtain ⟨hlam_le, hlami_le⟩ := moser_lam_bounds hh0 hh1 hr hzA hiA hleA (mem_ball_zero_iff.mp hρw_mem).le
    have hlhs_zero := circle_avg_s2Eval_sub_scale (R := r / 2) (ρ := ρ) (by positivity) hρ_pos ht_J.2.2.1
      hlam_ne hw_lt.le (by nlinarith) (by nlinarith) hρ_r2
    let γ : ℝ → ℂ × ℂ := fun t => (Complex.exp (Complex.I * (t : ℂ)) * w, Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ))
    have hγ_prod : ∀ t : ℝ, (γ t).1 * (γ t).2 = (ρ : ℂ) * w := fun t => by
      dsimp only [γ]
      have hexp : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
      calc (Complex.exp (Complex.I * (t : ℂ)) * w) * (Complex.exp (-Complex.I * (t : ℂ)) * (ρ : ℂ))
          = (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ))) * ((ρ : ℂ) * w) := by ring
        _ = (ρ : ℂ) * w := by rw [hexp, one_mul]
    have hγ_mem : ∀ t : ℝ, γ t ∈ ball (0 : ℂ × ℂ) r₁ := fun t => by
      rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only [γ]
      rw [norm_mul, norm_mul, norm_exp_I_real, norm_exp_neg_I_real, one_mul, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
      exact max_lt (hw_lt.trans (by linarith)) (by linarith)
    have hγ_mem2 : ∀ t : ℝ, γ t ∈ ball (0 : ℂ × ℂ) (r₁ / 2) := fun t => by
      rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only [γ]
      rw [norm_mul, norm_mul, norm_exp_I_real, norm_exp_neg_I_real, one_mul, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
      exact max_lt (hw_lt.trans hρ_lt) hρ_lt
    have hpt_id : ∀ t : ℝ,
        s2Eval cJ (γ t).1 (γ t).2 - s2Eval cJ (lam * (γ t).1) (lam⁻¹ * (γ t).2) =
        fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2) (γ t) (1, 0) *
          (B ((ρ : ℂ) * w) + (ρ : ℂ) * w * deriv B ((ρ : ℂ) * w)) -
        ((γ t).2 ^ 2 * fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2) (γ t) (0, 1)) * deriv B ((ρ : ℂ) * w) := fun t => by
      have h1_lt : ‖(γ t).1‖ ≤ r / 2 := ((le_max_left _ _).trans_lt (mem_ball_zero_iff.mp (hγ_mem2 t))).le.trans (by linarith)
      have h2_lt : ‖(γ t).2‖ ≤ r / 2 := ((le_max_right _ _).trans_lt (mem_ball_zero_iff.mp (hγ_mem2 t))).le.trans (by linarith)
      have hσ_eq : σ (γ t) = (lam * (γ t).1, lam⁻¹ * (γ t).2) := by
        dsimp only [σ, moserSigma, lam]; rw [hγ_prod t, Complex.exp_neg]
      have hs1_lt : ‖lam * (γ t).1‖ ≤ r / 2 := by
        have := (heval (γ t) (hγ_mem t)).2.2.1; rwa [hσ_eq] at this
      have hs2_lt : ‖lam⁻¹ * (γ t).2‖ ≤ r / 2 := by
        have := (heval (γ t) (hγ_mem t)).2.2.2.1; rwa [hσ_eq] at this
      rw [ht_J.2.2.2.1 h1_lt h2_lt, ht_J.2.2.2.1 hs1_lt hs2_lt, ← hσ_eq]
      have hid := moser_det_identity hr hr₁_pos hr₁_le hU1 hU2 hzA hiA hB_diff hconj_diff hconj_det heval (hγ_mem t)
      have hfd_eq : fderiv ℂ h1 (γ t) = fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2) (γ t) := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [isOpen_ball.mem_nhds (hγ_mem2 t)] with z hz
        have hz_lt := mem_ball_zero_iff.mp hz
        exact (ht_h1.2.2.2 ((le_max_left _ _).trans_lt hz_lt).le ((le_max_right _ _).trans_lt hz_lt).le).symm
      rw [hid, hfd_eq, hγ_prod t]; ring
    have hint1 : IntervalIntegrable (fun t : ℝ =>
        fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2) (γ t) (1, 0) *
          (B ((ρ : ℂ) * w) + (ρ : ℂ) * w * deriv B ((ρ : ℂ) * w))) volume 0 (2 * Real.pi) := by
      have hcont : Continuous (fun t : ℝ => fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2) (γ t) (1, 0)) :=
        (s2Eval_partials_spec (by positivity) ht_h1.2.1).2.2.1.continuousOn.comp_continuous (by fun_prop) hγ_mem2
      exact (hcont.mul continuous_const).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ =>
        ((γ t).2 ^ 2 * fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2) (γ t) (0, 1)) * deriv B ((ρ : ℂ) * w))
        volume 0 (2 * Real.pi) := by
      have hcont : Continuous (fun t : ℝ => fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2) (γ t) (0, 1)) :=
        (s2Eval_partials_spec (by positivity) ht_h1.2.1).2.2.2.continuousOn.comp_continuous (by fun_prop) hγ_mem2
      exact (((Continuous.pow (by fun_prop) 2).mul hcont).mul continuous_const).intervalIntegrable _ _
    have hint_eq : ∫ t in (0 : ℝ)..(2 * Real.pi),
        (s2Eval cJ (γ t).1 (γ t).2 - s2Eval cJ (lam * (γ t).1) (lam⁻¹ * (γ t).2)) =
        (2 * Real.pi : ℂ) * (H' w * B ((ρ : ℂ) * w) + H w * (deriv B ((ρ : ℂ) * w) * (ρ : ℂ))) := by
      simp_rw [hpt_id]
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const, havg_h1.2.1, havg_h1.2.2]
      ring
    rw [hlhs_zero] at hint_eq
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hval0 : H' w * B ((ρ : ℂ) * w) + H w * (deriv B ((ρ : ℂ) * w) * (ρ : ℂ)) = 0 :=
      (mul_eq_zero.mp hint_eq.symm).resolve_left h2pi_ne
    rwa [hval0] at hprod_deriv
  have hHB_zero : ∀ w ∈ ball (0 : ℂ) ρ, H w * B ((ρ : ℂ) * w) = 0 := by
    have hconst : ∀ w ∈ ball (0 : ℂ) ρ, H w * B ((ρ : ℂ) * w) = H 0 * B ((ρ : ℂ) * 0) :=
      fun w hw => Convex.is_const_of_fderivWithin_eq_zero (convex_ball 0 ρ)
        (fun z hz => (hHB_deriv_zero z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [fderivWithin_of_isOpen isOpen_ball hz, (hHB_deriv_zero z hz).hasFDerivAt.fderiv]
          ext; simp)
        hw (Metric.mem_ball_self hρ_pos)
    intro w hw; rw [hconst w hw, mul_zero, hB0, mul_zero]
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    have h0 : ∀ k : ℕ, d (k + 1, k) * (ρ : ℂ) ^ k * (0 : ℂ) ^ (k + 1) = 0 := fun k => by simp
    simp_rw [h0, tsum_zero]
  have hH'0 : H' 0 = Complex.exp (h : ℂ) := by
    have hsum0 : H' 0 = d (1, 0) := by
      dsimp only [H']
      rw [tsum_eq_single 0 (fun k hk => by cases k with | zero => contradiction | succ k' => simp)]
      simp
    have hd10 : d (1, 0) = fderiv ℂ h1 (0, 0) (1, 0) := by
      have hfd_eq : fderiv ℂ h1 (0, 0) = fderiv ℂ (fun z : ℂ × ℂ => s2Eval d z.1 z.2) (0, 0) := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < r₁ / 2))] with z hz
        have hz_lt := mem_ball_zero_iff.mp hz
        exact (ht_h1.2.2.2 ((le_max_left _ _).trans_lt hz_lt).le ((le_max_right _ _).trans_lt hz_lt).le).symm
      rw [hfd_eq, (s2Eval_partials_spec (by positivity) ht_h1.2.1).1 (0, 0) (Metric.mem_ball_self (by positivity))]
      unfold s2Eval s2DerivU
      rw [tsum_eq_single (0, 0) (fun p hp => by
        rcases p with ⟨m, n⟩; by_cases hm : m = 0
        · subst hm; have hn : n ≠ 0 := fun hn => hp (Prod.ext rfl hn)
          simp [zero_pow hn]
        · simp [zero_pow hm])]
      simp
    have hfd_h1_0 : fderiv ℂ h1 (0, 0) (1, 0) = Complex.exp (h : ℂ) := by
      have hline : HasDerivAt (fun u : ℂ => h1 (u, 0)) (fderiv ℂ h1 (0, 0) (1, 0)) 0 := by
        have hhd := (hh1_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))).hasFDerivAt
        have hcomp := hhd.comp_hasDerivAt (f := fun u : ℂ => (u, (0 : ℂ))) 0
          ((hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ)))
        exact hcomp
      have hline2 : HasDerivAt (fun u : ℂ => h1 (u, 0)) (Complex.exp (h : ℂ)) 0 := by
        have hA0_val : moserA zA 0 = 1 := by
          unfold moserA iSeries1D
          have h0 : ∀ k : ℕ, zA (k, k) * (0 : ℂ) ^ k = 0 := fun k => by
            cases k with | zero => simp [hA0] | succ k' => simp
          simp_rw [h0, tsum_zero]; simp
        have hU1_10 : s2Eval (s2DerivU U₁) 0 0 = 0 := by
          unfold s2Eval s2DerivU
          rw [tsum_eq_single (0, 0) (fun p hp => by
            rcases p with ⟨m, n⟩; by_cases hm : m = 0
            · subst hm; have hn : n ≠ 0 := fun hn => hp (Prod.ext rfl hn)
              simp [zero_pow hn]
            · simp [zero_pow hm])]
          simp [hoU1 (1, 0) (by norm_num)]
        have heq_u : ∀ u : ℂ, h1 (u, 0) = Complex.exp (h : ℂ) * u + s2Eval U₁ (Complex.exp (h : ℂ) * u) 0 := fun u => by
          dsimp only [h1, Φ, σ, moserPhi, moserSigma]; simp [hA0_val]
        have hcompU : HasDerivAt (fun u : ℂ => s2Eval U₁ (Complex.exp (h : ℂ) * u) 0) 0 0 := by
          have hfd := s2Eval_hasFDerivAt hr hU1 (z₀ := (Complex.exp (h : ℂ) * 0, (0 : ℂ))) (by simp; exact hr)
          have hc := hfd.comp_hasDerivAt (f := fun u : ℂ => (Complex.exp (h : ℂ) * u, (0 : ℂ))) 0
            (((hasDerivAt_id' (0 : ℂ)).const_mul (Complex.exp (h : ℂ)) |>.congr_deriv (mul_one _)).prodMk
              (hasDerivAt_const (0 : ℂ) (0 : ℂ)))
          have hval : fderiv ℂ (fun w : ℂ × ℂ => s2Eval U₁ w.1 w.2) (0, 0) (Complex.exp (h : ℂ), 0) = 0 := by
            have hsmul : (Complex.exp (h : ℂ), (0 : ℂ)) = Complex.exp (h : ℂ) • ((1 : ℂ), (0 : ℂ)) := by ext <;> simp
            rw [hsmul, map_smul, (s2Eval_partials_spec hr hU1).1 (0, 0) (Metric.mem_ball_self hr), hU1_10, smul_zero]
          rw [← hfd.fderiv] at hc
          simp only [mul_zero] at hc
          rw [hval] at hc
          exact hc
        have hlin : HasDerivAt (fun u : ℂ => Complex.exp (h : ℂ) * u) (Complex.exp (h : ℂ)) 0 :=
          (hasDerivAt_id' (0 : ℂ)).const_mul (Complex.exp (h : ℂ)) |>.congr_deriv (mul_one _)
        have hsum_d := (hlin.add hcompU).congr_deriv (add_zero _)
        exact hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun u => heq_u u)
      exact hline.unique hline2
    rw [hsum0, hd10, hfd_h1_0]
  have hH_ne_nhds : ∀ᶠ w in 𝓝[≠] (0 : ℂ), H w ≠ 0 := by
    have hderiv0 := (circle_avg_h1_derivs (R := r₁ / 2) (ρ := ρ) (by positivity) hρ_pos hρ_lt ht_h1.2.1
      (Metric.mem_ball_self hρ_pos)).1
    change HasDerivAt H (H' 0) 0 at hderiv0
    rw [hH'0] at hderiv0
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hderiv0
    have hev := hsl.eventually_ne (Complex.exp_ne_zero _)
    filter_upwards [hev, self_mem_nhdsWithin] with w hw _
    intro hHw
    rw [zero_add, hHw, hH0, sub_zero, smul_zero] at hw
    exact hw rfl
  have hB_ev0 : B =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hB_punct : ∀ᶠ w in 𝓝[≠] (0 : ℂ), B ((ρ : ℂ) * w) = 0 := by
      filter_upwards [hH_ne_nhds, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))] with w hwH hw_ball
      exact (mul_eq_zero.mp (hHB_zero w hw_ball)).resolve_left hwH
    have hB_w0 : ∀ᶠ w in 𝓝 (0 : ℂ), B ((ρ : ℂ) * w) = 0 := by
      rw [eventually_nhdsWithin_iff] at hB_punct
      filter_upwards [hB_punct] with w hw
      by_cases hw0 : w = 0
      · subst hw0; simp [hB0]
      · exact hw hw0
    have hcont : ContinuousAt (fun I : ℂ => I / (ρ : ℂ)) 0 := (continuous_id.div_const _).continuousAt
    have h0 : (0 : ℂ) / (ρ : ℂ) = 0 := zero_div _
    have hpull := hcont.eventually (by rwa [h0] : ∀ᶠ w in 𝓝 ((0 : ℂ) / (ρ : ℂ)), B ((ρ : ℂ) * w) = 0)
    filter_upwards [hpull] with I hI
    rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')] at hI
  have hB_an : AnalyticOnNhd ℂ B (ball (0 : ℂ) (r ^ 2)) := hB_diff.analyticOnNhd isOpen_ball
  exact fun I hI => hB_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball
    (Metric.mem_ball_self (sq_pos_of_pos hr)) hB_ev0 hI

/-! ## 3. Invariance under `σ_h` forces `IsISeries` -/

/-- Any convergent 2-variable series invariant under `σ_h` with `h > 0` real is a pure `I = u v` series. -/
theorem moser_jac_isISeries {h r r₁ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hr : 0 < r) (hr₁ : 0 < r₁) (hr₁_le : r₁ ≤ r / 4)
    {c zA : ℕ × ℕ → ℂ} (hc : HasS2Norm (r / 2) c) (hzA : HasS2Norm r zA)
    (hiA : IsISeries zA) (hA0 : zA (0, 0) = 0) (hleA : s2Norm r zA ≤ 1 / 8)
    (hinv : ∀ z ∈ ball (0 : ℂ × ℂ) r₁,
      s2Eval c z.1 z.2 = s2Eval c (moserSigma h zA z).1 (moserSigma h zA z).2) :
    IsISeries c := by
  have hzA_spec := iSeries1D_spec hr hzA hiA
  have hA_zero : moserA zA 0 = 1 := by
    unfold moserA iSeries1D
    have h0 : ∀ k : ℕ, zA (k, k) * (0 : ℂ) ^ k = 0 := fun k => by
      cases k with | zero => simp [hA0] | succ k' => simp
    simp_rw [h0, tsum_zero]; simp
  have hA_cont : ContinuousAt (moserA zA) 0 :=
    ((differentiableOn_const (1 : ℂ)).add hzA_spec.1).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (Metric.mem_ball_self (sq_pos_of_pos hr)))
  have hstep : ∀ N : ℕ, (∀ p : ℕ × ℕ, p.1 + p.2 < N → p.1 ≠ p.2 → c p = 0) →
      ∀ p : ℕ × ℕ, p.1 + p.2 = N → p.1 ≠ p.2 → c p = 0 := by
    intro N ih
    -- Show the degree-`N` homogeneous polynomial vanishes for all `v₀` with `‖v₀‖ ≤ 1`
    let a : ℕ → ℂ := fun k =>
      c (N - k, k) * (1 - Complex.exp ((h : ℂ) * ((((N - k : ℕ) : ℤ) - (k : ℤ) : ℤ) : ℂ)))
    have hpoly_zero : ∀ v₀ : ℂ, ‖v₀‖ ≤ 1 → ∑ k ∈ Finset.range (N + 1), a k * v₀ ^ k = 0 := by
      intro v₀ hv₀
      set δ : ℝ := min (r₁ / 2) (r / 8)
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      -- For `t ∈ (0, δ)`, evaluate `0 = (s2Eval c (t, t v₀) - s2Eval c (σ (t, t v₀))) / t^N`
      let lam : ℝ → ℂ := fun t => Complex.exp ((h : ℂ) * moserA zA ((t : ℂ) ^ 2 * v₀))
      have hlam_tend : Tendsto lam (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (h : ℂ))) := by
        have harg : Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * v₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc' : Continuous (fun t : ℝ => (t : ℂ) ^ 2 * v₀) := by fun_prop
          simpa using (hc'.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have hA_t : Tendsto (fun t : ℝ => (h : ℂ) * moserA zA ((t : ℂ) ^ 2 * v₀)) (𝓝[>] (0 : ℝ)) (𝓝 (h : ℂ)) := by
          simpa [hA_zero] using (hA_cont.tendsto.comp harg).const_mul (h : ℂ)
        exact (Complex.continuous_exp.continuousAt.tendsto.comp hA_t)
      have hlam_bd : ∀ t : ℝ, 0 < t → t < δ → ‖lam t‖ ≤ 2 ∧ ‖(lam t)⁻¹‖ ≤ 1 := by
        intro t ht0 htδ
        have ht_r : t < r := lt_of_lt_of_le (htδ.trans_le (min_le_right _ _)) (by linarith)
        have hI_le : ‖(t : ℂ) ^ 2 * v₀‖ ≤ r ^ 2 := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          calc t ^ 2 * ‖v₀‖ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hv₀ (sq_nonneg t)
            _ = t ^ 2 := mul_one _
            _ ≤ r ^ 2 := by nlinarith
        exact moser_lam_bounds hh0 hh1 hr hzA hiA hleA hI_le
      let mainSum : ℝ → ℂ := fun t =>
        ∑ k ∈ Finset.range (N + 1), c (N - k, k) * (1 - (lam t) ^ ((((N - k : ℕ) : ℤ) - (k : ℤ)))) * v₀ ^ k
      have hmain_tend : Tendsto mainSum (𝓝[>] (0 : ℝ)) (𝓝 (∑ k ∈ Finset.range (N + 1), a k * v₀ ^ k)) := by
        refine tendsto_finsetSum _ fun k _ => ?_
        have hzpow : Tendsto (fun t : ℝ => (lam t) ^ ((((N - k : ℕ) : ℤ) - (k : ℤ))))
            (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (h : ℂ) ^ ((((N - k : ℕ) : ℤ) - (k : ℤ))))) :=
          (continuousAt_zpow₀ _ _ (Or.inl (Complex.exp_ne_zero _))).tendsto.comp hlam_tend
        have hexp_eq : Complex.exp (h : ℂ) ^ ((((N - k : ℕ) : ℤ) - (k : ℤ))) =
            Complex.exp ((h : ℂ) * ((((N - k : ℕ) : ℤ) - (k : ℤ) : ℤ) : ℂ)) := by
          rw [← Complex.exp_intCast_mul]; congr 1; ring
        rw [hexp_eq] at hzpow
        exact (((tendsto_const_nhds.sub hzpow).const_mul (c (N - k, k))).mul_const (v₀ ^ k))
      -- Bound `‖mainSum t‖ ≤ C * t` on `(0, δ)`
      set Ctail : ℝ := 2 ^ (N + 2) / (r / 2) ^ (N + 1) * s2Norm (r / 2) c
      have hmain_bd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖mainSum t‖ ≤ Ctail * t := by
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht0, htδ⟩
        have ht_r1 : t < r₁ / 2 := htδ.trans_le (min_le_left _ _)
        have ht_r8 : t < r / 8 := htδ.trans_le (min_le_right _ _)
        have ⟨hlam2, hlami1⟩ := hlam_bd t ht0 htδ
        have hlam_ne : lam t ≠ 0 := Complex.exp_ne_zero _
        have hz_mem : ((t : ℂ), (t : ℂ) * v₀) ∈ ball (0 : ℂ × ℂ) r₁ := by
          rw [mem_ball_zero_iff, Prod.norm_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          exact max_lt (by linarith) (by nlinarith)
        have h1_le : ‖(t : ℂ)‖ ≤ r / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; linarith
        have h2_le : ‖(t : ℂ) * v₀‖ ≤ r / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; nlinarith
        have h3_le : ‖lam t * (t : ℂ)‖ ≤ r / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; nlinarith
        have h4_le : ‖(lam t)⁻¹ * ((t : ℂ) * v₀)‖ ≤ r / 2 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          calc ‖(lam t)⁻¹‖ * (t * ‖v₀‖) ≤ 1 * (t * 1) :=
                mul_le_mul hlami1 (mul_le_mul_of_nonneg_left hv₀ ht0.le) (by positivity) zero_le_one
            _ ≤ r / 2 := by linarith
        have hinv_t := hinv _ hz_mem
        have hsig_eq : moserSigma h zA ((t : ℂ), (t : ℂ) * v₀) = (lam t * (t : ℂ), (lam t)⁻¹ * ((t : ℂ) * v₀)) := by
          unfold moserSigma; dsimp only [lam]
          rw [show (t : ℂ) * ((t : ℂ) * v₀) = (t : ℂ) ^ 2 * v₀ by ring, Complex.exp_neg]
        rw [hsig_eq] at hinv_t
        have hdiff0 : s2Eval c (t : ℂ) ((t : ℂ) * v₀) -
            s2Eval c (lam t * (t : ℂ)) ((lam t)⁻¹ * ((t : ℂ) * v₀)) = 0 := sub_eq_zero.mpr hinv_t
        let F : ℕ × ℕ → ℂ := fun p =>
          c p * (1 - (lam t) ^ ((p.1 : ℤ) - (p.2 : ℤ))) * (t : ℂ) ^ (p.1 + p.2) * v₀ ^ p.2
        have hF_sum : Summable F := by
          have hs1 := summable_s2Eval (by positivity : (0 : ℝ) ≤ r / 2) hc h1_le h2_le
          have hs2 := summable_s2Eval (by positivity : (0 : ℝ) ≤ r / 2) hc h3_le h4_le
          convert hs1.sub hs2 using 1
          funext ⟨m, n⟩
          dsimp only [F]
          have hlam_mn : (lam t) ^ m * ((lam t)⁻¹) ^ n = (lam t) ^ ((m : ℤ) - (n : ℤ)) := by
            rw [inv_pow, ← zpow_natCast _ m, ← zpow_natCast _ n, ← zpow_neg, ← zpow_add₀ hlam_ne, ← sub_eq_add_neg]
          rw [mul_pow, mul_pow, mul_pow, pow_add, ← hlam_mn]; ring
        have htsum0 : ∑' p : ℕ × ℕ, F p = 0 := by
          have hs1 := summable_s2Eval (by positivity : (0 : ℝ) ≤ r / 2) hc h1_le h2_le
          have hs2 := summable_s2Eval (by positivity : (0 : ℝ) ≤ r / 2) hc h3_le h4_le
          unfold s2Eval at hdiff0
          rw [← hs1.tsum_sub hs2] at hdiff0
          rw [← hdiff0]; congr 1; funext ⟨m, n⟩
          dsimp only [F]
          have hlam_mn : (lam t) ^ m * ((lam t)⁻¹) ^ n = (lam t) ^ ((m : ℤ) - (n : ℤ)) := by
            rw [inv_pow, ← zpow_natCast _ m, ← zpow_natCast _ n, ← zpow_neg, ← zpow_add₀ hlam_ne, ← sub_eq_add_neg]
          rw [mul_pow, mul_pow, mul_pow, pow_add, ← hlam_mn]; ring
        -- Split `∑' p, F p` into finite set `S_N = {p | p.1 + p.2 ≤ N}` and tail `{p | N < p.1 + p.2}`
        let S : Finset (ℕ × ℕ) := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 = N)
        have hF_lt : ∀ p : ℕ × ℕ, p.1 + p.2 < N → F p = 0 := fun p hp => by
          dsimp only [F]
          by_cases heq : p.1 = p.2
          · rw [heq, sub_self, zpow_zero, sub_self, mul_zero, zero_mul, zero_mul]
          · rw [ih p hp heq, zero_mul, zero_mul, zero_mul]
        have hS_sum : ∑ p ∈ S, F p = (t : ℂ) ^ N * mainSum t := by
          have heq_img : S = (Finset.range (N + 1)).image (fun k => (N - k, k)) := by
            ext ⟨m, n⟩
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
            constructor
            · rintro ⟨⟨_, _⟩, hmn⟩; exact ⟨n, by omega, Prod.ext (by omega) rfl⟩
            · rintro ⟨k, hk, h⟩; cases Prod.mk.inj h; exact ⟨⟨by omega, by omega⟩, by omega⟩
          rw [heq_img, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
          dsimp only [mainSum, F]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.sub_add_cancel hkN]; ring
        let tail : ℕ × ℕ → ℂ := fun p => if N < p.1 + p.2 then F p else 0
        have htail_sum : Summable tail :=
          Summable.of_norm_bounded hF_sum.norm fun p => by dsimp only [tail]; split_ifs <;> simp
        have hsplit_eq : (t : ℂ) ^ N * mainSum t + ∑' p : ℕ × ℕ, tail p = 0 := by
          rw [← hS_sum, ← htsum0]
          have hfin : ∑ p ∈ S, F p = ∑' p : ℕ × ℕ, (if p ∈ S then F p else 0) := by
            rw [tsum_eq_sum (s := S) (fun p hp => by simp [hp])]
            exact (Finset.sum_congr rfl fun p hp => by simp [hp]).symm
          have hS_summable : Summable (fun p : ℕ × ℕ => if p ∈ S then F p else 0) :=
            summable_of_ne_finset_zero (s := S) fun p hp => by simp [hp]
          rw [hfin, ← hS_summable.tsum_add htail_sum]
          congr 1; funext p
          by_cases hgt : N < p.1 + p.2
          · have hpS : p ∉ S := by simp only [S, Finset.mem_filter]; omega
            simp [tail, hgt, hpS]
          · by_cases heq : p.1 + p.2 = N
            · have hpS : p ∈ S := by
                simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
              simp [tail, hgt, hpS]
            · have hlt : p.1 + p.2 < N := by omega
              have hpS : p ∉ S := by simp only [S, Finset.mem_filter]; omega
              simp [tail, hgt, hpS, hF_lt p hlt]
        have htN_pos : 0 < t ^ N := pow_pos ht0 N
        have hnorm_eq : t ^ N * ‖mainSum t‖ = ‖∑' p : ℕ × ℕ, tail p‖ := by
          have heq : (t : ℂ) ^ N * mainSum t = -(∑' p : ℕ × ℕ, tail p) := eq_neg_of_add_eq_zero_left hsplit_eq
          have hn := congrArg norm heq
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, norm_neg] at hn
          exact hn
        have htail_bd : ∀ p : ℕ × ℕ, ‖tail p‖ ≤ (t ^ N * (2 ^ (N + 2) / (r / 2) ^ (N + 1) * t)) * (‖c p‖ * (r / 2) ^ (p.1 + p.2)) := by
          intro ⟨m, n⟩
          dsimp only [tail]
          split_ifs with hgt
          · dsimp only [F]
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
            have htri := norm_sub_le (1 : ℂ) ((lam t) ^ ((m : ℤ) - (n : ℤ)))
            rw [norm_one] at htri
            have hlam_pow : ‖(lam t) ^ ((m : ℤ) - (n : ℤ))‖ ≤ 2 ^ (m + n) := by
              rw [norm_zpow, sub_eq_add_neg, zpow_add₀ (norm_ne_zero_iff.mpr hlam_ne), zpow_neg,
                zpow_natCast, zpow_natCast, ← inv_pow, ← norm_inv]
              have h1 : ‖lam t‖ ^ m ≤ 2 ^ m := pow_le_pow_left₀ (norm_nonneg _) hlam2 m
              have h2 : ‖(lam t)⁻¹‖ ^ n ≤ 2 ^ n := pow_le_pow_left₀ (norm_nonneg _) (by linarith) n
              rw [pow_add]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
            have h1_le2 : (1 : ℝ) ≤ 2 ^ (m + n) := one_le_pow₀ (by norm_num)
            have hratio_le : (2 * t / (r / 2)) ^ (m + n) ≤ (2 * t / (r / 2)) ^ (N + 1) :=
              pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) (by omega)
            have hpow_t : (2 * t) ^ (m + n) ≤ (2 * t / (r / 2)) ^ (N + 1) * (r / 2) ^ (m + n) := by
              have heq : (2 * t) ^ (m + n) = (2 * t / (r / 2)) ^ (m + n) * (r / 2) ^ (m + n) := by
                rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (by positivity))]
              rw [heq]; exact mul_le_mul_of_nonneg_right hratio_le (by positivity)
            have hv0_pow : ‖v₀‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hv₀
            have h2t_pow : 2 * (2 * t / (r / 2)) ^ (N + 1) = t ^ N * (2 ^ (N + 2) / (r / 2) ^ (N + 1) * t) := by
              rw [div_pow, mul_pow, pow_succ (2 : ℝ) (N + 1), pow_succ t N]; ring
            calc ‖c (m, n)‖ * ‖1 - (lam t) ^ ((m : ℤ) - (n : ℤ))‖ * t ^ (m + n) * ‖v₀‖ ^ n
                ≤ ‖c (m, n)‖ * (2 * 2 ^ (m + n)) * t ^ (m + n) * 1 := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) (by positivity)) hv0_pow (by positivity) (by positivity)
              _ = 2 * ‖c (m, n)‖ * (2 * t) ^ (m + n) := by rw [mul_pow]; ring
              _ ≤ 2 * ‖c (m, n)‖ * ((2 * t / (r / 2)) ^ (N + 1) * (r / 2) ^ (m + n)) :=
                  mul_le_mul_of_nonneg_left hpow_t (by positivity)
              _ = (2 * (2 * t / (r / 2)) ^ (N + 1)) * (‖c (m, n)‖ * (r / 2) ^ (m + n)) := by ring
              _ = (t ^ N * (2 ^ (N + 2) / (r / 2) ^ (N + 1) * t)) * (‖c (m, n)‖ * (r / 2) ^ (m + n)) := by rw [h2t_pow]
          · rw [norm_zero]; positivity
        have hts_le : ‖∑' p : ℕ × ℕ, tail p‖ ≤ t ^ N * (Ctail * t) := by
          calc ‖∑' p : ℕ × ℕ, tail p‖ ≤ ∑' p : ℕ × ℕ, ‖tail p‖ := norm_tsum_le_tsum_norm htail_sum.norm
            _ ≤ ∑' p : ℕ × ℕ, (t ^ N * (2 ^ (N + 2) / (r / 2) ^ (N + 1) * t)) * (‖c p‖ * (r / 2) ^ (p.1 + p.2)) :=
                htail_sum.norm.tsum_le_tsum htail_bd (hc.mul_left _)
            _ = t ^ N * (Ctail * t) := by rw [tsum_mul_left]; dsimp [Ctail, s2Norm]; ring
        rw [← hnorm_eq] at hts_le
        exact le_of_mul_le_mul_left hts_le htN_pos
      have hnorm_tend : Tendsto (fun t : ℝ => ‖mainSum t‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖∑ k ∈ Finset.range (N + 1), a k * v₀ ^ k‖) :=
        hmain_tend.norm
      have hrhs_tend : Tendsto (fun t : ℝ => Ctail * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc' : Continuous (fun t : ℝ => Ctail * t) := continuous_const.mul continuous_id
        simpa using (hc'.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hle0 : ‖∑ k ∈ Finset.range (N + 1), a k * v₀ ^ k‖ ≤ 0 :=
        le_of_tendsto_of_tendsto hnorm_tend hrhs_tend hmain_bd
      exact norm_le_zero_iff.mp hle0
    -- Deduce `a k = 0` for all `k ≤ N` via `Polynomial.eq_zero_of_infinite_isRoot`
    let P : Polynomial ℂ := ∑ k ∈ Finset.range (N + 1), Polynomial.C (a k) * Polynomial.X ^ k
    have hP_eval : ∀ z : ℂ, P.eval z = ∑ k ∈ Finset.range (N + 1), a k * z ^ k := fun z => by
      simp [P, Polynomial.eval_finsetSum]
    have hP_inf : Set.Infinite {z : ℂ | P.IsRoot z} := by
      refine Set.Infinite.mono (s := Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹)) ?_ ?_
      · rintro _ ⟨n, rfl⟩
        change P.eval (((n + 1 : ℕ) : ℂ)⁻¹) = 0
        rw [hP_eval]
        refine hpoly_zero _ ?_
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      · refine Set.infinite_range_of_injective fun m n hmn => ?_
        have h1 := inv_injective hmn
        exact Nat.succ_injective (Nat.cast_injective h1)
    have hP_zero : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hP_inf
    intro ⟨m, n⟩ hmn hne
    have hn_le : n ≤ N := by omega
    have hcoeff : P.coeff n = a n := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn.symm]
      · intro hn_not; exact absurd (Finset.mem_range.mpr (by omega)) hn_not
    have ha0 : a n = 0 := by rw [← hcoeff, hP_zero, Polynomial.coeff_zero]
    dsimp only [a] at ha0
    rw [show N - n = m by omega] at ha0
    have hexp_ne : 1 - Complex.exp ((h : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)) ≠ 0 := by
      intro h0
      have h1 : Complex.exp ((h : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)) = 1 := sub_eq_zero.mp h0 |>.symm
      have hreal : Complex.exp ((h : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)) =
          ((Real.exp (h * ((m : ℤ) - (n : ℤ))) : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal] at h1
      have hre1 : Real.exp (h * ((m : ℤ) - (n : ℤ))) = 1 := by exact_mod_cast h1
      have hmul0 : h * ((m : ℤ) - (n : ℤ)) = 0 := Real.exp_injective (by simpa [Real.exp_zero] using hre1)
      have hmn0 : ((m : ℤ) - (n : ℤ) : ℝ) = 0 := (mul_eq_zero.mp hmul0).resolve_left hh0.ne'
      have hmn_z : (m : ℤ) - (n : ℤ) = 0 := by exact_mod_cast hmn0
      exact hne (by omega)
    exact (mul_eq_zero.mp ha0).resolve_right hexp_ne
  have hall : ∀ N : ℕ, ∀ p : ℕ × ℕ, p.1 + p.2 < N → p.1 ≠ p.2 → c p = 0 := by
    intro N; induction N with
    | zero => intro p hp; omega
    | succ N ih =>
      intro p hp hne
      by_cases hlt : p.1 + p.2 < N
      · exact ih p hlt hne
      · exact hstep N ih p (by omega) hne
  exact fun p hne => hall (p.1 + p.2 + 1) p (by omega) hne

/-! ## 4. Packaged uniform Moser conjugacy with `det DΦ = J₀(u v)` -/

/-- Complete uniform `K`-independent real-analytic Moser conjugacy on `ball 0 r₁`,
with `B ≡ 0` eliminated and `det DΦ(u, v) = iSeries1D cJ (u * v)` (`cJ (0, 0) = 1`, real). -/
theorem exists_saddle_moser_conjugacy :
    ∃ K₀ r : ℝ, 0 < K₀ ∧ 0 < r ∧ r ≤ 1 / 48 ∧
      ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
        let h := Splitting.R01.hSaddle K
        let r₁ := min (r / 4) (r ^ 2 / 80)
        0 < h ∧ h ≤ 1 / 2 ∧
        ∃ U₁ U₂ zA cJ : ℕ × ℕ → ℂ,
          HasS2Norm r U₁ ∧ HasS2Norm r U₂ ∧ HasS2Norm r zA ∧ HasS2Norm (r / 2) cJ ∧
          HasOrderGe 2 U₁ ∧ HasOrderGe 2 U₂ ∧
          IsISeries zA ∧ zA (0, 0) = 0 ∧
          IsISeries cJ ∧ cJ (0, 0) = 1 ∧
          IsRealS2 U₁ ∧ IsRealS2 U₂ ∧ IsRealS2 zA ∧ IsRealS2 cJ ∧
          s2Norm r U₁ + s2Norm r U₂ ≤ r ^ ((3 : ℝ) / 2) ∧
          s2Norm r zA ≤ 1 / 8 ∧
          (∀ z ∈ ball (0 : ℂ × ℂ) r₁,
            ‖(moserPhi U₁ U₂ z).1‖ ≤ 1 / 12 ∧ ‖(moserPhi U₁ U₂ z).2‖ ≤ 1 / 12 ∧
            ‖(moserSigma h zA z).1‖ ≤ r / 2 ∧ ‖(moserSigma h zA z).2‖ ≤ r / 2 ∧
            saddleConjugated K (moserPhi U₁ U₂ z) = moserPhi U₁ U₂ (moserSigma h zA z)) ∧
          (∀ z ∈ ball (0 : ℂ × ℂ) (r / 2),
            (jacMat (moserPhi U₁ U₂) z).det = iSeries1D cJ (z.1 * z.2)) := by
  obtain ⟨K_c, hK_c, hconj⟩ := saddleConjugated_local_props
  obtain ⟨K_m, r, hK_m, hr_pos, hr48, hmoser⟩ := exists_saddle_moser_fixedPoint
  refine ⟨min K_c K_m, r, by positivity, hr_pos, hr48, ?_⟩
  intro K hK0 hKK
  obtain ⟨hh0, hh1, hconj_diff, hconj_det, _, _, _, _⟩ := hconj hK0 (hKK.trans (min_le_left _ _))
  obtain ⟨U₁, U₂, zA, hU1, hU2, hzA, hoU1, hoU2, hiA, hA0, _, _, hsum, hleA, hfix, hzA_eq,
    hP1, hP2, hP1_norm, hoP1, hoP2, hP_eval, hrP1, hrP2⟩ := hmoser hK0 (hKK.trans (min_le_right _ _))
  obtain ⟨hrU1, hrU2, hrzA⟩ := moser_fixedPoint_isReal hh0 hh1 hoP1 hoP2 hrP1 hrP2 hoU1 hoU2 hfix hzA_eq
  obtain ⟨hB_diff, hB0, heval_pt⟩ := moser_eval_with_B hr_pos hr48 hh0 hh1 hU1 hU2 hzA hoU1 hoU2 hiA hA0
    hsum hleA hfix hzA_eq hP1 hP2 hP1_norm hoP1 hoP2 hP_eval
  set r₁ : ℝ := min (r / 4) (r ^ 2 / 80)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁_le : r₁ ≤ r / 4 := min_le_left _ _
  have heval_ball : ∀ z ∈ ball (0 : ℂ × ℂ) r₁,
      ‖(moserPhi U₁ U₂ z).1‖ ≤ 1 / 12 ∧ ‖(moserPhi U₁ U₂ z).2‖ ≤ 1 / 12 ∧
      ‖(moserSigma (Splitting.R01.hSaddle K) zA z).1‖ ≤ r / 2 ∧
      ‖(moserSigma (Splitting.R01.hSaddle K) zA z).2‖ ≤ r / 2 ∧
      (saddleConjugated K (moserPhi U₁ U₂ z)).1 = (moserPhi U₁ U₂ (moserSigma (Splitting.R01.hSaddle K) zA z)).1 ∧
      (saddleConjugated K (moserPhi U₁ U₂ z)).2 =
        (moserPhi U₁ U₂ (moserSigma (Splitting.R01.hSaddle K) zA z)).2 +
          z.2 * moserB (Splitting.R01.hSaddle K) zA (s2Comp2 (saddlePertS2 K) (s2U + U₁) (s2V + U₂)) (z.1 * z.2) := by
    intro z hz
    have hz_lt := mem_ball_zero_iff.mp hz
    exact heval_pt ((le_max_left _ _).trans_lt hz_lt).le ((le_max_right _ _).trans_lt hz_lt).le
  have hB_zero := moser_elim_B hr_pos hr48 hh0 hh1 hU1 hU2 hzA hoU1 hoU2 hiA hA0 hsum hleA
    hB_diff hB0 hconj_diff hconj_det heval_ball
  obtain ⟨_, _, hcJ_norm, hcJ_eval, hcJ0, hcJ_real⟩ := moser_jac_taylor hr_pos hU1 hU2 hoU1 hoU2
  set cJ := taylor2 (fun z : ℂ × ℂ => (jacMat (moserPhi U₁ U₂) z).det)
  have hinv_cJ : ∀ z ∈ ball (0 : ℂ × ℂ) r₁,
      s2Eval cJ z.1 z.2 = s2Eval cJ (moserSigma (Splitting.R01.hSaddle K) zA z).1
        (moserSigma (Splitting.R01.hSaddle K) zA z).2 := by
    intro z hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have h1 : ‖z.1‖ ≤ r / 2 := ((le_max_left _ _).trans_lt hz_lt).le.trans (by linarith)
    have h2 : ‖z.2‖ ≤ r / 2 := ((le_max_right _ _).trans_lt hz_lt).le.trans (by linarith)
    have h3 : ‖(moserSigma (Splitting.R01.hSaddle K) zA z).1‖ ≤ r / 2 := (heval_ball z hz).2.2.1
    have h4 : ‖(moserSigma (Splitting.R01.hSaddle K) zA z).2‖ ≤ r / 2 := (heval_ball z hz).2.2.2.1
    rw [hcJ_eval h1 h2, hcJ_eval h3 h4]
    have hid := moser_det_identity hr_pos hr₁_pos hr₁_le hU1 hU2 hzA hiA hB_diff hconj_diff hconj_det heval_ball hz
    have hprod_mem : z.1 * z.2 ∈ ball (0 : ℂ) (r ^ 2) := by
      rw [mem_ball_zero_iff, norm_mul, sq]
      exact mul_lt_mul'' (h1.trans_lt (by linarith)) (h2.trans_lt (by linarith)) (norm_nonneg _) (norm_nonneg _)
    have hB_eq0 : moserB (Splitting.R01.hSaddle K) zA (s2Comp2 (saddlePertS2 K) (s2U + U₁) (s2V + U₂)) (z.1 * z.2) = 0 :=
      hB_zero _ hprod_mem
    have hB'_eq0 : deriv (moserB (Splitting.R01.hSaddle K) zA (s2Comp2 (saddlePertS2 K) (s2U + U₁) (s2V + U₂))) (z.1 * z.2) = 0 := by
      have hev : moserB (Splitting.R01.hSaddle K) zA (s2Comp2 (saddlePertS2 K) (s2U + U₁) (s2V + U₂)) =ᶠ[𝓝 (z.1 * z.2)] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hprod_mem] with I hI; exact hB_zero I hI
      rw [hev.deriv_eq]; exact deriv_const _ 0
    rw [hB_eq0, hB'_eq0] at hid
    simp only [mul_zero, add_zero, sub_self] at hid
    exact sub_eq_zero.mp hid
  have hiJ : IsISeries cJ := moser_jac_isISeries hh0 hh1 hr_pos hr₁_pos hr₁_le hcJ_norm hzA hiA hA0 hleA hinv_cJ
  refine ⟨hh0, hh1, U₁, U₂, zA, cJ, hU1, hU2, hzA, hcJ_norm, hoU1, hoU2, hiA, hA0, hiJ, hcJ0,
    hrU1, hrU2, hrzA, hcJ_real hrU1 hrU2, hsum, hleA, ?_, ?_⟩
  · intro z hz
    have hpt := heval_ball z hz
    have hprod_mem : z.1 * z.2 ∈ ball (0 : ℂ) (r ^ 2) := by
      have hz_lt := mem_ball_zero_iff.mp hz
      rw [mem_ball_zero_iff, norm_mul, sq]
      exact mul_lt_mul'' (((le_max_left _ _).trans_lt hz_lt).trans_le (by linarith))
        (((le_max_right _ _).trans_lt hz_lt).trans_le (by linarith)) (norm_nonneg _) (norm_nonneg _)
    refine ⟨hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, Prod.ext hpt.2.2.2.2.1 ?_⟩
    rw [hpt.2.2.2.2.2, hB_zero _ hprod_mem, mul_zero, add_zero]
  · rintro ⟨u, v⟩ hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have h1 : ‖u‖ ≤ r / 2 := ((le_max_left _ _).trans_lt hz_lt).le
    have h2 : ‖v‖ ≤ r / 2 := ((le_max_right _ _).trans_lt hz_lt).le
    have hev := hcJ_eval h1 h2
    dsimp only at hev
    rw [← hev, (iSeries1D_spec (by positivity : 0 < r / 2) hcJ_norm hiJ).2.1 h1 h2]

end SmallParameterStandardMap.ReturnGeom.R02
