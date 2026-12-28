module

public import SmallParameterStandardMap.ReturnGeom.R02.Step2c2c2a_HoloBounds

@[expose] public section

/-!
# `R02` Stage 2c2c2b: Area Canonicalization (`det DΦ_can ≡ 1`)

Completes Step A of `R02` Sec 3 (line 158):
Given `(U₁, U₂, zA, cJ)` from `exists_saddle_moser_conjugacy`, inverts `η(I) = I * G(I)`
uniformly via `holo_inv_1d` to obtain `ηInv`, defines
`T(u, v) = (u, v * G(uv))`, `TInv(u', v') = (u', v' * (G (ηInv (u' * v')))⁻¹)`,
`Φ_can = moserPhi U₁ U₂ ∘ TInv`, and `A_can = moserA zA ∘ ηInv`.

Proves on uniform `r`-only balls (independent of `K`) that `Φ_can` is holomorphic,
real on `ℝ²`, satisfies `Φ_can 0 = 0`, `jacMat Φ_can 0 = 1`, `det (jacMat Φ_can z) = 1`,
`‖fderiv ℂ Φ_can z - id‖ ≤ 1 / 2`, exact conjugacy `F (Φ_can z) = Φ_can (sigmaCan h A_can z)`,
and exports the `T`/`TInv` identities for swap-reversibility in `Step2c2c2c`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Canonical hyperbolic twist map `σ_{h, A}(u, v) = (e^{h A(uv)} u, e^{-h A(uv)} v)`. -/
noncomputable def sigmaCan (h : ℝ) (A : ℂ → ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp ((h : ℂ) * A (z.1 * z.2)) * z.1,
    Complex.exp (-((h : ℂ) * A (z.1 * z.2))) * z.2)

private lemma tInv_det_eq {Rη ρCan : ℝ} (hρCan : 0 < ρCan)
    (hρCan_lt1 : ρCan < 1) (hρCan_le : ρCan ≤ Rη / 8)
    {J₀ G η ηInv : ℂ → ℂ}
    (hG0 : G 0 = 1) (hJ₀0 : J₀ 0 = 1)
    (hG_ne : ∀ I ∈ ball (0 : ℂ) Rη, G I ≠ 0)
    (hη_eq : ∀ I : ℂ, η I = I * G I)
    (hη_deriv : ∀ I ∈ ball (0 : ℂ) Rη, HasDerivAt η (J₀ I) I)
    (hηInv_spec : ∀ w ∈ closedBall (0 : ℂ) (Rη / 4),
      ηInv w ∈ closedBall (0 : ℂ) (Rη / 2) ∧ ‖ηInv w‖ ≤ 2 * ‖w‖ ∧ η (ηInv w) = w)
    (hηInv_diff : DifferentiableOn ℂ ηInv (ball (0 : ℂ) (Rη / 4)))
    (hηInv_deriv : ∀ w ∈ ball (0 : ℂ) (Rη / 4), deriv ηInv w = (deriv η (ηInv w))⁻¹)
    (hηInv0 : ηInv 0 = 0)
    (hTInv_diff : DifferentiableOn ℂ (fun z : ℂ × ℂ => (z.1, z.2 * (G (ηInv (z.1 * z.2)))⁻¹))
      (ball (0 : ℂ × ℂ) ρCan)) :
    ∀ z ∈ ball (0 : ℂ × ℂ) ρCan,
      (jacMat (fun w : ℂ × ℂ => (w.1, w.2 * (G (ηInv (w.1 * w.2)))⁻¹)) z).det =
        (J₀ (ηInv (z.1 * z.2)))⁻¹ := by
  let TInv : ℂ × ℂ → ℂ × ℂ := fun w => (w.1, w.2 * (G (ηInv (w.1 * w.2)))⁻¹)
  intro ⟨u, v⟩ hz
  have hTInv_at := hTInv_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hz_lt := mem_ball_zero_iff.mp hz
  have huv_b4 : u * v ∈ ball (0 : ℂ) (Rη / 4) := by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖u‖ * ‖v‖ < ρCan * ρCan := mul_lt_mul'' ((le_max_left _ _).trans_lt hz_lt)
          ((le_max_right _ _).trans_lt hz_lt) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ρCan * 1 := mul_le_mul_of_nonneg_left hρCan_lt1.le hρCan.le
      _ < Rη / 4 := by linarith
  have hηu_b : ηInv (u * v) ∈ ball (0 : ℂ) Rη :=
    closedBall_subset_ball (by linarith) (hηInv_spec _ (ball_subset_closedBall huv_b4)).1
  have hrow0 : (fderiv ℂ TInv (u, v) (1, 0)).1 = 1 ∧ (fderiv ℂ TInv (u, v) (0, 1)).1 = 0 := by
    have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp (u, v) hTInv_at.hasFDerivAt).unique
      (hasFDerivAt_fst (𝕜 := ℂ) (p := (u, v)))
    exact ⟨by simpa using congrArg (fun L => L (1, 0)) h1,
      by simpa using congrArg (fun L => L (0, 1)) h1⟩
  have hcol1_2 : (fderiv ℂ TInv (u, v) (0, 1)).2 = (J₀ (ηInv (u * v)))⁻¹ := by
    have hline : HasDerivAt (fun w : ℂ => (TInv (u, w)).2) (fderiv ℂ TInv (u, v) (0, 1)).2 v := by
      have hc := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp (u, v) hTInv_at.hasFDerivAt).comp v
        ((hasDerivAt_const v u).prodMk (hasDerivAt_id v) |>.hasFDerivAt)
      exact hc.hasDerivAt.congr_deriv (by simp [ContinuousLinearMap.comp_apply]; rfl)
    by_cases hu0 : u = 0
    · subst hu0
      have heq : (fun w : ℂ => (TInv (0, w)).2) = id := by
        funext w; dsimp [TInv]; simp [hηInv0, hG0]
      have hd1 : HasDerivAt (fun w : ℂ => (TInv (0, w)).2) 1 v := by rw [heq]; exact hasDerivAt_id v
      rw [hline.unique hd1, zero_mul, hηInv0, hJ₀0, inv_one]
    · have hev : (fun w : ℂ => (TInv (u, w)).2) =ᶠ[𝓝 v] (fun w : ℂ => u⁻¹ * ηInv (u * w)) := by
        filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds huv_b4)] with w hw
        dsimp only [TInv]
        have hηw_b : ηInv (u * w) ∈ ball (0 : ℂ) Rη :=
          closedBall_subset_ball (by linarith) (hηInv_spec _ (ball_subset_closedBall hw)).1
        have hηeq : ηInv (u * w) * G (ηInv (u * w)) = u * w := by
          simpa [hη_eq] using (hηInv_spec _ (ball_subset_closedBall hw)).2.2
        have hGne := hG_ne _ hηw_b
        calc w * (G (ηInv (u * w)))⁻¹
            = u⁻¹ * (u * w) * (G (ηInv (u * w)))⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
          _ = u⁻¹ * (ηInv (u * w) * G (ηInv (u * w))) * (G (ηInv (u * w)))⁻¹ := by rw [hηeq]
          _ = u⁻¹ * ηInv (u * w) := by rw [mul_assoc, mul_inv_cancel_right₀ hGne (ηInv (u * w))]
      have hη_at : HasDerivAt ηInv (J₀ (ηInv (u * v)))⁻¹ (u * v) := by
        have h1 := (hηInv_diff.differentiableAt (isOpen_ball.mem_nhds huv_b4)).hasDerivAt
        rw [hηInv_deriv _ huv_b4, (hη_deriv _ hηu_b).deriv] at h1
        exact h1
      have hd2 : HasDerivAt (fun w : ℂ => u⁻¹ * ηInv (u * w)) (J₀ (ηInv (u * v)))⁻¹ v := by
        have hc := (hη_at.comp v ((hasDerivAt_id v).const_mul u |>.congr_deriv (mul_one u))).const_mul u⁻¹
        refine hc.congr_deriv ?_; field_simp [hu0]
      exact hline.unique (hd2.congr_of_eventuallyEq hev)
  change (jacMat TInv (u, v)).det = (J₀ (ηInv (u * v)))⁻¹
  rw [jacMat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    hrow0.1, hrow0.2, hcol1_2, one_mul, zero_mul, sub_zero]

private lemma tInv_jacMat_zero {Rη : ℝ} (hRη : 0 < Rη) {G ηInv : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) Rη)) (hG0 : G 0 = 1)
    (hηInv_diff : DifferentiableOn ℂ ηInv (ball (0 : ℂ) (Rη / 4))) (hηInv0 : ηInv 0 = 0) :
    jacMat (fun w : ℂ × ℂ => (w.1, w.2 * (G (ηInv (w.1 * w.2)))⁻¹)) 0 = 1 := by
  let TInv : ℂ × ℂ → ℂ × ℂ := fun w => (w.1, w.2 * (G (ηInv (w.1 * w.2)))⁻¹)
  have hGη_at : DifferentiableAt ℂ (fun w : ℂ × ℂ => (G (ηInv (w.1 * w.2)))⁻¹) 0 := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.1 * w.2) 0 := differentiableAt_fst.mul differentiableAt_snd
    have h2 : DifferentiableAt ℂ ηInv 0 := hηInv_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    have h3 : DifferentiableAt ℂ G (ηInv 0) := by
      rw [hηInv0]; exact hG_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hRη))
    have hcomp1 : DifferentiableAt ℂ (fun z : ℂ => G (ηInv z)) 0 := h3.comp 0 h2
    have hcomp2 : DifferentiableAt ℂ (fun w : ℂ × ℂ => G (ηInv (w.1 * w.2))) 0 :=
      DifferentiableAt.comp (g := fun z : ℂ => G (ηInv z)) (f := fun w : ℂ × ℂ => w.1 * w.2) 0
        (by simpa [Prod.fst_zero, Prod.snd_zero, mul_zero] using hcomp1) h1
    exact hcomp2.inv (by simp [hηInv0, hG0])
  have h2 : HasFDerivAt (fun w : ℂ × ℂ => (TInv w).2) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 := by
    have hmul := (hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).mul hGη_at.hasFDerivAt
    convert hmul using 1
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp [Prod.zero_eq_mk, hηInv0, hG0]
  have hfd : HasFDerivAt TInv (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 :=
    ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  exact jacMat_eq_of_hasFDerivAt hfd (by simp) (by simp)

private lemma s2Eval_real_im_zero {r : ℝ} (hr : 0 < r) {c : ℕ × ℕ → ℂ}
    (hc : HasS2Norm r c) (hrc : IsRealS2 c) {x y : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    (s2Eval c (x : ℂ) (y : ℂ)).im = 0 := by
  have hs := summable_s2Eval hr.le hc (u := (x : ℂ)) (v := (y : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hy)
  have him := Complex.imCLM.map_tsum hs
  change (∑' p : ℕ × ℕ, c p * (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2).im = 0
  rw [← Complex.imCLM_apply, him]
  have h0 : ∀ p : ℕ × ℕ, Complex.imCLM (c p * (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2) = 0 := fun p => by
    change (c p * (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2).im = 0
    have hxy_r : (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2 = ((x ^ p.1 * y ^ p.2 : ℝ) : ℂ) := by push_cast; rfl
    rw [mul_assoc, hxy_r, Complex.mul_im, Complex.ofReal_im, mul_zero, hrc p, zero_mul, add_zero]
  simp_rw [h0, tsum_zero]

/-- Step A of `R02` Sec 3 (line 158): area canonicalization of the Moser chart `Φ = moserPhi U₁ U₂`
via `T(u, v) = (u, v * G(uv))` and `Φ_can = Φ ∘ TInv`. All radii depend ONLY on `r` (not `K`). -/
theorem moser_canonical_chart {r h : ℝ} (hr : 0 < r) (hr48 : r ≤ 1 / 48)
    {F : ℂ × ℂ → ℂ × ℂ} {U₁ U₂ zA cJ : ℕ × ℕ → ℂ}
    (hU1 : HasS2Norm r U₁) (hU2 : HasS2Norm r U₂) (hzA : HasS2Norm r zA) (hcJ : HasS2Norm (r / 2) cJ)
    (hoU1 : HasOrderGe 2 U₁) (hoU2 : HasOrderGe 2 U₂)
    (hiA : IsISeries zA) (hA0 : zA (0, 0) = 0)
    (hiJ : IsISeries cJ) (hcJ0 : cJ (0, 0) = 1)
    (hrU1 : IsRealS2 U₁) (hrU2 : IsRealS2 U₂) (hrzA : IsRealS2 zA) (hrcJ : IsRealS2 cJ)
    (hsum : s2Norm r U₁ + s2Norm r U₂ ≤ r ^ ((3 : ℝ) / 2))
    (hleA : s2Norm r zA ≤ 1 / 8)
    (hconj : ∀ z ∈ ball (0 : ℂ × ℂ) (min (r / 4) (r ^ 2 / 80)),
      ‖(moserPhi U₁ U₂ z).1‖ ≤ 1 / 12 ∧ ‖(moserPhi U₁ U₂ z).2‖ ≤ 1 / 12 ∧
      F (moserPhi U₁ U₂ z) = moserPhi U₁ U₂ (moserSigma h zA z))
    (hdet : ∀ z ∈ ball (0 : ℂ × ℂ) (r / 2),
      (jacMat (moserPhi U₁ U₂) z).det = iSeries1D cJ (z.1 * z.2)) :
    let Rη : ℝ := r ^ 2 / 2048
    let ρCan : ℝ := min (min (r / 4) (r ^ 2 / 80) / 4) (Rη / 8)
    let ρInv : ℝ := min (ρCan / 8) (ρCan ^ 2 / (2048 * (1 + ρCan)))
    ∃ G η ηInv A_can : ℂ → ℂ, ∃ T TInv Φ_can : ℂ × ℂ → ℂ × ℂ,
      (∀ I : ℂ, η I = I * G I) ∧
      DifferentiableOn ℂ G (ball (0 : ℂ) Rη) ∧
      (∀ I ∈ ball (0 : ℂ) Rη, ‖G I - 1‖ ≤ 1 / 2 ∧ G I ≠ 0) ∧
      (∀ x : ℝ, |x| < Rη → (G (x : ℂ)).im = 0) ∧
      (∀ I' ∈ closedBall (0 : ℂ) (Rη / 4),
        ηInv I' ∈ closedBall (0 : ℂ) (Rη / 2) ∧ ‖ηInv I'‖ ≤ 2 * ‖I'‖ ∧ η (ηInv I') = I') ∧
      (∀ I ∈ closedBall (0 : ℂ) (Rη / 8), ηInv (η I) = I) ∧
      DifferentiableOn ℂ ηInv (ball (0 : ℂ) (Rη / 4)) ∧
      ηInv 0 = 0 ∧
      (∀ x : ℝ, |x| ≤ Rη / 4 → (ηInv (x : ℂ)).im = 0) ∧
      (∀ z : ℂ × ℂ, T z = (z.1, z.2 * G (z.1 * z.2))) ∧
      (∀ z : ℂ × ℂ, TInv z = (z.1, z.2 * (G (ηInv (z.1 * z.2)))⁻¹)) ∧
      (∀ I' : ℂ, A_can I' = moserA zA (ηInv I')) ∧
      (∀ z : ℂ × ℂ, Φ_can z = moserPhi U₁ U₂ (TInv z)) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) ρCan,
        TInv z ∈ ball (0 : ℂ × ℂ) (min (r / 4) (r ^ 2 / 80)) ∧
        T (TInv z) = z ∧ (TInv z).1 * (TInv z).2 = ηInv (z.1 * z.2)) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) (ρCan / 4),
        T z ∈ ball (0 : ℂ × ℂ) ρCan ∧ TInv (T z) = z ∧
        T (moserSigma h zA z) = sigmaCan h A_can (T z)) ∧
      DifferentiableOn ℂ Φ_can (ball (0 : ℂ × ℂ) ρCan) ∧
      DifferentiableOn ℂ A_can (ball (0 : ℂ) (Rη / 4)) ∧
      A_can 0 = 1 ∧
      (∀ I' ∈ ball (0 : ℂ) (Rη / 4), ‖A_can I' - 1‖ ≤ 1 / 8) ∧
      (∀ x : ℝ, |x| ≤ Rη / 4 → (A_can (x : ℂ)).im = 0) ∧
      Φ_can 0 = 0 ∧
      jacMat Φ_can 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) ρCan,
        ‖(Φ_can z).1‖ ≤ 1 / 12 ∧ ‖(Φ_can z).2‖ ≤ 1 / 12 ∧
        (jacMat Φ_can z).det = 1 ∧
        F (Φ_can z) = Φ_can (sigmaCan h A_can z)) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) ρInv,
        ‖fderiv ℂ Φ_can z - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ 1 / 2) ∧
      (∀ x y : ℝ, |x| < ρCan → |y| < ρCan →
        (Φ_can (x, y)).1.im = 0 ∧ (Φ_can (x, y)).2.im = 0) := by
  set r₁ : ℝ := min (r / 4) (r ^ 2 / 80)
  set Rη : ℝ := r ^ 2 / 2048
  set ρCan : ℝ := min (r₁ / 4) (Rη / 8)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hRη_pos : 0 < Rη := by dsimp [Rη]; positivity
  have hρCan_pos : 0 < ρCan := by dsimp [ρCan]; positivity
  have hRη_lt_sq : Rη < (r / 2) ^ 2 := by dsimp [Rη]; nlinarith [sq_pos_of_pos hr]
  have hρCan_lt1 : ρCan < 1 := by
    have h1 : ρCan ≤ Rη / 8 := min_le_right _ _; dsimp [Rη] at h1; nlinarith
  obtain ⟨hPhi_diff, hPhi0, hjac_Phi0, _⟩ := moserPhi_diff_and_jacMat hr hU1 hU2 hoU1 hoU2
  obtain ⟨hG_diff, hη_diff, hG0, hη0, hJ₀0, hη_deriv, hJ₀_sub, hG_sub, hG_real⟩ :=
    moser_J0_and_G_props hr hr48 hU1 hU2 hcJ hoU1 hoU2 hiJ hcJ0 hrcJ hsum hdet
  set cG : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 then cJ p / ((p.1 : ℂ) + 1) else 0
  set G : ℂ → ℂ := iSeries1D cG
  set η : ℂ → ℂ := fun I => I * G I
  obtain ⟨ηInv, hηInv_spec, hηInv_left, _, hηInv_diff, hηInv_deriv, hηInv0, hηInv_real_imp⟩ :=
    holo_inv_1d hRη_pos hη_diff hη0 (fun z hz => by rw [(hη_deriv z hz).deriv]; exact hJ₀_sub z hz)
  have hηInv_real : ∀ x : ℝ, |x| ≤ Rη / 4 → (ηInv (x : ℂ)).im = 0 :=
    hηInv_real_imp fun x hx => by
      dsimp only [η]; simp [Complex.mul_im, hG_real x (hx.le.trans hRη_lt_sq.le)]
  let T : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, z.2 * G (z.1 * z.2))
  let TInv : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, z.2 * (G (ηInv (z.1 * z.2)))⁻¹)
  let A_can : ℂ → ℂ := fun I' => moserA zA (ηInv I')
  let Φ_can : ℂ × ℂ → ℂ × ℂ := fun z => moserPhi U₁ U₂ (TInv z)
  have hG_inv_bd : ∀ I ∈ ball (0 : ℂ) Rη, ‖(G I)⁻¹‖ ≤ 2 := fun I hI => by
    have h1 := (hG_sub I hI).1
    have htri := norm_add_le (G I) (1 - G I); rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
  have hG_bd : ∀ I ∈ ball (0 : ℂ) Rη, ‖G I‖ ≤ 3 / 2 := fun I hI => by
    have htri := norm_add_le (G I - 1) 1; rw [sub_add_cancel, norm_one] at htri; linarith [(hG_sub I hI).1]
  have huv_ball4 : ∀ {u v : ℂ}, (u, v) ∈ ball (0 : ℂ × ℂ) ρCan → u * v ∈ ball (0 : ℂ) (Rη / 4) := by
    intro u v hz; have hz_lt := mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff, norm_mul]; have h1 : ρCan ≤ Rη / 8 := min_le_right _ _
    calc ‖u‖ * ‖v‖ < ρCan * ρCan := mul_lt_mul'' ((le_max_left _ _).trans_lt hz_lt)
          ((le_max_right _ _).trans_lt hz_lt) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ρCan * 1 := mul_le_mul_of_nonneg_left hρCan_lt1.le hρCan_pos.le
      _ < Rη / 4 := by linarith
  have hTInv_props : ∀ z ∈ ball (0 : ℂ × ℂ) ρCan,
      TInv z ∈ ball (0 : ℂ × ℂ) r₁ ∧ T (TInv z) = z ∧ (TInv z).1 * (TInv z).2 = ηInv (z.1 * z.2) := by
    intro ⟨u, v⟩ hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have huv_c := ball_subset_closedBall (huv_ball4 hz)
    have hηu_b : ηInv (u * v) ∈ ball (0 : ℂ) Rη := closedBall_subset_ball (by linarith) (hηInv_spec _ huv_c).1
    have hG_ne := (hG_sub _ hηu_b).2
    have hηeq : ηInv (u * v) * G (ηInv (u * v)) = u * v := by
      have h1 := (hηInv_spec _ huv_c).2.2; dsimp only [η] at h1; exact h1
    have hprod : (TInv (u, v)).1 * (TInv (u, v)).2 = ηInv (u * v) := by
      dsimp only [TInv]
      calc u * (v * (G (ηInv (u * v)))⁻¹) = (u * v) * (G (ηInv (u * v)))⁻¹ := (mul_assoc _ _ _).symm
        _ = (ηInv (u * v) * G (ηInv (u * v))) * (G (ηInv (u * v)))⁻¹ := by rw [hηeq]
        _ = ηInv (u * v) := mul_inv_cancel_right₀ hG_ne (ηInv (u * v))
    refine ⟨?_, ?_, hprod⟩
    · rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only [TInv]
      have hρ_r1 : ρCan ≤ r₁ / 4 := min_le_left _ _
      refine max_lt (by linarith [(le_max_left _ _).trans_lt hz_lt]) ?_
      rw [norm_mul]
      calc ‖v‖ * ‖(G (ηInv (u * v)))⁻¹‖ ≤ ρCan * 2 :=
            mul_le_mul ((le_max_right _ _).trans_lt hz_lt).le (hG_inv_bd _ hηu_b) (norm_nonneg _) hρCan_pos.le
        _ < r₁ := by linarith
    · dsimp only [T]; rw [show (TInv (u, v)).1 = u from rfl, hprod]
      dsimp only [TInv]; rw [mul_assoc, inv_mul_cancel₀ hG_ne, mul_one]
  have hT_props : ∀ z ∈ ball (0 : ℂ × ℂ) (ρCan / 4),
      T z ∈ ball (0 : ℂ × ℂ) ρCan ∧ TInv (T z) = z ∧
      T (moserSigma h zA z) = sigmaCan h A_can (T z) := by
    intro ⟨u, v⟩ hz
    have hz_lt := mem_ball_zero_iff.mp hz
    have hu_lt := (le_max_left _ _).trans_lt hz_lt; have hv_lt := (le_max_right _ _).trans_lt hz_lt
    have huv_c8 : u * v ∈ closedBall (0 : ℂ) (Rη / 8) := by
      rw [mem_closedBall_zero_iff, norm_mul]; have h1 : ρCan ≤ Rη / 8 := min_le_right _ _
      calc ‖u‖ * ‖v‖ ≤ (ρCan / 4) * (ρCan / 4) := mul_le_mul hu_lt.le hv_lt.le (norm_nonneg _) (by positivity)
        _ ≤ ρCan * 1 := by nlinarith
        _ ≤ Rη / 8 := by linarith
    have huv_b : u * v ∈ ball (0 : ℂ) Rη := closedBall_subset_ball (by linarith) huv_c8
    have hprodT : (T (u, v)).1 * (T (u, v)).2 = η (u * v) := by dsimp only [T, η]; ring
    have hη_left := hηInv_left (u * v) huv_c8
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ball_zero_iff, Prod.norm_def]; dsimp only [T]
      refine max_lt (by linarith) ?_; rw [norm_mul]
      calc ‖v‖ * ‖G (u * v)‖ ≤ (ρCan / 4) * (3 / 2) :=
            mul_le_mul hv_lt.le (hG_bd _ huv_b) (norm_nonneg _) (by positivity)
        _ < ρCan := by linarith
    · dsimp only [TInv]; rw [hprodT, hη_left]; dsimp only [T]
      rw [mul_assoc, mul_inv_cancel₀ (hG_sub _ huv_b).2, mul_one]
    · dsimp only [T, moserSigma, sigmaCan, A_can]
      have hms_prod : Complex.exp ((h : ℂ) * moserA zA (u * v)) * u *
          (Complex.exp (-((h : ℂ) * moserA zA (u * v))) * v) = u * v := by
        rw [show Complex.exp ((h : ℂ) * moserA zA (u * v)) * u *
              (Complex.exp (-((h : ℂ) * moserA zA (u * v))) * v) =
            (Complex.exp ((h : ℂ) * moserA zA (u * v)) * Complex.exp (-((h : ℂ) * moserA zA (u * v)))) *
              (u * v) by ring, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [hms_prod, show u * (v * G (u * v)) = η (u * v) by dsimp [η]; ring, hη_left]
      ext <;> [rfl; ring]
  have hTInv_diff : DifferentiableOn ℂ TInv (ball (0 : ℂ × ℂ) ρCan) := by
    intro ⟨u, v⟩ hz
    have huv_b4 := huv_ball4 hz
    have hηu_b : ηInv (u * v) ∈ ball (0 : ℂ) Rη :=
      closedBall_subset_ball (by linarith) (hηInv_spec _ (ball_subset_closedBall huv_b4)).1
    have hprod_d : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.1 * z.2) (u, v) := differentiableAt_fst.mul differentiableAt_snd
    have hη_at := hηInv_diff.differentiableAt (isOpen_ball.mem_nhds huv_b4)
    have hG_at := hG_diff.differentiableAt (isOpen_ball.mem_nhds hηu_b)
    have hGη : DifferentiableAt ℂ (G ∘ ηInv) (u * v) := hG_at.comp (u * v) hη_at
    have hGηprod : DifferentiableAt ℂ (fun z : ℂ × ℂ => G (ηInv (z.1 * z.2))) (u, v) :=
      DifferentiableAt.comp (f := fun z : ℂ × ℂ => z.1 * z.2) (g := G ∘ ηInv) (u, v) hGη hprod_d
    have h2 : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.2 * (G (ηInv (z.1 * z.2)))⁻¹) (u, v) :=
      differentiableAt_snd.mul (hGηprod.inv (hG_sub _ hηu_b).2)
    exact (differentiableAt_fst.prodMk h2).differentiableWithinAt
  have hΦcan_diff : DifferentiableOn ℂ Φ_can (ball (0 : ℂ × ℂ) ρCan) :=
    hPhi_diff.comp hTInv_diff (fun z hz => by
      have hr1_le : r₁ ≤ r / 4 := min_le_left _ _
      exact ball_subset_ball (by linarith) (hTInv_props z hz).1)
  have hzA_spec := iSeries1D_spec hr hzA hiA
  have hAcan_diff : DifferentiableOn ℂ A_can (ball (0 : ℂ) (Rη / 4)) :=
    ((differentiableOn_const (1 : ℂ)).add hzA_spec.1).comp hηInv_diff fun I' hI' =>
      closedBall_subset_ball (by dsimp [Rη]; nlinarith [sq_pos_of_pos hr])
        (hηInv_spec I' (ball_subset_closedBall hI')).1
  have hTInv_det := tInv_det_eq hρCan_pos hρCan_lt1 (min_le_right _ _)
    hG0 hJ₀0 (fun I hI => (hG_sub I hI).2) (fun _ => rfl) hη_deriv
    hηInv_spec hηInv_diff hηInv_deriv hηInv0 hTInv_diff
  have hΦcan_det : ∀ z ∈ ball (0 : ℂ × ℂ) ρCan, (jacMat Φ_can z).det = 1 := by
    intro z hz
    have hTInv_b2 : TInv z ∈ ball (0 : ℂ × ℂ) (r / 2) := by
      have hr1_le : r₁ ≤ r / 4 := min_le_left _ _
      exact ball_subset_ball (by linarith) (hTInv_props z hz).1
    have hTInv_at := hTInv_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hPhi_at := hPhi_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hTInv_b2))
    rw [show Φ_can = moserPhi U₁ U₂ ∘ TInv from rfl, jacMat_comp hPhi_at hTInv_at, Matrix.det_mul,
      hdet _ hTInv_b2, (hTInv_props z hz).2.2, hTInv_det z hz]
    have hηu_b : ηInv (z.1 * z.2) ∈ ball (0 : ℂ) Rη :=
      closedBall_subset_ball (by linarith) (hηInv_spec _ (ball_subset_closedBall (huv_ball4 hz))).1
    have hJne : iSeries1D cJ (ηInv (z.1 * z.2)) ≠ 0 := fun h0 => by
      have := hJ₀_sub _ hηu_b; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith
    exact mul_inv_cancel₀ hJne
  have hTInv0 : TInv 0 = 0 := by simp [TInv, Prod.zero_eq_mk]
  have hΦcan0 : Φ_can 0 = 0 := by dsimp [Φ_can]; rw [hTInv0, hPhi0]
  have hjac_Φcan0 : jacMat Φ_can 0 = 1 := by
    have hTInv_at := hTInv_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρCan_pos))
    have hPhi_at := hPhi_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    rw [show Φ_can = moserPhi U₁ U₂ ∘ TInv from rfl, jacMat_comp (by rwa [hTInv0]) hTInv_at,
      hTInv0, hjac_Phi0, tInv_jacMat_zero hRη_pos hG_diff hG0 hηInv_diff hηInv0, mul_one]
  have hΦcan_conj : ∀ z ∈ ball (0 : ℂ × ℂ) ρCan,
      ‖(Φ_can z).1‖ ≤ 1 / 12 ∧ ‖(Φ_can z).2‖ ≤ 1 / 12 ∧
      (jacMat Φ_can z).det = 1 ∧ F (Φ_can z) = Φ_can (sigmaCan h A_can z) := by
    intro ⟨u, v⟩ hz
    have hT := hTInv_props (u, v) hz; have hc := hconj (TInv (u, v)) hT.1
    refine ⟨hc.1, hc.2.1, hΦcan_det (u, v) hz, ?_⟩
    dsimp only [Φ_can]; rw [hc.2.2]; congr 1
    dsimp only [moserSigma, TInv, sigmaCan, A_can]
    have hprod : u * (v * (G (ηInv (u * v)))⁻¹) = ηInv (u * v) := hT.2.2
    rw [hprod]
    have hsc_prod : Complex.exp ((h : ℂ) * moserA zA (ηInv (u * v))) * u *
        (Complex.exp (-((h : ℂ) * moserA zA (ηInv (u * v)))) * v) = u * v := by
      rw [show Complex.exp ((h : ℂ) * moserA zA (ηInv (u * v))) * u *
            (Complex.exp (-((h : ℂ) * moserA zA (ηInv (u * v)))) * v) =
          (Complex.exp ((h : ℂ) * moserA zA (ηInv (u * v))) *
            Complex.exp (-((h : ℂ) * moserA zA (ηInv (u * v))))) * (u * v) by ring,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [hsc_prod]; ext <;> [rfl; ring]
  have hΦcan_fderiv := holo2_fderiv_close_id (R := ρCan) (M := 1) hρCan_pos le_rfl
    hΦcan_diff hjac_Φcan0 (fun z hz => by
      rw [Prod.norm_def]; exact max_le ((hΦcan_conj z hz).1.trans (by norm_num))
        ((hΦcan_conj z hz).2.1.trans (by norm_num)))
  refine ⟨G, η, ηInv, A_can, T, TInv, Φ_can,
    fun _ => rfl, hG_diff, hG_sub, fun x hx => hG_real x (hx.le.trans hRη_lt_sq.le),
    hηInv_spec, hηInv_left, hηInv_diff, hηInv0, hηInv_real,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    hTInv_props, hT_props, hΦcan_diff, hAcan_diff, ?_, ?_, ?_, hΦcan0, hjac_Φcan0,
    hΦcan_conj, hΦcan_fderiv, ?_⟩
  · dsimp only [A_can, moserA, iSeries1D]; rw [hηInv0]
    rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]; simp [hA0]
  · intro I' hI'; dsimp only [A_can, moserA]; rw [add_sub_cancel_left]
    have hη_le : ‖ηInv I'‖ ≤ r ^ 2 :=
      (mem_closedBall_zero_iff.mp (hηInv_spec I' (ball_subset_closedBall hI')).1).trans
        (by dsimp [Rη]; nlinarith [sq_pos_of_pos hr])
    exact (hzA_spec.2.2.1 hη_le).trans hleA
  · intro x hx; dsimp only [A_can, moserA]
    have hη_eq : ηInv (x : ℂ) = ((ηInv (x : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hηInv_real x hx])
    have hη_abs : |(ηInv (x : ℂ)).re| ≤ r ^ 2 := by
      have h1 := Complex.abs_re_le_norm (ηInv (x : ℂ))
      have h2 := mem_closedBall_zero_iff.mp (hηInv_spec (x : ℂ) (by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx)).1
      dsimp [Rη] at h2; nlinarith [sq_pos_of_pos hr]
    rw [hη_eq, Complex.add_im, Complex.one_im, zero_add]
    exact hzA_spec.2.2.2 hrzA _ hη_abs
  · intro x y hx hy
    have hxy_b : ((x : ℂ), (y : ℂ)) ∈ ball (0 : ℂ × ℂ) ρCan := by
      rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]; exact max_lt hx hy
    have hxy_le : |x * y| ≤ Rη / 4 := by
      have h1 := mem_ball_zero_iff.mp (huv_ball4 hxy_b)
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1.le
    have hη_eq : ηInv ((x : ℂ) * (y : ℂ)) = ((ηInv ((x * y : ℝ) : ℂ)).re : ℂ) := by
      have hmul : (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) := (Complex.ofReal_mul x y).symm
      rw [hmul]; exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact hηInv_real (x * y) hxy_le)
    have hη_abs : |(ηInv ((x * y : ℝ) : ℂ)).re| ≤ (r / 2) ^ 2 := by
      have h1 := Complex.abs_re_le_norm (ηInv ((x * y : ℝ) : ℂ))
      have h2 := mem_closedBall_zero_iff.mp (hηInv_spec ((x * y : ℝ) : ℂ) (by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hxy_le)).1
      linarith
    have hG_im : (G (ηInv ((x : ℂ) * (y : ℂ)))).im = 0 := by rw [hη_eq]; exact hG_real _ hη_abs
    have hT_im2 : ((TInv (x, y)).2).im = 0 := by
      dsimp only [TInv]
      have hG_eq : G (ηInv ((x : ℂ) * (y : ℂ))) = ((G (ηInv ((x : ℂ) * (y : ℂ)))).re : ℂ) :=
        Complex.ext rfl (by simp [hG_im])
      rw [hG_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]
    set v' : ℝ := ((TInv (x, y)).2).re
    have hT_eq : TInv (x, y) = ((x : ℂ), (v' : ℂ)) :=
      Prod.ext rfl (Complex.ext rfl (by simp [v', hT_im2]))
    have hx_r : |x| ≤ r := by
      have : ρCan ≤ r₁ / 4 := min_le_left _ _; have : r₁ ≤ r / 4 := min_le_left _ _; linarith
    have hv'_r : |v'| ≤ r := by
      have h1 : ‖(TInv (x, y)).2‖ < r₁ := (le_max_right _ _).trans_lt (mem_ball_zero_iff.mp (hTInv_props _ hxy_b).1)
      have : r₁ ≤ r / 4 := min_le_left _ _
      linarith [Complex.abs_re_le_norm (TInv (x, y)).2]
    dsimp only [Φ_can]; rw [hT_eq]; dsimp only [moserPhi]
    exact ⟨by simp [s2Eval_real_im_zero hr hU1 hrU1 hx_r hv'_r],
      by simp [s2Eval_real_im_zero hr hU2 hrU2 hx_r hv'_r]⟩

end SmallParameterStandardMap.ReturnGeom.R02
