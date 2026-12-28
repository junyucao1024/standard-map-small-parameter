module

public import SmallParameterStandardMap.Convergence.R22.Step2b1b_DeepArmMotion
public import SmallParameterStandardMap.Convergence.R22.Step2b2b1_TerminalPropagation
public import SmallParameterStandardMap.Convergence.R22.Step5a1_TaylorAndVandermonde

@[expose] public section

/-!
# R22 Step 3a1: Complex Moving-Frame Shear & Deep-Block Taylor Tails (`R22` L109–113)

Establishes the holomorphic moving-frame shear calculus and quantitative deep-block estimates:
1. Complex determinant `det2C`, complex Euclidean complement `eucCompC`, and `IsFrameShearC`:
   additivity across consecutive blocks, negation on inversion, and exact determinant extraction
   when `cJacDet Ψ ζ = 1`.
2. Deep-boundary analyticity and norm bounds (`≤ 4 * exp m`) for both `eucCompC (V t)` and
   the valley alternative complement `E_cent / det2C E_cent (V t)` (`R22` L109).
3. Single deep-block shear bound `‖U_r t‖ ≤ exp (3 * m_r)` on `closedBall 0 (exp (2 * κ * m_r))`,
   degree-`q` Taylor remainder & derivative bounds `C(T, q) * exp ((3 - (q + 1) * κ) * m_r)`,
   low-coefficient bounds `≤ 2^k * exp (3 * m_r)`, and geometric tail summability over
   1-separated block heights (`R22` L111–113).
-/

namespace SmallParameterStandardMap.R22.Step3

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Complex Determinant, Complex Euclidean Complement & Frame Shear Algebra -/

/-- Complex planar determinant on `ℂ × ℂ`. -/
def det2C (u v : ℂ × ℂ) : ℂ := u.1 * v.2 - u.2 * v.1

/-- Holomorphic Euclidean complement `D(V) = (V₂, -V₁) / (V₁² + V₂²)` on `ℂ × ℂ`. -/
def eucCompC (V : ℂ × ℂ) : ℂ × ℂ :=
  (V.2 / (V.1 ^ 2 + V.2 ^ 2), -V.1 / (V.1 ^ 2 + V.2 ^ 2))

lemma det2C_ofReal2 (u v : ℝ × ℝ) : det2C (ofReal2 u) (ofReal2 v) = (det2 u v : ℂ) := by
  unfold det2C det2 ofReal2; simp

lemma eucCompC_ofReal2 (v : ℝ × ℝ) : eucCompC (ofReal2 v) = ofReal2 (eucComp v) := by
  unfold eucCompC eucComp normSq2 ofReal2; ext <;> simp

lemma det2C_self (u : ℂ × ℂ) : det2C u u = 0 := by unfold det2C; ring

lemma det2C_swap (u v : ℂ × ℂ) : det2C u v = -det2C v u := by unfold det2C; ring

lemma det2C_add_right (u v w : ℂ × ℂ) : det2C u (v + w) = det2C u v + det2C u w := by
  unfold det2C; simp only [Prod.fst_add, Prod.snd_add]; ring

lemma det2C_smul_right (u : ℂ × ℂ) (c : ℂ) (v : ℂ × ℂ) : det2C u (c • v) = c * det2C u v := by
  unfold det2C; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma det2C_smul_left (c : ℂ) (u v : ℂ × ℂ) : det2C (c • u) v = c * det2C u v := by
  unfold det2C; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma det2C_eucCompC_self {V : ℂ × ℂ} (hsq : V.1 ^ 2 + V.2 ^ 2 ≠ 0) :
    det2C (eucCompC V) V = 1 := by
  unfold det2C eucCompC; dsimp only
  field_simp [hsq]; ring

lemma norm_det2C_le (u v : ℂ × ℂ) : ‖det2C u v‖ ≤ norm2C u * norm2C v := by
  have h1 : ‖det2C u v‖ ≤ ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ := by
    unfold det2C
    calc ‖u.1 * v.2 - u.2 * v.1‖ ≤ ‖u.1 * v.2‖ + ‖u.2 * v.1‖ := norm_sub_le _ _
      _ = ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ := by rw [norm_mul, norm_mul]
  refine h1.trans ?_
  have hsq : (‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖) ^ 2 ≤
      (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u.1‖ * ‖v.1‖ - ‖u.2‖ * ‖v.2‖)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at hsqrt
  exact hsqrt

/-- Any `ℂ`-linear map `L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)` multiplies `det2C` by its determinant. -/
lemma det2C_clm_apply (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (u v : ℂ × ℂ) :
    det2C (L u) (L v) =
      ((L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2) * det2C u v := by
  have hL : ∀ w : ℂ × ℂ, L w = w.1 • L (1, 0) + w.2 • L (0, 1) := fun w => by
    have hw : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  rw [hL u, hL v]
  unfold det2C
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Holomorphic map `Ψ` with `cJacDet Ψ ζ = 1` preserves `det2C` under `fderiv ℂ Ψ ζ`. -/
lemma det2C_fderiv_of_cJacDet_one {Ψ : ℂ × ℂ → ℂ × ℂ} {ζ : ℂ × ℂ}
    (hdet : cJacDet Ψ ζ = 1) (u v : ℂ × ℂ) :
    det2C (fderiv ℂ Ψ ζ u) (fderiv ℂ Ψ ζ v) = det2C u v := by
  rw [det2C_clm_apply]; change cJacDet Ψ ζ * det2C u v = det2C u v; rw [hdet, one_mul]

/-- Complex moving-frame shear relation for a `ℂ`-linear transfer `L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)`. -/
def IsFrameShearC (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (Dr Xr Ds Xs : ℂ × ℂ) (U : ℂ) : Prop :=
  L Xr = Xs ∧ L Dr = Ds + U • Xs

/-- Determinant preservation (`det L = 1`) + unit-bracket frames (`det2C Dr Xr = 1 = det2C Ds Xs`)
+ velocity transport (`L Xr = Xs`) automatically yield `IsFrameShearC` with `U = det2C Ds (L Dr)`. -/
lemma isFrameShearC_of_det_one {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {Dr Xr Ds Xs : ℂ × ℂ}
    (hdetL : (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 = 1)
    (hdet_r : det2C Dr Xr = 1) (hdet_s : det2C Ds Xs = 1) (hX : L Xr = Xs) :
    IsFrameShearC L Dr Xr Ds Xs (det2C Ds (L Dr)) := by
  refine ⟨hX, ?_⟩
  have hdet_img : det2C (L Dr) Xs = 1 := by
    rw [← hX, det2C_clm_apply, hdetL, one_mul, hdet_r]
  -- Expand `L Dr - Ds - det2C Ds (L Dr) • Xs = 0` via Cramer's rule in `(Ds, Xs)` basis
  set w := L Dr - Ds
  have h1 : det2C w Xs = 0 := by
    unfold det2C at hdet_img hdet_s ⊢
    dsimp only [w, Prod.fst_sub, Prod.snd_sub]
    linear_combination hdet_img - hdet_s
  have h2 : det2C Ds w = det2C Ds (L Dr) := by
    unfold w det2C; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have hw_eq : w = det2C Ds (L Dr) • Xs := by
    have hc1 : w.1 * det2C Ds Xs = det2C Ds (L Dr) * Xs.1 := by
      unfold det2C at h1 h2 ⊢; linear_combination Ds.1 * h1 + Xs.1 * h2
    have hc2 : w.2 * det2C Ds Xs = det2C Ds (L Dr) * Xs.2 := by
      unfold det2C at h1 h2 ⊢; linear_combination Ds.2 * h1 + Xs.2 * h2
    rw [hdet_s, mul_one] at hc1 hc2
    ext <;> [exact hc1; exact hc2]
  calc L Dr = Ds + w := by simp [w]
    _ = Ds + det2C Ds (L Dr) • Xs := by rw [hw_eq]

lemma IsFrameShearC.eq_det2C {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {Dr Xr Ds Xs : ℂ × ℂ} {U : ℂ}
    (h : IsFrameShearC L Dr Xr Ds Xs U) (hdet : det2C Ds Xs = 1) :
    U = det2C Ds (L Dr) := by
  rw [h.2, det2C_add_right, det2C_self, zero_add, det2C_smul_right, hdet, mul_one]

lemma IsFrameShearC.comp {L₁ L₂ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    {D₀ X₀ D₁ X₁ D₂ X₂ : ℂ × ℂ} {U₁ U₂ : ℂ}
    (h₁ : IsFrameShearC L₁ D₀ X₀ D₁ X₁ U₁)
    (h₂ : IsFrameShearC L₂ D₁ X₁ D₂ X₂ U₂) :
    IsFrameShearC (L₂.comp L₁) D₀ X₀ D₂ X₂ (U₁ + U₂) := by
  refine ⟨by rw [ContinuousLinearMap.comp_apply, h₁.1, h₂.1], ?_⟩
  rw [ContinuousLinearMap.comp_apply, h₁.2, map_add, map_smul, h₂.2, h₂.1, add_smul, add_assoc,
    add_comm (U₂ • X₂) (U₁ • X₂)]

lemma IsFrameShearC.symm_of_left_inv {L Linv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    {Dr Xr Ds Xs : ℂ × ℂ} {U : ℂ}
    (h : IsFrameShearC L Dr Xr Ds Xs U) (hinv : ∀ v, Linv (L v) = v) :
    IsFrameShearC Linv Ds Xs Dr Xr (-U) := by
  refine ⟨by rw [← h.1, hinv], ?_⟩
  have h1 : Dr = Linv (Ds + U • Xs) := by rw [← h.2, hinv]
  have hX : Linv Xs = Xr := by rw [← h.1, hinv]
  rw [map_add, map_smul, hX] at h1
  rw [h1, neg_smul, add_assoc, add_neg_cancel, add_zero]

/-- Chain product of `n` consecutive complex linear maps `L 0, ..., L (n - 1)`. -/
def blockCompCLM (L : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)
  | 0 => ContinuousLinearMap.id ℂ (ℂ × ℂ)
  | n + 1 => (L n).comp (blockCompCLM L n)

/-- Complex shear additivity across `n` consecutive blocks (`R22` L111). -/
lemma isFrameShearC_blockCompCLM (L : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
    (D X : ℕ → ℂ × ℂ) (U : ℕ → ℂ)
    (hstep : ∀ k : ℕ, IsFrameShearC (L k) (D k) (X k) (D (k + 1)) (X (k + 1)) (U k)) :
    ∀ n : ℕ, IsFrameShearC (blockCompCLM L n) (D 0) (X 0) (D n) (X n) (∑ k ∈ range n, U k)
  | 0 => by simp [IsFrameShearC, blockCompCLM]
  | n + 1 => by
      rw [blockCompCLM, sum_range_succ]
      exact (isFrameShearC_blockCompCLM L D X U hstep n).comp (hstep n)

/-! ## 2. Deep-Boundary Complement Analyticity & Norm Bounds (`R22` L109) -/

/-- If `V : ℂ → ℂ × ℂ` is holomorphic on `ball 0 R` with `norm2 V₀ ≥ exp (-m)` and
`norm2C (V t - ofReal2 V₀) ≤ (1 / 8) * exp (-m)` on `ball 0 R`, then `V₁² + V₂²` stays bounded
below by `(1 / 2) * ‖V₀‖² ≥ (1 / 2) * exp (-2 m)`, so `eucCompC (V t)` is holomorphic on `ball 0 R`,
real-valued on `(-R, R)`, satisfies `det2C (eucCompC (V t)) (V t) = 1`, and has
`norm2C (eucCompC (V t)) ≤ 4 * exp m`. -/
lemma eucCompC_deep_boundary_bounds {V : ℂ → ℂ × ℂ} {V₀ : ℝ × ℝ} {m R : ℝ}
    (_hR : 0 < R) (hV₀ : Real.exp (-m) ≤ norm2 V₀)
    (hdiff : DifferentiableOn ℂ V (ball (0 : ℂ) R))
    (hreal : ∀ x : ℝ, |x| < R → (V x).1.im = 0 ∧ (V x).2.im = 0)
    (hclose : ∀ t ∈ ball (0 : ℂ) R, norm2C (V t - ofReal2 V₀) ≤ (1 / 8) * Real.exp (-m)) :
    DifferentiableOn ℂ (fun t => eucCompC (V t)) (ball (0 : ℂ) R) ∧
    (∀ x : ℝ, |x| < R → (eucCompC (V x)).1.im = 0 ∧ (eucCompC (V x)).2.im = 0) ∧
    (∀ t ∈ ball (0 : ℂ) R,
      (V t).1 ^ 2 + (V t).2 ^ 2 ≠ 0 ∧
      det2C (eucCompC (V t)) (V t) = 1 ∧
      norm2C (eucCompC (V t)) ≤ 4 * Real.exp m) := by
  have hsq0_pos : 0 < normSq2 V₀ := by
    have h1 : Real.exp (-m) ^ 2 ≤ norm2 V₀ ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hV₀ 2
    rw [norm2, Real.sq_sqrt (normSq2_nonneg V₀)] at h1
    linarith [sq_pos_of_pos (Real.exp_pos (-m))]
  have hden_lb : ∀ t ∈ ball (0 : ℂ) R, (1 / 2) * normSq2 V₀ ≤ ‖(V t).1 ^ 2 + (V t).2 ^ 2‖ := by
    intro t ht
    set δ := V t - ofReal2 V₀
    have hδ_le : norm2C δ ≤ (1 / 8) * norm2 V₀ := (hclose t ht).trans (by linarith)
    have hdiff_id : ((V t).1 ^ 2 + (V t).2 ^ 2) - ((normSq2 V₀ : ℝ) : ℂ) =
        2 * ((V₀.1 : ℂ) * δ.1 + (V₀.2 : ℂ) * δ.2) + (δ.1 ^ 2 + δ.2 ^ 2) := by
      have h1 : (V t).1 = (V₀.1 : ℂ) + δ.1 := by simp [δ, ofReal2]
      have h2 : (V t).2 = (V₀.2 : ℂ) + δ.2 := by simp [δ, ofReal2]
      rw [h1, h2]; unfold normSq2; push_cast; ring
    have hlin_bd : ‖(V₀.1 : ℂ) * δ.1 + (V₀.2 : ℂ) * δ.2‖ ≤ norm2 V₀ * norm2C δ := by
      have htri : ‖(V₀.1 : ℂ) * δ.1 + (V₀.2 : ℂ) * δ.2‖ ≤ |V₀.1| * ‖δ.1‖ + |V₀.2| * ‖δ.2‖ := by
        calc ‖(V₀.1 : ℂ) * δ.1 + (V₀.2 : ℂ) * δ.2‖
            ≤ ‖(V₀.1 : ℂ) * δ.1‖ + ‖(V₀.2 : ℂ) * δ.2‖ := norm_add_le _ _
          _ = |V₀.1| * ‖δ.1‖ + |V₀.2| * ‖δ.2‖ := by simp [Complex.norm_real]
      refine htri.trans ?_
      have hcs : (|V₀.1| * ‖δ.1‖ + |V₀.2| * ‖δ.2‖) ^ 2 ≤
          normSq2 V₀ * (‖δ.1‖ ^ 2 + ‖δ.2‖ ^ 2) := by
        unfold normSq2; rw [← sq_abs V₀.1, ← sq_abs V₀.2]
        nlinarith [sq_nonneg (|V₀.1| * ‖δ.2‖ - |V₀.2| * ‖δ.1‖)]
      have hrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (normSq2_nonneg V₀)] at hrt
      exact hrt
    have hsq_bd : ‖δ.1 ^ 2 + δ.2 ^ 2‖ ≤ norm2C δ ^ 2 := by
      calc ‖δ.1 ^ 2 + δ.2 ^ 2‖ ≤ ‖δ.1 ^ 2‖ + ‖δ.2 ^ 2‖ := norm_add_le _ _
        _ = ‖δ.1‖ ^ 2 + ‖δ.2‖ ^ 2 := by rw [norm_pow, norm_pow]
        _ = norm2C δ ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have herr_le : ‖((V t).1 ^ 2 + (V t).2 ^ 2) - ((normSq2 V₀ : ℝ) : ℂ)‖ ≤ (1 / 2) * normSq2 V₀ := by
      rw [hdiff_id]
      calc ‖2 * ((V₀.1 : ℂ) * δ.1 + (V₀.2 : ℂ) * δ.2) + (δ.1 ^ 2 + δ.2 ^ 2)‖
          ≤ ‖(2 : ℂ) * ((V₀.1 : ℂ) * δ.1 + (V₀.2 : ℂ) * δ.2)‖ + ‖δ.1 ^ 2 + δ.2 ^ 2‖ := norm_add_le _ _
        _ = 2 * ‖(V₀.1 : ℂ) * δ.1 + (V₀.2 : ℂ) * δ.2‖ + ‖δ.1 ^ 2 + δ.2 ^ 2‖ := by
            rw [norm_mul]; norm_num
        _ ≤ 2 * (norm2 V₀ * norm2C δ) + norm2C δ ^ 2 := by linarith
        _ ≤ 2 * (norm2 V₀ * ((1 / 8) * norm2 V₀)) + ((1 / 8) * norm2 V₀) ^ 2 := by
            have h1 : norm2 V₀ * norm2C δ ≤ norm2 V₀ * ((1 / 8) * norm2 V₀) :=
              mul_le_mul_of_nonneg_left hδ_le (Real.sqrt_nonneg _)
            have h2 : norm2C δ ^ 2 ≤ ((1 / 8) * norm2 V₀) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hδ_le 2
            linarith
        _ = (17 / 64) * norm2 V₀ ^ 2 := by ring
        _ ≤ (1 / 2) * normSq2 V₀ := by
            rw [norm2, Real.sq_sqrt (normSq2_nonneg V₀)]; linarith
    have htri := norm_sub_norm_le ((normSq2 V₀ : ℝ) : ℂ) ((V t).1 ^ 2 + (V t).2 ^ 2)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq0_pos] at htri
    linarith
  have hden_ne : ∀ t ∈ ball (0 : ℂ) R, (V t).1 ^ 2 + (V t).2 ^ 2 ≠ 0 := fun t ht h0 => by
    have h := hden_lb t ht; rw [h0, norm_zero] at h; linarith
  have h1 : DifferentiableOn ℂ (fun t => (V t).1) (ball (0 : ℂ) R) := differentiable_fst.comp_differentiableOn hdiff
  have h2 : DifferentiableOn ℂ (fun t => (V t).2) (ball (0 : ℂ) R) := differentiable_snd.comp_differentiableOn hdiff
  have hden_diff : DifferentiableOn ℂ (fun t => (V t).1 ^ 2 + (V t).2 ^ 2) (ball (0 : ℂ) R) :=
    (h1.pow 2).add (h2.pow 2)
  refine ⟨(h2.div hden_diff hden_ne).prodMk (h1.neg.div hden_diff hden_ne), fun x hx => ?_, fun t ht => ?_⟩
  · have hre := hreal x hx
    set a := (V (x : ℂ)).1.re; set b := (V (x : ℂ)).2.re
    have hv1 : (V (x : ℂ)).1 = (a : ℂ) := Complex.ext rfl hre.1
    have hv2 : (V (x : ℂ)).2 = (b : ℂ) := Complex.ext rfl hre.2
    unfold eucCompC; rw [hv1, hv2]
    have hd : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hd, ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_div]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩
  · refine ⟨hden_ne t ht, det2C_eucCompC_self (hden_ne t ht), ?_⟩
    have hVt_le : norm2C (V t) ≤ (9 / 8) * norm2 V₀ := by
      have htri := norm2C_add_le (V t - ofReal2 V₀) (ofReal2 V₀)
      have h0 : norm2C (ofReal2 V₀) = norm2 V₀ := by
        simp [norm2C, norm2, normSq2, ofReal2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [sub_add_cancel] at htri
      linarith [hclose t ht]
    have hnorm_euc : norm2C (eucCompC (V t)) = norm2C (V t) / ‖(V t).1 ^ 2 + (V t).2 ^ 2‖ := by
      unfold norm2C eucCompC; simp only [norm_div, norm_neg]
      have hd_pos : 0 < ‖(V t).1 ^ 2 + (V t).2 ^ 2‖ := norm_pos_iff.mpr (hden_ne t ht)
      calc Real.sqrt ((‖(V t).2‖ / ‖(V t).1 ^ 2 + (V t).2 ^ 2‖) ^ 2 +
              (‖(V t).1‖ / ‖(V t).1 ^ 2 + (V t).2 ^ 2‖) ^ 2)
          = Real.sqrt ((‖(V t).1‖ ^ 2 + ‖(V t).2‖ ^ 2) / ‖(V t).1 ^ 2 + (V t).2 ^ 2‖ ^ 2) := by
            congr 1; field_simp [hd_pos.ne']; ring
        _ = Real.sqrt (‖(V t).1‖ ^ 2 + ‖(V t).2‖ ^ 2) / ‖(V t).1 ^ 2 + (V t).2 ^ 2‖ := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]
    rw [hnorm_euc]
    have hV₀_pos : 0 < norm2 V₀ := lt_of_lt_of_le (Real.exp_pos _) hV₀
    have hsq_eq : normSq2 V₀ = norm2 V₀ ^ 2 := (Real.sq_sqrt (normSq2_nonneg V₀)).symm
    calc norm2C (V t) / ‖(V t).1 ^ 2 + (V t).2 ^ 2‖
        ≤ ((9 / 8) * norm2 V₀) / ((1 / 2) * normSq2 V₀) :=
          div_le_div₀ (by positivity) hVt_le (by positivity) (hden_lb t ht)
      _ = (9 / 4) / norm2 V₀ := by rw [hsq_eq]; field_simp [hV₀_pos.ne']; ring
      _ ≤ (9 / 4) / Real.exp (-m) := div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hV₀
      _ = (9 / 4) * Real.exp m := by rw [Real.exp_neg, div_inv_eq_mul]
      _ ≤ 4 * Real.exp m := by linarith [Real.exp_pos m]

/-- Valley alternative complement `E_cent / det2C E_cent (V t)` (`R22` L109, offset `X` at valley):
when `det2 E_cent V₀ = 1` and `norm2 E_cent * norm2C (V t - ofReal2 V₀) ≤ 1 / 2` on `ball 0 R`,
`D_alt t := (det2C (ofReal2 E_cent) (V t))⁻¹ • ofReal2 E_cent` is holomorphic on `ball 0 R`,
real-valued on `(-R, R)`, satisfies `det2C (D_alt t) (V t) = 1`, and has
`norm2C (D_alt t) ≤ 2 * norm2 E_cent`. -/
lemma valleyAltCompC_bounds {V : ℂ → ℂ × ℂ} {V₀ E_cent : ℝ × ℝ} {R : ℝ}
    (_hR : 0 < R) (hdet0 : det2 E_cent V₀ = 1)
    (hdiff : DifferentiableOn ℂ V (ball (0 : ℂ) R))
    (hreal : ∀ x : ℝ, |x| < R → (V x).1.im = 0 ∧ (V x).2.im = 0)
    (hclose : ∀ t ∈ ball (0 : ℂ) R, norm2 E_cent * norm2C (V t - ofReal2 V₀) ≤ 1 / 2) :
    let D_alt : ℂ → ℂ × ℂ := fun t => (det2C (ofReal2 E_cent) (V t))⁻¹ • ofReal2 E_cent
    DifferentiableOn ℂ D_alt (ball (0 : ℂ) R) ∧
    (∀ x : ℝ, |x| < R → (D_alt x).1.im = 0 ∧ (D_alt x).2.im = 0) ∧
    (∀ t ∈ ball (0 : ℂ) R,
      det2C (ofReal2 E_cent) (V t) ≠ 0 ∧
      det2C (D_alt t) (V t) = 1 ∧
      norm2C (D_alt t) ≤ 2 * norm2 E_cent) := by
  intro D_alt
  have hE2c : norm2C (ofReal2 E_cent) = norm2 E_cent := by
    simp [norm2C, norm2, normSq2, ofReal2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdet_lb : ∀ t ∈ ball (0 : ℂ) R, (1 / 2 : ℝ) ≤ ‖det2C (ofReal2 E_cent) (V t)‖ := fun t ht => by
    have hsub : det2C (ofReal2 E_cent) (V t) - 1 = det2C (ofReal2 E_cent) (V t - ofReal2 V₀) := by
      have h0 : det2C (ofReal2 E_cent) (ofReal2 V₀) = 1 := by rw [det2C_ofReal2, hdet0]; simp
      rw [← h0]; unfold det2C; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hle : ‖det2C (ofReal2 E_cent) (V t) - 1‖ ≤ 1 / 2 := by
      rw [hsub]; exact (norm_det2C_le _ _).trans (by rw [hE2c]; exact hclose t ht)
    have htri := norm_sub_norm_le (1 : ℂ) (det2C (ofReal2 E_cent) (V t))
    rw [norm_sub_rev, norm_one] at htri; linarith
  have hdet_ne : ∀ t ∈ ball (0 : ℂ) R, det2C (ofReal2 E_cent) (V t) ≠ 0 := fun t ht h0 => by
    have := hdet_lb t ht; rw [h0, norm_zero] at this; linarith
  have h1 := differentiable_fst.comp_differentiableOn hdiff
  have h2 := differentiable_snd.comp_differentiableOn hdiff
  have hdet_diff : DifferentiableOn ℂ (fun t => det2C (ofReal2 E_cent) (V t)) (ball (0 : ℂ) R) :=
    ((differentiableOn_const _).mul h2).sub ((differentiableOn_const _).mul h1)
  refine ⟨(hdet_diff.inv hdet_ne).smul (differentiableOn_const _), fun x hx => ?_, fun t ht => ?_⟩
  · have hre := hreal x hx
    set a := (V (x : ℂ)).1.re; set b := (V (x : ℂ)).2.re
    have hv1 : (V (x : ℂ)).1 = (a : ℂ) := Complex.ext rfl hre.1
    have hv2 : (V (x : ℂ)).2 = (b : ℂ) := Complex.ext rfl hre.2
    have hd_im : (det2C (ofReal2 E_cent) (V (x : ℂ))).im = 0 := by
      unfold det2C ofReal2; rw [hv1, hv2]; simp
    set d_re := (det2C (ofReal2 E_cent) (V (x : ℂ))).re
    have hd_re : det2C (ofReal2 E_cent) (V (x : ℂ)) = (d_re : ℂ) := Complex.ext rfl hd_im
    dsimp only [D_alt]; rw [hd_re]
    simp only [ofReal2, Prod.smul_mk, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩
  · refine ⟨hdet_ne t ht, ?_, ?_⟩
    · dsimp only [D_alt]; rw [det2C_smul_left, inv_mul_cancel₀ (hdet_ne t ht)]
    · dsimp only [D_alt]
      have hnorm : norm2C ((det2C (ofReal2 E_cent) (V t))⁻¹ • ofReal2 E_cent) =
          ‖det2C (ofReal2 E_cent) (V t)‖⁻¹ * norm2 E_cent := by
        unfold norm2C
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul, norm_inv]
        calc Real.sqrt ((‖det2C (ofReal2 E_cent) (V t)‖⁻¹ * ‖(ofReal2 E_cent).1‖) ^ 2 +
                (‖det2C (ofReal2 E_cent) (V t)‖⁻¹ * ‖(ofReal2 E_cent).2‖) ^ 2)
            = Real.sqrt (‖det2C (ofReal2 E_cent) (V t)‖⁻¹ ^ 2 *
                (‖(ofReal2 E_cent).1‖ ^ 2 + ‖(ofReal2 E_cent).2‖ ^ 2)) := by congr 1; ring
          _ = ‖det2C (ofReal2 E_cent) (V t)‖⁻¹ * norm2C (ofReal2 E_cent) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; rfl
          _ = ‖det2C (ofReal2 E_cent) (V t)‖⁻¹ * norm2 E_cent := by rw [hE2c]
      rw [hnorm]
      have hinv_le : ‖det2C (ofReal2 E_cent) (V t)‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr (hdet_ne t ht)) (by norm_num)]; linarith [hdet_lb t ht]
      exact mul_le_mul_of_nonneg_right hinv_le (Real.sqrt_nonneg _)

/-! ## 3. Single Deep-Block Shear Bound & Degree-`q` Taylor Tails (`R22` L109–113) -/

/-- **Single deep-block shear & Taylor remainder estimate (`R22` L109–113):**
if a block shear `U : ℂ → ℂ` is holomorphic on `ball 0 (exp (2 * κ * m))`, real-valued on
`(-exp (2 * κ * m), exp (2 * κ * m))`, and bounded by `exp (3 * m)` on
`closedBall 0 (exp (κ * m))`, then:
1. Low Taylor coefficients (`k ≤ q`): `‖iteratedDslope U k 0‖ ≤ 2^k * exp (3 * m)`.
2. On any disk `closedBall 0 T` with `T ≥ 0` and `T + 1 ≤ exp (κ * m)`:
   - `‖taylorRemZero U q z‖ ≤ (2 * (T + 1))^(q + 1) * exp ((3 - (q + 1) * κ) * m)`,
   - `‖deriv (taylorRemZero U q) z‖ ≤ (2 * (T + 1))^(q + 1) * exp ((3 - (q + 1) * κ) * m)`. -/
theorem deep_block_shear_taylor_bounds {U : ℂ → ℂ} {κ m T : ℝ} {q : ℕ}
    (hκ : 0 < κ) (hm : 0 < m) (hT : 0 ≤ T) (hTR : T + 1 ≤ Real.exp (κ * m))
    (hdiff : DifferentiableOn ℂ U (ball (0 : ℂ) (Real.exp (2 * κ * m))))
    (hbd : ∀ w ∈ closedBall (0 : ℂ) (Real.exp (κ * m)), ‖U w‖ ≤ Real.exp (3 * m)) :
    (∀ k : ℕ, ‖iteratedDslope U k 0‖ ≤ 2 ^ k * Real.exp (3 * m)) ∧
    (∀ z ∈ closedBall (0 : ℂ) T,
      ‖taylorRemZero U q z‖ ≤ (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m) ∧
      ‖deriv (taylorRemZero U q) z‖ ≤ (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m)) := by
  have hrad_lt : Real.exp (κ * m) < Real.exp (2 * κ * m) := Real.exp_lt_exp.mpr (by nlinarith)
  have hsub : closedBall (0 : ℂ) (Real.exp (κ * m)) ⊆ ball (0 : ℂ) (Real.exp (2 * κ * m)) :=
    closedBall_subset_ball hrad_lt
  have h1le : (1 : ℝ) ≤ Real.exp (κ * m) := Real.one_le_exp (by positivity)
  have hrew_exp : Real.exp (3 * m) * (2 / Real.exp (κ * m)) ^ (q + 1) * (T + 1) ^ (q + 1) =
      (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m) := by
    have hdiv : (2 / Real.exp (κ * m)) ^ (q + 1) = 2 ^ (q + 1) * Real.exp (-(((q + 1 : ℕ) : ℝ) * κ * m)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
    rw [hdiv, mul_pow]
    calc Real.exp (3 * m) * (2 ^ (q + 1) * Real.exp (-(((q + 1 : ℕ) : ℝ) * κ * m))) * (T + 1) ^ (q + 1)
        = 2 ^ (q + 1) * (T + 1) ^ (q + 1) * (Real.exp (3 * m) * Real.exp (-(((q + 1 : ℕ) : ℝ) * κ * m))) := by ring
      _ = 2 ^ (q + 1) * (T + 1) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m) := by
          rw [← Real.exp_add]; congr 2; ring
  refine ⟨fun k => ?_, fun z hz => ?_⟩
  · have h := norm_iteratedDslope_le_of_closedBall isOpen_ball (Real.exp_pos _) hsub hdiff hbd k 0
      (mem_closedBall_self (Real.exp_pos _).le)
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) (Real.exp_pos _).le)
    exact div_le_self (by norm_num) h1le
  · have hz_rad : z ∈ closedBall (0 : ℂ) (Real.exp (κ * m)) :=
      closedBall_subset_closedBall (by linarith) hz
    have hrem := norm_taylorRemZero_le_of_closedBall isOpen_ball (Real.exp_pos _) hsub hdiff hbd q hz_rad
    have hzn : ‖z‖ ≤ T + 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
    have hrem_bd : ‖taylorRemZero U q z‖ ≤ (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m) := by
      rw [← hrew_exp]
      exact hrem.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzn _) (by positivity))
    have hder := norm_deriv_taylorRemZero_le isOpen_ball (Real.exp_pos _) hT hTR hsub hdiff hbd q z hz
    rw [hrew_exp] at hder
    exact ⟨hrem_bd, hder⟩

/-- **Deep-block displaced shear modulus bound (`R22` L109):**
on a block `[u, v]` where `D_u, D_v` satisfy `norm2C ≤ C_D * exp m` on `ball 0 R`, and the
displaced transfer `DΦ(t)` has entrywise bound `‖DΦ t p q‖ ≤ B_T` on `ball 0 R`, the block shear
`U(t) = det2C (D_v t) (matAppC (DΦ t) (D_u t))` satisfies `‖U t‖ ≤ 4 * C_D² * B_T * exp (2 * m)`. -/
lemma norm_block_shear_le_of_entry_bound {D_u D_v : ℂ → ℂ × ℂ}
    {DΦ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {C_D B_T m : ℝ}
    (hCD : 0 ≤ C_D) (hBT : 0 ≤ B_T) {t : ℂ}
    (hDu : norm2C (D_u t) ≤ C_D * Real.exp m) (hDv : norm2C (D_v t) ≤ C_D * Real.exp m)
    (hDΦ : ∀ p q : Fin 2, ‖DΦ t p q‖ ≤ B_T) :
    ‖det2C (D_v t) (DΦ t 0 0 * (D_u t).1 + DΦ t 0 1 * (D_u t).2,
        DΦ t 1 0 * (D_u t).1 + DΦ t 1 1 * (D_u t).2)‖ ≤
      4 * C_D ^ 2 * B_T * Real.exp (2 * m) := by
  set w : ℂ × ℂ := (DΦ t 0 0 * (D_u t).1 + DΦ t 0 1 * (D_u t).2,
    DΦ t 1 0 * (D_u t).1 + DΦ t 1 1 * (D_u t).2)
  have hu1 : ‖(D_u t).1‖ ≤ norm2C (D_u t) := (le_max_left _ _).trans ((Prod.norm_def (D_u t)).symm ▸ norm_le_norm2C (D_u t))
  have hu2 : ‖(D_u t).2‖ ≤ norm2C (D_u t) := (le_max_right _ _).trans ((Prod.norm_def (D_u t)).symm ▸ norm_le_norm2C (D_u t))
  have hw1 : ‖w.1‖ ≤ 2 * B_T * norm2C (D_u t) := by
    calc ‖DΦ t 0 0 * (D_u t).1 + DΦ t 0 1 * (D_u t).2‖
        ≤ ‖DΦ t 0 0‖ * ‖(D_u t).1‖ + ‖DΦ t 0 1‖ * ‖(D_u t).2‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ B_T * norm2C (D_u t) + B_T * norm2C (D_u t) :=
          add_le_add (mul_le_mul (hDΦ 0 0) hu1 (norm_nonneg _) hBT)
            (mul_le_mul (hDΦ 0 1) hu2 (norm_nonneg _) hBT)
      _ = 2 * B_T * norm2C (D_u t) := by ring
  have hw2 : ‖w.2‖ ≤ 2 * B_T * norm2C (D_u t) := by
    calc ‖DΦ t 1 0 * (D_u t).1 + DΦ t 1 1 * (D_u t).2‖
        ≤ ‖DΦ t 1 0‖ * ‖(D_u t).1‖ + ‖DΦ t 1 1‖ * ‖(D_u t).2‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ B_T * norm2C (D_u t) + B_T * norm2C (D_u t) :=
          add_le_add (mul_le_mul (hDΦ 1 0) hu1 (norm_nonneg _) hBT)
            (mul_le_mul (hDΦ 1 1) hu2 (norm_nonneg _) hBT)
      _ = 2 * B_T * norm2C (D_u t) := by ring
  have hw_2c : norm2C w ≤ 4 * B_T * norm2C (D_u t) := by
    have hDu_nn : 0 ≤ norm2C (D_u t) := Real.sqrt_nonneg _
    unfold norm2C
    calc Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
        ≤ Real.sqrt ((2 * B_T * norm2C (D_u t)) ^ 2 + (2 * B_T * norm2C (D_u t)) ^ 2) :=
          Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hw1 2)
            (pow_le_pow_left₀ (norm_nonneg _) hw2 2))
      _ = Real.sqrt 2 * (2 * B_T * norm2C (D_u t)) := by
          rw [show (2 * B_T * norm2C (D_u t)) ^ 2 + (2 * B_T * norm2C (D_u t)) ^ 2 =
            2 * (2 * B_T * norm2C (D_u t)) ^ 2 by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by positivity)]
      _ ≤ 2 * (2 * B_T * norm2C (D_u t)) := by
          have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = 4 * B_T * norm2C (D_u t) := by ring
  calc ‖det2C (D_v t) w‖ ≤ norm2C (D_v t) * norm2C w := norm_det2C_le _ _
    _ ≤ (C_D * Real.exp m) * (4 * B_T * (C_D * Real.exp m)) :=
        mul_le_mul hDv (hw_2c.trans (mul_le_mul_of_nonneg_left hDu (by positivity))) (Real.sqrt_nonneg _) (by positivity)
    _ = 4 * C_D ^ 2 * B_T * (Real.exp m * Real.exp m) := by ring
    _ = 4 * C_D ^ 2 * B_T * Real.exp (2 * m) := by rw [← Real.exp_add, two_mul]

/-- **Geometric summation of deep-block Taylor tails over 1-separated block starts (`R22` L111–113):**
if `m : Fin L → ℝ` is 1-separated from `M_lo` (i.e., `∀ r : Fin L, M_lo + (L - 1 - r.val) ≤ m r`
or `m r ≥ M_lo` and `r₁ < r₂ → m r₂ + 1 ≤ m r₁`), and `c > 0`, then
`∑ r : Fin L, exp (-c * m r) ≤ (1 / (1 - exp (-c))) * exp (-c * M_lo)`. -/
lemma sum_exp_neg_one_separated_fin {L : ℕ} {m : Fin L → ℝ} {M_lo c : ℝ} (hc : 0 < c)
    (hsep : ∀ r : Fin L, M_lo + ((L - 1 - r.val : ℕ) : ℝ) ≤ m r) :
    ∑ r : Fin L, Real.exp (-c * m r) ≤ (1 / (1 - Real.exp (-c))) * Real.exp (-c * M_lo) := by
  have hr_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : ∑ r : Fin L, Real.exp (-c * m r) ≤
      ∑ k ∈ Finset.range L, Real.exp (-c * M_lo) * (Real.exp (-c)) ^ k := by
    have h2 : ∑ r : Fin L, Real.exp (-c * m r) ≤
        ∑ r : Fin L, Real.exp (-c * M_lo) * (Real.exp (-c)) ^ (L - 1 - r.val) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hsep r])
    refine h2.trans_eq ?_
    refine Finset.sum_bij (fun r _ => L - 1 - r.val)
      (fun r _ => Finset.mem_range.mpr (by omega))
      (fun r₁ _ r₂ _ h => Fin.ext (by omega))
      (fun k hk => ⟨⟨L - 1 - k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_univ _, by
        have := Finset.mem_range.mp hk; dsimp; omega⟩)
      (fun _ _ => rfl)
  rw [← Finset.mul_sum] at h1
  have hgeom : ∑ k ∈ Finset.range L, (Real.exp (-c)) ^ k ≤ 1 / (1 - Real.exp (-c)) := by
    rw [geom_sum_eq hr_lt.ne]
    have hpos : 0 < 1 - Real.exp (-c) := by linarith
    have hpow_nn : 0 ≤ (Real.exp (-c)) ^ L := pow_nonneg (Real.exp_pos _).le L
    have hrew : ((Real.exp (-c)) ^ L - 1) / (Real.exp (-c) - 1) =
        (1 - (Real.exp (-c)) ^ L) / (1 - Real.exp (-c)) := by
      rw [← neg_sub (1 : ℝ) ((Real.exp (-c)) ^ L), ← neg_sub (1 : ℝ) (Real.exp (-c)), neg_div_neg_eq]
    rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) hpos.le
  calc ∑ r : Fin L, Real.exp (-c * m r)
      ≤ Real.exp (-c * M_lo) * (1 / (1 - Real.exp (-c))) :=
        h1.trans (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le)
    _ = (1 / (1 - Real.exp (-c))) * Real.exp (-c * M_lo) := by ring

/-- **Low-coefficient sum bound (`R22` L111–113):** if `m : Fin L → ℝ` is 1-separated and bounded
above by `M_hi` (so `m r ≤ M_hi - r.val`), then
`∑ r : Fin L, exp (3 * m r) ≤ (1 / (1 - exp (-3))) * exp (3 * M_hi)`. -/
lemma sum_exp_pos_one_separated_fin {L : ℕ} {m : Fin L → ℝ} {M_hi : ℝ}
    (hsep : ∀ r : Fin L, m r ≤ M_hi - (r.val : ℝ)) :
    ∑ r : Fin L, Real.exp (3 * m r) ≤ (1 / (1 - Real.exp (-3))) * Real.exp (3 * M_hi) := by
  have hr_lt : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1 : ∑ r : Fin L, Real.exp (3 * m r) ≤
      ∑ k ∈ Finset.range L, Real.exp (3 * M_hi) * (Real.exp (-3)) ^ k := by
    have h2 : ∑ r : Fin L, Real.exp (3 * m r) ≤
        ∑ r : Fin L, Real.exp (3 * M_hi) * (Real.exp (-3)) ^ r.val := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hsep r])
    refine h2.trans_eq ?_
    exact Fin.sum_univ_eq_sum_range (fun k => Real.exp (3 * M_hi) * (Real.exp (-3)) ^ k) L
  rw [← Finset.mul_sum] at h1
  have hgeom : ∑ k ∈ Finset.range L, (Real.exp (-3)) ^ k ≤ 1 / (1 - Real.exp (-3)) := by
    rw [geom_sum_eq hr_lt.ne]
    have hpos : 0 < 1 - Real.exp (-3) := by linarith
    have hpow_nn : 0 ≤ (Real.exp (-3)) ^ L := pow_nonneg (Real.exp_pos _).le L
    have hrew : ((Real.exp (-3)) ^ L - 1) / (Real.exp (-3) - 1) =
        (1 - (Real.exp (-3)) ^ L) / (1 - Real.exp (-3)) := by
      rw [← neg_sub (1 : ℝ) ((Real.exp (-3)) ^ L), ← neg_sub (1 : ℝ) (Real.exp (-3)), neg_div_neg_eq]
    rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) hpos.le
  calc ∑ r : Fin L, Real.exp (3 * m r)
      ≤ Real.exp (3 * M_hi) * (1 / (1 - Real.exp (-3))) :=
        h1.trans (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le)
    _ = (1 / (1 - Real.exp (-3))) * Real.exp (3 * M_hi) := by ring

end

end SmallParameterStandardMap.R22.Step3
