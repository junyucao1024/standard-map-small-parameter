module

public import SmallParameterStandardMap.Convergence.R22.Step1a_TransferBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!
# R22 Step 2a1: Complex Planar Geometry, Cauchy Disk Bounds & Integrated Scale-Transfer Error

Provides the complex-analytic tools on `ℂ × ℂ` used throughout `R22` (`Step2`–`Step6`):
1. Complex Euclidean norm `norm2C`, bilinear determinant `det2C`, and real-matrix action `matAppC`
   on `ℂ × ℂ`, with sharp bound `norm2C (matAppC M z) ≤ eucOpNorm M * norm2C z`.
2. Cauchy derivative bounds on complex balls for `ℂ → ℂ × ℂ` (`norm2C_deriv_le_of_ball` and
   `norm2C_deriv_sub_linear_le_of_ball`).
3. Integrated transfer error on `HasScaleTransferDisks` (`scaleTransferDisk_integrated_error`):
   for every `i ∈ [t₁, t₂]` and `norm2C ζ < rad`,
   `norm2C (Φ i ζ - matAppC T_{ai} ζ) ≤ 4 * eucOpNorm T_{ai} * exp(m^{9/10}) * M_max * (norm2C ζ)^2`.
-/

namespace SmallParameterStandardMap.R22.Step2

open Set Metric Real Filter
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1

/-! ## 1. Complex Planar Euclidean Geometry on `ℂ × ℂ` -/

/-- Complex Euclidean norm `√(‖z₁‖² + ‖z₂‖²)` on `ℂ × ℂ`. -/
noncomputable def norm2C (z : ℂ × ℂ) : ℝ :=
  Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)

/-- Complex bilinear determinant `u₁ v₂ - u₂ v₁` on `ℂ × ℂ`. -/
def det2C (u v : ℂ × ℂ) : ℂ :=
  u.1 * v.2 - u.2 * v.1

/-- Action of a real `2 × 2` matrix on `ℂ × ℂ`. -/
def matAppC (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((M 0 0 : ℂ) * z.1 + (M 0 1 : ℂ) * z.2, (M 1 0 : ℂ) * z.1 + (M 1 1 : ℂ) * z.2)

/-- Embed a real planar vector `ℝ × ℝ` into `ℂ × ℂ`. -/
def ofReal2 (v : ℝ × ℝ) : ℂ × ℂ := ((v.1 : ℂ), (v.2 : ℂ))

lemma norm2C_nonneg (z : ℂ × ℂ) : 0 ≤ norm2C z := Real.sqrt_nonneg _

lemma norm2C_sq (z : ℂ × ℂ) : (norm2C z) ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma norm2C_zero : norm2C (0 : ℂ × ℂ) = 0 := by simp [norm2C]

lemma norm2C_ofReal2 (v : ℝ × ℝ) : norm2C (ofReal2 v) = norm2 v := by
  simp [norm2C, ofReal2, norm2, normSq2]

lemma norm2C_smul (c : ℂ) (z : ℂ × ℂ) : norm2C (c • z) = ‖c‖ * norm2C z := by
  unfold norm2C
  change Real.sqrt (‖c * z.1‖ ^ 2 + ‖c * z.2‖ ^ 2) = ‖c‖ * Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

lemma norm_le_norm2C (z : ℂ × ℂ) : ‖z‖ ≤ norm2C z := by
  rw [Prod.norm_def]
  apply max_le
  · rw [← Real.sqrt_sq (norm_nonneg z.1)]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z.2‖])
  · rw [← Real.sqrt_sq (norm_nonneg z.2)]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z.1‖])

lemma norm2C_le_sqrt2_norm (z : ℂ × ℂ) : norm2C z ≤ Real.sqrt 2 * ‖z‖ := by
  have h1 : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
    have ha : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hb : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have h1' : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have h2' : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    linarith
  calc norm2C z = Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := rfl
    _ ≤ Real.sqrt (2 * ‖z‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 2 * ‖z‖ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

lemma norm2C_add_le (u v : ℂ × ℂ) : norm2C (u + v) ≤ norm2C u + norm2C v := by
  have hsq : (norm2C (u + v)) ^ 2 ≤ (norm2C u + norm2C v) ^ 2 := by
    rw [norm2C_sq, add_sq, norm2C_sq, norm2C_sq]
    have h1 : ‖u.1 + v.1‖ ^ 2 ≤ (‖u.1‖ + ‖v.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have h2 : ‖u.2 + v.2‖ ^ 2 ≤ (‖u.2‖ + ‖v.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hcs : ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ ≤ norm2C u * norm2C v := by
      have hcs_sq : (‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖) ^ 2 ≤ (norm2C u * norm2C v) ^ 2 := by
        rw [mul_pow, norm2C_sq, norm2C_sq]
        nlinarith [sq_nonneg (‖u.1‖ * ‖v.2‖ - ‖u.2‖ * ‖v.1‖)]
      exact le_of_sq_le_sq hcs_sq (mul_nonneg (norm2C_nonneg u) (norm2C_nonneg v))
    change ‖u.1 + v.1‖ ^ 2 + ‖u.2 + v.2‖ ^ 2 ≤ _
    nlinarith
  exact le_of_sq_le_sq hsq (add_nonneg (norm2C_nonneg u) (norm2C_nonneg v))

lemma norm2C_neg (z : ℂ × ℂ) : norm2C (-z) = norm2C z := by
  simp [norm2C]

lemma norm2C_sub_le (u v : ℂ × ℂ) : norm2C (u - v) ≤ norm2C u + norm2C v := by
  rw [sub_eq_add_neg]; exact (norm2C_add_le u (-v)).trans_eq (by rw [norm2C_neg])

lemma norm2C_sub_comm (u v : ℂ × ℂ) : norm2C (u - v) = norm2C (v - u) := by
  rw [← norm2C_neg (u - v), neg_sub]

lemma norm2C_matAppC_le (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    norm2C (matAppC M z) ≤ eucOpNorm M * norm2C z := by
  let zr : ℝ × ℝ := (z.1.re, z.2.re)
  let zi : ℝ × ℝ := (z.1.im, z.2.im)
  have hre : ((matAppC M z).1.re, (matAppC M z).2.re) = matApp M zr := by
    simp [matAppC, matApp, zr]
  have him : ((matAppC M z).1.im, (matAppC M z).2.im) = matApp M zi := by
    simp [matAppC, matApp, zi]
  have hsq_split : ∀ w : ℂ × ℂ, ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 =
      normSq2 (w.1.re, w.2.re) + normSq2 (w.1.im, w.2.im) := fun w => by
    have h1 : ‖w.1‖ ^ 2 = w.1.re ^ 2 + w.1.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖w.2‖ ^ 2 = w.2.re ^ 2 + w.2.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    unfold normSq2; linarith
  have hsq : ‖(matAppC M z).1‖ ^ 2 + ‖(matAppC M z).2‖ ^ 2 ≤
      (eucOpNorm M) ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    rw [hsq_split (matAppC M z), hre, him, hsq_split z]
    have h1 := normSq2_matApp_le_eucOpNorm M zr
    have h2 := normSq2_matApp_le_eucOpNorm M zi
    dsimp only [zr, zi] at h1 h2
    linarith
  calc norm2C (matAppC M z) = Real.sqrt (‖(matAppC M z).1‖ ^ 2 + ‖(matAppC M z).2‖ ^ 2) := rfl
    _ ≤ Real.sqrt ((eucOpNorm M) ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = eucOpNorm M * norm2C z := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (eucOpNorm_nonneg M)]; rfl

lemma matAppC_ofReal2 (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matAppC M (ofReal2 v) = ofReal2 (matApp M v) := by
  ext <;> simp [matAppC, ofReal2, matApp]

lemma matAppC_one (z : ℂ × ℂ) : matAppC (1 : Matrix (Fin 2) (Fin 2) ℝ) z = z := by
  ext <;> simp [matAppC]

lemma matAppC_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    matAppC (A * B) z = matAppC A (matAppC B z) := by
  apply Prod.ext <;>
  · simp [matAppC, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma matAppC_add (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ) :
    matAppC M (u + v) = matAppC M u + matAppC M v := by
  apply Prod.ext <;> (simp [matAppC]; ring)

lemma matAppC_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ) :
    matAppC M (u - v) = matAppC M u - matAppC M v := by
  apply Prod.ext <;> (simp [matAppC]; ring)

lemma matAppC_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℂ) (z : ℂ × ℂ) :
    matAppC M (c • z) = c • matAppC M z := by
  apply Prod.ext <;> (simp [matAppC]; ring)

lemma norm_det2C_le (u v : ℂ × ℂ) : ‖det2C u v‖ ≤ norm2C u * norm2C v := by
  have h1 : ‖det2C u v‖ ≤ ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ := by
    calc ‖u.1 * v.2 - u.2 * v.1‖ ≤ ‖u.1 * v.2‖ + ‖u.2 * v.1‖ := norm_sub_le _ _
      _ = ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ := by rw [norm_mul, norm_mul]
  have h2 : (‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖) ^ 2 ≤ (norm2C u * norm2C v) ^ 2 := by
    rw [mul_pow, norm2C_sq, norm2C_sq]
    nlinarith [sq_nonneg (‖u.1‖ * ‖v.1‖ - ‖u.2‖ * ‖v.2‖)]
  exact le_trans h1 (le_of_sq_le_sq h2 (mul_nonneg (norm2C_nonneg u) (norm2C_nonneg v)))

lemma det2C_matAppC (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ) :
    det2C (matAppC M u) (matAppC M v) = (M.det : ℂ) * det2C u v := by
  rw [Matrix.det_fin_two]; unfold det2C matAppC; push_cast; ring

/-! ## 2. Cauchy Derivative Bounds on Complex Balls for `ℂ → ℂ × ℂ` -/

/-- Cauchy derivative estimate on concentric balls for holomorphic `f : ℂ → ℂ × ℂ`:
if `norm2C (f w) ≤ B` on `ball 0 R₂` (`0 < R₁ < R₂`), then for every `t ∈ closedBall 0 R₁`,
`norm2C (deriv f t) ≤ 2 * √2 * B / (R₂ - R₁)`. -/
lemma norm2C_deriv_le_of_ball {f : ℂ → ℂ × ℂ} {R₁ R₂ B : ℝ}
    (_hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) (_hB : 0 ≤ B)
    (hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) R₂))
    (hbd : ∀ w ∈ ball (0 : ℂ) R₂, norm2C (f w) ≤ B) :
    ∀ t ∈ closedBall (0 : ℂ) R₁, norm2C (deriv f t) ≤ 2 * Real.sqrt 2 * B / (R₂ - R₁) := by
  intro t ht
  set r : ℝ := (R₂ - R₁) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hcb : closedBall t r ⊆ ball (0 : ℂ) R₂ := by
    intro w hw
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - t) + t‖ := by ring_nf
      _ ≤ ‖w - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ r + R₁ := add_le_add hw ht
      _ < R₂ := by dsimp [r]; linarith
  have hcderiv : Complex.cderiv r f t = deriv f t :=
    Complex.cderiv_eq_deriv isOpen_ball hdiff hr_pos hcb
  have hnorm : ‖deriv f t‖ ≤ B / r := by
    rw [← hcderiv]
    exact Complex.norm_cderiv_le hr_pos fun w hw =>
      le_trans (norm_le_norm2C (f w)) (hbd w (hcb (sphere_subset_closedBall hw)))
  calc norm2C (deriv f t) ≤ Real.sqrt 2 * ‖deriv f t‖ := norm2C_le_sqrt2_norm _
    _ ≤ Real.sqrt 2 * (B / r) := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt 2 * B / (R₂ - R₁) := by dsimp [r]; field_simp

/-- Sharper Cauchy derivative bound for `f t - t • V` when `norm2C (f w - w • V) ≤ ‖w‖ * E` on
`ball 0 R₂` and `0 < R₁ ≤ R₂ / 2`: for every `t ∈ closedBall 0 R₁`,
`norm2C (deriv f t - V) ≤ 4 * √2 * E`. -/
lemma norm2C_deriv_sub_linear_le_of_ball {f : ℂ → ℂ × ℂ} {V : ℂ × ℂ} {R₁ R₂ E : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 < R₂) (hR₁₂ : R₁ ≤ R₂ / 2) (hE : 0 ≤ E)
    (hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) R₂))
    (hbd : ∀ w ∈ ball (0 : ℂ) R₂, norm2C (f w - w • V) ≤ ‖w‖ * E) :
    ∀ t ∈ closedBall (0 : ℂ) R₁, norm2C (deriv f t - V) ≤ 4 * Real.sqrt 2 * E := by
  intro t ht
  let g : ℂ → ℂ × ℂ := fun w => f w - w • V
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R₂) :=
    hdiff.sub ((differentiableOn_id (s := ball (0 : ℂ) R₂)).smul (differentiableOn_const V))
  have hg_bd : ∀ w ∈ ball (0 : ℂ) R₂, norm2C (g w) ≤ R₂ * E := fun w hw => by
    have hw_lt : ‖w‖ < R₂ := mem_ball_zero_iff.mp hw
    exact le_trans (hbd w hw) (mul_le_mul_of_nonneg_right hw_lt.le hE)
  have ht_in : t ∈ ball (0 : ℂ) R₂ := by
    rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at ht; linarith
  have hderiv_g : deriv g t = deriv f t - V := by
    have hf_at : DifferentiableAt ℂ f t := hdiff.differentiableAt (isOpen_ball.mem_nhds ht_in)
    have hlin : HasDerivAt (fun w : ℂ => w • V) V t := by
      simpa using (hasDerivAt_id t).smul_const V
    exact (hf_at.hasDerivAt.sub hlin).deriv
  have hest := norm2C_deriv_le_of_ball hR₁ (by linarith : R₁ < R₂) (mul_nonneg hR₂.le hE) hg_diff hg_bd t ht
  rw [hderiv_g] at hest
  have hden : R₂ / 2 ≤ R₂ - R₁ := by linarith
  calc norm2C (deriv f t - V) ≤ 2 * Real.sqrt 2 * (R₂ * E) / (R₂ - R₁) := hest
    _ ≤ 2 * Real.sqrt 2 * (R₂ * E) / (R₂ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hden
    _ = 4 * Real.sqrt 2 * E := by field_simp [hR₂.ne']; ring

/-! ## 3. Integrated Transfer Error on `HasScaleTransferDisks` (`R22` L74–78) -/

/-- **Integrated scale-transfer error (`R22` L74–78):**
Given the local displacement maps `Φ, DΦ` from `HasScaleTransferDisks` on `[t₁, t₂]` starting at
`a ∈ [t₁, t₂]`, for every `i ∈ [t₁, t₂]` and every `ζ` with `norm2C ζ < rad`,
`norm2C (Φ i ζ - matAppC T_{ai} ζ) ≤ 4 * eucOpNorm T_{ai} * exp(m^{9/10}) * M_max * (norm2C ζ)^2`. -/
theorem scaleTransferDisk_integrated_error
    {M_max rad m : ℝ} {T : Matrix (Fin 2) (Fin 2) ℝ}
    {Φ : ℂ × ℂ → ℂ × ℂ} {DΦ : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : 0 ≤ M_max) (hrad : 0 < rad)
    (h0 : Φ (0, 0) = (0, 0))
    (hdiff : DifferentiableOn ℂ Φ { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 })
    (hfderiv : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ w : ℂ × ℂ,
      fderiv ℂ Φ ζ w = (DΦ ζ 0 0 * w.1 + DΦ ζ 0 1 * w.2, DΦ ζ 1 0 * w.1 + DΦ ζ 1 1 * w.2))
    (herr : ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 → ∀ p q : Fin 2,
      ‖DΦ ζ p q - (T p q : ℂ)‖ ≤ eucOpNorm T * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * norm2C ζ))
    {ζ : ℂ × ℂ} (hζ : norm2C ζ < rad) :
    norm2C (Φ ζ - matAppC T ζ) ≤
      4 * eucOpNorm T * Real.exp (m ^ (9 / 10 : ℝ)) * M_max * (norm2C ζ) ^ 2 := by
  let U : Set (ℂ × ℂ) := { w | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < rad ^ 2 }
  have hU_open : IsOpen U :=
    isOpen_lt (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
  let g : ℝ → ℂ × ℂ := fun s => Φ ((s : ℂ) • ζ) - (s : ℂ) • matAppC T ζ
  let L : ℝ := 2 * eucOpNorm T * Real.exp (m ^ (9 / 10 : ℝ)) * M_max * (norm2C ζ) ^ 2
  have hmem_s : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) • ζ ∈ U := by
    intro s ⟨hs0, hs1⟩
    change ‖(s : ℂ) * ζ.1‖ ^ 2 + ‖(s : ℂ) * ζ.2‖ ^ 2 < rad ^ 2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0,
      mul_pow, mul_pow, ← mul_add, ← norm2C_sq]
    have hs_le : s ^ 2 ≤ 1 := by nlinarith
    have hsq_lt : (norm2C ζ) ^ 2 < rad ^ 2 := by nlinarith [norm2C_nonneg ζ]
    nlinarith [sq_nonneg (norm2C ζ)]
  have hderiv_s : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ d : ℂ × ℂ, HasDerivAt g d s ∧ ‖d‖ ≤ L := by
    intro s hs
    have hms := hmem_s s hs
    have hΦ_at : HasFDerivAt Φ (fderiv ℂ Φ ((s : ℂ) • ζ)) ((s : ℂ) • ζ) :=
      (hdiff.differentiableAt (hU_open.mem_nhds hms)).hasFDerivAt
    have hray : HasDerivAt (fun r : ℝ => (r : ℂ) • ζ) ζ s := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
      simpa using h1.smul_const ζ
    have hcomp := (hΦ_at.restrictScalars ℝ).comp_hasDerivAt s hray
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) • matAppC T ζ) (matAppC T ζ) s := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
      simpa using h1.smul_const (matAppC T ζ)
    refine ⟨fderiv ℂ Φ ((s : ℂ) • ζ) ζ - matAppC T ζ, hcomp.sub hlin, ?_⟩
    rw [hfderiv ((s : ℂ) • ζ) hms ζ]
    let E_s : ℝ := eucOpNorm T * (Real.exp (m ^ (9 / 10 : ℝ)) * M_max * norm2C ((s : ℂ) • ζ))
    have hEs_le : E_s ≤ eucOpNorm T * Real.exp (m ^ (9 / 10 : ℝ)) * M_max * norm2C ζ := by
      dsimp only [E_s]
      rw [norm2C_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have h1 : s * norm2C ζ ≤ norm2C ζ := by nlinarith [hs.2, norm2C_nonneg ζ]
      have h2 : 0 ≤ eucOpNorm T * Real.exp (m ^ (9 / 10 : ℝ)) * M_max := by
        have := eucOpNorm_nonneg T; positivity
      nlinarith
    have hcoord : ∀ (a b : ℂ), ‖a‖ ≤ E_s → ‖b‖ ≤ E_s → ‖a * ζ.1 + b * ζ.2‖ ≤ L := by
      intro a b ha hb
      have hζ1 : ‖ζ.1‖ ≤ norm2C ζ := by
        rw [← Real.sqrt_sq (norm_nonneg ζ.1)]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ζ.2‖])
      have hζ2 : ‖ζ.2‖ ≤ norm2C ζ := by
        rw [← Real.sqrt_sq (norm_nonneg ζ.2)]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ζ.1‖])
      calc ‖a * ζ.1 + b * ζ.2‖ ≤ ‖a * ζ.1‖ + ‖b * ζ.2‖ := norm_add_le _ _
        _ = ‖a‖ * ‖ζ.1‖ + ‖b‖ * ‖ζ.2‖ := by rw [norm_mul, norm_mul]
        _ ≤ E_s * norm2C ζ + E_s * norm2C ζ := by
            exact add_le_add (mul_le_mul ha hζ1 (norm_nonneg _) (le_trans (norm_nonneg a) ha))
              (mul_le_mul hb hζ2 (norm_nonneg _) (le_trans (norm_nonneg b) hb))
        _ = 2 * E_s * norm2C ζ := by ring
        _ ≤ L := by dsimp [L]; nlinarith [norm2C_nonneg ζ]
    rw [Prod.norm_def]
    apply max_le
    · change ‖(DΦ ((s : ℂ) • ζ) 0 0 * ζ.1 + DΦ ((s : ℂ) • ζ) 0 1 * ζ.2) -
          ((T 0 0 : ℂ) * ζ.1 + (T 0 1 : ℂ) * ζ.2)‖ ≤ L
      rw [show (DΦ ((s : ℂ) • ζ) 0 0 * ζ.1 + DΦ ((s : ℂ) • ζ) 0 1 * ζ.2) -
          ((T 0 0 : ℂ) * ζ.1 + (T 0 1 : ℂ) * ζ.2) =
          (DΦ ((s : ℂ) • ζ) 0 0 - (T 0 0 : ℂ)) * ζ.1 + (DΦ ((s : ℂ) • ζ) 0 1 - (T 0 1 : ℂ)) * ζ.2 by ring]
      exact hcoord _ _ (herr _ hms 0 0) (herr _ hms 0 1)
    · change ‖(DΦ ((s : ℂ) • ζ) 1 0 * ζ.1 + DΦ ((s : ℂ) • ζ) 1 1 * ζ.2) -
          ((T 1 0 : ℂ) * ζ.1 + (T 1 1 : ℂ) * ζ.2)‖ ≤ L
      rw [show (DΦ ((s : ℂ) • ζ) 1 0 * ζ.1 + DΦ ((s : ℂ) • ζ) 1 1 * ζ.2) -
          ((T 1 0 : ℂ) * ζ.1 + (T 1 1 : ℂ) * ζ.2) =
          (DΦ ((s : ℂ) • ζ) 1 0 - (T 1 0 : ℂ)) * ζ.1 + (DΦ ((s : ℂ) • ζ) 1 1 - (T 1 1 : ℂ)) * ζ.2 by ring]
      exact hcoord _ _ (herr _ hms 1 0) (herr _ hms 1 1)
  let f' : ℝ → ℂ × ℂ := fun s => if hs : s ∈ Set.Icc (0 : ℝ) 1 then (hderiv_s s hs).choose else 0
  have hmvt : ‖g 1 - g 0‖ ≤ L * ‖(1 : ℝ) - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := f')
      (fun s hs => by
        have h : HasDerivWithinAt g (hderiv_s s hs).choose (Set.Icc (0 : ℝ) 1) s :=
          (hderiv_s s hs).choose_spec.1.hasDerivWithinAt
        simpa only [f', hs, ↓reduceDIte] using h)
      (fun s hs => by
        have h := (hderiv_s s hs).choose_spec.2
        simpa only [f', hs, ↓reduceDIte] using h)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hg0 : g 0 = 0 := by
    change Φ ((0 : ℂ) • ζ) - (0 : ℂ) • matAppC T ζ = 0
    rw [zero_smul, zero_smul, sub_zero]
    exact h0
  have hg1 : g 1 = Φ ζ - matAppC T ζ := by simp [g]
  rw [hg1, hg0, sub_zero, sub_zero, norm_one, mul_one] at hmvt
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hL_nn : 0 ≤ L := by have := eucOpNorm_nonneg T; dsimp [L]; positivity
  calc norm2C (Φ ζ - matAppC T ζ) ≤ Real.sqrt 2 * ‖Φ ζ - matAppC T ζ‖ := norm2C_le_sqrt2_norm _
    _ ≤ 2 * L := mul_le_mul hsqrt2 hmvt (norm_nonneg _) (by norm_num)
    _ = 4 * eucOpNorm T * Real.exp (m ^ (9 / 10 : ℝ)) * M_max * (norm2C ζ) ^ 2 := by dsimp [L]; ring

end SmallParameterStandardMap.R22.Step2
