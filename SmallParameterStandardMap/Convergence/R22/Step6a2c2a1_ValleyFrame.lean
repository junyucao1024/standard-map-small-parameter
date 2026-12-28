module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c1c_ValleyVelocity
public import SmallParameterStandardMap.Convergence.R22.Step5a2a_CurvedArrayBase

@[expose] public section

/-!
# R22 Step 6a2c2a1: Valley Frame at `(0, 0)`, Velocity Limits & Analytic Helpers (`R21` L172)

1. `2 × 2` frame linear algebra (`colMat`, `eucOpNorm_inv_le_of_det_ne_zero`,
   `norm2C_matAppComplex_le`), projective scalar ratio `F_C_ratio`, complex mean-value
   bound `norm_sub_linear_le_of_deriv_le`, `taylorPolyZero_real_and_bound`, chain-rule
   lemma `deriv_chain_blockCompCLM`, and inner-arm uniqueness `deep_arm_inner_u_arm_eq`.
2. Valley frame at `(0, 0)`: `valleyE0`, `valleyWP`, `valleyWQ`, `valleyU`, `valleySigma`,
   `valleyV`, `valleyW`, `valleyAlpha`, and `valley_frame_and_velocity_limits`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Valley Frame Linear Algebra & Complex Analytic Helpers -/

/-- `2 × 2` real matrix with columns `u, v ∈ ℝ²`. -/
def colMat (u v : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![u.1, v.1], ![u.2, v.2]]

lemma colMat_det (u v : ℝ × ℝ) : (colMat u v).det = det2 u v := by
  simp [colMat, Matrix.det_fin_two, det2]; ring

lemma colMat_matApp_e1 (u v : ℝ × ℝ) : matApp (colMat u v) (1, 0) = u := by
  ext <;> simp [colMat, matApp]

lemma colMat_matApp_e2 (u v : ℝ × ℝ) : matApp (colMat u v) (0, 1) = v := by
  ext <;> simp [colMat, matApp]

lemma colMat_inv_matApp_fst {u v : ℝ × ℝ} (hdet : det2 u v ≠ 0) :
    matApp (colMat u v)⁻¹ u = (1, 0) := by
  have hu : IsUnit (colMat u v).det := isUnit_iff_ne_zero.mpr (by rwa [colMat_det])
  calc matApp (colMat u v)⁻¹ u = matApp (colMat u v)⁻¹ (matApp (colMat u v) (1, 0)) := by rw [colMat_matApp_e1]
    _ = matApp ((colMat u v)⁻¹ * colMat u v) (1, 0) := (matApp_mul _ _ _).symm
    _ = (1, 0) := by rw [Matrix.nonsing_inv_mul _ hu, matApp_one]

lemma colMat_inv_matApp_snd {u v : ℝ × ℝ} (hdet : det2 u v ≠ 0) :
    matApp (colMat u v)⁻¹ v = (0, 1) := by
  have hu : IsUnit (colMat u v).det := isUnit_iff_ne_zero.mpr (by rwa [colMat_det])
  calc matApp (colMat u v)⁻¹ v = matApp (colMat u v)⁻¹ (matApp (colMat u v) (0, 1)) := by rw [colMat_matApp_e2]
    _ = matApp ((colMat u v)⁻¹ * colMat u v) (0, 1) := (matApp_mul _ _ _).symm
    _ = (0, 1) := by rw [Matrix.nonsing_inv_mul _ hu, matApp_one]

lemma eucOpNorm_colMat_le (u v : ℝ × ℝ) : eucOpNorm (colMat u v) ≤ norm2 u + norm2 v := by
  refine eucOpNorm_le_of_norm2_le (colMat u v)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun w => ?_
  have heq : matApp (colMat u v) w = w.1 • u + w.2 • v := by
    ext <;> simp [colMat, matApp] <;> ring
  rw [heq]
  have hw1 : |w.1| ≤ norm2 w := by
    rw [norm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith [sq_nonneg w.2])
  have hw2 : |w.2| ≤ norm2 w := by
    rw [norm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith [sq_nonneg w.1])
  calc norm2 (w.1 • u + w.2 • v)
      ≤ |w.1| * norm2 u + |w.2| * norm2 v := by
        simpa [norm2_smul] using norm2_add_le (w.1 • u) (w.2 • v)
    _ ≤ norm2 w * norm2 u + norm2 w * norm2 v :=
        add_le_add (mul_le_mul_of_nonneg_right hw1 (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hw2 (Real.sqrt_nonneg _))
    _ = (norm2 u + norm2 v) * norm2 w := by ring

lemma eucOpNorm_inv_le_of_det_ne_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (_hdet : M.det ≠ 0) :
    eucOpNorm M⁻¹ ≤ Real.sqrt 2 * |M.det|⁻¹ * eucOpNorm M := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]]
  have hinv_eq : M⁻¹ = (M.det)⁻¹ • A := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  have hA_le : eucOpNorm A ≤ Real.sqrt 2 * eucOpNorm M := by
    refine eucOpNorm_le_of_norm2_le A
      (mul_nonneg (Real.sqrt_nonneg _) (eucOpNorm_nonneg M)) fun v => ?_
    have hm1 : norm2 (matApp M (1, 0)) ^ 2 ≤ (eucOpNorm M) ^ 2 := by
      have h' : norm2 (matApp M (1, 0)) ≤ eucOpNorm M := by simpa [norm2, normSq2] using norm2_matApp_le_eucOpNorm M (1, 0)
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    have hm2 : norm2 (matApp M (0, 1)) ^ 2 ≤ (eucOpNorm M) ^ 2 := by
      have h' : norm2 (matApp M (0, 1)) ≤ eucOpNorm M := by simpa [norm2, normSq2] using norm2_matApp_le_eucOpNorm M (0, 1)
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    rw [norm2, Real.sq_sqrt (normSq2_nonneg _)] at hm1 hm2
    simp only [normSq2, matApp, mul_one, mul_zero, add_zero, zero_add] at hm1 hm2
    have hsq : normSq2 (matApp A v) ≤ 2 * (eucOpNorm M) ^ 2 * normSq2 v := by
      simp only [normSq2, matApp, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (M 1 1 * v.2 + M 0 1 * v.1), sq_nonneg (M 1 0 * v.2 + M 0 0 * v.1),
        sq_nonneg v.1, sq_nonneg v.2, hm1, hm2]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (eucOpNorm_nonneg M)] at hsqrt
    exact hsqrt
  refine eucOpNorm_le_of_norm2_le M⁻¹
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (abs_nonneg _))) (eucOpNorm_nonneg M)) fun v => ?_
  rw [hinv_eq]
  have hsm : matApp (M.det⁻¹ • A) v = M.det⁻¹ • matApp A v := by
    ext <;> simp [matApp, Matrix.smul_apply] <;> ring
  rw [hsm, norm2_smul, abs_inv]
  calc |M.det|⁻¹ * norm2 (matApp A v)
      ≤ |M.det|⁻¹ * (eucOpNorm A * norm2 v) :=
        mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm A v) (by positivity)
    _ ≤ |M.det|⁻¹ * ((Real.sqrt 2 * eucOpNorm M) * norm2 v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_le (Real.sqrt_nonneg _)) (by positivity)
    _ = Real.sqrt 2 * |M.det|⁻¹ * eucOpNorm M * norm2 v := by ring

lemma norm2C_matAppComplex_le (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    norm2C (matAppComplex M z) ≤ Real.sqrt 2 * eucOpNorm M * norm2C z := by
  let zr : ℝ × ℝ := (z.1.re, z.2.re); let zi : ℝ × ℝ := (z.1.im, z.2.im)
  have h1 : norm2C (matAppComplex M z) ^ 2 = normSq2 (matApp M zr) + normSq2 (matApp M zi) := by
    rw [norm2C_sq]; simp only [matAppComplex, matApp, normSq2, zr, zi, Complex.normSq_apply,
      Complex.sq_norm, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have h2 : norm2C z ^ 2 = normSq2 zr + normSq2 zi := by
    rw [norm2C_sq]; simp only [normSq2, zr, zi, Complex.sq_norm, Complex.normSq_apply]; ring
  have hle_r : normSq2 (matApp M zr) ≤ (eucOpNorm M) ^ 2 * normSq2 zr := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (norm2_matApp_le_eucOpNorm M zr) 2
    rw [mul_pow] at h; unfold norm2 at h
    rwa [Real.sq_sqrt (normSq2_nonneg _), Real.sq_sqrt (normSq2_nonneg _)] at h
  have hle_i : normSq2 (matApp M zi) ≤ (eucOpNorm M) ^ 2 * normSq2 zi := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (norm2_matApp_le_eucOpNorm M zi) 2
    rw [mul_pow] at h; unfold norm2 at h
    rwa [Real.sq_sqrt (normSq2_nonneg _), Real.sq_sqrt (normSq2_nonneg _)] at h
  have hsq : norm2C (matAppComplex M z) ^ 2 ≤ (Real.sqrt 2 * eucOpNorm M * norm2C z) ^ 2 := by
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, h2]
    nlinarith [hle_r, hle_i, sq_nonneg (eucOpNorm M), normSq2_nonneg zr, normSq2_nonneg zi]
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (eucOpNorm_nonneg M)) (norm2C_nonneg z))

lemma matAppComplex_ofReal2 (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matAppComplex M (ofReal2 v) = ofReal2 (matApp M v) := by
  ext <;> simp [matAppComplex, matApp, ofReal2]

lemma matAppComplex_add (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ) :
    matAppComplex M (u + v) = matAppComplex M u + matAppComplex M v := by
  ext <;> simp [matAppComplex] <;> ring

lemma matAppComplex_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ) :
    matAppComplex M (u - v) = matAppComplex M u - matAppComplex M v := by
  ext <;> simp [matAppComplex] <;> ring

lemma matAppComplex_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℂ) (u : ℂ × ℂ) :
    matAppComplex M (c • u) = c • matAppComplex M u := by
  ext <;> simp [matAppComplex] <;> ring

/-- Complex projective scalar ratio `F_C e₀ u = det2C (ofReal2 e₀) u / (e₀.1 * u.1 + e₀.2 * u.2)`. -/
def F_C_ratio (e₀ : ℝ × ℝ) (u : ℂ × ℂ) : ℂ :=
  Step3.det2C (ofReal2 e₀) u / ((e₀.1 : ℂ) * u.1 + (e₀.2 : ℂ) * u.2)

lemma F_C_ratio_smul {e₀ : ℝ × ℝ} {c : ℂ} (hc : c ≠ 0) (u : ℂ × ℂ) :
    F_C_ratio e₀ (c • u) = F_C_ratio e₀ u := by
  unfold F_C_ratio Step3.det2C ofReal2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h1 : (e₀.1 : ℂ) * (c * u.2) - (e₀.2 : ℂ) * (c * u.1) = c * ((e₀.1 : ℂ) * u.2 - (e₀.2 : ℂ) * u.1) := by ring
  have h2 : (e₀.1 : ℂ) * (c * u.1) + (e₀.2 : ℂ) * (c * u.2) = c * ((e₀.1 : ℂ) * u.1 + (e₀.2 : ℂ) * u.2) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hc]

lemma F_C_ratio_ofReal2 (e₀ u : ℝ × ℝ) :
    F_C_ratio e₀ (ofReal2 u) = ((det2 e₀ u / dot2 e₀ u : ℝ) : ℂ) := by
  unfold F_C_ratio Step3.det2C ofReal2 det2 dot2
  push_cast; rfl

lemma norm_sub_linear_le_of_deriv_le {f : ℂ → ℂ} {c : ℂ} {R R_big M : ℝ}
    (hR : 0 ≤ R) (hRlt : R < R_big) (_hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R_big))
    (hd : ∀ w ∈ closedBall (0 : ℂ) R, ‖deriv f w - c‖ ≤ M) :
    ∀ t ∈ closedBall (0 : ℂ) R, ‖f t - f 0 - c * t‖ ≤ M * ‖t‖ := by
  intro t ht
  let g : ℂ → ℂ := fun w => f w - c * w
  have hg_diff : ∀ w ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ g w := fun w hw => by
    have hmem : w ∈ ball (0 : ℂ) R_big := closedBall_subset_ball hRlt hw
    exact (hf.differentiableAt (isOpen_ball.mem_nhds hmem)).sub ((differentiableAt_const c).mul differentiableAt_id)
  have hg_der : ∀ w ∈ closedBall (0 : ℂ) R, ‖deriv g w‖ ≤ M := fun w hw => by
    have hmem : w ∈ ball (0 : ℂ) R_big := closedBall_subset_ball hRlt hw
    have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => c * z) c w := by simpa using (hasDerivAt_id w).const_mul c
    change ‖deriv (fun z => f z - c * z) w‖ ≤ M
    rw [(h1.fun_sub h2).deriv]; exact hd w hw
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hg_diff hg_der (convex_closedBall (0 : ℂ) R)
    (mem_closedBall_self hR) ht
  simpa [g, sub_zero, sub_sub, add_comm] using hmv

lemma iteratedDslope_real_im_zero {R r₀ : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U (openBox R r₀))
    (hreal : ∀ x : ℝ, |x| < R + r₀ → (U x).im = 0) :
    ∀ k : ℕ, ∀ x : ℝ, |x| < r₀ / 2 → (iteratedDslope U k x).im = 0 := by
  have hopen : IsOpen (openBox R r₀) := by
    unfold openBox
    exact (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have h0_mem : (0 : ℂ) ∈ openBox R r₀ := ⟨by simp; positivity, by simp [hr₀]⟩
  have hsub : closedBall (0 : ℂ) (r₀ / 2) ⊆ openBox R r₀ := fun z hz => by
    have hzn : ‖z‖ ≤ r₀ / 2 := by simpa [mem_closedBall, dist_zero_right] using hz
    exact ⟨(Complex.abs_re_le_norm z).trans_lt (by linarith), (Complex.abs_im_le_norm z).trans_lt (by linarith)⟩
  intro k; induction k with
  | zero => intro x hx; exact hreal x (by linarith)
  | succ k ih =>
    intro x hx
    change (dslope (iteratedDslope U k) 0 (x : ℂ)).im = 0
    have hdk : DifferentiableOn ℂ (iteratedDslope U k) (openBox R r₀) :=
      differentiableOn_iteratedDslope hopen h0_mem hU k
    by_cases hx0 : x = 0
    · subst hx0; rw [Complex.ofReal_zero, dslope_same]
      have hsub' : closedBall (0 : ℂ) (r₀ / 4) ⊆ openBox R r₀ :=
        (closedBall_subset_closedBall (by linarith : r₀ / 4 ≤ r₀ / 2)).trans hsub
      exact Step5.deriv_real_im_zero hopen hsub' hdk (fun y hy => ih y (by linarith)) (by simp [hr₀])
    · rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hx0), slope_def_field, sub_zero]
      have h1 : (iteratedDslope U k (x : ℂ)).im = 0 := ih x hx
      have h2 : (iteratedDslope U k 0).im = 0 := by simpa using ih 0 (by simp [hr₀])
      have hnum : (iteratedDslope U k (x : ℂ) - iteratedDslope U k 0).im = 0 := by simp [h1, h2]
      rw [Complex.div_ofReal_im, hnum, zero_div]

lemma taylorPolyZero_real_and_bound {q : ℕ} {R r₀ B : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) (hB : 0 ≤ B)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U (openBox R r₀))
    (hreal : ∀ x : ℝ, |x| < R + r₀ → (U x).im = 0)
    (hcoef : ∀ k ≤ q, ‖iteratedDslope U k 0‖ ≤ B) :
    Differentiable ℂ (taylorPolyZero U q) ∧
    (∀ y : ℝ, (taylorPolyZero U q y).im = 0) ∧
    (∀ R_bd : ℝ, 0 < R_bd → ∀ t ∈ closedBall (0 : ℂ) R_bd,
      ‖taylorPolyZero U q t‖ ≤ ((q + 1 : ℕ) : ℝ) * B * (max 1 R_bd) ^ q) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold taylorPolyZero
    exact Differentiable.fun_sum fun k _ => (differentiable_const _).mul (differentiable_id.pow k)
  · intro y; unfold taylorPolyZero
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := iteratedDslope_real_im_zero hR hr₀ hU hreal k 0 (by simp [hr₀])
    rw [Complex.ofReal_zero] at hk
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, hk, zero_mul]
  · intro R_bd hRbd t ht
    unfold taylorPolyZero
    have ht_le : ‖t‖ ≤ max 1 R_bd := (mem_closedBall_zero_iff.mp ht).trans (le_max_right _ _)
    have h1 : ‖∑ k ∈ Finset.range (q + 1), iteratedDslope U k 0 * t ^ k‖ ≤
        ∑ k ∈ Finset.range (q + 1), B * (max 1 R_bd) ^ q := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hcoef k hkq)
        ((pow_le_pow_left₀ (norm_nonneg t) ht_le k).trans (pow_le_pow_right₀ (le_max_left _ _) hkq))
        (pow_nonneg (norm_nonneg t) k) hB
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] using h1

/-- Chain rule along a finite step recurrence `g (u₁ + s + 1) = f_s ∘ g (u₁ + s)` near `t₀`. -/
lemma deriv_chain_blockCompCLM {f : ℕ → ℂ × ℂ → ℂ × ℂ} {g : ℤ → ℂ → ℂ × ℂ}
    {u₁ : ℤ} {t₀ : ℂ} :
    ∀ m : ℕ,
      (∀ s ≤ m, DifferentiableAt ℂ (g (u₁ + (s : ℤ))) t₀) →
      (∀ s < m, g (u₁ + ((s + 1 : ℕ) : ℤ)) =ᶠ[𝓝 t₀] f s ∘ g (u₁ + (s : ℤ))) →
      (∀ s < m, DifferentiableAt ℂ (f s) (g (u₁ + (s : ℤ)) t₀)) →
      deriv (g (u₁ + (m : ℤ))) t₀ =
        blockCompCLM (fun s => fderiv ℂ (f s) (g (u₁ + (s : ℤ)) t₀)) m (deriv (g u₁) t₀)
  | 0, _, _, _ => by simp [blockCompCLM]
  | m + 1, hg, hstep, hf => by
    have hih := deriv_chain_blockCompCLM m (fun s hs => hg s (by omega))
      (fun s hs => hstep s (by omega)) (fun s hs => hf s (by omega))
    have hhd : HasDerivAt (g (u₁ + (m : ℤ))) (deriv (g (u₁ + (m : ℤ))) t₀) t₀ :=
      (hg m (by omega)).hasDerivAt
    have hcomp := (hf m (by omega)).hasFDerivAt.comp_hasDerivAt t₀ hhd
    have heq := (hstep m (by omega)).deriv_eq
    rw [heq, hcomp.deriv, hih]
    rfl

/-- Uniqueness of two `DeepArmMotionOutput`s on the same inner arm `[min 0 J, max 0 J]`. -/
lemma deep_arm_inner_u_arm_eq {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k x κ C_tr₁ C_adj₁ M₁ C_tr₂ C_adj₂ M₂ : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {J : ℤ} {goNeg : Bool} {v : ℝ × ℝ} {d_J : ℝ}
    (hκ : 0 < κ) (hx : 0 < x)
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (h0_eq : (if goNeg then J - (J.natAbs : ℤ) else J + (J.natAbs : ℤ)) = 0)
    (hinj : ∀ t : ℤ, ∀ ζ₁ ζ₂ : ℂ × ℂ,
      ‖ζ₁.1‖ ^ 2 + ‖ζ₁.2‖ ^ 2 < ((F.sec k).stepBound (orb t))⁻¹ ^ 2 →
      ‖ζ₂.1‖ ^ 2 + ‖ζ₂.2‖ ^ 2 < ((F.sec k).stepBound (orb t))⁻¹ ^ 2 →
      centeredSectionLiftStep F k (orb t) ζ₁ = centeredSectionLiftStep F k (orb t) ζ₂ → ζ₁ = ζ₂)
    (o₁ : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg J.natAbs 0 v d_J κ C_tr₁ C_adj₁ M₁)
    (o₂ : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg J.natAbs 0 v d_J κ C_tr₂ C_adj₂ M₂)
    (hl₁ : o₁.idx (Fin.last o₁.numBlocks) = J.natAbs)
    (hl₂ : o₂.idx (Fin.last o₂.numBlocks) = J.natAbs)
    {w : ℂ} (hw : ‖w‖ < Real.exp (2 * κ * (x / 6))) :
    o₁.u_arm 0 w = o₂.u_arm 0 w := by
  have hstep_eq : ∀ s : ℕ, s ≤ J.natAbs →
      let d_s : ℤ := if goNeg then J - (s : ℤ) else J + (s : ℤ)
      o₁.u_arm d_s w = o₂.u_arm d_s w := by
    intro s; induction s with
    | zero => intro _; simp only [Nat.cast_zero, sub_zero, add_zero, ite_self]; rw [o₁.u_arm_peak, o₂.u_arm_peak]
    | succ m ih =>
      intro hm; have hprev := ih (by omega)
      have hstep_in : ∀ {C_tr C_adj M_cut : ℝ}
          (o : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg J.natAbs 0 v d_J κ C_tr C_adj M_cut),
          o.idx (Fin.last o.numBlocks) = J.natAbs →
          let d_cur : ℤ := if goNeg then J - ((m + 1 : ℕ) : ℤ) else J + (m : ℤ)
          ‖(o.u_arm d_cur w).1‖ ^ 2 + ‖(o.u_arm d_cur w).2‖ ^ 2 < ((F.sec k).stepBound (orb d_cur))⁻¹ ^ 2 ∧
          o.u_arm (d_cur + 1) w = centeredSectionLiftStep F k (orb d_cur) (o.u_arm d_cur w) := by
        intro _ _ _ o hlast
        obtain ⟨r', _, hr'1, hr'2⟩ := exists_block_covering_idx o.idx_zero o.idx_strictMono (Fin.last o.numBlocks) (m := m) (by rw [hlast]; omega)
        have hmin := o.boundary_running_min (Fin.last o.numBlocks) (o.idx r'.castSucc) (o.idx_strictMono.monotone (Fin.le_last _))
        rw [hlast, h0_eq, hcons.1, zero_add] at hmin
        have hmem_b : w ∈ ball (0 : ℂ) (Real.exp (8 * κ *
            (h (if goNeg then J - (o.idx r'.castSucc : ℤ) else J + (o.idx r'.castSucc : ℤ)) + x / 6))) := by
          rw [mem_ball_zero_iff]; exact hw.trans_le (Real.exp_le_exp.mpr (by nlinarith only [hκ, hx, hmin]))
        have hrec := (o.block_bounds r').2
        cases goNeg
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmem_b hrec ⊢
          exact hrec (J + (m : ℤ)) (by omega) (by omega) w hmem_b
        · simp only [↓reduceIte] at hmem_b hrec ⊢
          exact hrec (J - ((m + 1 : ℕ) : ℤ)) (by omega) (by omega) w hmem_b
      have hrec1 := hstep_in o₁ hl₁; have hrec2 := hstep_in o₂ hl₂
      cases goNeg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hprev hrec1 hrec2 ⊢
        rw [show J + ((m + 1 : ℕ) : ℤ) = J + (m : ℤ) + 1 by push_cast; ring, hrec1.2, hrec2.2, hprev]
      · simp only [↓reduceIte] at hprev hrec1 hrec2 ⊢
        have h1 := hrec1.2; have h2 := hrec2.2
        rw [show J - ((m + 1 : ℕ) : ℤ) + 1 = J - (m : ℤ) by push_cast; ring] at h1 h2
        exact hinj _ _ _ hrec1.1 hrec2.1 (by rw [← h1, ← h2, hprev])
  simpa only [h0_eq] using hstep_eq J.natAbs le_rfl

/-! ## 2. Valley Frame at `(0, 0)` and Limiting Basis Vectors -/

section ValleyFrame

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
variable {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}

def valleyE0 (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n : ℕ) : ℝ × ℝ := T.mainVec n 0 0 ω 0

def valleyWP (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) : ℝ × ℝ :=
  let k := ks (T.sub n)
  matApp (transferMat (F.sec k).returnDeriv (T.mainOrb n r c ω) (T.dateP n r c ω) 0)
    ((Real.exp (-(T.mainH n r c ω (T.dateP n r c ω))) /
      det2 (T.mainVec n r c ω (T.dateP n r c ω)) (T.axisP n ω)) • T.axisP n ω)

def valleyWQ (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) : ℝ × ℝ :=
  let k := ks (T.sub n)
  matApp (transferMat (F.sec k).returnDeriv (T.mainOrb n r c ω) (T.dateQ n r c ω) 0)
    ((Real.exp (-(T.mainH n r c ω (T.dateQ n r c ω))) /
      det2 (T.mainVec n r c ω (T.dateQ n r c ω)) (T.axisQ n ω)) • T.axisQ n ω)

def valleyU (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  colMat (valleyWP T ω n 0 0) (valleyWQ T ω n 0 0)

def valleySigma (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n : ℕ) : ℝ :=
  det2 (valleyWP T ω n 0 0) (valleyWQ T ω n 0 0)

def valleyV (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) : ℝ × ℝ :=
  matApp (valleyU T ω n)⁻¹ (valleyWP T ω n r c)

def valleyW (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) : ℝ × ℝ :=
  matApp (valleyU T ω n)⁻¹ (valleyWQ T ω n r c)

def valleyAlpha (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) : ℝ :=
  Real.exp (T.mainH n r c ω (T.dateP n r c ω) - T.mainH n r 0 ω (T.dateP n r 0 ω)) *
    (det2 (T.mainVec n r c ω (T.dateP n r c ω)) (T.axisP n ω) /
     det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω))

theorem valley_frame_and_velocity_limits
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam) (hq_le : deg.q ≤ M_idx) :
    (∀ᶠ n in atTop,
      let x := T.x_off n ω
      valleySigma T ω n ≠ 0 ∧
      |valleySigma T ω n| ≤ Real.exp (x / 500) ∧
      |valleySigma T ω n|⁻¹ ≤ Real.exp (x / 500) ∧
      eucOpNorm (valleyU T ω n) ≤ Real.exp (x / 1000) ∧
      eucOpNorm (valleyU T ω n)⁻¹ ≤ Real.exp (x / 400) ∧
      ∀ r ≤ M_idx, ∀ c ≤ M_idx,
        norm2 (valleyV T ω n r c - (1, 0)) ≤ Real.exp (-(5 / 1000 : ℝ) * x) ∧
        norm2 (valleyW T ω n r c - (0, 1)) ≤ Real.exp (-(5 / 1000 : ℝ) * x)) ∧
    (∀ r ≤ M_idx, ∀ c ≤ M_idx,
      Tendsto (fun n => valleyV T ω n r c) atTop (𝓝 (1, 0)) ∧
      Tendsto (fun n => valleyW T ω n r c) atTop (𝓝 (0, 1)) ∧
      Tendsto (fun n => valleyAlpha T ω n r c) atTop (𝓝 1)) := by
  obtain ⟨C_B, _, n₀, hCB1, _, hlaw⟩ := hω.array_laws
  have hvc_ev := all_entries_valley_comparison hSplit hC T hks_pos hks_lim hDp hDm hω deg hq_le
  obtain ⟨C_WP, _, _, _, _, hCWP1, _, _, _, hWP0_ev⟩ :=
    inner_arm_B_z_bounds T hks_pos hks_lim hω (Nat.zero_le M_idx) (Nat.zero_le M_idx) true
  obtain ⟨C_WQ, _, _, _, _, hCWQ1, _, _, _, hWQ0_ev⟩ :=
    inner_arm_B_z_bounds T hks_pos hks_lim hω (Nat.zero_le M_idx) (Nat.zero_le M_idx) false
  let C_U : ℝ := max C_WP C_WQ
  have hx_top := (goodOmega_x_off_top hω).1
  have hpoly_U : ∀ᶠ x : ℝ in atTop,
      2 * C_U * (2 + x) ^ C_U ≤ Real.exp (x / 1000) ∧
      Real.sqrt 2 * Real.exp (x / 1000 + C_B) * Real.exp (x / 1000) ≤ Real.exp (x / 400) ∧
      x / 1000 + C_B ≤ x / 500 ∧
      Real.exp (x / 400) * Real.exp (-(85 / 10000 : ℝ) * x) ≤ Real.exp (-(5 / 1000 : ℝ) * x) := by
    have hpoly : Tendsto (fun m : ℝ => (2 + m) ^ C_U * Real.exp (-(1 / 1000 : ℝ) * m)) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C_U (1 / 1000) (by norm_num)).comp
        (tendsto_atTop_add_const_left atTop 2 tendsto_id)).const_mul (Real.exp (2 * (1 / 1000)))
      rw [mul_zero] at h1
      refine h1.congr' (eventually_atTop.mpr ⟨0, fun m _ => ?_⟩)
      simp only [Function.comp_def, id]; rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
    have ht := hpoly.const_mul (2 * C_U)
    filter_upwards [eventually_ge_atTop (max 10000 (2000 * C_B + 4000)),
      ht.eventually (gt_mem_nhds (by simp : 2 * C_U * (0 : ℝ) < 1))] with x hx hlt
    have hx1 : 10000 ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : 2000 * C_B + 4000 ≤ x := le_trans (le_max_right _ _) hx
    refine ⟨?_, ?_, by linarith only [hx2, hCB1], ?_⟩
    · have hle : 2 * C_U * (2 + x) ^ C_U * Real.exp (-(1 / 1000 : ℝ) * x) ≤ 1 := by
        have : 2 * C_U * ((2 + x) ^ C_U * Real.exp (-(1 / 1000 : ℝ) * x)) ≤ 1 := hlt.le
        linarith only [this]
      have h1 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (x / 1000)).le
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add, show -(1 / 1000 : ℝ) * x + x / 1000 = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at h1; exact h1
    · have hsq2 : Real.sqrt 2 ≤ Real.exp 1 := by
        have h1 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
        have h2 := Real.add_one_le_exp (1 : ℝ); linarith only [h1, h2]
      calc Real.sqrt 2 * Real.exp (x / 1000 + C_B) * Real.exp (x / 1000)
          ≤ Real.exp 1 * Real.exp (x / 1000 + C_B) * Real.exp (x / 1000) := by gcongr
        _ = Real.exp (1 + (x / 1000 + C_B) + x / 1000) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (x / 400) := Real.exp_le_exp.mpr (by linarith only [hx1, hx2])
    · rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx1])
  have hmain : ∀ᶠ n in atTop,
      let x := T.x_off n ω
      valleySigma T ω n ≠ 0 ∧
      |valleySigma T ω n| ≤ Real.exp (x / 500) ∧
      |valleySigma T ω n|⁻¹ ≤ Real.exp (x / 500) ∧
      eucOpNorm (valleyU T ω n) ≤ Real.exp (x / 1000) ∧
      eucOpNorm (valleyU T ω n)⁻¹ ≤ Real.exp (x / 400) ∧
      ∀ r ≤ M_idx, ∀ c ≤ M_idx,
        norm2 (valleyV T ω n r c - (1, 0)) ≤ Real.exp (-(5 / 1000 : ℝ) * x) ∧
        norm2 (valleyW T ω n r c - (0, 1)) ≤ Real.exp (-(5 / 1000 : ℝ) * x) := by
    filter_upwards [eventually_ge_atTop n₀, hvc_ev, hWP0_ev, hWQ0_ev, hx_top.eventually hpoly_U,
      hx_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hn hvc hWP0 hWQ0 hxp hx1
    have h00 := (hlaw n hn).2.2.2.2.2.2.2.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    have hsig_ne : valleySigma T ω n ≠ 0 := h00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlog_sig : |Real.log (|valleySigma T ω n|)| ≤ T.x_off n ω / ((M_idx : ℝ) + 1000) + C_B :=
      h00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlog_le : |Real.log (|valleySigma T ω n|)| ≤ T.x_off n ω / 1000 + C_B := by
      have hdiv : T.x_off n ω / ((M_idx : ℝ) + 1000) ≤ T.x_off n ω / 1000 :=
        div_le_div_of_nonneg_left (by linarith only [hx1]) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) M_idx])
      linarith only [hlog_sig, hdiv]
    have hsig_pos : 0 < |valleySigma T ω n| := abs_pos.mpr hsig_ne
    have hsig_hi : |valleySigma T ω n| ≤ Real.exp (T.x_off n ω / 1000 + C_B) := by
      rw [← Real.exp_log hsig_pos]; exact Real.exp_le_exp.mpr (abs_le.mp hlog_le).2
    have hsig_inv : |valleySigma T ω n|⁻¹ ≤ Real.exp (T.x_off n ω / 1000 + C_B) := by
      rw [← Real.exp_log (inv_pos.mpr hsig_pos), Real.log_inv]
      exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hlog_le).1])
    have hU_le : eucOpNorm (valleyU T ω n) ≤ Real.exp (T.x_off n ω / 1000) := by
      have hbase : 1 ≤ 2 + T.x_off n ω := by linarith only [hx1]
      have h1 : norm2 (valleyWP T ω n 0 0) ≤ C_U * (2 + T.x_off n ω) ^ C_U :=
        hWP0.1.trans (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _))
          (by positivity) (by positivity))
      have h2 : norm2 (valleyWQ T ω n 0 0) ≤ C_U * (2 + T.x_off n ω) ^ C_U :=
        hWQ0.1.trans (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hbase (le_max_right _ _))
          (by positivity) (by positivity))
      exact (eucOpNorm_colMat_le _ _).trans (by linarith only [h1, h2, hxp.1])
    have hUinv_le : eucOpNorm (valleyU T ω n)⁻¹ ≤ Real.exp (T.x_off n ω / 400) := by
      have h1 := eucOpNorm_inv_le_of_det_ne_zero (valleyU T ω n) (by rw [valleyU, colMat_det]; exact hsig_ne)
      rw [valleyU, colMat_det] at h1
      calc eucOpNorm (valleyU T ω n)⁻¹
          ≤ Real.sqrt 2 * |valleySigma T ω n|⁻¹ * eucOpNorm (valleyU T ω n) := h1
        _ ≤ Real.sqrt 2 * Real.exp (T.x_off n ω / 1000 + C_B) * Real.exp (T.x_off n ω / 1000) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsig_inv (Real.sqrt_nonneg _)) hU_le (eucOpNorm_nonneg _) (by positivity)
        _ ≤ Real.exp (T.x_off n ω / 400) := hxp.2.1
    refine ⟨hsig_ne, hsig_hi.trans (Real.exp_le_exp.mpr hxp.2.2.1),
      hsig_inv.trans (Real.exp_le_exp.mpr hxp.2.2.1), hU_le, hUinv_le, fun r hr c hc => ?_⟩
    have hvrc := hvc r hr c hc
    have hv_eq : valleyV T ω n r c - (1, 0) = matApp (valleyU T ω n)⁻¹ (valleyWP T ω n r c - valleyWP T ω n 0 0) := by
      dsimp only [valleyV]; rw [← colMat_inv_matApp_fst hsig_ne]; ext <;> simp [valleyU, matApp] <;> ring
    have hw_eq : valleyW T ω n r c - (0, 1) = matApp (valleyU T ω n)⁻¹ (valleyWQ T ω n r c - valleyWQ T ω n 0 0) := by
      dsimp only [valleyW]; rw [← colMat_inv_matApp_snd hsig_ne]; ext <;> simp [valleyU, matApp] <;> ring
    exact ⟨by rw [hv_eq]; exact ((norm2_matApp_le_eucOpNorm _ _).trans
        (mul_le_mul hUinv_le hvrc.2.2.2.1 (Real.sqrt_nonneg _) (by positivity))).trans hxp.2.2.2,
      by rw [hw_eq]; exact ((norm2_matApp_le_eucOpNorm _ _).trans
        (mul_le_mul hUinv_le hvrc.2.2.2.2.1 (Real.sqrt_nonneg _) (by positivity))).trans hxp.2.2.2⟩
  refine ⟨hmain, fun r hr c hc => ⟨?_, ?_, ?_⟩⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    have hexp0 : Tendsto (fun n => Real.exp (-(5 / 1000 : ℝ) * T.x_off n ω)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : -(5 / 1000 : ℝ) < 0) hx_top)
    filter_upwards [hmain, hexp0.eventually (gt_mem_nhds hε)] with n hn hlt
    have hbn := (hn.2.2.2.2.2 r hr c hc).1
    have hdist : dist (valleyV T ω n r c) (1, 0) ≤ norm2 (valleyV T ω n r c - (1, 0)) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · rw [norm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; simp; positivity)
      · rw [norm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; simp; positivity)
    exact (hdist.trans hbn).trans_lt hlt
  · rw [Metric.tendsto_nhds]; intro ε hε
    have hexp0 : Tendsto (fun n => Real.exp (-(5 / 1000 : ℝ) * T.x_off n ω)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : -(5 / 1000 : ℝ) < 0) hx_top)
    filter_upwards [hmain, hexp0.eventually (gt_mem_nhds hε)] with n hn hlt
    have hbn := (hn.2.2.2.2.2 r hr c hc).2
    have hdist : dist (valleyW T ω n r c) (0, 1) ≤ norm2 (valleyW T ω n r c - (0, 1)) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · rw [norm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; simp; positivity)
      · rw [norm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; simp; positivity)
    exact (hdist.trans hbn).trans_lt hlt
  · have hDinv0 : Tendsto (fun n => (T.D_band n ω)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hω.D_top
    have hh_zero : Tendsto (fun n => T.mainH n r c ω (T.dateP n r c ω) - T.mainH n r 0 ω (T.dateP n r 0 ω)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDinv0
      filter_upwards [eventually_ge_atTop n₀] with n hn
      rw [Real.norm_eq_abs]; exact ((hlaw n hn).2.2.2.2.2.2.2.2.2 r hr c hc).2.2.2.2.2.2.2.2.1
    have hratio1 : Tendsto (fun n =>
        det2 (T.mainVec n r c ω (T.dateP n r c ω)) (T.axisP n ω) /
        det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω)) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [eventually_ge_atTop n₀, (hDinv0.const_mul (Real.sqrt 2)).eventually (gt_mem_nhds (by simpa using hε))] with n hn hlt
      have hrc := (hlaw n hn).2.2.2.2.2.2.2.2.2 r hr c hc
      have hr0 := (hlaw n hn).2.2.2.2.2.2.2.2.2 r hr 0 (Nat.zero_le _)
      have hd0_ge : 1 / Real.sqrt 2 ≤ det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω) := hr0.2.2.2.2.2.1
      have hd0_pos : 0 < det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω) := lt_of_lt_of_le (by positivity) hd0_ge
      have hdiff : |det2 (T.mainVec n r c ω (T.dateP n r c ω)) (T.axisP n ω) -
          det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω)| ≤ (T.D_band n ω)⁻¹ := hrc.2.2.2.2.2.2.2.1
      rw [Real.dist_eq, show det2 (T.mainVec n r c ω (T.dateP n r c ω)) (T.axisP n ω) /
            det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω) - 1 =
          (det2 (T.mainVec n r c ω (T.dateP n r c ω)) (T.axisP n ω) -
            det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω)) /
            det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω) by field_simp [hd0_pos.ne'],
        abs_div, abs_of_pos hd0_pos, div_eq_mul_inv]
      have hinv_le : (det2 (T.mainVec n r 0 ω (T.dateP n r 0 ω)) (T.axisP n ω))⁻¹ ≤ Real.sqrt 2 := by
        have := inv_anti₀ (by positivity) hd0_ge; rwa [one_div, inv_inv] at this
      have hDnn : 0 ≤ (T.D_band n ω)⁻¹ := inv_nonneg.mpr (by linarith [(hlaw n hn).2.1])
      exact ((mul_le_mul hdiff hinv_le (inv_nonneg.mpr hd0_pos.le) hDnn).trans_eq (mul_comm _ _)).trans_lt hlt
    have hexp1 : Tendsto (fun n => Real.exp (T.mainH n r c ω (T.dateP n r c ω) - T.mainH n r 0 ω (T.dateP n r 0 ω))) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hh_zero
    simpa [valleyAlpha] using hexp1.mul hratio1

end ValleyFrame

end

end SmallParameterStandardMap.R22.Step6
