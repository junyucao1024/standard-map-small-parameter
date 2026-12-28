module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a1_SingleBlockEst
public import SmallParameterStandardMap.TwoPeak.R15

@[expose] public section

/-!
# `R18` Step 9a2b1: 2D Banach Inverse, Holomorphic Remainder & `det = 1` Level-Curve Lift (`R15` L147–161)

Pure 2D real-analytic and complex-analytic machinery for the `R15` rounded-column `Q`-passage lift:
1. `banach_local_inv_ball`: elementary geometric-series Banach inverse on a `norm2`-ball
   `{ y | norm2 (y - y₀) ≤ R }` with uniqueness, `2 K_inv`-Lipschitzness, and exact Fréchet
   derivative `(DG (G_inv w))⁻¹` at interior points.
2. `holo_real_deriv_and_lip_rem`: for a real-preserving holomorphic map `G_c` on `cBall rad` with
   entrywise derivative bound `‖DG_c ζ p q‖ ≤ M`, extracts the real `HasFDerivAt`, Cauchy
   Lipschitz bound on `DG`, and quadratic remainder `norm2 (G y₂ - G y₁ - DG y₀ (y₂ - y₁))`.
3. `det_one_level_curve_horiz_bound` (`R15` L147–161): given `G` (`det DG = 1`, `‖DG‖ ≤ K_inv`),
   invertible `U`, midline `h₁, h₂`, and `‖U⁻¹ DG(Y) w_Q - (0, 1)‖ ≤ η ≤ 1/4`, constructs the
   midline lift `γ(h)`, unique common-height parameter `s(h)`, proves the `det = 1` horizontal
   speed bound `|L'(h)| = |V_s(h, 0) / V_s(h, s(h))| ≤ 2`, hence `|L h₂ - L h₁| ≤ 2 |h₂ - h₁|`,
   AND bounds the common-height `Q`-input displacement `norm2 (Y h₂ - Y h₁) ≤ 2 K_inv U_norm |h₂ - h₁|`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Basic `norm2`, `matCLM`, and `SL(2, ℝ)` Adjugate Helpers -/

/-- Continuous linear map on `ℝ × ℝ` induced by a `2 × 2` real matrix `M`. -/
def matCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := matApp M
      map_add' := fun u v => by ext <;> simp [matApp] <;> ring
      map_smul' := fun c u => by ext <;> simp [matApp] <;> ring }

lemma matCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : matCLM M v = matApp M v := rfl

lemma norm2_nonneg' (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

lemma norm2_zero' : norm2 (0, 0) = 0 := by simp [norm2, normSq2]

lemma norm2_neg' (v : ℝ × ℝ) : norm2 (-v) = norm2 v := by
  unfold norm2 normSq2; simp

lemma norm2_add_le' (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have h1 : norm2 (u + v) = cNorm (((u.1 + v.1 : ℝ) : ℂ), ((u.2 + v.2 : ℝ) : ℂ)) := by
    unfold norm2 normSq2 cNorm cNormSq
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, Prod.fst_add, Prod.snd_add]
    ring_nf
  have h2 : norm2 u = cNorm ((u.1 : ℂ), (u.2 : ℂ)) := by
    unfold norm2 normSq2 cNorm cNormSq
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]; ring_nf
  have h3 : norm2 v = cNorm ((v.1 : ℂ), (v.2 : ℂ)) := by
    unfold norm2 normSq2 cNorm cNormSq
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]; ring_nf
  rw [h1, h2, h3]
  have hsum : (((u.1 + v.1 : ℝ) : ℂ), ((u.2 + v.2 : ℝ) : ℂ)) =
      ((u.1 : ℂ), (u.2 : ℂ)) + ((v.1 : ℂ), (v.2 : ℂ)) := by
    ext <;> simp
  rw [hsum]; exact cNorm_triangle _ _

lemma norm2_sub_le' (u v : ℝ × ℝ) : norm2 (u - v) ≤ norm2 u + norm2 v := by
  rw [sub_eq_add_neg]; exact (norm2_add_le' u (-v)).trans_eq (by rw [norm2_neg'])

lemma norm2_sub_comm' (u v : ℝ × ℝ) : norm2 (u - v) = norm2 (v - u) := by
  rw [← norm2_neg' (u - v), neg_sub]

lemma norm_le_norm2' (v : ℝ × ℝ) : ‖v‖ ≤ norm2 v := by
  rw [Prod.norm_def]; refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold normSq2; linarith [sq_nonneg v.2])
  · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold normSq2; linarith [sq_nonneg v.1])

lemma norm2_le_sqrt_two_mul_norm' (v : ℝ × ℝ) : norm2 v ≤ Real.sqrt 2 * ‖v‖ := by
  unfold norm2 normSq2
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg v.1, norm_nonneg v]) (by simpa [Real.norm_eq_abs] using norm_fst_le v)
  have h2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg v.2, norm_nonneg v]) (by simpa [Real.norm_eq_abs] using norm_snd_le v)
  linarith

lemma norm2_smul_eq' (c : ℝ) (v : ℝ × ℝ) : norm2 (c • v) = |c| * norm2 v := by
  unfold norm2 normSq2
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma eucOpNorm_le_of_bound {M : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : ℝ × ℝ, norm2 (matApp M u) ≤ B * norm2 u) : eucOpNorm M ≤ B := by
  unfold eucOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  have hx : norm2 (x.ofLp 0, x.ofLp 1) = ‖x‖ := by
    rw [EuclideanSpace.norm_eq]; unfold norm2 normSq2
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hmx : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x‖ = norm2 (matApp M (x.ofLp 0, x.ofLp 1)) := by
    rw [EuclideanSpace.norm_eq]; unfold norm2 normSq2 matApp
    congr 1; rw [Fin.sum_univ_two]
    have h0 : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x).ofLp 0 =
        M 0 0 * x.ofLp 0 + M 0 1 * x.ofLp 1 := by simp [Matrix.toEuclideanLin]
    have h1 : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x).ofLp 1 =
        M 1 0 * x.ofLp 0 + M 1 1 * x.ofLp 1 := by simp [Matrix.toEuclideanLin]
    simp only [h0, h1, Real.norm_eq_abs, sq_abs]
  rw [hmx, ← hx]; exact h (x.ofLp 0, x.ofLp 1)

private lemma eucOpNorm_nonneg' (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ eucOpNorm M := by
  have h := norm2_matApp_le_eucOpNorm M (1, 0)
  have h1 : norm2 (1, 0) = 1 := by simp [norm2, normSq2]
  rw [h1, mul_one] at h
  exact (norm2_nonneg' _).trans h

lemma continuous_norm2' : Continuous norm2 :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

lemma matApp_add' (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    matApp M (u + v) = matApp M u + matApp M v := by
  ext <;> simp [matApp] <;> ring

lemma matApp_sub' (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    matApp M (u - v) = matApp M u - matApp M v := by
  ext <;> simp [matApp] <;> ring

lemma matApp_mul' (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matApp (A * B) v = matApp A (matApp B v) := by
  ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matApp_one' (v : ℝ × ℝ) : matApp (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v := by
  ext <;> simp [matApp]

/-- Adjugate (explicit inverse for `det = 1`) of a `2 × 2` real matrix. -/
def adj2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

lemma adj2_mul_self {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) : adj2 M * M = 1 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

lemma self_mul_adj2 {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) : M * adj2 M = 1 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma norm2_rot90 (u : ℝ × ℝ) : norm2 (-u.2, u.1) = norm2 u := by
  unfold norm2 normSq2; simp [add_comm]

private lemma dot2_le_norm2_mul (u v : ℝ × ℝ) :
    u.1 * v.1 + u.2 * v.2 ≤ norm2 u * norm2 v := by
  have h1 : 0 ≤ (u.1 * v.2 - u.2 * v.1) ^ 2 := sq_nonneg _
  have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold normSq2; nlinarith
  have hr : norm2 u * norm2 v = Real.sqrt (normSq2 u * normSq2 v) := by
    unfold norm2; rw [← Real.sqrt_mul (by unfold normSq2; positivity)]
  rw [hr]
  calc u.1 * v.1 + u.2 * v.2 ≤ |u.1 * v.1 + u.2 * v.2| := le_abs_self _
    _ = Real.sqrt ((u.1 * v.1 + u.2 * v.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (normSq2 u * normSq2 v) := Real.sqrt_le_sqrt hsq

private lemma norm2_rot90' (u : ℝ × ℝ) : norm2 (u.2, -u.1) = norm2 u := by
  unfold norm2 normSq2; simp [add_comm]

private lemma eucOpNorm_transpose_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm Mᵀ ≤ eucOpNorm M := by
  refine eucOpNorm_le_of_bound (eucOpNorm_nonneg' M) fun u => ?_
  set w := matApp Mᵀ u
  by_cases hw : norm2 w = 0
  · rw [hw]; exact mul_nonneg (eucOpNorm_nonneg' M) (norm2_nonneg' u)
  · have hw_pos : 0 < norm2 w := lt_of_le_of_ne (norm2_nonneg' w) (Ne.symm hw)
    let v : ℝ × ℝ := (norm2 w)⁻¹ • w
    have hv_norm : norm2 v = 1 := by
      dsimp only [v]; rw [norm2_smul_eq', abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
    have hdot : w.1 * v.1 + w.2 * v.2 = norm2 w := by
      dsimp only [v]
      have hsq : norm2 w ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
        unfold norm2 normSq2; exact Real.sq_sqrt (by positivity)
      calc w.1 * ((norm2 w)⁻¹ * w.1) + w.2 * ((norm2 w)⁻¹ * w.2)
          = (norm2 w)⁻¹ * (w.1 ^ 2 + w.2 ^ 2) := by ring
        _ = (norm2 w)⁻¹ * norm2 w ^ 2 := by rw [hsq]
        _ = norm2 w := by field_simp [hw_pos.ne']
    have hadj : w.1 * v.1 + w.2 * v.2 = u.1 * (matApp M v).1 + u.2 * (matApp M v).2 := by
      dsimp only [w, matApp, Matrix.transpose_apply]; ring
    rw [← hdot, hadj]
    calc u.1 * (matApp M v).1 + u.2 * (matApp M v).2
        ≤ norm2 u * norm2 (matApp M v) := dot2_le_norm2_mul u (matApp M v)
      _ ≤ norm2 u * (eucOpNorm M * norm2 v) :=
          mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm M v) (norm2_nonneg' u)
      _ = eucOpNorm M * norm2 u := by rw [hv_norm, mul_one, mul_comm]

lemma eucOpNorm_adj2_eq (M : Matrix (Fin 2) (Fin 2) ℝ) : eucOpNorm (adj2 M) = eucOpNorm M := by
  have hle : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, eucOpNorm (adj2 A) ≤ eucOpNorm A := fun A => by
    refine eucOpNorm_le_of_bound (eucOpNorm_nonneg' A) fun u => ?_
    have hrot : norm2 (matApp (adj2 A) u) = norm2 (matApp Aᵀ (-u.2, u.1)) := by
      have hid : matApp (adj2 A) u = ((matApp Aᵀ (-u.2, u.1)).2, -(matApp Aᵀ (-u.2, u.1)).1) := by
        apply Prod.ext
        · simp [adj2, matApp, Matrix.transpose_apply]; ring
        · simp [adj2, matApp, Matrix.transpose_apply]
      rw [hid, norm2_rot90']
    rw [hrot]
    calc norm2 (matApp Aᵀ (-u.2, u.1)) ≤ eucOpNorm Aᵀ * norm2 (-u.2, u.1) := norm2_matApp_le_eucOpNorm _ _
      _ ≤ eucOpNorm A * norm2 u := by
          rw [norm2_rot90]; exact mul_le_mul_of_nonneg_right (eucOpNorm_transpose_le A) (norm2_nonneg' u)
  have hinv : adj2 (adj2 M) = M := by
    ext i j; fin_cases i
    · fin_cases j <;> simp [adj2]
    · fin_cases j <;> simp [adj2]
  exact le_antisymm (hle M) (by simpa [hinv] using hle (adj2 M))

/-! ## 2. 2D Banach Contraction Inverse Theorem on a `norm2`-Ball -/

/-- **2D Banach Local Inverse Theorem** on `{ y | norm2 (y - y₀) ≤ R }`:
if `A_inv * A = 1`, `A * A_inv = 1`, `eucOpNorm A_inv ≤ K_inv`, and `G` has Lipschitz remainder
`norm2 ((G y₂ - G y₁) - matApp A (y₂ - y₁)) ≤ (1 / (2 * K_inv)) * norm2 (y₂ - y₁)` on the closed
`norm2`-ball of radius `R` around `y₀`, then:
1. On `{ y | norm2 (y - y₀) ≤ R }`, `G` is `2 K_inv`-expanding:
   `norm2 (y₂ - y₁) ≤ 2 * K_inv * norm2 (G y₂ - G y₁)`.
2. For every `w` with `norm2 (w - G y₀) ≤ R / (2 * K_inv)`, there is a unique `y` with
   `norm2 (y - y₀) ≤ R` and `G y = w`, and it satisfies `norm2 (y - y₀) ≤ 2 * K_inv * norm2 (w - G y₀)`.
3. If `G_inv` selects this unique preimage, and at an interior point `y = G_inv w` (`norm2 (y - y₀) < R`,
   `norm2 (w - G y₀) < R / (2 * K_inv)`), `HasFDerivAt G (matCLM D) y` with `D_inv * D = 1`, then
   `HasFDerivAt G_inv (matCLM D_inv) w`. -/
theorem banach_local_inv_ball {G : ℝ × ℝ → ℝ × ℝ} {A A_inv : Matrix (Fin 2) (Fin 2) ℝ}
    {y₀ : ℝ × ℝ} {R K_inv : ℝ} (hR : 0 < R) (hK : 0 < K_inv)
    (hAA : A_inv * A = 1) (_hAA' : A * A_inv = 1) (hAinv : eucOpNorm A_inv ≤ K_inv)
    (hrem : ∀ y₁ y₂ : ℝ × ℝ, norm2 (y₁ - y₀) ≤ R → norm2 (y₂ - y₀) ≤ R →
      norm2 ((G y₂ - G y₁) - matApp A (y₂ - y₁)) ≤ (1 / (2 * K_inv)) * norm2 (y₂ - y₁)) :
    (∀ y₁ y₂ : ℝ × ℝ, norm2 (y₁ - y₀) ≤ R → norm2 (y₂ - y₀) ≤ R →
      norm2 (y₂ - y₁) ≤ 2 * K_inv * norm2 (G y₂ - G y₁)) ∧
    ∃ G_inv : ℝ × ℝ → ℝ × ℝ,
      (∀ w : ℝ × ℝ, norm2 (w - G y₀) ≤ R / (2 * K_inv) →
        norm2 (G_inv w - y₀) ≤ R ∧ G (G_inv w) = w ∧
        norm2 (G_inv w - y₀) ≤ 2 * K_inv * norm2 (w - G y₀) ∧
        ∀ y' : ℝ × ℝ, norm2 (y' - y₀) ≤ R → G y' = w → y' = G_inv w) ∧
      (∀ w₁ w₂ : ℝ × ℝ, norm2 (w₁ - G y₀) ≤ R / (2 * K_inv) → norm2 (w₂ - G y₀) ≤ R / (2 * K_inv) →
        norm2 (G_inv w₂ - G_inv w₁) ≤ 2 * K_inv * norm2 (w₂ - w₁)) ∧
      (∀ w : ℝ × ℝ, ∀ D D_inv : Matrix (Fin 2) (Fin 2) ℝ,
        norm2 (w - G y₀) < R / (2 * K_inv) →
        HasFDerivAt G (matCLM D) (G_inv w) →
        D_inv * D = 1 →
        HasFDerivAt G_inv (matCLM D_inv) w) := by
  classical
  -- Step 1: Global `2 K_inv` expansion bound on the closed ball
  have hexp : ∀ y₁ y₂ : ℝ × ℝ, norm2 (y₁ - y₀) ≤ R → norm2 (y₂ - y₀) ≤ R →
      norm2 (y₂ - y₁) ≤ 2 * K_inv * norm2 (G y₂ - G y₁) := fun y₁ y₂ hy₁ hy₂ => by
    have hid : y₂ - y₁ = matApp A_inv (G y₂ - G y₁) - matApp A_inv ((G y₂ - G y₁) - matApp A (y₂ - y₁)) := by
      rw [← matApp_sub', sub_sub_cancel, ← matApp_mul', hAA, matApp_one']
    have htri : norm2 (y₂ - y₁) ≤
        norm2 (matApp A_inv (G y₂ - G y₁)) + norm2 (matApp A_inv ((G y₂ - G y₁) - matApp A (y₂ - y₁))) := by
      nth_rw 1 [hid]; exact norm2_sub_le' _ _
    have h1 : norm2 (matApp A_inv (G y₂ - G y₁)) ≤ K_inv * norm2 (G y₂ - G y₁) :=
      (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_right hAinv (norm2_nonneg' _))
    have h2 : norm2 (matApp A_inv ((G y₂ - G y₁) - matApp A (y₂ - y₁))) ≤ (1 / 2 : ℝ) * norm2 (y₂ - y₁) := by
      calc norm2 (matApp A_inv ((G y₂ - G y₁) - matApp A (y₂ - y₁)))
          ≤ K_inv * norm2 ((G y₂ - G y₁) - matApp A (y₂ - y₁)) :=
            (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_right hAinv (norm2_nonneg' _))
        _ ≤ K_inv * ((1 / (2 * K_inv)) * norm2 (y₂ - y₁)) :=
            mul_le_mul_of_nonneg_left (hrem y₁ y₂ hy₁ hy₂) hK.le
        _ = (1 / 2 : ℝ) * norm2 (y₂ - y₁) := by field_simp [hK.ne']
    linarith
  -- Step 2: Existence of unique preimage on `norm2 (w - G y₀) ≤ R / (2 * K_inv)` via geometric iteration
  have hex_sol : ∀ w : ℝ × ℝ, norm2 (w - G y₀) ≤ R / (2 * K_inv) →
      ∃ y : ℝ × ℝ, norm2 (y - y₀) ≤ R ∧ G y = w := fun w hw => by
    let T : ℝ × ℝ → ℝ × ℝ := fun y => y - matApp A_inv (G y - w)
    have hT_lip : ∀ y₁ y₂ : ℝ × ℝ, norm2 (y₁ - y₀) ≤ R → norm2 (y₂ - y₀) ≤ R →
        norm2 (T y₂ - T y₁) ≤ (1 / 2 : ℝ) * norm2 (y₂ - y₁) := fun y₁ y₂ hy₁ hy₂ => by
      have hid : T y₂ - T y₁ = -(matApp A_inv ((G y₂ - G y₁) - matApp A (y₂ - y₁))) := by
        dsimp only [T]
        have h1 : matApp A_inv (G y₂ - w) - matApp A_inv (G y₁ - w) = matApp A_inv (G y₂ - G y₁) := by
          rw [← matApp_sub']; congr 1; abel
        have h2 : y₂ - y₁ = matApp A_inv (matApp A (y₂ - y₁)) := by
          rw [← matApp_mul', hAA, matApp_one']
        have h3 : matApp A_inv (G y₂ - G y₁) - matApp A_inv (matApp A (y₂ - y₁)) =
            matApp A_inv ((G y₂ - G y₁) - matApp A (y₂ - y₁)) := (matApp_sub' A_inv _ _).symm
        calc (y₂ - matApp A_inv (G y₂ - w)) - (y₁ - matApp A_inv (G y₁ - w))
            = (y₂ - y₁) - (matApp A_inv (G y₂ - w) - matApp A_inv (G y₁ - w)) := by abel
          _ = matApp A_inv (matApp A (y₂ - y₁)) - matApp A_inv (G y₂ - G y₁) := by rw [h1, ← h2]
          _ = -(matApp A_inv (G y₂ - G y₁) - matApp A_inv (matApp A (y₂ - y₁))) := by abel
          _ = -(matApp A_inv ((G y₂ - G y₁) - matApp A (y₂ - y₁))) := by rw [h3]
      rw [hid, norm2_neg']
      calc norm2 (matApp A_inv ((G y₂ - G y₁) - matApp A (y₂ - y₁)))
          ≤ K_inv * norm2 ((G y₂ - G y₁) - matApp A (y₂ - y₁)) :=
            (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_right hAinv (norm2_nonneg' _))
        _ ≤ K_inv * ((1 / (2 * K_inv)) * norm2 (y₂ - y₁)) :=
            mul_le_mul_of_nonneg_left (hrem y₁ y₂ hy₁ hy₂) hK.le
        _ = (1 / 2 : ℝ) * norm2 (y₂ - y₁) := by field_simp [hK.ne']
    have hT0 : norm2 (T y₀ - y₀) ≤ R / 2 := by
      have hid : T y₀ - y₀ = matApp A_inv (w - G y₀) := by
        dsimp only [T]
        have : -(G y₀ - w) = w - G y₀ := by abel
        calc y₀ - matApp A_inv (G y₀ - w) - y₀ = -(matApp A_inv (G y₀ - w)) := by abel
          _ = matApp A_inv (-(G y₀ - w)) := by ext <;> simp [matApp] <;> ring
          _ = matApp A_inv (w - G y₀) := by rw [this]
      rw [hid]
      calc norm2 (matApp A_inv (w - G y₀))
          ≤ K_inv * norm2 (w - G y₀) :=
            (norm2_matApp_le_eucOpNorm _ _).trans (mul_le_mul_of_nonneg_right hAinv (norm2_nonneg' _))
        _ ≤ K_inv * (R / (2 * K_inv)) := mul_le_mul_of_nonneg_left hw hK.le
        _ = R / 2 := by field_simp [hK.ne']
    let seq : ℕ → ℝ × ℝ := fun n => Nat.iterate T n y₀
    have hiter : ∀ n : ℕ, norm2 (seq n - y₀) ≤ (1 - (1 / 2 : ℝ) ^ n) * R ∧
        norm2 (seq (n + 1) - seq n) ≤ (1 / 2 : ℝ) ^ n * (R / 2) := fun n => by
      induction n with
      | zero =>
        refine ⟨?_, ?_⟩
        · simp only [seq, Function.iterate_zero, id_eq, sub_self, show (0 : ℝ × ℝ) = (0, 0) from rfl,
            norm2_zero', pow_zero, zero_mul, le_refl]
        · show norm2 (T^[1] y₀ - T^[0] y₀) ≤ (1 / 2 : ℝ) ^ 0 * (R / 2)
          simpa only [Function.iterate_zero, id_eq, Function.iterate_one, pow_zero, one_mul] using hT0
      | succ k ih =>
        have hk_ball : norm2 (seq k - y₀) ≤ R :=
          ih.1.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])
        have hk1_ball : norm2 (seq (k + 1) - y₀) ≤ (1 - (1 / 2 : ℝ) ^ (k + 1)) * R := by
          have htri : norm2 (seq (k + 1) - y₀) ≤ norm2 (seq (k + 1) - seq k) + norm2 (seq k - y₀) := by
            have : seq (k + 1) - y₀ = (seq (k + 1) - seq k) + (seq k - y₀) := by abel
            rw [this]; exact norm2_add_le' _ _
          have hstep : (1 / 2 : ℝ) ^ k * (R / 2) + (1 - (1 / 2 : ℝ) ^ k) * R = (1 - (1 / 2 : ℝ) ^ (k + 1)) * R := by
            rw [pow_succ]; ring
          linarith [ih.1, ih.2]
        have hk1_leR : norm2 (seq (k + 1) - y₀) ≤ R :=
          hk1_ball.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)])
        have hstep2 : norm2 (seq (k + 2) - seq (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) * (R / 2) := by
          have h1 : seq (k + 2) = T (seq (k + 1)) := Function.iterate_succ_apply' T (k + 1) y₀
          have h2 : seq (k + 1) = T (seq k) := Function.iterate_succ_apply' T k y₀
          calc norm2 (seq (k + 2) - seq (k + 1))
              = norm2 (T (seq (k + 1)) - T (seq k)) := by rw [h1, h2]
            _ ≤ (1 / 2 : ℝ) * norm2 (seq (k + 1) - seq k) := hT_lip (seq k) (seq (k + 1)) hk_ball hk1_leR
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (R / 2)) := mul_le_mul_of_nonneg_left ih.2 (by norm_num)
            _ = (1 / 2 : ℝ) ^ (k + 1) * (R / 2) := by rw [pow_succ]; ring
        exact ⟨hk1_ball, hstep2⟩
    have hcauchy : CauchySeq seq := cauchySeq_of_le_geometric (1 / 2) (R / 2) (by norm_num) fun n => by
      rw [dist_eq_norm, ← norm_neg, neg_sub]
      exact (norm_le_norm2' _).trans ((hiter n).2.trans_eq (by ring))
    obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hy_ball : norm2 (y - y₀) ≤ R := by
      have hcont : Tendsto (fun n => norm2 (seq n - y₀)) atTop (𝓝 (norm2 (y - y₀))) :=
        (continuous_norm2'.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hy_lim
      exact le_of_tendsto hcont (Eventually.of_forall fun n =>
        (hiter n).1.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]))
    have hT_fix : T y = y := by
      have hlim_T : Tendsto (fun n => T (seq n)) atTop (𝓝 (T y)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_lim (ε / Real.sqrt 2) (by positivity)
        refine ⟨N, fun n hn => ?_⟩
        have hsn_ball : norm2 (seq n - y₀) ≤ R :=
          (hiter n).1.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
        rw [dist_eq_norm]
        calc ‖T (seq n) - T y‖ ≤ norm2 (T (seq n) - T y) := norm_le_norm2' _
          _ ≤ (1 / 2 : ℝ) * norm2 (seq n - y) := hT_lip y (seq n) hy_ball hsn_ball
          _ ≤ (1 / 2 : ℝ) * (Real.sqrt 2 * ‖seq n - y‖) := mul_le_mul_of_nonneg_left (norm2_le_sqrt_two_mul_norm' _) (by norm_num)
          _ < (1 / 2 : ℝ) * (Real.sqrt 2 * (ε / Real.sqrt 2)) := by
              have hlt := hN n hn; rw [dist_eq_norm] at hlt
              exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt (by positivity)) (by norm_num)
          _ = ε / 2 := by field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
          _ < ε := by linarith
      have hlim_shift : Tendsto (fun n => T (seq n)) atTop (𝓝 y) := by
        have hsucc : (fun n => T (seq n)) = fun n => seq (n + 1) :=
          funext fun n => (Function.iterate_succ_apply' T n y₀).symm
        rw [hsucc]; exact hy_lim.comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique hlim_T hlim_shift
    have hGy : G y = w := by
      have h0 : matApp A_inv (G y - w) = (0, 0) := by
        have : y - matApp A_inv (G y - w) = y := hT_fix
        have hsub : matApp A_inv (G y - w) = 0 := by
          have := congrArg (fun z => y - z) this; simpa using this
        exact hsub
      have hmul := congrArg (matApp A) h0
      rw [← matApp_mul', _hAA', matApp_one'] at hmul
      have hA0 : matApp A (0, 0) = (0, 0) := by simp [matApp]
      rw [hA0] at hmul; exact sub_eq_zero.mp hmul
    exact ⟨y, hy_ball, hGy⟩
  -- Define `G_inv` via `Classical.choose`
  let G_inv : ℝ × ℝ → ℝ × ℝ := fun w =>
    if hw : norm2 (w - G y₀) ≤ R / (2 * K_inv) then Classical.choose (hex_sol w hw) else y₀
  have hG_inv_spec : ∀ w : ℝ × ℝ, norm2 (w - G y₀) ≤ R / (2 * K_inv) →
      norm2 (G_inv w - y₀) ≤ R ∧ G (G_inv w) = w ∧
      norm2 (G_inv w - y₀) ≤ 2 * K_inv * norm2 (w - G y₀) ∧
      ∀ y' : ℝ × ℝ, norm2 (y' - y₀) ≤ R → G y' = w → y' = G_inv w := fun w hw => by
    have hch := Classical.choose_spec (hex_sol w hw)
    have hval : G_inv w = Classical.choose (hex_sol w hw) := by
      simp only [G_inv, hw, ↓reduceDIte]
    rw [hval]
    have hdist0 : norm2 (Classical.choose (hex_sol w hw) - y₀) ≤ 2 * K_inv * norm2 (w - G y₀) := by
      have h1 := hexp y₀ (Classical.choose (hex_sol w hw))
        (by rw [sub_self, show (0 : ℝ × ℝ) = (0, 0) from rfl, norm2_zero']; exact hR.le) hch.1
      rwa [hch.2] at h1
    refine ⟨hch.1, hch.2, hdist0, fun y' hy' hGy' => ?_⟩
    have h0 := hexp (Classical.choose (hex_sol w hw)) y' hch.1 hy'
    rw [hGy', hch.2, sub_self, show (0 : ℝ × ℝ) = (0, 0) from rfl, norm2_zero', mul_zero] at h0
    have hsq : normSq2 (y' - Classical.choose (hex_sol w hw)) = 0 := by
      have hle0 : norm2 (y' - Classical.choose (hex_sol w hw)) = 0 := le_antisymm h0 (norm2_nonneg' _)
      have := congrArg (· ^ 2) hle0; unfold norm2 at this
      rwa [Real.sq_sqrt (by unfold normSq2; positivity), zero_pow two_ne_zero] at this
    unfold normSq2 at hsq
    have h1 : (y' - Classical.choose (hex_sol w hw)).1 = 0 := by nlinarith [sq_nonneg (y' - Classical.choose (hex_sol w hw)).1, sq_nonneg (y' - Classical.choose (hex_sol w hw)).2]
    have h2 : (y' - Classical.choose (hex_sol w hw)).2 = 0 := by nlinarith [sq_nonneg (y' - Classical.choose (hex_sol w hw)).1, sq_nonneg (y' - Classical.choose (hex_sol w hw)).2]
    exact sub_eq_zero.mp (Prod.ext h1 h2)
  have hG_inv_lip : ∀ w₁ w₂ : ℝ × ℝ, norm2 (w₁ - G y₀) ≤ R / (2 * K_inv) →
      norm2 (w₂ - G y₀) ≤ R / (2 * K_inv) →
      norm2 (G_inv w₂ - G_inv w₁) ≤ 2 * K_inv * norm2 (w₂ - w₁) := fun w₁ w₂ hw₁ hw₂ => by
    have h1 := hG_inv_spec w₁ hw₁; have h2 := hG_inv_spec w₂ hw₂
    have h := hexp (G_inv w₁) (G_inv w₂) h1.1 h2.1
    rwa [h1.2.1, h2.2.1] at h
  -- Step 3: Exact Fréchet derivative of `G_inv` at interior points
  have hG_inv_fderiv : ∀ w : ℝ × ℝ, ∀ D D_inv : Matrix (Fin 2) (Fin 2) ℝ,
      norm2 (w - G y₀) < R / (2 * K_inv) →
      HasFDerivAt G (matCLM D) (G_inv w) →
      D_inv * D = 1 →
      HasFDerivAt G_inv (matCLM D_inv) w := fun w D D_inv hw_lt hG_fd hDD => by
    have hw_le : norm2 (w - G y₀) ≤ R / (2 * K_inv) := hw_lt.le
    have hGw := hG_inv_spec w hw_le
    have hopen : ∀ᶠ w' in 𝓝 w, norm2 (w' - G y₀) ≤ R / (2 * K_inv) :=
      ((continuous_norm2'.comp (continuous_id.sub continuous_const)).continuousAt.eventually
        (Iio_mem_nhds hw_lt)).mono fun _ h => h.le
    have hbigO : (fun w' => G_inv w' - G_inv w) =O[𝓝 w] (fun w' => w' - w) := by
      refine Asymptotics.IsBigO.of_bound (2 * K_inv * Real.sqrt 2) ?_
      filter_upwards [hopen] with w' hw'
      calc ‖G_inv w' - G_inv w‖ ≤ norm2 (G_inv w' - G_inv w) := norm_le_norm2' _
        _ ≤ 2 * K_inv * norm2 (w' - w) := hG_inv_lip w w' hw_le hw'
        _ ≤ 2 * K_inv * (Real.sqrt 2 * ‖w' - w‖) := mul_le_mul_of_nonneg_left (norm2_le_sqrt_two_mul_norm' _) (by positivity)
        _ = (2 * K_inv * Real.sqrt 2) * ‖w' - w‖ := by ring
    have hcont_inv : Tendsto G_inv (𝓝 w) (𝓝 (G_inv w)) := by
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      let δ := min ((R / (2 * K_inv) - norm2 (w - G y₀)) / Real.sqrt 2) (ε / (2 * K_inv * Real.sqrt 2 + 1))
      have hδ_pos : 0 < δ := lt_min (div_pos (by linarith) (by positivity)) (by positivity)
      refine ⟨δ, hδ_pos, fun w' hw' => ?_⟩
      rw [dist_eq_norm] at hw' ⊢
      have hwn : norm2 (w' - w) < R / (2 * K_inv) - norm2 (w - G y₀) := by
        calc norm2 (w' - w) ≤ Real.sqrt 2 * ‖w' - w‖ := norm2_le_sqrt_two_mul_norm' _
          _ < Real.sqrt 2 * δ := mul_lt_mul_of_pos_left hw' (by positivity)
          _ ≤ Real.sqrt 2 * ((R / (2 * K_inv) - norm2 (w - G y₀)) / Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ = R / (2 * K_inv) - norm2 (w - G y₀) := mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))
      have hw'_le : norm2 (w' - G y₀) ≤ R / (2 * K_inv) := by
        have hrew : w' - G y₀ = (w' - w) + (w - G y₀) := by abel
        rw [hrew]; linarith [norm2_add_le' (w' - w) (w - G y₀), hwn]
      calc ‖G_inv w' - G_inv w‖ ≤ norm2 (G_inv w' - G_inv w) := norm_le_norm2' _
        _ ≤ 2 * K_inv * norm2 (w' - w) := hG_inv_lip w w' hw_le hw'_le
        _ ≤ 2 * K_inv * (Real.sqrt 2 * ‖w' - w‖) := mul_le_mul_of_nonneg_left (norm2_le_sqrt_two_mul_norm' _) (by positivity)
        _ < (2 * K_inv * Real.sqrt 2 + 1) * δ := by
            have h1 : 2 * K_inv * (Real.sqrt 2 * ‖w' - w‖) < 2 * K_inv * (Real.sqrt 2 * δ) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hw' (by positivity)) (by positivity)
            linarith [h1, hδ_pos]
        _ ≤ (2 * K_inv * Real.sqrt 2 + 1) * (ε / (2 * K_inv * Real.sqrt 2 + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    have hrem_G : (fun w' => G (G_inv w') - G (G_inv w) - matCLM D (G_inv w' - G_inv w)) =o[𝓝 w]
        (fun w' => w' - w) :=
      (hG_fd.isLittleO.comp_tendsto hcont_inv).trans_isBigO hbigO
    have hrem_lin : (fun w' => -matCLM D_inv (G (G_inv w') - G (G_inv w) - matCLM D (G_inv w' - G_inv w))) =o[𝓝 w]
        (fun w' => w' - w) :=
      ((matCLM D_inv).isBigO_comp _ _).trans_isLittleO hrem_G |>.neg_left
    rw [hasFDerivAt_iff_isLittleO]
    refine hrem_lin.congr' ?_ EventuallyEq.rfl
    filter_upwards [hopen] with w' hw'
    have hGw' := hG_inv_spec w' hw'
    rw [hGw'.2.1, hGw.2.1, map_sub, matCLM_apply, matCLM_apply, matCLM_apply, ← matApp_mul', hDD, matApp_one']
    abel
  exact ⟨hexp, G_inv, hG_inv_spec, hG_inv_lip, hG_inv_fderiv⟩

/-! ## 3. Real Derivative & Lipschitz Remainder from a Holomorphic Map on `cBall rad` -/

/-- For a real-preserving holomorphic map `G_c` on `cBall rad` with `fderiv ℂ G_c ζ = cMatApp (DG_c ζ)`
and uniform entry bound `‖DG_c ζ p q‖ ≤ M`, the real restriction `G` has Fréchet derivative
`matCLM (DG x)` on `norm2 x < rad` AND satisfies a Lipschitz Jacobian bound on `norm2 y ≤ rad / 2`. -/
theorem holo_real_deriv_and_lip_rem {G_c : ℂ × ℂ → ℂ × ℂ}
    {DG_c : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {rad M : ℝ} (hrad : 0 < rad) (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ G_c (cBall rad))
    (hreal : ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ cBall rad → (G_c (u, v)).1.im = 0 ∧ (G_c (u, v)).2.im = 0)
    (hfd : ∀ ζ ∈ cBall rad, ∀ w : ℂ × ℂ, fderiv ℂ G_c ζ w = cMatApp (DG_c ζ) w)
    (hbd : ∀ ζ ∈ cBall rad, ∀ p q : Fin 2, ‖DG_c ζ p q‖ ≤ M) :
    let G : ℝ × ℝ → ℝ × ℝ := fun x => ((G_c (x.1, x.2)).1.re, (G_c (x.1, x.2)).2.re)
    let DG : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x p q => (DG_c (x.1, x.2) p q).re
    (∀ x : ℝ × ℝ, norm2 x < rad →
      HasFDerivAt G (matCLM (DG x)) x ∧
      ∀ p q : Fin 2, (DG_c (x.1, x.2) p q).im = 0) ∧
    (∀ y₀ : ℝ × ℝ, norm2 y₀ < rad / 2 → ∀ R : ℝ, 0 < R → R ≤ rad / 8 →
      ∀ y₁ y₂ : ℝ × ℝ, norm2 (y₁ - y₀) ≤ R → norm2 (y₂ - y₀) ≤ R →
        norm2 ((G y₂ - G y₁) - matApp (DG y₀) (y₂ - y₁)) ≤ (32 * M / rad) * R * norm2 (y₂ - y₁)) := by
  intro G DG
  -- Helper: embedding `ℝ × ℝ → ℂ × ℂ` and projection `ℂ × ℂ → ℝ × ℝ`
  let emb : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  let projRe : (ℂ × ℂ) →L[ℝ] (ℝ × ℝ) := Complex.reCLM.prodMap Complex.reCLM
  let projIm : (ℂ × ℂ) →L[ℝ] (ℝ × ℝ) := Complex.imCLM.prodMap Complex.imCLM
  have hemb_cNorm : ∀ x : ℝ × ℝ, cNorm (emb x) = norm2 x := fun x => by
    have heq : emb x = ((x.1 : ℂ), (x.2 : ℂ)) := rfl
    rw [heq]; unfold cNorm cNormSq norm2 normSq2
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]; ring_nf
  have hmem_cBall : ∀ x : ℝ × ℝ, norm2 x < rad → emb x ∈ cBall rad := fun x hx =>
    (mem_cBall_iff hrad).mpr (by rwa [hemb_cNorm])
  have hreal_fd : ∀ x : ℝ × ℝ, norm2 x < rad →
      HasFDerivAt G (matCLM (DG x)) x ∧ ∀ p q : Fin 2, (DG_c (x.1, x.2) p q).im = 0 := fun x hx => by
    have hx_b : emb x ∈ cBall rad := hmem_cBall x hx
    have hda_c : HasFDerivAt G_c (fderiv ℂ G_c (emb x)) (emb x) :=
      (hdiff.differentiableAt ((isOpen_cBall rad).mem_nhds hx_b)).hasFDerivAt
    have hcomp : HasFDerivAt (fun y : ℝ × ℝ => G_c (emb y))
        (((fderiv ℂ G_c (emb x)).restrictScalars ℝ).comp emb) x :=
      (hda_c.restrictScalars ℝ).comp x emb.hasFDerivAt
    have hG_has : HasFDerivAt G (projRe.comp (((fderiv ℂ G_c (emb x)).restrictScalars ℝ).comp emb)) x :=
      projRe.hasFDerivAt.comp x hcomp
    have hIm_has : HasFDerivAt (fun y : ℝ × ℝ => projIm (G_c (emb y)))
        (projIm.comp (((fderiv ℂ G_c (emb x)).restrictScalars ℝ).comp emb)) x :=
      projIm.hasFDerivAt.comp x hcomp
    have hIm_zero : projIm.comp (((fderiv ℂ G_c (emb x)).restrictScalars ℝ).comp emb) = 0 := by
      have hev : ∀ᶠ y in 𝓝 x, projIm (G_c (emb y)) = (0, 0) :=
        ((continuous_norm2'.continuousAt.eventually (Iio_mem_nhds hx))).mono fun y hy => by
          have hr := hreal y.1 y.2 (hmem_cBall y hy)
          exact Prod.ext hr.1 hr.2
      exact hIm_has.unique ((hasFDerivAt_const (0, 0) x).congr_of_eventuallyEq hev)
    have him_pq : ∀ p q : Fin 2, (DG_c (x.1, x.2) p q).im = 0 := fun p q => by
      let eqv : ℝ × ℝ := if q = 0 then (1, 0) else (0, 1)
      have h0 := congrArg (fun L => L eqv) hIm_zero
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        zero_apply] at h0
      rw [hfd (emb x) hx_b (emb eqv)] at h0
      have hemb_x : emb x = ((x.1 : ℂ), (x.2 : ℂ)) := rfl
      rw [hemb_x] at h0
      have hfst0 := congrArg Prod.fst h0
      have hsnd0 := congrArg Prod.snd h0
      fin_cases q <;> fin_cases p
      · simpa [eqv, emb, projIm, cMatApp] using hfst0
      · simpa [eqv, emb, projIm, cMatApp] using hsnd0
      · simpa [eqv, emb, projIm, cMatApp] using hfst0
      · simpa [eqv, emb, projIm, cMatApp] using hsnd0
    have hL_eq : projRe.comp (((fderiv ℂ G_c (emb x)).restrictScalars ℝ).comp emb) = matCLM (DG x) := by
      apply ContinuousLinearMap.ext; intro v; apply Prod.ext
      · change ((fderiv ℂ G_c (emb x) (emb v)).1).re = (matApp (DG x) v).1
        rw [hfd (emb x) hx_b (emb v)]
        have hemb_x : emb x = ((x.1 : ℂ), (x.2 : ℂ)) := rfl
        rw [hemb_x]; simp [emb, cMatApp, matApp, DG]
      · change ((fderiv ℂ G_c (emb x) (emb v)).2).re = (matApp (DG x) v).2
        rw [hfd (emb x) hx_b (emb v)]
        have hemb_x : emb x = ((x.1 : ℂ), (x.2 : ℂ)) := rfl
        rw [hemb_x]; simp [emb, cMatApp, matApp, DG]
    exact ⟨hL_eq ▸ hG_has, him_pq⟩
  refine ⟨hreal_fd, ?_⟩
  -- Cauchy bound on `|DG y p q - DG y₀ p q|` for `norm2 (y - y₀) ≤ R ≤ rad / 8`, `norm2 y₀ < rad / 2`
  intro y₀ hy₀ R hR hR8 y₁ y₂ hy₁ hy₂
  have hDG_lip : ∀ y : ℝ × ℝ, norm2 (y - y₀) ≤ R → ∀ p q : Fin 2,
      |DG y p q - DG y₀ p q| ≤ (8 * M / rad) * norm2 (y - y₀) := fun y hy p q => by
    by_cases heq : y = y₀
    · subst heq; simp only [sub_self, abs_zero, show (0 : ℝ × ℝ) = (0, 0) from rfl, norm2_zero', mul_zero, le_refl]
    · set δ : ℝ := norm2 (y - y₀)
      have hδ_pos : 0 < δ := by
        by_contra hle; push Not at hle
        have h0 : norm2 (y - y₀) = 0 := le_antisymm hle (norm2_nonneg' _)
        have hsq : normSq2 (y - y₀) = 0 := by
          have := congrArg (· ^ 2) h0; unfold norm2 at this
          rwa [Real.sq_sqrt (by unfold normSq2; positivity), zero_pow two_ne_zero] at this
        unfold normSq2 at hsq
        have h1 : (y - y₀).1 = 0 := by nlinarith [hsq, sq_nonneg (y - y₀).1, sq_nonneg (y - y₀).2]
        have h2 : (y - y₀).2 = 0 := by nlinarith [hsq, sq_nonneg (y - y₀).1, sq_nonneg (y - y₀).2]
        exact heq (sub_eq_zero.mp (Prod.ext h1 h2))
      let u : ℝ × ℝ := δ⁻¹ • (y - y₀)
      have hu_norm : norm2 u = 1 := by
        dsimp only [u]; rw [norm2_smul_eq', abs_inv, abs_of_pos hδ_pos, inv_mul_cancel₀ hδ_pos.ne']
      let dir_q : ℂ × ℂ := if q = 0 then (1, 0) else (0, 1)
      let f_pq : ℂ × ℂ → ℂ := fun ζ =>
        if p = 0 then (fderiv ℂ (fun z => (G_c z).1) ζ dir_q) else (fderiv ℂ (fun z => (G_c z).2) ζ dir_q)
      have hf_eq : ∀ ζ ∈ cBall rad, f_pq ζ = DG_c ζ p q := fun ζ hζ => by
        have hda := (hdiff.differentiableAt ((isOpen_cBall rad).mem_nhds hζ)).hasFDerivAt
        have h1 : fderiv ℂ (fun z => (G_c z).1) ζ dir_q = (fderiv ℂ G_c ζ dir_q).1 := by
          have h : HasFDerivAt (fun z => (G_c z).1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ G_c ζ)) ζ :=
            (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ hda
          rw [h.fderiv]; rfl
        have h2 : fderiv ℂ (fun z => (G_c z).2) ζ dir_q = (fderiv ℂ G_c ζ dir_q).2 := by
          have h : HasFDerivAt (fun z => (G_c z).2) ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ G_c ζ)) ζ :=
            (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ hda
          rw [h.fderiv]; rfl
        dsimp only [f_pq]; rw [h1, h2, hfd ζ hζ dir_q]
        fin_cases p <;> fin_cases q <;> simp [dir_q, cMatApp]
      have hf_diff : DifferentiableOn ℂ f_pq (cBall rad) := by
        dsimp only [f_pq]
        by_cases hp : p = 0
        · simp only [hp, ↓reduceIte]
          exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hdiff).fderiv_apply_prod
            (isOpen_cBall rad) dir_q
        · simp only [hp, ↓reduceIte]
          exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hdiff).fderiv_apply_prod
            (isOpen_cBall rad) dir_q
      let γ_c : ℂ → ℂ × ℂ := fun t => emb y₀ + t • emb u
      have hγ_mem : ∀ t : ℂ, ‖t‖ < rad / 2 → γ_c t ∈ cBall rad := fun t ht => by
        rw [mem_cBall_iff hrad]
        calc cNorm (γ_c t) ≤ cNorm (emb y₀) + cNorm (t • emb u) := cNorm_triangle _ _
          _ = norm2 y₀ + ‖t‖ * norm2 u := by rw [cNorm_smul, hemb_cNorm, hemb_cNorm]
          _ < rad / 2 + (rad / 2) * 1 := by rw [hu_norm]; linarith
          _ = rad := by ring
      let g : ℂ → ℂ := f_pq ∘ γ_c
      have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (rad / 2)) :=
        hf_diff.comp ((differentiableOn_const _).add (differentiableOn_id.smul_const _))
          (fun t ht => hγ_mem t (by rwa [mem_ball, dist_zero_right] at ht))
      have hg_bd : ∀ t ∈ ball (0 : ℂ) (rad / 2), ‖g t‖ ≤ M := fun t ht => by
        have hm := hγ_mem t (by rwa [mem_ball, dist_zero_right] at ht)
        change ‖f_pq (γ_c t)‖ ≤ M; rw [hf_eq _ hm]; exact hbd _ hm p q
      -- Apply MVT on `[0, δ]` to `t ↦ (g t).re` using Cauchy `‖deriv g t‖ ≤ M / (rad / 4)` for `t ∈ [0, δ]`!
      have hder_bd : ∀ s ∈ Icc (0 : ℝ) δ, ‖deriv g (s : ℂ)‖ ≤ 4 * M / rad := fun s hs => by
        have hsub : closedBall (s : ℂ) (rad / 4) ⊆ ball (0 : ℂ) (rad / 2) := fun z hz => by
          rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball, dist_zero_right]
          have hns : ‖(s : ℂ)‖ ≤ rad / 8 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2, hy, hR8]
          calc ‖z‖ = ‖(z - (s : ℂ)) + (s : ℂ)‖ := by abel_nf
            _ ≤ ‖z - (s : ℂ)‖ + ‖(s : ℂ)‖ := norm_add_le _ _
            _ < rad / 2 := by linarith
        have hc := SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hg_diff (by positivity : 0 < rad / 4) hsub
          (fun z hz => hg_bd z (hsub hz))
        exact hc.trans_eq (by ring)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ => g (s : ℂ))
        (s := Icc (0 : ℝ) δ) (C := 4 * M / rad)
        (fun s hs => by
          have hs_b : (s : ℂ) ∈ ball (0 : ℂ) (rad / 2) := by
            rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2, hy, hR8]
          have hda := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hs_b)).hasDerivAt
          have h1 := (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
          exact h1.differentiableAt)
        (fun s hs => by
          have hs_b : (s : ℂ) ∈ ball (0 : ℂ) (rad / 2) := by
            rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2, hy, hR8]
          have hda := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hs_b)).hasDerivAt
          have h1 := (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
          have h2 : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (s : ℂ)) s := by
            simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
              ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply,
              Complex.ofReal_one, one_smul] using h1
          rw [h2.deriv]; exact hder_bd s hs)
        (convex_Icc 0 δ) (⟨le_rfl, hδ_pos.le⟩ : (0 : ℝ) ∈ Icc 0 δ) (⟨hδ_pos.le, le_rfl⟩ : δ ∈ Icc 0 δ)
      have hg0 : g (0 : ℂ) = DG_c (y₀.1, y₀.2) p q := by
        change f_pq (emb y₀ + (0 : ℂ) • emb u) = _
        rw [zero_smul, add_zero, hf_eq _ (hmem_cBall y₀ (by linarith))]; rfl
      have hgδ : g (δ : ℂ) = DG_c (y.1, y.2) p q := by
        have hγδ : γ_c (δ : ℂ) = emb y := by
          dsimp only [γ_c, u]
          have : emb (δ • (δ⁻¹ • (y - y₀))) = (δ : ℂ) • emb (δ⁻¹ • (y - y₀)) := by
            ext <;> simp [emb]
          rw [← this, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul, ← map_add, add_sub_cancel]
        change f_pq (γ_c (δ : ℂ)) = _
        rw [hγδ, hf_eq _ (hmem_cBall y (by
          have : y = y₀ + (y - y₀) := by abel
          rw [this]; linarith [norm2_add_le' y₀ (y - y₀)]))]
        rfl
      rw [Complex.ofReal_zero, hgδ, hg0, sub_zero, Real.norm_eq_abs, abs_of_pos hδ_pos] at hmvt
      have hre_le : |DG y p q - DG y₀ p q| ≤ ‖DG_c (y.1, y.2) p q - DG_c (y₀.1, y₀.2) p q‖ := by
        change |(DG_c (y.1, y.2) p q - DG_c (y₀.1, y₀.2) p q).re| ≤ _
        exact Complex.abs_re_le_norm _
      exact hre_le.trans (hmvt.trans (by
        have hnn : 0 ≤ M / rad * δ := by positivity
        have h4 : 4 * M / rad * δ = 4 * (M / rad * δ) := by ring
        have h8 : 8 * M / rad * δ = 8 * (M / rad * δ) := by ring
        linarith))
  -- Now apply real MVT to `H y := G y - matApp (DG y₀) y` on the segment `[y₁, y₂]`!
  let H : ℝ × ℝ → ℝ × ℝ := fun y => G y - matApp (DG y₀) y
  have hH_fd : ∀ y : ℝ × ℝ, norm2 (y - y₀) ≤ R →
      HasFDerivAt H (matCLM (DG y - DG y₀)) y := fun y hy => by
    have hy_rad : norm2 y < rad := by
      have : y = y₀ + (y - y₀) := by abel
      rw [this]; linarith [norm2_add_le' y₀ (y - y₀)]
    have h1 := (hreal_fd y hy_rad).1.sub (matCLM (DG y₀)).hasFDerivAt
    have hL : matCLM (DG y) - matCLM (DG y₀) = matCLM (DG y - DG y₀) := by
      apply ContinuousLinearMap.ext; intro v; apply Prod.ext <;> simp [matCLM, matApp] <;> ring
    exact hL ▸ h1
  let seg : ℝ → ℝ × ℝ := fun t => y₁ + t • (y₂ - y₁)
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, norm2 (seg t - y₀) ≤ R := fun t ht => by
    have hrew : seg t - y₀ = (1 - t) • (y₁ - y₀) + t • (y₂ - y₀) := by
      dsimp only [seg]; ext <;> simp <;> ring
    rw [hrew]
    calc norm2 ((1 - t) • (y₁ - y₀) + t • (y₂ - y₀))
        ≤ norm2 ((1 - t) • (y₁ - y₀)) + norm2 (t • (y₂ - y₀)) := norm2_add_le' _ _
      _ = (1 - t) * norm2 (y₁ - y₀) + t * norm2 (y₂ - y₀) := by
          rw [norm2_smul_eq', norm2_smul_eq', abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * R + t * R := add_le_add (mul_le_mul_of_nonneg_left hy₁ (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left hy₂ ht.1)
      _ = R := by ring
  have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (H (seg s)).1) (matApp (DG (seg t) - DG y₀) (y₂ - y₁)).1 t ∧
      HasDerivAt (fun s : ℝ => (H (seg s)).2) (matApp (DG (seg t) - DG y₀) (y₂ - y₁)).2 t := fun t ht => by
    have hseg_d : HasDerivAt seg (y₂ - y₁) t := by
      have h1 : HasDerivAt (fun s : ℝ => s • (y₂ - y₁)) ((1 : ℝ) • (y₂ - y₁)) t :=
        (hasDerivAt_id' t).smul_const (y₂ - y₁)
      simpa only [one_smul] using h1.const_add y₁
    have hH_c := (hH_fd (seg t) (hseg_in t ht)).comp_hasDerivAt t hseg_d
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hH_c,
           (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hH_c⟩
  have hcomp_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      |(matApp (DG (seg t) - DG y₀) (y₂ - y₁)).1| ≤ (16 * M / rad) * R * norm2 (y₂ - y₁) ∧
      |(matApp (DG (seg t) - DG y₀) (y₂ - y₁)).2| ≤ (16 * M / rad) * R * norm2 (y₂ - y₁) := fun t ht => by
    have he := fun p q => (hDG_lip (seg t) (hseg_in t ht) p q).trans
      (mul_le_mul_of_nonneg_left (hseg_in t ht) (by positivity))
    have hv1 : |(y₂ - y₁).1| ≤ norm2 (y₂ - y₁) := by
      have := norm_fst_le (y₂ - y₁); rw [Real.norm_eq_abs] at this; exact this.trans (norm_le_norm2' _)
    have hv2 : |(y₂ - y₁).2| ≤ norm2 (y₂ - y₁) := by
      have := norm_snd_le (y₂ - y₁); rw [Real.norm_eq_abs] at this; exact this.trans (norm_le_norm2' _)
    constructor
    · simp only [matApp, Matrix.sub_apply]
      calc |(DG (seg t) 0 0 - DG y₀ 0 0) * (y₂ - y₁).1 + (DG (seg t) 0 1 - DG y₀ 0 1) * (y₂ - y₁).2|
          ≤ |(DG (seg t) 0 0 - DG y₀ 0 0) * (y₂ - y₁).1| + |(DG (seg t) 0 1 - DG y₀ 0 1) * (y₂ - y₁).2| := abs_add_le _ _
        _ = |DG (seg t) 0 0 - DG y₀ 0 0| * |(y₂ - y₁).1| + |DG (seg t) 0 1 - DG y₀ 0 1| * |(y₂ - y₁).2| := by rw [abs_mul, abs_mul]
        _ ≤ (8 * M / rad * R) * norm2 (y₂ - y₁) + (8 * M / rad * R) * norm2 (y₂ - y₁) :=
            add_le_add (mul_le_mul (he 0 0) hv1 (abs_nonneg _) (by positivity))
              (mul_le_mul (he 0 1) hv2 (abs_nonneg _) (by positivity))
        _ = (16 * M / rad) * R * norm2 (y₂ - y₁) := by ring
    · simp only [matApp, Matrix.sub_apply]
      calc |(DG (seg t) 1 0 - DG y₀ 1 0) * (y₂ - y₁).1 + (DG (seg t) 1 1 - DG y₀ 1 1) * (y₂ - y₁).2|
          ≤ |(DG (seg t) 1 0 - DG y₀ 1 0) * (y₂ - y₁).1| + |(DG (seg t) 1 1 - DG y₀ 1 1) * (y₂ - y₁).2| := abs_add_le _ _
        _ = |DG (seg t) 1 0 - DG y₀ 1 0| * |(y₂ - y₁).1| + |DG (seg t) 1 1 - DG y₀ 1 1| * |(y₂ - y₁).2| := by rw [abs_mul, abs_mul]
        _ ≤ (8 * M / rad * R) * norm2 (y₂ - y₁) + (8 * M / rad * R) * norm2 (y₂ - y₁) :=
            add_le_add (mul_le_mul (he 1 0) hv1 (abs_nonneg _) (by positivity))
              (mul_le_mul (he 1 1) hv2 (abs_nonneg _) (by positivity))
        _ = (16 * M / rad) * R * norm2 (y₂ - y₁) := by ring
  have hmvt1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ => (H (seg s)).1)
    (s := Icc (0 : ℝ) 1) (C := (16 * M / rad) * R * norm2 (y₂ - y₁))
    (fun t ht => (hcomp_deriv t ht).1.differentiableAt)
    (fun t ht => by rw [(hcomp_deriv t ht).1.deriv, Real.norm_eq_abs]; exact (hcomp_bd t ht).1)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hmvt2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ => (H (seg s)).2)
    (s := Icc (0 : ℝ) 1) (C := (16 * M / rad) * R * norm2 (y₂ - y₁))
    (fun t ht => (hcomp_deriv t ht).2.differentiableAt)
    (fun t ht => by rw [(hcomp_deriv t ht).2.deriv, Real.norm_eq_abs]; exact (hcomp_bd t ht).2)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hseg0 : seg 0 = y₁ := by simp [seg]
  have hseg1 : seg 1 = y₂ := by simp [seg]
  rw [hseg1, hseg0, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hmvt1 hmvt2
  have hdiff_eq : (G y₂ - G y₁) - matApp (DG y₀) (y₂ - y₁) = H y₂ - H y₁ := by
    dsimp only [H]; rw [matApp_sub']; abel
  rw [hdiff_eq]
  have hnorm_le : ‖H y₂ - H y₁‖ ≤ (16 * M / rad) * R * norm2 (y₂ - y₁) := by
    rw [Prod.norm_def]; exact max_le (by simpa [Real.norm_eq_abs] using hmvt1) (by simpa [Real.norm_eq_abs] using hmvt2)
  calc norm2 (H y₂ - H y₁) ≤ Real.sqrt 2 * ‖H y₂ - H y₁‖ := norm2_le_sqrt_two_mul_norm' _
    _ ≤ 2 * ((16 * M / rad) * R * norm2 (y₂ - y₁)) :=
        mul_le_mul (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) hnorm_le (norm_nonneg _) (by norm_num)
    _ = (32 * M / rad) * R * norm2 (y₂ - y₁) := by ring

/-! ## 4. Determinant-One Level-Curve Horizontal Separation & `Q`-Input Lift (`R15` L147–161) -/

private lemma det2_matApp (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  simp only [det2, matApp, Matrix.det_fin_two]; ring

private def toEucR2 : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.toLp 2 ![v.1, v.2])
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }

private lemma norm_toEucR2 (v : ℝ × ℝ) : ‖toEucR2 v‖ = norm2 v := by
  rw [EuclideanSpace.norm_eq]
  unfold norm2 normSq2
  simp only [toEucR2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]

/-- **Determinant-One Level-Curve Lift Theorem (`R15` L147–161)**:
Given a real `C¹` area-preserving map `G` (`det DG = 1`, `‖DG‖ ≤ K_inv`) on `closedBall2 y₀ R_disk`,
invertible frame `U` (`‖U‖ ≤ U_norm`), midline segment `(h, v₀)` from `h₁` to `h₂` with
`G y₀ = U(h₁, v₀)` and `U_norm |h₂ - h₁| < R_mid / (2 K_inv)`, and vertical velocity
`norm2 (U⁻¹ DG(y) w_Q - (0, 1)) ≤ η ≤ 1/4` throughout `closedBall2 y₀ R_disk`:
1. There is a `C¹` midline lift `γ : ℝ → ℝ × ℝ` with `G (γ h) = U (h, v₀)`, `γ h₁ = y₀`, and
   `norm2 (γ h - y₀) ≤ 2 K_inv U_norm |h - h₁|` on `[min h₁ h₂, max h₁ h₂]`.
2. For every target height `v` with `|v - v₀| ≤ 2 d_tile`, there is a unique `s : ℝ → ℝ` with
   `|s h| ≤ 4 d_tile` and `(U⁻¹ G (γ h + s h • w_Q)).2 = v` on `[min h₁ h₂, max h₁ h₂]`.
3. Setting `L h := (U⁻¹ G (γ h + s h • w_Q)).1` and `Y h := γ h + s h • w_Q`:
   - `|L h₂ - L h₁| ≤ 2 * |h₂ - h₁|` (from `L'(h) = V_s(h, 0) / V_s(h, s h) ∈ [3/5, 5/3]`),
   - `norm2 (Y h₂ - Y h₁) ≤ 2 * K_inv * U_norm * |h₂ - h₁|` (exact `det = 1` common-height `Q`-input bound). -/
theorem det_one_level_curve_horiz_bound {G : ℝ × ℝ → ℝ × ℝ}
    {DG : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {U U_inv : Matrix (Fin 2) (Fin 2) ℝ}
    {y₀ w_Q : ℝ × ℝ} {R_mid R_disk K_inv U_norm d_tile η h₁ h₂ v₀ : ℝ}
    (hR_mid : 0 < R_mid) (hR_disk : 4 * d_tile * norm2 w_Q + R_mid < R_disk)
    (hK : 0 < K_inv) (hUn : 0 < U_norm) (hd : 0 < d_tile) (_hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4)
    (hUU : U_inv * U = 1) (hUU' : U * U_inv = 1) (hU_bd : eucOpNorm U ≤ U_norm)
    (hG_fd : ∀ y : ℝ × ℝ, norm2 (y - y₀) ≤ R_disk →
      HasFDerivAt G (matCLM (DG y)) y ∧ (DG y).det = 1 ∧ eucOpNorm (DG y) ≤ K_inv)
    (hG_rem : ∀ y₁ y₂ : ℝ × ℝ, norm2 (y₁ - y₀) ≤ R_mid → norm2 (y₂ - y₀) ≤ R_mid →
      norm2 ((G y₂ - G y₁) - matApp (DG y₀) (y₂ - y₁)) ≤ (1 / (2 * K_inv)) * norm2 (y₂ - y₁))
    (hG0 : G y₀ = matApp U (h₁, v₀))
    (hh_in : U_norm * |h₂ - h₁| < R_mid / (2 * K_inv))
    (hvel : ∀ y : ℝ × ℝ, norm2 (y - y₀) ≤ R_disk →
      norm2 (matApp U_inv (matApp (DG y) w_Q) - (0, 1)) ≤ η) :
    ∃ γ : ℝ → ℝ × ℝ,
      γ h₁ = y₀ ∧
      (∀ h ∈ Icc (min h₁ h₂) (max h₁ h₂),
        norm2 (γ h - y₀) ≤ R_mid ∧
        G (γ h) = matApp U (h, v₀) ∧
        norm2 (γ h - y₀) ≤ 2 * K_inv * U_norm * |h - h₁|) ∧
      ∀ v : ℝ, |v - v₀| ≤ 2 * d_tile →
        ∃ s : ℝ → ℝ,
          (∀ h ∈ Icc (min h₁ h₂) (max h₁ h₂),
            |s h| ≤ 4 * d_tile ∧
            (matApp U_inv (G (γ h + s h • w_Q))).2 = v ∧
            ∀ s' : ℝ, |s'| ≤ 4 * d_tile → (matApp U_inv (G (γ h + s' • w_Q))).2 = v → s' = s h) ∧
          |(matApp U_inv (G (γ h₂ + s h₂ • w_Q))).1 - (matApp U_inv (G (γ h₁ + s h₁ • w_Q))).1| ≤
            2 * |h₂ - h₁| ∧
          norm2 ((γ h₂ + s h₂ • w_Q) - (γ h₁ + s h₁ • w_Q)) ≤
            2 * K_inv * U_norm * |h₂ - h₁| := by
  classical
  have hy0_disk : norm2 (y₀ - y₀) ≤ R_disk := by
    rw [sub_self, show (0 : ℝ × ℝ) = (0, 0) from rfl, norm2_zero']
    have : 0 ≤ 4 * d_tile * norm2 w_Q := mul_nonneg (mul_nonneg (by norm_num) hd.le) (norm2_nonneg' _)
    linarith
  have hG0_fd := hG_fd y₀ hy0_disk
  obtain ⟨_hexp, G_inv, hG_inv_spec, _hG_inv_lip, hG_inv_fd⟩ :=
    banach_local_inv_ball hR_mid hK (adj2_mul_self hG0_fd.2.1) (self_mul_adj2 hG0_fd.2.1)
      ((eucOpNorm_adj2_eq _).le.trans hG0_fd.2.2) hG_rem
  let I_h : Set ℝ := Icc (min h₁ h₂) (max h₁ h₂)
  let γ : ℝ → ℝ × ℝ := fun h => G_inv (matApp U (h, v₀))
  have hseg_lt : ∀ h ∈ I_h, norm2 (matApp U (h, v₀) - G y₀) < R_mid / (2 * K_inv) ∧
      norm2 (matApp U (h, v₀) - G y₀) ≤ U_norm * |h - h₁| := fun h hh => by
    have hdiff : matApp U (h, v₀) - G y₀ = matApp U (h - h₁, 0) := by
      rw [hG0, ← matApp_sub']; congr 1; ext <;> simp
    have hbd : norm2 (matApp U (h, v₀) - G y₀) ≤ U_norm * |h - h₁| := by
      rw [hdiff]
      have hn : norm2 (h - h₁, 0) = |h - h₁| := by
        unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]
      calc norm2 (matApp U (h - h₁, 0)) ≤ eucOpNorm U * norm2 (h - h₁, 0) := norm2_matApp_le_eucOpNorm _ _
        _ ≤ U_norm * |h - h₁| := by rw [hn]; exact mul_le_mul_of_nonneg_right hU_bd (abs_nonneg _)
    have habs : |h - h₁| ≤ |h₂ - h₁| := by
      rcases hh with ⟨hlo, hhi⟩
      rcases le_total h₁ h₂ with hle | hle
      · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact ⟨hbd.trans_lt ((mul_le_mul_of_nonneg_left habs hUn.le).trans_lt hh_in), hbd⟩
  have hγ_h1 : γ h₁ = y₀ := by
    have h0 : norm2 (matApp U (h₁, v₀) - G y₀) ≤ R_mid / (2 * K_inv) := by
      rw [hG0, sub_self, show (0 : ℝ × ℝ) = (0, 0) from rfl, norm2_zero']; positivity
    exact ((hG_inv_spec _ h0).2.2.2 y₀ (by rw [sub_self, show (0 : ℝ × ℝ) = (0, 0) from rfl, norm2_zero']; exact hR_mid.le) hG0).symm
  have hγ_props : ∀ h ∈ I_h, norm2 (γ h - y₀) ≤ R_mid ∧ G (γ h) = matApp U (h, v₀) ∧
      norm2 (γ h - y₀) ≤ 2 * K_inv * U_norm * |h - h₁| ∧
      HasDerivAt γ (matApp (adj2 (DG (γ h))) (matApp U (1, 0))) h := fun h hh => by
    have hs := hG_inv_spec _ (hseg_lt h hh).1.le
    have hγ_disk : norm2 (γ h - y₀) ≤ R_disk := by
      have : 0 ≤ 4 * d_tile * norm2 w_Q := mul_nonneg (mul_nonneg (by norm_num) hd.le) (norm2_nonneg' _)
      linarith [hs.1]
    have hfd_γ := hG_fd (γ h) hγ_disk
    have hGinv_d := hG_inv_fd (matApp U (h, v₀)) (DG (γ h)) (adj2 (DG (γ h))) (hseg_lt h hh).1
      hfd_γ.1 (adj2_mul_self hfd_γ.2.1)
    have hlin_d : HasDerivAt (fun t : ℝ => matApp U (t, v₀)) (matApp U (1, 0)) h := by
      have hpair : HasDerivAt (fun t : ℝ => (t, v₀)) ((1 : ℝ), (0 : ℝ)) h :=
        (hasDerivAt_id' h).prodMk (hasDerivAt_const h v₀)
      exact (matCLM U).hasFDerivAt.comp_hasDerivAt h hpair
    refine ⟨hs.1, hs.2.1, hs.2.2.1.trans (by
      calc 2 * K_inv * norm2 (matApp U (h, v₀) - G y₀)
          ≤ 2 * K_inv * (U_norm * |h - h₁|) := mul_le_mul_of_nonneg_left (hseg_lt h hh).2 (by positivity)
        _ = 2 * K_inv * U_norm * |h - h₁| := by ring),
      by simpa only [Function.comp_def, matCLM_apply] using hGinv_d.comp_hasDerivAt h hlin_d⟩
  refine ⟨γ, hγ_h1, fun h hh => ⟨(hγ_props h hh).1, (hγ_props h hh).2.1, (hγ_props h hh).2.2.1⟩, ?_⟩
  -- Now fix target height `v` with `|v - v₀| ≤ 2 d_tile`
  intro v hv
  let F_UV : ℝ → ℝ → ℝ × ℝ := fun h s => matApp U_inv (G (γ h + s • w_Q))
  let L_fn : ℝ → ℝ → ℝ := fun h s => (F_UV h s).1
  let V_fn : ℝ → ℝ → ℝ := fun h s => (F_UV h s).2
  have hin_disk : ∀ h ∈ I_h, ∀ s : ℝ, |s| ≤ 4 * d_tile → norm2 (γ h + s • w_Q - y₀) ≤ R_disk := fun h hh s hs => by
    have hrew : γ h + s • w_Q - y₀ = (γ h - y₀) + s • w_Q := by abel
    rw [hrew]
    calc norm2 ((γ h - y₀) + s • w_Q) ≤ norm2 (γ h - y₀) + norm2 (s • w_Q) := norm2_add_le' _ _
      _ = norm2 (γ h - y₀) + |s| * norm2 w_Q := by rw [norm2_smul_eq']
      _ ≤ R_mid + 4 * d_tile * norm2 w_Q :=
          add_le_add (hγ_props h hh).1 (mul_le_mul_of_nonneg_right hs (norm2_nonneg' _))
      _ ≤ R_disk := by linarith
  have hVs_bds : ∀ h ∈ I_h, ∀ s : ℝ, |s| ≤ 4 * d_tile →
      HasDerivAt (V_fn h) (matApp U_inv (matApp (DG (γ h + s • w_Q)) w_Q)).2 s ∧
      HasDerivAt (L_fn h) (matApp U_inv (matApp (DG (γ h + s • w_Q)) w_Q)).1 s ∧
      3 / 4 ≤ (matApp U_inv (matApp (DG (γ h + s • w_Q)) w_Q)).2 ∧
      (matApp U_inv (matApp (DG (γ h + s • w_Q)) w_Q)).2 ≤ 5 / 4 := fun h hh s hs => by
    have hline : HasDerivAt (fun u : ℝ => γ h + u • w_Q) w_Q s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w_Q).const_add (γ h)
    have hF_d := ((matCLM U_inv).hasFDerivAt.comp (γ h + s • w_Q)
      (hG_fd _ (hin_disk h hh s hs)).1).comp_hasDerivAt s hline
    have hV_d := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hF_d
    have hL_d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hF_d
    have hvel_s := hvel _ (hin_disk h hh s hs)
    have hdiff2 : |(matApp U_inv (matApp (DG (γ h + s • w_Q)) w_Q)).2 - 1| ≤ η := by
      have := norm_snd_le (matApp U_inv (matApp (DG (γ h + s • w_Q)) w_Q) - (0, 1))
      rw [Real.norm_eq_abs] at this; exact this.trans ((norm_le_norm2' _).trans hvel_s)
    exact ⟨hV_d, hL_d, by linarith [(abs_le.mp hdiff2).1], by linarith [(abs_le.mp hdiff2).2]⟩
  -- For each `h ∈ I_h`, `V_fn h` is strictly increasing with derivative ≥ 3/4 on `[-(4 * d_tile), 4 * d_tile]`
  have hV_mono : ∀ h ∈ I_h, ∀ s₁ s₂ : ℝ, -(4 * d_tile) ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 4 * d_tile →
      (3 / 4 : ℝ) * (s₂ - s₁) ≤ V_fn h s₂ - V_fn h s₁ := fun h hh s₁ s₂ h1 h12 h2 => by
    let g : ℝ → ℝ := fun s => V_fn h s - (3 / 4 : ℝ) * s
    have hg_mono : MonotoneOn g (Icc s₁ s₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂) ?_ ?_ ?_
      · exact fun s hs => ((hVs_bds h hh s (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1.sub
          ((hasDerivAt_id' s).const_mul (3 / 4 : ℝ))).continuousAt.continuousWithinAt
      · intro s hs
        have hs' := interior_subset hs
        exact ((hVs_bds h hh s (abs_le.mpr ⟨by linarith [hs'.1], by linarith [hs'.2]⟩)).1.sub
          ((hasDerivAt_id' s).const_mul (3 / 4 : ℝ))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hda : HasDerivAt g ((matApp U_inv (matApp (DG (γ h + s • w_Q)) w_Q)).2 - 3 / 4) s :=
          (hVs_bds h hh s (abs_le.mpr ⟨by linarith [hs'.1], by linarith [hs'.2]⟩)).1.sub
            (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul (3 / 4 : ℝ))
        rw [hda.deriv]
        linarith [(hVs_bds h hh s (abs_le.mpr ⟨by linarith [hs'.1], by linarith [hs'.2]⟩)).2.2.1]
    have := hg_mono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
    dsimp only [g] at this; linarith
  have hV0 : ∀ h ∈ I_h, V_fn h 0 = v₀ := fun h hh => by
    dsimp only [V_fn, F_UV]; rw [zero_smul, add_zero, (hγ_props h hh).2.1, ← matApp_mul', hUU, matApp_one']
  have hex_s : ∀ h ∈ I_h, ∃ s : ℝ, |s| ≤ 4 * d_tile ∧ V_fn h s = v := fun h hh => by
    have hcont : ContinuousOn (V_fn h) (Icc (-(4 * d_tile)) (4 * d_tile)) := fun s hs =>
      (hVs_bds h hh s (abs_le.mpr hs)).1.continuousAt.continuousWithinAt
    have hlo : V_fn h (-(4 * d_tile)) ≤ v := by
      have := hV_mono h hh (-(4 * d_tile)) 0 le_rfl (by linarith) (by linarith)
      rw [hV0 h hh] at this; linarith [(abs_le.mp hv).1]
    have hhi : v ≤ V_fn h (4 * d_tile) := by
      have := hV_mono h hh 0 (4 * d_tile) (by linarith) (by linarith) le_rfl
      rw [hV0 h hh] at this; linarith [(abs_le.mp hv).2]
    obtain ⟨s, hs_in, hs_eq⟩ := intermediate_value_Icc (by linarith : -(4 * d_tile) ≤ 4 * d_tile) hcont ⟨hlo, hhi⟩
    exact ⟨s, abs_le.mpr hs_in, hs_eq⟩
  let s_fn : ℝ → ℝ := fun h => if hh : h ∈ I_h then Classical.choose (hex_s h hh) else 0
  have hs_spec : ∀ h ∈ I_h, |s_fn h| ≤ 4 * d_tile ∧ V_fn h (s_fn h) = v ∧
      ∀ s' : ℝ, |s'| ≤ 4 * d_tile → V_fn h s' = v → s' = s_fn h := fun h hh => by
    have hch := Classical.choose_spec (hex_s h hh)
    have hval : s_fn h = Classical.choose (hex_s h hh) := by
      simp only [s_fn, hh, ↓reduceDIte]
    rw [hval]
    refine ⟨hch.1, hch.2, fun s' hs' hVs' => ?_⟩
    rcases le_total s' (Classical.choose (hex_s h hh)) with hle | hle
    · have := hV_mono h hh s' (Classical.choose (hex_s h hh)) (abs_le.mp hs').1 hle (abs_le.mp hch.1).2
      linarith
    · have := hV_mono h hh (Classical.choose (hex_s h hh)) s' (abs_le.mp hch.1).1 hle (abs_le.mp hs').2
      linarith
  -- Now prove `HasDerivWithinAt` of `s_fn`, `L_fn · (s_fn ·)`, and `Y := γ · + s_fn · • w_Q` on `I_h`!
  have hs_deriv : ∀ h ∈ I_h,
      let y := γ h + s_fn h • w_Q
      let γ' := matApp (adj2 (DG (γ h))) (matApp U (1, 0))
      let col_h := matApp U_inv (matApp (DG y) γ')
      let col_s := matApp U_inv (matApp (DG y) w_Q)
      HasDerivWithinAt s_fn (-col_h.2 / col_s.2) I_h h ∧
      HasDerivWithinAt (fun t => L_fn t (s_fn t))
        ((matApp U_inv (matApp (DG (γ h)) w_Q)).2 / col_s.2) I_h h ∧
      HasDerivWithinAt (fun t => toEucR2 (γ t + s_fn t • w_Q))
        (toEucR2 (matApp (adj2 (DG y)) (matApp U ((matApp U_inv (matApp (DG (γ h)) w_Q)).2 / col_s.2, 0)))) I_h h := fun h hh => by
    intro y γ' col_h col_s
    have hVs_pos : 3 / 4 ≤ col_s.2 := (hVs_bds h hh (s_fn h) (hs_spec h hh).1).2.2.1
    -- Joint Fréchet derivative of `p = (t, u) ↦ F_UV t u` at `(h, s_fn h)`!
    let P_fn : ℝ × ℝ → ℝ × ℝ := fun p => γ p.1 + p.2 • w_Q
    have hP_fd : HasFDerivAt P_fn (matCLM !![γ'.1, w_Q.1; γ'.2, w_Q.2]) (h, s_fn h) := by
      have h1 := (hγ_props h hh).2.2.2.hasFDerivAt.comp (h, s_fn h) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have h2 := ((hasDerivAt_id' (s_fn h)).smul_const w_Q).hasFDerivAt.comp (h, s_fn h)
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hsum : HasFDerivAt P_fn _ (h, s_fn h) := h1.add h2
      convert hsum using 1
      apply ContinuousLinearMap.ext; intro q; apply Prod.ext <;>
        simp [γ', matCLM, matApp, ContinuousLinearMap.toSpanSingleton_apply] <;> ring
    have hF_fd : HasFDerivAt (fun p : ℝ × ℝ => F_UV p.1 p.2)
        (matCLM !![col_h.1, col_s.1; col_h.2, col_s.2]) (h, s_fn h) := by
      have hc := ((matCLM U_inv).hasFDerivAt.comp y (hG_fd y (hin_disk h hh (s_fn h) (hs_spec h hh).1)).1).comp
        (h, s_fn h) hP_fd
      change HasFDerivAt (fun p : ℝ × ℝ => F_UV p.1 p.2) _ (h, s_fn h) at hc
      convert hc using 1
      apply ContinuousLinearMap.ext; intro q; apply Prod.ext <;>
        simp [col_h, col_s, matCLM, matApp] <;> ring
    have hV_fd : HasFDerivAt (fun p : ℝ × ℝ => V_fn p.1 p.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (matCLM !![col_h.1, col_s.1; col_h.2, col_s.2])) (h, s_fn h) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (h, s_fn h) hF_fd
    -- Big-O / Lipschitz bound `|s_fn t - s_fn h| = O(|t - h|)` within `I_h`!
    have hVh_d : HasDerivAt (fun t => V_fn t (s_fn h)) col_h.2 h := by
      have hc := hV_fd.comp_hasDerivAt h ((hasDerivAt_id' h).prodMk (hasDerivAt_const h (s_fn h)))
      have hev : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (matCLM !![col_h.1, col_s.1; col_h.2, col_s.2])) (1, 0) = col_h.2 := by
        simp [matCLM, matApp]
      rwa [hev] at hc
    have hVh_bigO : (fun t => V_fn t (s_fn h) - V_fn h (s_fn h)) =O[𝓝 h] (fun t => t - h) := by
      have h1 := hVh_d.isLittleO.isBigO
      have h2 : (fun t => (t - h) • col_h.2) =O[𝓝 h] (fun t => t - h) :=
        Asymptotics.IsBigO.of_bound |col_h.2| (Eventually.of_forall fun t => by
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm])
      have hadd := h1.add h2
      simpa only [sub_add_cancel] using hadd
    have hs_bigO : (fun t => s_fn t - s_fn h) =O[𝓝[I_h] h] (fun t => t - h) := by
      obtain ⟨C, hC⟩ := hVh_bigO.bound
      refine Asymptotics.IsBigO.of_bound ((4 / 3 : ℝ) * max C 0) ?_
      filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with t ht htI
      have hmono_diff : (3 / 4 : ℝ) * |s_fn t - s_fn h| ≤ |V_fn t (s_fn h) - V_fn h (s_fn h)| := by
        have hVt := (hs_spec t htI).2.1; have hVh := (hs_spec h hh).2.1
        rcases le_total (s_fn t) (s_fn h) with hle | hle
        · have hm := hV_mono t htI (s_fn t) (s_fn h) (abs_le.mp (hs_spec t htI).1).1 hle (abs_le.mp (hs_spec h hh).1).2
          rw [hVt] at hm; rw [abs_of_nonpos (by linarith)]
          have : 0 ≤ V_fn t (s_fn h) - v := by linarith
          rw [hVh, abs_of_nonneg this]; linarith
        · have hm := hV_mono t htI (s_fn h) (s_fn t) (abs_le.mp (hs_spec h hh).1).1 hle (abs_le.mp (hs_spec t htI).1).2
          rw [hVt] at hm; rw [abs_of_nonneg (by linarith)]
          have : V_fn t (s_fn h) - v ≤ 0 := by linarith
          rw [hVh, abs_of_nonpos this]; linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at ht ⊢
      have hC_le : C * |t - h| ≤ max C 0 * |t - h| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      linarith
    have hpair_bigO : (fun t => (t, s_fn t) - (h, s_fn h)) =O[𝓝[I_h] h] (fun t => t - h) := by
      obtain ⟨C, hC⟩ := hs_bigO.bound
      refine Asymptotics.IsBigO.of_bound (max 1 (max C 0)) ?_
      filter_upwards [hC] with t ht
      rw [Prod.norm_def]; refine max_le ?_ ?_
      · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
      · exact ht.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
    have hpair_tendsto : Tendsto (fun t => (t, s_fn t)) (𝓝[I_h] h) (𝓝 (h, s_fn h)) := by
      have h1 : Tendsto (fun t => (t, s_fn t) - (h, s_fn h)) (𝓝[I_h] h) (𝓝 0) :=
        hpair_bigO.trans_tendsto (by
          have : Tendsto (fun t => t - h) (𝓝[I_h] h) (𝓝 (h - h)) :=
            (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa only [sub_self] using this)
      have h2 := h1.add (tendsto_const_nhds (x := (h, s_fn h)))
      simpa only [sub_add_cancel, zero_add] using h2
    -- Plug `(t, s_fn t)` into `hV_fd.isLittleO` to get `HasDerivWithinAt s_fn (-col_h.2 / col_s.2) I_h h`!
    have hV_o : (fun t => (t - h) * col_h.2 + (s_fn t - s_fn h) * col_s.2) =o[𝓝[I_h] h] (fun t => t - h) := by
      have ho := (hV_fd.isLittleO.comp_tendsto hpair_tendsto).trans_isBigO hpair_bigO
      refine ho.neg_left.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with t htI
      change -((V_fn t (s_fn t) - V_fn h (s_fn h)) -
        ((matApp !![col_h.1, col_s.1; col_h.2, col_s.2] (t - h, s_fn t - s_fn h)).2)) = _
      rw [(hs_spec t htI).2.1, (hs_spec h hh).2.1, sub_self, zero_sub, neg_neg]
      simp [matApp]; ring
    have hs_d : HasDerivWithinAt s_fn (-col_h.2 / col_s.2) I_h h := by
      rw [hasDerivWithinAt_iff_isLittleO]
      have hsc := hV_o.const_mul_left (col_s.2)⁻¹
      refine hsc.congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
      have hne : col_s.2 ≠ 0 := by linarith
      simp only [smul_eq_mul]; field_simp [hne]; ring
    -- Chain rule for `t ↦ F_UV t (s_fn t)` and `t ↦ toEucR2 (γ t + s_fn t • w_Q)`!
    have hpair_d : HasDerivWithinAt (fun t => (t, s_fn t)) (1, -col_h.2 / col_s.2) I_h h :=
      (hasDerivWithinAt_id h I_h).prodMk hs_d
    have hF_comp := hF_fd.comp_hasDerivWithinAt h hpair_d
    have hL_d : HasDerivWithinAt (fun t => L_fn t (s_fn t)) (col_h.1 + (-col_h.2 / col_s.2) * col_s.1) I_h h := by
      have hc := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt h hF_comp
      have hev : (ContinuousLinearMap.fst ℝ ℝ ℝ) (matCLM !![col_h.1, col_s.1; col_h.2, col_s.2] (1, -col_h.2 / col_s.2)) =
          col_h.1 + (-col_h.2 / col_s.2) * col_s.1 := by simp [matCLM, matApp]; ring
      rwa [hev] at hc
    -- Determinant-1 identity: `col_h.1 * col_s.2 - col_h.2 * col_s.1 = (U_inv (DG (γ h) w_Q)).2`!
    have hdet_id : col_h.1 * col_s.2 - col_h.2 * col_s.1 = (matApp U_inv (matApp (DG (γ h)) w_Q)).2 := by
      have h1 : det2 col_h col_s = U_inv.det * det2 γ' w_Q := by
        dsimp only [col_h, col_s]
        rw [det2_matApp U_inv, det2_matApp (DG y), (hG_fd y (hin_disk h hh (s_fn h) (hs_spec h hh).1)).2.1, one_mul]
      have h2 : det2 (matApp U_inv (matApp (DG (γ h)) γ')) (matApp U_inv (matApp (DG (γ h)) w_Q)) =
          U_inv.det * det2 γ' w_Q := by
        have hγ_disk : norm2 (γ h - y₀) ≤ R_disk := by
          have : 0 ≤ 4 * d_tile * norm2 w_Q := mul_nonneg (mul_nonneg (by norm_num) hd.le) (norm2_nonneg' _)
          linarith [(hγ_props h hh).1]
        rw [det2_matApp U_inv, det2_matApp (DG (γ h)), (hG_fd (γ h) hγ_disk).2.1, one_mul]
      have h3 : matApp U_inv (matApp (DG (γ h)) γ') = (1, 0) := by
        have hγ_disk : norm2 (γ h - y₀) ≤ R_disk := by
          have : 0 ≤ 4 * d_tile * norm2 w_Q := mul_nonneg (mul_nonneg (by norm_num) hd.le) (norm2_nonneg' _)
          linarith [(hγ_props h hh).1]
        dsimp only [γ']
        rw [← matApp_mul' (DG (γ h)) (adj2 (DG (γ h))), self_mul_adj2 (hG_fd (γ h) hγ_disk).2.1, matApp_one',
          ← matApp_mul' U_inv U, hUU, matApp_one']
      rw [h3] at h2
      have h4 : det2 ((1 : ℝ), (0 : ℝ)) (matApp U_inv (matApp (DG (γ h)) w_Q)) =
          (matApp U_inv (matApp (DG (γ h)) w_Q)).2 := by simp [det2]
      rw [h4] at h2
      calc col_h.1 * col_s.2 - col_h.2 * col_s.1 = det2 col_h col_s := rfl
        _ = U_inv.det * det2 γ' w_Q := h1
        _ = (matApp U_inv (matApp (DG (γ h)) w_Q)).2 := h2.symm
    have hL_val : col_h.1 + (-col_h.2 / col_s.2) * col_s.1 =
        (matApp U_inv (matApp (DG (γ h)) w_Q)).2 / col_s.2 := by
      have hne : col_s.2 ≠ 0 := by linarith
      rw [← hdet_id]; field_simp [hne]; ring
    rw [hL_val] at hL_d
    -- Derivative of `Y t = γ t + s_fn t • w_Q` in `EuclideanSpace ℝ (Fin 2)`!
    have hY_d : HasDerivWithinAt (fun t => γ t + s_fn t • w_Q)
        (matApp (adj2 (DG y)) (matApp U ((matApp U_inv (matApp (DG (γ h)) w_Q)).2 / col_s.2, 0))) I_h h := by
      have hc := hP_fd.comp_hasDerivWithinAt h hpair_d
      have hvec_eq : matCLM !![γ'.1, w_Q.1; γ'.2, w_Q.2] (1, -col_h.2 / col_s.2) =
          matApp (adj2 (DG y)) (matApp U ((matApp U_inv (matApp (DG (γ h)) w_Q)).2 / col_s.2, 0)) := by
        have hlin0 : matCLM !![γ'.1, w_Q.1; γ'.2, w_Q.2] (1, -col_h.2 / col_s.2) =
            (1 : ℝ) • γ' + (-col_h.2 / col_s.2) • w_Q := by
          apply Prod.ext <;> simp [matCLM, matApp] <;> ring
        rw [hlin0]
        have hDG_apply : matApp U_inv (matApp (DG y) ((1 : ℝ) • γ' + (-col_h.2 / col_s.2) • w_Q)) =
            ((matApp U_inv (matApp (DG (γ h)) w_Q)).2 / col_s.2, 0) := by
          have hlin : matApp U_inv (matApp (DG y) ((1 : ℝ) • γ' + (-col_h.2 / col_s.2) • w_Q)) =
              col_h + (-col_h.2 / col_s.2) • col_s := by
            dsimp only [col_h, col_s]
            ext <;> simp [matApp] <;> ring
          rw [hlin]
          have hne : col_s.2 ≠ 0 := by linarith
          apply Prod.ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; exact hL_val
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [hne]; ring
        have h1 := congrArg (fun z => matApp (adj2 (DG y)) (matApp U z)) hDG_apply
        rw [← matApp_mul' U U_inv, hUU', matApp_one', ← matApp_mul' (adj2 (DG y)) (DG y),
          adj2_mul_self (hG_fd y (hin_disk h hh (s_fn h) (hs_spec h hh).1)).2.1, matApp_one'] at h1
        exact h1
      rwa [hvec_eq] at hc
    exact ⟨hs_d, hL_d, toEucR2.hasFDerivAt.comp_hasDerivWithinAt h hY_d⟩
  -- Apply MVT on `I_h` to `t ↦ L_fn t (s_fn t)` and `t ↦ toEucR2 (γ t + s_fn t • w_Q)`!
  have hh1_in : h₁ ∈ I_h := ⟨min_le_left _ _, le_max_left _ _⟩
  have hh2_in : h₂ ∈ I_h := ⟨min_le_right _ _, le_max_right _ _⟩
  have hspeed_bd : ∀ h ∈ I_h,
      |(matApp U_inv (matApp (DG (γ h)) w_Q)).2 /
        (matApp U_inv (matApp (DG (γ h + s_fn h • w_Q)) w_Q)).2| ≤ 2 := fun h hh => by
    have h0 := hVs_bds h hh 0 (by simp; linarith)
    have hs := hVs_bds h hh (s_fn h) (hs_spec h hh).1
    rw [zero_smul, add_zero] at h0
    rw [abs_div, abs_of_pos (by linarith [h0.2.2.1]), abs_of_pos (by linarith [hs.2.2.1]),
      div_le_iff₀ (by linarith [hs.2.2.1])]
    linarith [h0.2.2.2, hs.2.2.1]
  have hL_mvt : |L_fn h₂ (s_fn h₂) - L_fn h₁ (s_fn h₁)| ≤ 2 * |h₂ - h₁| := by
    by_cases h12 : h₁ = h₂
    · subst h12; simp
    · have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => L_fn t (s_fn t))
        (f' := fun t => (matApp U_inv (matApp (DG (γ t)) w_Q)).2 /
          (matApp U_inv (matApp (DG (γ t + s_fn t • w_Q)) w_Q)).2)
        (s := I_h) (C := 2)
        (fun h hh => (hs_deriv h hh).2.1)
        (fun h hh => by rw [Real.norm_eq_abs]; exact hspeed_bd h hh)
        (convex_Icc _ _) hh1_in hh2_in
      simpa only [Real.norm_eq_abs] using hm
  have hY_mvt : norm2 ((γ h₂ + s_fn h₂ • w_Q) - (γ h₁ + s_fn h₁ • w_Q)) ≤
      2 * K_inv * U_norm * |h₂ - h₁| := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => toEucR2 (γ t + s_fn t • w_Q))
      (f' := fun t => toEucR2 (matApp (adj2 (DG (γ t + s_fn t • w_Q)))
        (matApp U ((matApp U_inv (matApp (DG (γ t)) w_Q)).2 /
          (matApp U_inv (matApp (DG (γ t + s_fn t • w_Q)) w_Q)).2, 0))))
      (s := I_h) (C := 2 * K_inv * U_norm)
      (fun h hh => (hs_deriv h hh).2.2)
      (fun h hh => by
        rw [norm_toEucR2]
        let y := γ h + s_fn h • w_Q
        let spd := (matApp U_inv (matApp (DG (γ h)) w_Q)).2 / (matApp U_inv (matApp (DG y) w_Q)).2
        have hDG_bd : eucOpNorm (adj2 (DG y)) ≤ K_inv :=
          (eucOpNorm_adj2_eq _).le.trans (hG_fd y (hin_disk h hh (s_fn h) (hs_spec h hh).1)).2.2
        have hspd_n : norm2 (spd, 0) = |spd| := by unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]
        calc norm2 (matApp (adj2 (DG y)) (matApp U (spd, 0)))
            ≤ eucOpNorm (adj2 (DG y)) * norm2 (matApp U (spd, 0)) := norm2_matApp_le_eucOpNorm _ _
          _ ≤ K_inv * (eucOpNorm U * norm2 (spd, 0)) :=
              mul_le_mul hDG_bd (norm2_matApp_le_eucOpNorm _ _) (norm2_nonneg' _) hK.le
          _ ≤ K_inv * (U_norm * 2) := by
              rw [hspd_n]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hU_bd (hspeed_bd h hh) (abs_nonneg _) hUn.le) hK.le
          _ = 2 * K_inv * U_norm := by ring)
      (convex_Icc _ _) hh1_in hh2_in
    rw [← map_sub, norm_toEucR2, Real.norm_eq_abs] at hm
    exact hm
  exact ⟨s_fn, hs_spec, hL_mvt, hY_mvt⟩

end

end SmallParameterStandardMap.TwoPeak.R18
