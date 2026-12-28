module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

/-! # `R18` Step 2: Explicit `2 × 2` SVD & Projective Angle Algebra (`R18` L77–82) -/

namespace SmallParameterStandardMap.TwoPeak.R18

open scoped Matrix

/-- Euclidean operator norm of a real `2 × 2` matrix (definitionally `SmallParameterStandardMap.eucOpNorm`). -/
noncomputable def sl2OpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- Signed determinant `[u, v] = u₁ v₂ - u₂ v₁` on `ℝ × ℝ` (definitionally `SmallParameterStandardMap.det2`). -/
def sl2Det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Euclidean norm squared `u₁² + u₂²` on `ℝ × ℝ` (definitionally `SmallParameterStandardMap.normSq2`). -/
def sl2NormSq2 (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- Euclidean norm `√(u₁² + u₂²)` on `ℝ × ℝ` (definitionally `SmallParameterStandardMap.norm2`). -/
noncomputable def sl2Norm2 (u : ℝ × ℝ) : ℝ := Real.sqrt (sl2NormSq2 u)

/-- Standard dot product `u₁ v₁ + u₂ v₂` on `ℝ × ℝ`. -/
def sl2Inner2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Quarter-turn rotation `u^⊥ = (-u₂, u₁)` (definitionally `SmallParameterStandardMap.rot90`). -/
def sl2Ortho (u : ℝ × ℝ) : ℝ × ℝ := (-u.2, u.1)

/-- Action of a `2 × 2` real matrix on `ℝ × ℝ` (definitionally `SmallParameterStandardMap.matApp`). -/
def sl2MatApp (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

/-- Isometric identification `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toEuc2 (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v.1, v.2]

lemma sl2NormSq2_nonneg (u : ℝ × ℝ) : 0 ≤ sl2NormSq2 u := by
  dsimp only [sl2NormSq2]; positivity

lemma sl2Norm2_nonneg (u : ℝ × ℝ) : 0 ≤ sl2Norm2 u := Real.sqrt_nonneg _

lemma sl2Norm2_sq (u : ℝ × ℝ) : (sl2Norm2 u) ^ 2 = sl2NormSq2 u :=
  Real.sq_sqrt (sl2NormSq2_nonneg u)

lemma sl2NormSq2_sub_le (u w : ℝ × ℝ) :
    sl2Norm2 (u - w) ≤ sl2Norm2 u + sl2Norm2 w := by
  have h1 : ‖toEuc2 u‖ = sl2Norm2 u := by
    rw [EuclideanSpace.norm_eq]; simp [toEuc2, sl2Norm2, sl2NormSq2, Fin.sum_univ_two]
  have h2 : ‖toEuc2 w‖ = sl2Norm2 w := by
    rw [EuclideanSpace.norm_eq]; simp [toEuc2, sl2Norm2, sl2NormSq2, Fin.sum_univ_two]
  have h3 : ‖toEuc2 (u - w)‖ = sl2Norm2 (u - w) := by
    rw [EuclideanSpace.norm_eq]; simp [toEuc2, sl2Norm2, sl2NormSq2, Fin.sum_univ_two]
  have hsub : toEuc2 (u - w) = toEuc2 u - toEuc2 w := by
    ext i; fin_cases i <;> rfl
  rw [← h1, ← h2, ← h3, hsub]
  exact norm_sub_le _ _

lemma norm_toEuc2 (v : ℝ × ℝ) : ‖toEuc2 v‖ = sl2Norm2 v := by
  rw [EuclideanSpace.norm_eq]; simp [toEuc2, sl2Norm2, sl2NormSq2, Fin.sum_univ_two]

lemma fromEuc2_norm (w : EuclideanSpace ℝ (Fin 2)) :
    sl2Norm2 (w 0, w 1) = ‖w‖ := by
  rw [EuclideanSpace.norm_eq]; simp [sl2Norm2, sl2NormSq2, Fin.sum_univ_two]

lemma toEuc2_of_pair (w : EuclideanSpace ℝ (Fin 2)) : toEuc2 (w 0, w 1) = w := by
  ext i; fin_cases i <;> rfl

lemma toEuclideanLin_toEuc2 (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    Matrix.toEuclideanLin M (toEuc2 v) = toEuc2 (sl2MatApp M v) := by
  ext i; fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two, toEuc2, sl2MatApp]

lemma sl2OpNorm_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ sl2OpNorm M := norm_nonneg _

lemma continuous_sl2OpNorm : Continuous sl2OpNorm := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  exact continuous_norm.comp L.continuous_of_finiteDimensional

lemma measurable_sl2OpNorm : Measurable sl2OpNorm := continuous_sl2OpNorm.measurable

lemma sl2Norm2_matApp_le (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    sl2Norm2 (sl2MatApp M v) ≤ sl2OpNorm M * sl2Norm2 v := by
  have h : ‖Matrix.toEuclideanLin M (toEuc2 v)‖ ≤ sl2OpNorm M * ‖toEuc2 v‖ :=
    ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) (toEuc2 v)
  rwa [toEuclideanLin_toEuc2, norm_toEuc2, norm_toEuc2] at h

lemma sl2OpNorm_le_of_bound {M : Matrix (Fin 2) (Fin 2) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : ℝ × ℝ, sl2Norm2 (sl2MatApp M v) ≤ C * sl2Norm2 v) :
    sl2OpNorm M ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun w => ?_
  have hw := h (w 0, w 1)
  rwa [fromEuc2_norm, ← norm_toEuc2, ← toEuclideanLin_toEuc2, toEuc2_of_pair] at hw

lemma sl2MatApp_one (v : ℝ × ℝ) : sl2MatApp 1 v = v := by
  ext <;> simp [sl2MatApp]

lemma sl2MatApp_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    sl2MatApp (A * B) v = sl2MatApp A (sl2MatApp B v) := by
  ext <;> simp [sl2MatApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma sl2OpNorm_one : sl2OpNorm 1 = 1 := by
  apply le_antisymm
  · refine sl2OpNorm_le_of_bound zero_le_one fun v => ?_
    rw [sl2MatApp_one, one_mul]
  · have h := sl2Norm2_matApp_le 1 (1, 0)
    have h10 : sl2Norm2 (1, 0) = 1 := by simp [sl2Norm2, sl2NormSq2]
    rw [sl2MatApp_one, h10, mul_one] at h; exact h

lemma sl2OpNorm_mul_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2OpNorm (A * B) ≤ sl2OpNorm A * sl2OpNorm B := by
  refine sl2OpNorm_le_of_bound (mul_nonneg (sl2OpNorm_nonneg A) (sl2OpNorm_nonneg B)) fun v => ?_
  rw [sl2MatApp_mul, mul_assoc]
  exact (sl2Norm2_matApp_le A _).trans
    (mul_le_mul_of_nonneg_left (sl2Norm2_matApp_le B v) (sl2OpNorm_nonneg A))

lemma sl2Det2_matApp (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    sl2Det2 (sl2MatApp M u) (sl2MatApp M v) = M.det * sl2Det2 u v := by
  rw [Matrix.det_fin_two]; dsimp only [sl2Det2, sl2MatApp]; ring

lemma sl2Lagrange (u v : ℝ × ℝ) :
    (sl2Inner2 u v) ^ 2 + (sl2Det2 u v) ^ 2 = sl2NormSq2 u * sl2NormSq2 v := by
  dsimp only [sl2Inner2, sl2Det2, sl2NormSq2]; ring

lemma sl2Mat_mul_inv {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  exact ⟨Matrix.mul_nonsing_inv M hu, Matrix.nonsing_inv_mul M hu⟩

lemma sl2OpNorm_pos_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) :
    0 < sl2OpNorm M := by
  have h1 : (1 : ℝ) ≤ sl2OpNorm M * sl2OpNorm M⁻¹ := by
    simpa only [(sl2Mat_mul_inv hM).1, sl2OpNorm_one] using sl2OpNorm_mul_le M M⁻¹
  exact lt_of_le_of_ne (sl2OpNorm_nonneg M) fun h0 => by linarith [h0 ▸ h1]

/-- Explicit measurable unit least-stretched direction of `M` in the canonical half-circle
`{v | v₂ > 0 ∨ (v₂ = 0 ∧ v₁ > 0)}`. -/
noncomputable def minStretchDir (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ :=
  let a := M 0 0 ^ 2 + M 1 0 ^ 2
  let d := M 0 1 ^ 2 + M 1 1 ^ 2
  let b := M 0 0 * M 0 1 + M 1 0 * M 1 1
  let disc := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  if b = 0 ∧ a ≤ d then
    (1, 0)
  else
    let wx := -2 * b
    let wy := a - d + disc
    let r := Real.sqrt (wx ^ 2 + wy ^ 2)
    (wx / r, wy / r)

lemma measurable_minStretchDir : Measurable minStretchDir := by
  have hm_entry : ∀ i j : Fin 2, Measurable fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j :=
    fun i j => (by fun_prop : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j).measurable
  let fa (M : Matrix (Fin 2) (Fin 2) ℝ) := M 0 0 ^ 2 + M 1 0 ^ 2
  let fd (M : Matrix (Fin 2) (Fin 2) ℝ) := M 0 1 ^ 2 + M 1 1 ^ 2
  let fb (M : Matrix (Fin 2) (Fin 2) ℝ) := M 0 0 * M 0 1 + M 1 0 * M 1 1
  let fdisc (M : Matrix (Fin 2) (Fin 2) ℝ) := Real.sqrt ((fa M - fd M) ^ 2 + 4 * fb M ^ 2)
  let fwx (M : Matrix (Fin 2) (Fin 2) ℝ) := -2 * fb M
  let fwy (M : Matrix (Fin 2) (Fin 2) ℝ) := fa M - fd M + fdisc M
  have ha : Measurable fa := ((hm_entry 0 0).pow_const 2).add ((hm_entry 1 0).pow_const 2)
  have hd : Measurable fd := ((hm_entry 0 1).pow_const 2).add ((hm_entry 1 1).pow_const 2)
  have hb : Measurable fb :=
    ((hm_entry 0 0).mul (hm_entry 0 1)).add ((hm_entry 1 0).mul (hm_entry 1 1))
  have hdisc : Measurable fdisc :=
    Real.continuous_sqrt.measurable.comp (((ha.sub hd).pow_const 2).add ((hb.pow_const 2).const_mul 4))
  have hwx : Measurable fwx := hb.const_mul (-2)
  have hwy : Measurable fwy := (ha.sub hd).add hdisc
  have hr : Measurable fun M => Real.sqrt (fwx M ^ 2 + fwy M ^ 2) :=
    Real.continuous_sqrt.measurable.comp ((hwx.pow_const 2).add (hwy.pow_const 2))
  have hcond : MeasurableSet {M : Matrix (Fin 2) (Fin 2) ℝ | fb M = 0 ∧ fa M ≤ fd M} :=
    (measurableSet_eq_fun hb measurable_const).inter (measurableSet_le ha hd)
  exact Measurable.ite hcond measurable_const ((hwx.div hr).prodMk (hwy.div hr))

private lemma wy_pos_of_not_branch {a d b : ℝ} (h : ¬ (b = 0 ∧ a ≤ d)) :
    0 < a - d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) := by
  by_cases hb : b = 0
  · have hda : d < a := lt_of_not_ge fun had => h ⟨hb, had⟩
    rw [hb, zero_pow (by norm_num), mul_zero, add_zero, Real.sqrt_sq (by linarith : 0 ≤ a - d)]
    linarith
  · have hb2 : 0 < 4 * b ^ 2 := by positivity
    have hlt : d - a < Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) := by
      by_cases hda : d - a ≤ 0
      · exact lt_of_le_of_lt hda (Real.sqrt_pos.mpr (by positivity))
      · push Not at hda
        rw [← Real.sqrt_sq hda.le]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    linarith

lemma sl2NormSq2_minStretchDir (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2NormSq2 (minStretchDir M) = 1 := by
  dsimp only [minStretchDir]
  split_ifs with h
  · simp [sl2NormSq2]
  · have hwy : 0 < (M 0 0 ^ 2 + M 1 0 ^ 2) - (M 0 1 ^ 2 + M 1 1 ^ 2) +
        Real.sqrt (((M 0 0 ^ 2 + M 1 0 ^ 2) - (M 0 1 ^ 2 + M 1 1 ^ 2)) ^ 2 +
          4 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) ^ 2) := wy_pos_of_not_branch h
    set wx := -2 * (M 0 0 * M 0 1 + M 1 0 * M 1 1)
    set wy := (M 0 0 ^ 2 + M 1 0 ^ 2) - (M 0 1 ^ 2 + M 1 1 ^ 2) +
      Real.sqrt (((M 0 0 ^ 2 + M 1 0 ^ 2) - (M 0 1 ^ 2 + M 1 1 ^ 2)) ^ 2 +
        4 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) ^ 2)
    have hr2_pos : 0 < wx ^ 2 + wy ^ 2 := by positivity
    dsimp only [sl2NormSq2]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hr2_pos.le, div_self hr2_pos.ne']

lemma sl2Norm2_minStretchDir (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2Norm2 (minStretchDir M) = 1 := by
  simp [sl2Norm2, sl2NormSq2_minStretchDir]

/-- Core spectral decomposition of `Mᵀ * M` along `(minStretchDir M, sl2Ortho (minStretchDir M))`. -/
private lemma svd_gram_decomp (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let a := M 0 0 ^ 2 + M 1 0 ^ 2
    let d := M 0 1 ^ 2 + M 1 1 ^ 2
    let b := M 0 0 * M 0 1 + M 1 0 * M 1 1
    let disc := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
    let v := minStretchDir M
    sl2NormSq2 (sl2MatApp M v) = (a + d - disc) / 2 ∧
    sl2NormSq2 (sl2MatApp M (sl2Ortho v)) = (a + d + disc) / 2 ∧
    sl2Inner2 (sl2MatApp M v) (sl2MatApp M (sl2Ortho v)) = 0 := by
  set a := M 0 0 ^ 2 + M 1 0 ^ 2
  set d := M 0 1 ^ 2 + M 1 1 ^ 2
  set b := M 0 0 * M 0 1 + M 1 0 * M 1 1
  set disc := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hdisc_sq : disc ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hquad : ∀ x y : ℝ, sl2NormSq2 (sl2MatApp M (x, y)) = a * x ^ 2 + 2 * b * x * y + d * y ^ 2 :=
    fun x y => by dsimp only [sl2NormSq2, sl2MatApp, a, d, b]; ring
  have hbilin : ∀ x₁ y₁ x₂ y₂ : ℝ, sl2Inner2 (sl2MatApp M (x₁, y₁)) (sl2MatApp M (x₂, y₂)) =
      a * x₁ * x₂ + b * (x₁ * y₂ + y₁ * x₂) + d * y₁ * y₂ :=
    fun x₁ y₁ x₂ y₂ => by dsimp only [sl2Inner2, sl2MatApp, a, d, b]; ring
  change sl2NormSq2 (sl2MatApp M (minStretchDir M)) = (a + d - disc) / 2 ∧
    sl2NormSq2 (sl2MatApp M (sl2Ortho (minStretchDir M))) = (a + d + disc) / 2 ∧
    sl2Inner2 (sl2MatApp M (minStretchDir M)) (sl2MatApp M (sl2Ortho (minStretchDir M))) = 0
  unfold minStretchDir
  change sl2NormSq2 (sl2MatApp M (if b = 0 ∧ a ≤ d then (1, 0) else
      (-2 * b / Real.sqrt ((-2 * b) ^ 2 + (a - d + disc) ^ 2),
       (a - d + disc) / Real.sqrt ((-2 * b) ^ 2 + (a - d + disc) ^ 2)))) = (a + d - disc) / 2 ∧
    sl2NormSq2 (sl2MatApp M (sl2Ortho (if b = 0 ∧ a ≤ d then (1, 0) else
      (-2 * b / Real.sqrt ((-2 * b) ^ 2 + (a - d + disc) ^ 2),
       (a - d + disc) / Real.sqrt ((-2 * b) ^ 2 + (a - d + disc) ^ 2))))) = (a + d + disc) / 2 ∧
    sl2Inner2 (sl2MatApp M (if b = 0 ∧ a ≤ d then (1, 0) else
      (-2 * b / Real.sqrt ((-2 * b) ^ 2 + (a - d + disc) ^ 2),
       (a - d + disc) / Real.sqrt ((-2 * b) ^ 2 + (a - d + disc) ^ 2))))
      (sl2MatApp M (sl2Ortho (if b = 0 ∧ a ≤ d then (1, 0) else
      (-2 * b / Real.sqrt ((-2 * b) ^ 2 + (a - d + disc) ^ 2),
       (a - d + disc) / Real.sqrt ((-2 * b) ^ 2 + (a - d + disc) ^ 2))))) = 0
  split_ifs with h
  · obtain ⟨hb0, had⟩ := h
    have hdisc0 : disc = d - a := by
      have hsq : (a - d) ^ 2 + 4 * b ^ 2 = (d - a) ^ 2 := by rw [hb0]; ring
      dsimp only [disc]; rw [hsq, Real.sqrt_sq (by linarith)]
    dsimp only [sl2Ortho]
    rw [hquad 1 0, hquad (-0) 1, hbilin 1 0 (-0) 1, hdisc0, hb0]
    refine ⟨by ring, by ring, by ring⟩
  · have hwy : 0 < a - d + disc := wy_pos_of_not_branch h
    set wx := -2 * b
    set wy := a - d + disc
    set r := Real.sqrt (wx ^ 2 + wy ^ 2)
    have hr2_pos : 0 < wx ^ 2 + wy ^ 2 := by positivity
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr2_pos).ne'
    have hr2 : r ^ 2 = 2 * disc * wy := by
      rw [Real.sq_sqrt hr2_pos.le]
      dsimp only [wx, wy]; linear_combination -hdisc_sq
    dsimp only [sl2Ortho]
    rw [hquad (wx / r) (wy / r), hquad (-(wy / r)) (wx / r),
      hbilin (wx / r) (wy / r) (-(wy / r)) (wx / r)]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hr_ne]
      rw [hr2]; dsimp only [wx, wy]; linear_combination 2 * (disc - d) * hdisc_sq
    · field_simp [hr_ne]
      rw [hr2]; dsimp only [wx, wy]; linear_combination -2 * (a + disc) * hdisc_sq
    · field_simp [hr_ne]
      dsimp only [wx, wy]; linear_combination -b * hdisc_sq

/-- Exact Pythagorean expansion along `(minStretchDir M, sl2Ortho (minStretchDir M))` for any `M`
and any vector `u : ℝ × ℝ`. -/
lemma sl2NormSq2_matApp_decomp (M : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    let a := M 0 0 ^ 2 + M 1 0 ^ 2
    let d := M 0 1 ^ 2 + M 1 1 ^ 2
    let b := M 0 0 * M 0 1 + M 1 0 * M 1 1
    let disc := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
    let v := minStretchDir M
    sl2NormSq2 (sl2MatApp M u) =
      (sl2Inner2 v u) ^ 2 * ((a + d - disc) / 2) +
      (sl2Det2 v u) ^ 2 * ((a + d + disc) / 2) := by
  obtain ⟨h1, h2, h3⟩ := svd_gram_decomp M
  set v := minStretchDir M
  have hv1 : v.1 ^ 2 + v.2 ^ 2 = 1 := sl2NormSq2_minStretchDir M
  set c₁ := sl2Inner2 v u
  set c₂ := sl2Det2 v u
  have hu_eq : u = (c₁ * v.1 - c₂ * v.2, c₁ * v.2 + c₂ * v.1) := by
    ext <;> dsimp only [c₁, c₂, sl2Inner2, sl2Det2]
    · linear_combination -u.1 * hv1
    · linear_combination -u.2 * hv1
  have hlin : sl2MatApp M u =
      (c₁ * (sl2MatApp M v).1 + c₂ * (sl2MatApp M (sl2Ortho v)).1,
       c₁ * (sl2MatApp M v).2 + c₂ * (sl2MatApp M (sl2Ortho v)).2) := by
    conv_lhs => rw [hu_eq]
    ext <;> dsimp only [sl2MatApp, sl2Ortho] <;> ring
  have hexp : sl2NormSq2 (sl2MatApp M u) =
      c₁ ^ 2 * sl2NormSq2 (sl2MatApp M v) +
      2 * c₁ * c₂ * sl2Inner2 (sl2MatApp M v) (sl2MatApp M (sl2Ortho v)) +
      c₂ ^ 2 * sl2NormSq2 (sl2MatApp M (sl2Ortho v)) := by
    rw [hlin]; dsimp only [sl2NormSq2, sl2Inner2]; ring
  rw [hexp, h1, h2, h3]; ring

/-- Operator norm squared of any `2 × 2` real matrix equals the top eigenvalue of `Mᵀ * M`. -/
lemma sl2OpNorm_sq_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (sl2OpNorm M) ^ 2 =
      ((M 0 0 ^ 2 + M 1 0 ^ 2) + (M 0 1 ^ 2 + M 1 1 ^ 2) +
        Real.sqrt (((M 0 0 ^ 2 + M 1 0 ^ 2) - (M 0 1 ^ 2 + M 1 1 ^ 2)) ^ 2 +
          4 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) ^ 2)) / 2 := by
  set a := M 0 0 ^ 2 + M 1 0 ^ 2
  set d := M 0 1 ^ 2 + M 1 1 ^ 2
  set b := M 0 0 * M 0 1 + M 1 0 * M 1 1
  set disc := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  set lamMax := (a + d + disc) / 2
  have ha : 0 ≤ a := by positivity
  have hd : 0 ≤ d := by positivity
  have hdisc_nn : 0 ≤ disc := Real.sqrt_nonneg _
  have hlam_nn : 0 ≤ lamMax := by dsimp only [lamMax]; positivity
  have hle : sl2OpNorm M ≤ Real.sqrt lamMax := by
    refine sl2OpNorm_le_of_bound (Real.sqrt_nonneg _) fun u => ?_
    have hdec := sl2NormSq2_matApp_decomp M u
    have hlag := sl2Lagrange (minStretchDir M) u
    rw [sl2NormSq2_minStretchDir, one_mul] at hlag
    have hsq_le : sl2NormSq2 (sl2MatApp M u) ≤ lamMax * sl2NormSq2 u := by
      calc sl2NormSq2 (sl2MatApp M u)
          = (sl2Inner2 (minStretchDir M) u) ^ 2 * ((a + d - disc) / 2) +
              (sl2Det2 (minStretchDir M) u) ^ 2 * lamMax := hdec
        _ ≤ (sl2Inner2 (minStretchDir M) u) ^ 2 * lamMax +
              (sl2Det2 (minStretchDir M) u) ^ 2 * lamMax :=
            add_le_add (mul_le_mul_of_nonneg_left (by dsimp only [lamMax]; linarith) (sq_nonneg _))
              le_rfl
        _ = lamMax * sl2NormSq2 u := by linear_combination lamMax * hlag
    rw [sl2Norm2, sl2Norm2, ← Real.sqrt_mul hlam_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have hge : Real.sqrt lamMax ≤ sl2OpNorm M := by
    have hperp := sl2Norm2_matApp_le M (sl2Ortho (minStretchDir M))
    have hnorm_perp : sl2Norm2 (sl2Ortho (minStretchDir M)) = 1 := by
      have hv1 := sl2NormSq2_minStretchDir M
      dsimp only [sl2Norm2, sl2NormSq2, sl2Ortho] at hv1 ⊢
      rw [show (- (minStretchDir M).2) ^ 2 + (minStretchDir M).1 ^ 2 =
        (minStretchDir M).1 ^ 2 + (minStretchDir M).2 ^ 2 by ring, hv1, Real.sqrt_one]
    have hval : sl2Norm2 (sl2MatApp M (sl2Ortho (minStretchDir M))) = Real.sqrt lamMax := by
      rw [sl2Norm2, (svd_gram_decomp M).2.1]
    rwa [hnorm_perp, mul_one, hval] at hperp
  have heq : sl2OpNorm M = Real.sqrt lamMax := le_antisymm hle hge
  rw [heq, Real.sq_sqrt hlam_nn]

/-- Exact Pythagorean SVD formula when `M.det ^ 2 = 1` (`det M = ±1`). -/
theorem sl2NormSq2_matApp_eq_svd {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ^ 2 = 1)
    (u : ℝ × ℝ) :
    sl2NormSq2 (sl2MatApp M u) =
      (sl2Inner2 (minStretchDir M) u) ^ 2 * ((sl2OpNorm M)⁻¹) ^ 2 +
      (sl2Det2 (minStretchDir M) u) ^ 2 * (sl2OpNorm M) ^ 2 := by
  set a := M 0 0 ^ 2 + M 1 0 ^ 2
  set d := M 0 1 ^ 2 + M 1 1 ^ 2
  set b := M 0 0 * M 0 1 + M 1 0 * M 1 1
  set disc := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hdisc_sq : disc ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have had_b : a * d - b ^ 2 = 1 := by
    rw [Matrix.det_fin_two] at hM
    dsimp only [a, d, b]; linear_combination hM
  have hprod : ((a + d - disc) / 2) * ((a + d + disc) / 2) = 1 := by
    calc ((a + d - disc) / 2) * ((a + d + disc) / 2)
        = ((a + d) ^ 2 - disc ^ 2) / 4 := by ring
      _ = 1 := by rw [hdisc_sq]; linear_combination had_b
  have hlamMax : (sl2OpNorm M) ^ 2 = (a + d + disc) / 2 := sl2OpNorm_sq_eq M
  have hne : (sl2OpNorm M) ^ 2 ≠ 0 := by
    intro h0; rw [← hlamMax, h0, mul_zero] at hprod; norm_num at hprod
  have hlamMin : (a + d - disc) / 2 = ((sl2OpNorm M)⁻¹) ^ 2 := by
    rw [inv_pow]; apply eq_inv_of_mul_eq_one_left; rwa [hlamMax]
  rw [sl2NormSq2_matApp_decomp M u, hlamMax, hlamMin]

lemma sl2OpNorm_ge_one_of_det_sq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ^ 2 = 1) :
    1 ≤ sl2OpNorm M := by
  set a := M 0 0 ^ 2 + M 1 0 ^ 2
  set d := M 0 1 ^ 2 + M 1 1 ^ 2
  set b := M 0 0 * M 0 1 + M 1 0 * M 1 1
  have had_b : a * d - b ^ 2 = 1 := by
    rw [Matrix.det_fin_two] at hM; dsimp only [a, d, b]; linear_combination hM
  have htr : 2 ≤ a + d := by
    have hsq : 4 ≤ (a + d) ^ 2 := by
      have : (a - d) ^ 2 + 4 * b ^ 2 ≥ 0 := by positivity
      nlinarith
    have hnn : 0 ≤ a + d := by dsimp only [a, d]; positivity
    nlinarith
  have hsq1 : 1 ≤ (sl2OpNorm M) ^ 2 := by
    rw [sl2OpNorm_sq_eq]
    have : 0 ≤ Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) := Real.sqrt_nonneg _
    linarith
  nlinarith [sl2OpNorm_nonneg M]

lemma sl2OpNorm_inv_of_det_sq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ^ 2 = 1) :
    sl2OpNorm M⁻¹ = sl2OpNorm M := by
  have hne : M.det ≠ 0 := fun h0 => by rw [h0] at hM; norm_num at hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
  have hinv_eq : M⁻¹ = (M.det)⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  have hd_inv : (M.det)⁻¹ ^ 2 = 1 := by rw [inv_pow, hM, inv_one]
  have h00 : M⁻¹ 0 0 = (M.det)⁻¹ * M 1 1 := by rw [hinv_eq]; simp
  have h01 : M⁻¹ 0 1 = -(M.det)⁻¹ * M 0 1 := by rw [hinv_eq]; simp
  have h10 : M⁻¹ 1 0 = -(M.det)⁻¹ * M 1 0 := by rw [hinv_eq]; simp
  have h11 : M⁻¹ 1 1 = (M.det)⁻¹ * M 0 0 := by rw [hinv_eq]; simp
  have hsq : (sl2OpNorm M⁻¹) ^ 2 = (sl2OpNorm M) ^ 2 := by
    rw [sl2OpNorm_sq_eq M⁻¹, sl2OpNorm_sq_eq M, h00, h01, h10, h11]
    have he1 : ((M.det)⁻¹ * M 1 1) ^ 2 + (-(M.det)⁻¹ * M 1 0) ^ 2 = M 0 1 ^ 2 + M 1 1 ^ 2 -
        (M 0 1 ^ 2 - M 1 0 ^ 2) := by linear_combination (M 1 1 ^ 2 + M 1 0 ^ 2) * hd_inv
    have hsum : (((M.det)⁻¹ * M 1 1) ^ 2 + (-(M.det)⁻¹ * M 1 0) ^ 2) +
        ((-(M.det)⁻¹ * M 0 1) ^ 2 + ((M.det)⁻¹ * M 0 0) ^ 2) =
        (M 0 0 ^ 2 + M 1 0 ^ 2) + (M 0 1 ^ 2 + M 1 1 ^ 2) := by
      linear_combination (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * hd_inv
    have hdisc_arg : ((((M.det)⁻¹ * M 1 1) ^ 2 + (-(M.det)⁻¹ * M 1 0) ^ 2) -
        ((-(M.det)⁻¹ * M 0 1) ^ 2 + ((M.det)⁻¹ * M 0 0) ^ 2)) ^ 2 +
        4 * (((M.det)⁻¹ * M 1 1) * (-(M.det)⁻¹ * M 0 1) +
          (-(M.det)⁻¹ * M 1 0) * ((M.det)⁻¹ * M 0 0)) ^ 2 =
        ((M 0 0 ^ 2 + M 1 0 ^ 2) - (M 0 1 ^ 2 + M 1 1 ^ 2)) ^ 2 +
          4 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) ^ 2 := by
      have hd4 : (M.det)⁻¹ ^ 4 = 1 := by
        calc (M.det)⁻¹ ^ 4 = ((M.det)⁻¹ ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hd_inv]; norm_num
      linear_combination
        (((M 1 1 ^ 2 + M 1 0 ^ 2 - (M 0 1 ^ 2 + M 0 0 ^ 2)) ^ 2 +
          4 * (M 1 1 * M 0 1 + M 1 0 * M 0 0) ^ 2)) * hd4
    rw [hsum, hdisc_arg]
  nlinarith [sl2OpNorm_nonneg M⁻¹, sl2OpNorm_nonneg M]

lemma sl2Norm2_matApp_minStretchDir {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ^ 2 = 1) :
    sl2Norm2 (sl2MatApp M (minStretchDir M)) = (sl2OpNorm M)⁻¹ := by
  have h1 := sl2NormSq2_matApp_eq_svd hM (minStretchDir M)
  have hdet0 : sl2Det2 (minStretchDir M) (minStretchDir M) = 0 := by
    dsimp only [sl2Det2]; ring
  have hinn1 : sl2Inner2 (minStretchDir M) (minStretchDir M) = 1 := by
    have hv := sl2NormSq2_minStretchDir M
    dsimp only [sl2Inner2, sl2NormSq2] at hv ⊢; linear_combination hv
  rw [hdet0, hinn1, one_pow, one_mul, zero_pow (by norm_num), zero_mul, add_zero] at h1
  rw [sl2Norm2, h1, Real.sqrt_sq (inv_nonneg.mpr (sl2OpNorm_nonneg M))]

lemma sl2Norm2_matApp_ge_inv_of_unit {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ^ 2 = 1)
    {u : ℝ × ℝ} (hu : sl2NormSq2 u = 1) :
    (sl2OpNorm M)⁻¹ ≤ sl2Norm2 (sl2MatApp M u) := by
  have h1 := sl2NormSq2_matApp_eq_svd hM u
  have hge1 := sl2OpNorm_ge_one_of_det_sq_one hM
  have hinv_le : ((sl2OpNorm M)⁻¹) ^ 2 ≤ (sl2OpNorm M) ^ 2 := by
    have hinv1 : (sl2OpNorm M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    nlinarith [inv_nonneg.mpr (sl2OpNorm_nonneg M)]
  have hlag := sl2Lagrange (minStretchDir M) u
  rw [sl2NormSq2_minStretchDir, one_mul, hu] at hlag
  have hsq : ((sl2OpNorm M)⁻¹) ^ 2 ≤ sl2NormSq2 (sl2MatApp M u) := by
    rw [h1]
    calc ((sl2OpNorm M)⁻¹) ^ 2
        = ((sl2Inner2 (minStretchDir M) u) ^ 2 + (sl2Det2 (minStretchDir M) u) ^ 2) *
            ((sl2OpNorm M)⁻¹) ^ 2 := by rw [hlag, one_mul]
      _ ≤ (sl2Inner2 (minStretchDir M) u) ^ 2 * ((sl2OpNorm M)⁻¹) ^ 2 +
            (sl2Det2 (minStretchDir M) u) ^ 2 * (sl2OpNorm M) ^ 2 := by
          nlinarith [sq_nonneg (sl2Det2 (minStretchDir M) u)]
  rw [← Real.sqrt_sq (inv_nonneg.mpr (sl2OpNorm_nonneg M))]
  exact Real.sqrt_le_sqrt hsq

lemma abs_det2_minStretchDir_le {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ^ 2 = 1)
    (u : ℝ × ℝ) :
    |sl2Det2 (minStretchDir M) u| ≤ sl2Norm2 (sl2MatApp M u) / sl2OpNorm M := by
  have hpos : 0 < sl2OpNorm M := lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hM)
  rw [le_div_iff₀ hpos]
  have hsq : (|sl2Det2 (minStretchDir M) u| * sl2OpNorm M) ^ 2 ≤ sl2NormSq2 (sl2MatApp M u) := by
    rw [mul_pow, sq_abs, sl2NormSq2_matApp_eq_svd hM u]
    linarith [mul_nonneg (sq_nonneg (sl2Inner2 (minStretchDir M) u))
      (sq_nonneg (sl2OpNorm M)⁻¹)]
  rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg _) hpos.le)]
  exact Real.sqrt_le_sqrt hsq

/-- Consecutive singular-direction sine bound (`R18` L79): for `T' = A * T` in `GL±(2, ℝ)`,
`|[v(T), v(A * T)]| ≤ ‖A‖ / (‖T‖ * ‖A * T‖)`. -/
theorem abs_det2_minStretchDir_step {T A : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T.det ^ 2 = 1) (hA : A.det ^ 2 = 1) :
    |sl2Det2 (minStretchDir T) (minStretchDir (A * T))| ≤
      sl2OpNorm A / (sl2OpNorm T * sl2OpNorm (A * T)) := by
  have hAT : (A * T).det ^ 2 = 1 := by rw [Matrix.det_mul, mul_pow, hA, hT, mul_one]
  have hA_ne : A.det ≠ 0 := fun h0 => by rw [h0] at hA; norm_num at hA
  set u := minStretchDir (A * T)
  have h1 := abs_det2_minStretchDir_le hT u
  have hTu : sl2MatApp T u = sl2MatApp A⁻¹ (sl2MatApp (A * T) u) := by
    rw [← sl2MatApp_mul, ← Matrix.mul_assoc, (sl2Mat_mul_inv hA_ne).2, Matrix.one_mul]
  have hnorm_Tu : sl2Norm2 (sl2MatApp T u) ≤ sl2OpNorm A / sl2OpNorm (A * T) := by
    rw [hTu]
    calc sl2Norm2 (sl2MatApp A⁻¹ (sl2MatApp (A * T) u))
        ≤ sl2OpNorm A⁻¹ * sl2Norm2 (sl2MatApp (A * T) u) := sl2Norm2_matApp_le _ _
      _ = sl2OpNorm A * (sl2OpNorm (A * T))⁻¹ := by
          rw [sl2OpNorm_inv_of_det_sq_one hA, sl2Norm2_matApp_minStretchDir hAT]
      _ = sl2OpNorm A / sl2OpNorm (A * T) := div_eq_mul_inv _ _
  calc |sl2Det2 (minStretchDir T) u|
      ≤ sl2Norm2 (sl2MatApp T u) / sl2OpNorm T := h1
    _ ≤ (sl2OpNorm A / sl2OpNorm (A * T)) / sl2OpNorm T :=
        div_le_div_of_nonneg_right hnorm_Tu (sl2OpNorm_nonneg T)
    _ = sl2OpNorm A / (sl2OpNorm T * sl2OpNorm (A * T)) := by rw [div_div, mul_comm (sl2OpNorm T)]

/-- Frame conjugation log-norm bound: `|log ‖B M B⁻¹‖ - log ‖M‖| ≤ log (‖B‖ * ‖B⁻¹‖)`. -/
lemma abs_log_sl2OpNorm_conj_sub_le {B M : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.det ≠ 0) (hM : M.det ≠ 0) :
    |Real.log (sl2OpNorm (B * M * B⁻¹)) - Real.log (sl2OpNorm M)| ≤
      Real.log (sl2OpNorm B * sl2OpNorm B⁻¹) := by
  have hBp : 0 < sl2OpNorm B := sl2OpNorm_pos_of_det_ne_zero hB
  have hBip : 0 < sl2OpNorm B⁻¹ := by
    have : B⁻¹.det ≠ 0 := by
      have hdet : (B * B⁻¹).det = 1 := by rw [(sl2Mat_mul_inv hB).1, Matrix.det_one]
      rw [Matrix.det_mul] at hdet; exact right_ne_zero_of_mul_eq_one hdet
    exact sl2OpNorm_pos_of_det_ne_zero this
  have hMp : 0 < sl2OpNorm M := sl2OpNorm_pos_of_det_ne_zero hM
  have hCp : 0 < sl2OpNorm (B * M * B⁻¹) := by
    refine sl2OpNorm_pos_of_det_ne_zero ?_
    have hdet : (B * B⁻¹).det = 1 := by rw [(sl2Mat_mul_inv hB).1, Matrix.det_one]
    rw [Matrix.det_mul] at hdet
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet, one_mul]; exact hM
  have hupper : sl2OpNorm (B * M * B⁻¹) ≤ (sl2OpNorm B * sl2OpNorm B⁻¹) * sl2OpNorm M := by
    calc sl2OpNorm (B * M * B⁻¹) ≤ sl2OpNorm (B * M) * sl2OpNorm B⁻¹ := sl2OpNorm_mul_le _ _
      _ ≤ (sl2OpNorm B * sl2OpNorm M) * sl2OpNorm B⁻¹ :=
          mul_le_mul_of_nonneg_right (sl2OpNorm_mul_le _ _) hBip.le
      _ = (sl2OpNorm B * sl2OpNorm B⁻¹) * sl2OpNorm M := by ring
  have hlower : sl2OpNorm M ≤ (sl2OpNorm B * sl2OpNorm B⁻¹) * sl2OpNorm (B * M * B⁻¹) := by
    have hrecover : M = B⁻¹ * (B * M * B⁻¹) * B := by
      calc M = 1 * M * 1 := by simp
        _ = (B⁻¹ * B) * M * (B⁻¹ * B) := by
            rw [(sl2Mat_mul_inv hB).2]
        _ = B⁻¹ * (B * M * B⁻¹) * B := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hrecover]
    calc sl2OpNorm (B⁻¹ * (B * M * B⁻¹) * B)
        ≤ sl2OpNorm (B⁻¹ * (B * M * B⁻¹)) * sl2OpNorm B := sl2OpNorm_mul_le _ _
      _ ≤ (sl2OpNorm B⁻¹ * sl2OpNorm (B * M * B⁻¹)) * sl2OpNorm B :=
          mul_le_mul_of_nonneg_right (sl2OpNorm_mul_le _ _) hBp.le
      _ = (sl2OpNorm B * sl2OpNorm B⁻¹) * sl2OpNorm (B * M * B⁻¹) := by ring
  rw [abs_le]
  constructor
  · have hlog := Real.log_le_log hMp hlower
    rw [Real.log_mul (mul_pos hBp hBip).ne' hCp.ne'] at hlog; linarith
  · have hlog := Real.log_le_log hCp hupper
    rw [Real.log_mul (mul_pos hBp hBip).ne' hMp.ne'] at hlog; linarith

/-- Double-angle projective embedding `ℝP¹ ↪ S¹`, `u ↦ (u₁² - u₂², 2 u₁ u₂)`. -/
def projDouble (u : ℝ × ℝ) : ℝ × ℝ := (u.1 ^ 2 - u.2 ^ 2, 2 * u.1 * u.2)

lemma continuous_projDouble : Continuous projDouble := by
  unfold projDouble; fun_prop

lemma sl2NormSq2_projDouble (u : ℝ × ℝ) : sl2NormSq2 (projDouble u) = (sl2NormSq2 u) ^ 2 := by
  dsimp only [sl2NormSq2, projDouble]; ring

lemma sl2Norm2_projDouble_sub {u w : ℝ × ℝ} (hu : sl2NormSq2 u = 1) (hw : sl2NormSq2 w = 1) :
    sl2Norm2 (projDouble u - projDouble w) = 2 * |sl2Det2 u w| := by
  have hpoly : sl2NormSq2 (projDouble u - projDouble w) =
      (sl2NormSq2 u - sl2NormSq2 w) ^ 2 + 4 * (sl2Det2 u w) ^ 2 := by
    dsimp only [sl2NormSq2, projDouble, sl2Det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hsq : sl2NormSq2 (projDouble u - projDouble w) = (2 * |sl2Det2 u w|) ^ 2 := by
    rw [hpoly, hu, hw, sub_self, zero_pow (by norm_num), zero_add, mul_pow, sq_abs]; norm_num
  rw [sl2Norm2, hsq, Real.sqrt_sq (by positivity)]

/-- Measurable unit half-angle section `S¹ → S¹` satisfying `projDouble (halfAngleDir q) = q`. -/
noncomputable def halfAngleDir (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.1 ≤ -1 then (0, 1)
  else
    let r := Real.sqrt (2 * (1 + q.1))
    ((1 + q.1) / r, q.2 / r)

lemma measurable_halfAngleDir : Measurable halfAngleDir := by
  have hr : Measurable fun q : ℝ × ℝ => Real.sqrt (2 * (1 + q.1)) :=
    Real.continuous_sqrt.measurable.comp ((measurable_const.add measurable_fst).const_mul 2)
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
    (((measurable_const.add measurable_fst).div hr).prodMk (measurable_snd.div hr))

lemma halfAngleDir_spec {q : ℝ × ℝ} (hq : sl2NormSq2 q = 1) :
    sl2NormSq2 (halfAngleDir q) = 1 ∧ projDouble (halfAngleDir q) = q := by
  dsimp only [halfAngleDir]
  split_ifs with hle
  · have hq1 : q.1 = -1 := by
      dsimp only [sl2NormSq2] at hq
      nlinarith [sq_nonneg q.2, sq_nonneg (q.1 + 1)]
    have hq2 : q.2 = 0 := by
      dsimp only [sl2NormSq2] at hq; rw [hq1] at hq; nlinarith
    refine ⟨by simp [sl2NormSq2], ?_⟩
    ext <;> simp [projDouble, hq1, hq2]
  · push Not at hle
    have hpos : 0 < 2 * (1 + q.1) := by linarith
    set r := Real.sqrt (2 * (1 + q.1))
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hr2 : r ^ 2 = 2 * (1 + q.1) := Real.sq_sqrt hpos.le
    dsimp only [sl2NormSq2] at hq
    refine ⟨?_, ?_⟩
    · dsimp only [sl2NormSq2]; field_simp [hr_ne]; rw [hr2]; linear_combination hq
    · ext
      · dsimp only [projDouble]; field_simp [hr_ne]; rw [hr2]; linear_combination -hq
      · dsimp only [projDouble]; field_simp [hr_ne]; rw [hr2]

end SmallParameterStandardMap.TwoPeak.R18
