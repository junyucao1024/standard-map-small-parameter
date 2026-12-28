module

public import SmallParameterStandardMap.Defs
public import SmallParameterStandardMap.Excursions.R06
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# Multivariable Holomorphic Disk, Root-Exclusion, and Isotropic DFT Tools (`R06`, `R16` L68–75)

Pure complex-analytic and linear-algebraic foundation for the `R06` relative analytic transfer-disk
reduction (`SmallParameterStandardMap/Excursions/DiskReduction.lean`):
1. Complex 2D Euclidean ball `cBall r = { ζ : ℂ × ℂ | ‖ζ.1‖^2 + ‖ζ.2‖^2 < r^2 }`, `cNorm`, complex
   Jacobian matrix `cLinMat`, and Frobenius norm `cFrobNorm`.
2. Two-variable Osgood holomorphicity lemma, joint holomorphicity of directional derivatives
   `ζ ↦ fderiv ℂ F ζ v`, and 2D complex analytic uniqueness from real displacements (`eqOn_cBall_of_real`).
3. Univariate Cauchy Taylor truncation (`taylor_poly_approx_on_closedBall`) and `ℂ[X]` root-factor
   avoidance ratio bound (`poly_root_avoidance_ratio_bound`) via `IsAlgClosed.splits`.
4. `(4 D + 1)`-direction isotropic discrete Fourier Taylor reconstruction (`dft_isotropic_variation_bound`).
-/

namespace SmallParameterStandardMap.Excursions

open MeasureTheory Set Filter Metric
open scoped ENNReal BigOperators Topology Matrix

/-! ### 1. Complex 2D Euclidean norm `cNorm`, `cBall`, and `2 × 2` Jacobian matrices -/

/-- Squared complex 2D Euclidean norm `‖ζ.1‖² + ‖ζ.2‖²` on `ℂ × ℂ`. -/
noncomputable def cNormSq (ζ : ℂ × ℂ) : ℝ :=
  ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2

/-- Complex 2D Euclidean norm `√(‖ζ.1‖² + ‖ζ.2‖²)` on `ℂ × ℂ`. -/
noncomputable def cNorm (ζ : ℂ × ℂ) : ℝ :=
  Real.sqrt (cNormSq ζ)

/-- Open complex 2D Euclidean ball `{ ζ : ℂ × ℂ | ‖ζ.1‖² + ‖ζ.2‖² < r² }` matching `Defs.lean`. -/
def cBall (r : ℝ) : Set (ℂ × ℂ) :=
  { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }

/-- Isometric identification of `ℂ × ℂ` (equipped with `cNorm`) with `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def toEucC2 (ζ : ℂ × ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then ζ.1 else ζ.2)

lemma toEucC2_zero : toEucC2 (0, 0) = 0 := by
  ext i; fin_cases i <;> rfl

lemma toEucC2_add (ζ₁ ζ₂ : ℂ × ℂ) : toEucC2 (ζ₁ + ζ₂) = toEucC2 ζ₁ + toEucC2 ζ₂ := by
  ext i; fin_cases i <;> rfl

lemma toEucC2_sub (ζ₁ ζ₂ : ℂ × ℂ) : toEucC2 (ζ₁ - ζ₂) = toEucC2 ζ₁ - toEucC2 ζ₂ := by
  ext i; fin_cases i <;> rfl

lemma toEucC2_smul (c : ℂ) (ζ : ℂ × ℂ) : toEucC2 (c • ζ) = c • toEucC2 ζ := by
  ext i; fin_cases i <;> rfl

lemma norm_toEucC2 (ζ : ℂ × ℂ) : ‖toEucC2 ζ‖ = cNorm ζ := by
  rw [EuclideanSpace.norm_eq]
  unfold cNorm cNormSq toEucC2
  congr 1
  rw [Fin.sum_univ_two]
  simp

lemma cNormSq_nonneg (ζ : ℂ × ℂ) : 0 ≤ cNormSq ζ := by
  unfold cNormSq; positivity

lemma cNorm_nonneg (ζ : ℂ × ℂ) : 0 ≤ cNorm ζ :=
  Real.sqrt_nonneg _

@[simp]
lemma cNorm_zero : cNorm (0, 0) = 0 := by
  rw [← norm_toEucC2, toEucC2_zero, norm_zero]

lemma cNorm_neg (ζ : ℂ × ℂ) : cNorm (-ζ) = cNorm ζ := by
  have : -ζ = (-1 : ℂ) • ζ := by ext <;> simp
  rw [this, ← norm_toEucC2, toEucC2_smul, norm_smul, norm_neg, norm_one, one_mul, norm_toEucC2]

lemma cNorm_smul (c : ℂ) (ζ : ℂ × ℂ) : cNorm (c • ζ) = ‖c‖ * cNorm ζ := by
  rw [← norm_toEucC2, toEucC2_smul, norm_smul, norm_toEucC2]

lemma cNorm_triangle (ζ₁ ζ₂ : ℂ × ℂ) : cNorm (ζ₁ + ζ₂) ≤ cNorm ζ₁ + cNorm ζ₂ := by
  rw [← norm_toEucC2, toEucC2_add, ← norm_toEucC2 ζ₁, ← norm_toEucC2 ζ₂]
  exact norm_add_le _ _

lemma cNorm_sub_le (ζ₁ ζ₂ : ℂ × ℂ) : cNorm (ζ₁ - ζ₂) ≤ cNorm ζ₁ + cNorm ζ₂ := by
  rw [sub_eq_add_neg, ← cNorm_neg ζ₂]
  exact cNorm_triangle ζ₁ (-ζ₂)

lemma cNorm_sq (ζ : ℂ × ℂ) : cNorm ζ ^ 2 = cNormSq ζ :=
  Real.sq_sqrt (cNormSq_nonneg ζ)

lemma norm_le_cNorm (ζ : ℂ × ℂ) : ‖ζ‖ ≤ cNorm ζ := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [← Real.sqrt_sq (norm_nonneg ζ.1)]
    exact Real.sqrt_le_sqrt (by unfold cNormSq; linarith [sq_nonneg ‖ζ.2‖])
  · rw [← Real.sqrt_sq (norm_nonneg ζ.2)]
    exact Real.sqrt_le_sqrt (by unfold cNormSq; linarith [sq_nonneg ‖ζ.1‖])

lemma cNorm_le_sqrt_two_mul_norm (ζ : ℂ × ℂ) : cNorm ζ ≤ Real.sqrt 2 * ‖ζ‖ := by
  have h1 : ‖ζ.1‖ ≤ ‖ζ‖ := le_max_left _ _
  have h2 : ‖ζ.2‖ ≤ ‖ζ‖ := le_max_right _ _
  rw [← Real.sqrt_sq (norm_nonneg ζ), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  unfold cNormSq
  nlinarith [norm_nonneg ζ.1, norm_nonneg ζ.2]

lemma norm_fst_add_snd_le (ζ : ℂ × ℂ) : ‖ζ.1‖ + ‖ζ.2‖ ≤ Real.sqrt 2 * cNorm ζ := by
  have hnn : 0 ≤ Real.sqrt 2 * cNorm ζ := mul_nonneg (Real.sqrt_nonneg _) (cNorm_nonneg ζ)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖ζ.1‖ + ‖ζ.2‖), ← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), cNorm_sq]
  unfold cNormSq
  nlinarith [sq_nonneg (‖ζ.1‖ - ‖ζ.2‖)]

lemma mem_cBall_iff {r : ℝ} (hr : 0 < r) {ζ : ℂ × ℂ} :
    ζ ∈ cBall r ↔ cNorm ζ < r := by
  unfold cBall cNorm cNormSq
  constructor
  · intro h
    rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_lt_sqrt (by positivity) h
  · intro h
    have hsq : Real.sqrt (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2) ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by norm_num)
    rwa [Real.sq_sqrt (by positivity)] at hsq

lemma zero_mem_cBall {r : ℝ} (hr : 0 < r) : ((0 : ℂ), (0 : ℂ)) ∈ cBall r := by
  rw [mem_cBall_iff hr, cNorm_zero]
  exact hr

lemma cBall_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) : cBall r₁ ⊆ cBall r₂ := by
  intro ζ hζ
  unfold cBall at hζ ⊢
  exact lt_of_lt_of_le hζ (pow_le_pow_left₀ hr₁ h 2)

lemma isOpen_cBall (r : ℝ) : IsOpen (cBall r) :=
  isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add
    ((continuous_norm.comp continuous_snd).pow 2)) continuous_const

lemma convex_cBall {r : ℝ} (hr : 0 < r) : Convex ℝ (cBall r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_cBall_iff hr] at hx hy ⊢
  have h1 : cNorm ((a : ℂ) • x + (b : ℂ) • y) ≤ a * cNorm x + b * cNorm y := by
    calc cNorm ((a : ℂ) • x + (b : ℂ) • y)
        ≤ cNorm ((a : ℂ) • x) + cNorm ((b : ℂ) • y) := cNorm_triangle _ _
      _ = ‖(a : ℂ)‖ * cNorm x + ‖(b : ℂ)‖ * cNorm y := by rw [cNorm_smul, cNorm_smul]
      _ = a * cNorm x + b * cNorm y := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hreal_smul : a • x + b • y = (a : ℂ) • x + (b : ℂ) • y := by
    ext <;> simp [Complex.real_smul]
  rw [hreal_smul]
  rcases eq_or_lt_of_le ha with rfl | hap
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have hax : a * cNorm x < a * r := mul_lt_mul_of_pos_left hx hap
    have hby : b * cNorm y ≤ b * r := mul_le_mul_of_nonneg_left hy.le hb
    calc cNorm ((a : ℂ) • x + (b : ℂ) • y) ≤ a * cNorm x + b * cNorm y := h1
      _ < a * r + b * r := add_lt_add_of_lt_of_le hax hby
      _ = r := by rw [← add_mul, hab, one_mul]

/-- `2 × 2` complex matrix representation of a `ℂ`-linear map `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)`. -/
def cLinMat (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(L (1, 0)).1, (L (0, 1)).1;
     (L (1, 0)).2, (L (0, 1)).2]

/-- Action of a `2 × 2` complex matrix on `ℂ × ℂ`. -/
def cMatApp (A : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (A 0 0 * w.1 + A 0 1 * w.2, A 1 0 * w.1 + A 1 1 * w.2)

lemma cLinMat_apply (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (w : ℂ × ℂ) :
    L w = (cLinMat L 0 0 * w.1 + cLinMat L 0 1 * w.2,
           cLinMat L 1 0 * w.1 + cLinMat L 1 1 * w.2) := by
  have hw : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  conv_lhs => rw [hw]
  rw [L.map_add, L.map_smul, L.map_smul]
  dsimp only [cLinMat]
  ext <;> simp [mul_comm]

lemma cLinMat_id : cLinMat (ContinuousLinearMap.id ℂ (ℂ × ℂ)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma cLinMat_comp (L₂ L₁ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :
    cLinMat (L₂.comp L₁) = cLinMat L₂ * cLinMat L₁ := by
  have ha := cLinMat_apply L₂ (L₁ (1, 0))
  have hb := cLinMat_apply L₂ (L₁ (0, 1))
  dsimp [cLinMat] at ha hb
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    dsimp [cLinMat] <;>
    simp only [ha, hb]

lemma norm_cLinMat_entry_le (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (p q : Fin 2) :
    ‖cLinMat L p q‖ ≤ ‖L‖ := by
  have h10 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have h01 : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  fin_cases p <;> fin_cases q
  · exact (le_max_left _ _).trans ((L.le_opNorm (1, 0)).trans (by rw [h10, mul_one]))
  · exact (le_max_left _ _).trans ((L.le_opNorm (0, 1)).trans (by rw [h01, mul_one]))
  · exact (le_max_right _ _).trans ((L.le_opNorm (1, 0)).trans (by rw [h10, mul_one]))
  · exact (le_max_right _ _).trans ((L.le_opNorm (0, 1)).trans (by rw [h01, mul_one]))

lemma cLinMat_eq_ofReal_of_matApp {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ u v : ℝ,
      let w := matApp M (u, v)
      L ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) (p q : Fin 2) :
    cLinMat L p q = (M p q : ℂ) := by
  have h10 := h 1 0
  have h01 := h 0 1
  simp only [Complex.ofReal_one, Complex.ofReal_zero, matApp, mul_one, mul_zero,
    add_zero, zero_add] at h10 h01
  fin_cases p <;> fin_cases q <;> simp [cLinMat, h10, h01]

lemma cNorm_cMatApp_le {A : Matrix (Fin 2) (Fin 2) ℂ} {K : ℝ} (hK0 : 0 ≤ K)
    (hA : ∀ p q, ‖A p q‖ ≤ K) (w : ℂ × ℂ) :
    cNorm (cMatApp A w) ≤ 2 * K * cNorm w := by
  have hrow : ∀ i : Fin 2, ‖A i 0 * w.1 + A i 1 * w.2‖ ^ 2 ≤ 2 * K ^ 2 * cNormSq w := by
    intro i
    have h1 := hA i 0
    have h2 := hA i 1
    calc ‖A i 0 * w.1 + A i 1 * w.2‖ ^ 2
        ≤ (‖A i 0 * w.1‖ + ‖A i 1 * w.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = (‖A i 0‖ * ‖w.1‖ + ‖A i 1‖ * ‖w.2‖) ^ 2 := by rw [norm_mul, norm_mul]
      _ ≤ (K * ‖w.1‖ + K * ‖w.2‖) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ = K ^ 2 * (‖w.1‖ + ‖w.2‖) ^ 2 := by ring
      _ ≤ K ^ 2 * (2 * cNormSq w) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
          unfold cNormSq
          nlinarith [sq_nonneg (‖w.1‖ - ‖w.2‖)]
      _ = 2 * K ^ 2 * cNormSq w := by ring
  have hnn : 0 ≤ 2 * K * cNorm w := mul_nonneg (by positivity) (cNorm_nonneg w)
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  unfold cNormSq cMatApp
  have hr0 := hrow 0
  have hr1 := hrow 1
  have hsq : (2 * K * cNorm w) ^ 2 = 4 * K ^ 2 * cNormSq w := by
    rw [mul_pow, cNorm_sq]; ring
  linarith

lemma norm2_matApp_le_eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    norm2 (matApp M u) ≤ eucOpNorm M * norm2 u := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then u.1 else u.2)
  have hx_norm : ‖x‖ = norm2 u := by
    rw [EuclideanSpace.norm_eq]
    unfold norm2 normSq2
    congr 1
    rw [Fin.sum_univ_two]
    simp [x, Real.norm_eq_abs, sq_abs]
  let L := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  have hLx_norm : ‖L x‖ = norm2 (matApp M u) := by
    rw [EuclideanSpace.norm_eq]
    unfold norm2 normSq2 matApp
    congr 1
    rw [Fin.sum_univ_two]
    have h0 : (L x).ofLp 0 = M 0 0 * u.1 + M 0 1 * u.2 := by
      simp [L, Matrix.toEuclideanLin, x]
    have h1 : (L x).ofLp 1 = M 1 0 * u.1 + M 1 1 * u.2 := by
      simp [L, Matrix.toEuclideanLin, x]
    simp [h0, h1, Real.norm_eq_abs, sq_abs]
  rw [← hLx_norm, ← hx_norm]
  exact L.le_opNorm x

lemma cNorm_matAppComplex_le (M : Matrix (Fin 2) (Fin 2) ℝ) (w : ℂ × ℂ) :
    cNorm (matAppComplex M w) ≤ eucOpNorm M * cNorm w := by
  let u_re : ℝ × ℝ := (w.1.re, w.2.re)
  let u_im : ℝ × ℝ := (w.1.im, w.2.im)
  have hre : ((matAppComplex M w).1.re, (matAppComplex M w).2.re) = matApp M u_re := by
    ext <;> simp [matAppComplex, matApp, u_re]
  have him : ((matAppComplex M w).1.im, (matAppComplex M w).2.im) = matApp M u_im := by
    ext <;> simp [matAppComplex, matApp, u_im]
  have hcsq : ∀ z : ℂ × ℂ,
      cNormSq z = normSq2 (z.1.re, z.2.re) + normSq2 (z.1.im, z.2.im) := by
    intro z
    unfold cNormSq normSq2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    ring
  have h1 : normSq2 (matApp M u_re) ≤ (eucOpNorm M) ^ 2 * normSq2 u_re := by
    have hle := norm2_matApp_le_eucOpNorm M u_re
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    unfold norm2 at hsq
    rwa [Real.sq_sqrt (by unfold normSq2; positivity), mul_pow,
      Real.sq_sqrt (by unfold normSq2; positivity)] at hsq
  have h2 : normSq2 (matApp M u_im) ≤ (eucOpNorm M) ^ 2 * normSq2 u_im := by
    have hle := norm2_matApp_le_eucOpNorm M u_im
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    unfold norm2 at hsq
    rwa [Real.sq_sqrt (by unfold normSq2; positivity), mul_pow,
      Real.sq_sqrt (by unfold normSq2; positivity)] at hsq
  have hnn_rhs : 0 ≤ eucOpNorm M * cNorm w :=
    mul_nonneg (norm_nonneg _) (cNorm_nonneg w)
  rw [← Real.sqrt_sq hnn_rhs]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, cNorm_sq, hcsq (matAppComplex M w), hre, him, hcsq w]
  linarith

lemma one_le_eucOpNorm_of_det_abs_ge_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 1 ≤ |M.det|) :
    1 ≤ eucOpNorm M := by
  have h10 := norm2_matApp_le_eucOpNorm M (1, 0)
  have h01 := norm2_matApp_le_eucOpNorm M (0, 1)
  have hn10 : norm2 (1, 0) = 1 := by unfold norm2 normSq2; norm_num
  have hn01 : norm2 (0, 1) = 1 := by unfold norm2 normSq2; norm_num
  rw [hn10, mul_one] at h10
  rw [hn01, mul_one] at h01
  have hdet_eq : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  have hcs : M.det ^ 2 ≤ normSq2 (matApp M (1, 0)) * normSq2 (matApp M (0, 1)) := by
    rw [hdet_eq]
    unfold normSq2 matApp
    simp only [mul_one, mul_zero, add_zero, zero_add]
    nlinarith [sq_nonneg (M 0 0 * M 0 1 + M 1 0 * M 1 1)]
  have hsq1 : 1 ≤ M.det ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hsq10 : normSq2 (matApp M (1, 0)) ≤ (eucOpNorm M) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h10 2
    rwa [Real.sq_sqrt (by unfold normSq2; positivity)] at this
  have hsq01 : normSq2 (matApp M (0, 1)) ≤ (eucOpNorm M) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h01 2
    rwa [Real.sq_sqrt (by unfold normSq2; positivity)] at this
  have h4 : 1 ≤ (eucOpNorm M) ^ 4 := by
    calc (1 : ℝ) ≤ M.det ^ 2 := hsq1
      _ ≤ normSq2 (matApp M (1, 0)) * normSq2 (matApp M (0, 1)) := hcs
      _ ≤ (eucOpNorm M) ^ 2 * (eucOpNorm M) ^ 2 :=
          mul_le_mul hsq10 hsq01 (by unfold normSq2; positivity) (sq_nonneg _)
      _ = (eucOpNorm M) ^ 4 := by ring
  by_contra hlt
  push Not at hlt
  have hnn : 0 ≤ eucOpNorm M := norm_nonneg _
  have : (eucOpNorm M) ^ 4 < 1 := by
    have hsq_lt : (eucOpNorm M) ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg (eucOpNorm M)]
  linarith

/-- Complex Frobenius norm `√(∑_{p, q} ‖A p q‖²)` of a `2 × 2` complex matrix. -/
noncomputable def cFrobNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)

lemma entry_le_cFrobNorm (A : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2) :
    ‖A p q‖ ≤ cFrobNorm A := by
  unfold cFrobNorm
  rw [← Real.sqrt_sq (norm_nonneg (A p q))]
  apply Real.sqrt_le_sqrt
  fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    linarith [sq_nonneg ‖A 0 0‖, sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 0‖, sq_nonneg ‖A 1 1‖]

lemma cFrobNorm_ofReal_le_sqrt_two_eucOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) :
    cFrobNorm (M.map Complex.ofReal) ≤ Real.sqrt 2 * eucOpNorm M := by
  have h10 := norm2_matApp_le_eucOpNorm M (1, 0)
  have h01 := norm2_matApp_le_eucOpNorm M (0, 1)
  have hn10 : norm2 (1, 0) = 1 := by unfold norm2 normSq2; norm_num
  have hn01 : norm2 (0, 1) = 1 := by unfold norm2 normSq2; norm_num
  rw [hn10, mul_one] at h10
  rw [hn01, mul_one] at h01
  have hsq10 : M 0 0 ^ 2 + M 1 0 ^ 2 ≤ (eucOpNorm M) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h10 2
    unfold norm2 normSq2 matApp at this
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  have hsq01 : M 0 1 ^ 2 + M 1 1 ^ 2 ≤ (eucOpNorm M) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h01 2
    unfold norm2 normSq2 matApp at this
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  have hnn : 0 ≤ Real.sqrt 2 * eucOpNorm M := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

/-! ### 2. Osgood's lemma, holomorphicity of `fderiv`, and 2D analytic uniqueness from reals -/

/-- Univariate Cauchy quadratic Taylor remainder: if `f : ℂ → ℂ` is holomorphic and bounded by `M`
on `closedBall z₀ (2 * r)` (`0 < r`), then `‖f (z₀ + w) - f z₀ - deriv f z₀ * w‖ ≤ (6 M / r²) ‖w‖²`
for `‖w‖ ≤ r / 2`. -/
lemma holomorphic_quadratic_taylor_remainder
    {f : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM0 : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall z₀ (2 * r)))
    (hfb : ∀ z ∈ closedBall z₀ (2 * r), ‖f z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ r / 2) :
    ‖f (z₀ + w) - f z₀ - deriv f z₀ * w‖ ≤ (6 * M / r ^ 2) * ‖w‖ ^ 2 := by
  let ψ : ℂ → ℂ := fun u => f (z₀ + u) - f z₀ - deriv f z₀ * u
  have hψ_diff2 : DifferentiableOn ℂ ψ (closedBall (0 : ℂ) (2 * r)) := by
    have hcomp : DifferentiableOn ℂ (fun u => f (z₀ + u)) (closedBall (0 : ℂ) (2 * r)) :=
      hf.comp (differentiable_id.const_add z₀).differentiableOn
        (fun u hu => by simpa [mem_closedBall, dist_eq_norm] using hu)
    exact (hcomp.sub (differentiableOn_const _)).sub
      (differentiable_id.const_mul (deriv f z₀)).differentiableOn
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ'0 : deriv ψ 0 = 0 := by
    have hopen : DifferentiableAt ℂ f (z₀ + (0 : ℂ)) := by
      rw [add_zero]
      exact (hf.mono ball_subset_closedBall).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have h1 : HasDerivAt (fun u : ℂ => f (z₀ + u) - f z₀) (deriv f (z₀ + 0) * 1) 0 :=
      (HasDerivAt.comp (0 : ℂ) hopen.hasDerivAt
        ((hasDerivAt_id' (0 : ℂ)).const_add z₀)).sub_const (f z₀)
    rw [add_zero] at h1
    have h2 : HasDerivAt (fun u : ℂ => deriv f z₀ * u) (deriv f z₀ * 1) 0 :=
      (hasDerivAt_id' (0 : ℂ)).const_mul (deriv f z₀)
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    change HasDerivAt ψ 0 0 at hsub
    exact hsub.deriv
  have hdf_le : ‖deriv f z₀‖ ≤ M / (2 * r) :=
    SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hf (by positivity) Subset.rfl hfb
  have hψ_bnd : ∀ u ∈ closedBall (0 : ℂ) (2 * r), ‖ψ u‖ ≤ 3 * M := by
    intro u hu
    rw [mem_closedBall, dist_zero_right] at hu
    have hzu : z₀ + u ∈ closedBall z₀ (2 * r) := by
      simpa [mem_closedBall, dist_eq_norm] using hu
    have h1 : ‖f (z₀ + u)‖ ≤ M := hfb _ hzu
    have h0 : ‖f z₀‖ ≤ M := hfb z₀ (mem_closedBall_self (by positivity))
    have hlin : ‖deriv f z₀ * u‖ ≤ M := by
      rw [norm_mul]
      calc ‖deriv f z₀‖ * ‖u‖ ≤ (M / (2 * r)) * (2 * r) :=
            mul_le_mul hdf_le hu (norm_nonneg _) (by positivity)
        _ = M := div_mul_cancel₀ M (by positivity)
    calc ‖ψ u‖ ≤ ‖f (z₀ + u) - f z₀‖ + ‖deriv f z₀ * u‖ := norm_sub_le _ _
      _ ≤ ‖f (z₀ + u)‖ + ‖f z₀‖ + M := add_le_add (norm_sub_le _ _) hlin
      _ ≤ 3 * M := by linarith
  have hψ'_diff : DifferentiableOn ℂ (deriv ψ) (closedBall (0 : ℂ) r) :=
    ((hψ_diff2.mono ball_subset_closedBall).deriv isOpen_ball).mono
      (closedBall_subset_ball (by linarith))
  have hψ'_bnd : ∀ u ∈ closedBall (0 : ℂ) r, ‖deriv ψ u‖ ≤ 3 * M / r := by
    intro u hu
    have hsub : closedBall u r ⊆ closedBall (0 : ℂ) (2 * r) := by
      intro v hv
      rw [mem_closedBall, dist_zero_right] at hu ⊢
      rw [mem_closedBall, dist_eq_norm] at hv
      calc ‖v‖ = ‖(v - u) + u‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ r + r := add_le_add hv hu
        _ = 2 * r := by ring
    exact SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hψ_diff2 hr hsub
      (fun v hv => hψ_bnd v (hsub hv))
  have hlin_ψ' := (holomorphic_closedBall_linear_bound hr hψ'_diff hψ'0 hψ'_bnd).2
  have hseg_bnd : ∀ u ∈ closedBall (0 : ℂ) ‖w‖, ‖deriv ψ u‖ ≤ (6 * M / r ^ 2) * ‖w‖ := by
    intro u hu
    have hu_r2 : u ∈ closedBall (0 : ℂ) (r / 2) := closedBall_subset_closedBall hw hu
    have h1 := hlin_ψ' u hu_r2
    rw [mem_closedBall, dist_zero_right] at hu
    calc ‖deriv ψ u‖ ≤ (2 * (3 * M / r) / r) * ‖u‖ := h1
      _ = (6 * M / r ^ 2) * ‖u‖ := by ring
      _ ≤ (6 * M / r ^ 2) * ‖w‖ := mul_le_mul_of_nonneg_left hu (by positivity)
  have hdiff_seg : ∀ u ∈ closedBall (0 : ℂ) ‖w‖, DifferentiableAt ℂ ψ u := by
    intro u hu
    rw [mem_closedBall, dist_zero_right] at hu
    have hu_ball : u ∈ ball (0 : ℂ) (2 * r) := by
      rw [mem_ball, dist_zero_right]; linarith
    exact (hψ_diff2.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hu_ball)
  have hmvt := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_deriv_le
    hdiff_seg hseg_bnd (mem_closedBall_self (norm_nonneg w))
    (by rw [mem_closedBall, dist_zero_right])
  rw [hψ0, sub_zero, sub_zero] at hmvt
  calc ‖f (z₀ + w) - f z₀ - deriv f z₀ * w‖ = ‖ψ w‖ := rfl
    _ ≤ (6 * M / r ^ 2) * ‖w‖ * ‖w‖ := hmvt
    _ = (6 * M / r ^ 2) * ‖w‖ ^ 2 := by ring

/-- Uniform limit of 1D holomorphic functions on an open set `U ⊆ ℂ` is holomorphic on `U`. -/
lemma differentiableOn_of_tendstoUniformlyOn_1d
    {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hunif : TendstoUniformlyOn f g atTop U) :
    DifferentiableOn ℂ g U := by
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hr2 : 0 < r / 2 := half_pos hr_pos
  have hr4 : 0 < r / 4 := by linarith
  have hcb_sub : ∀ z ∈ ball z₀ (r / 4), closedBall z (r / 2) ⊆ U := by
    intro z hz w hw
    apply hball
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
      _ < r / 2 + r / 4 := add_lt_add_of_le_of_lt hw hz
      _ < r := by linarith
  have hcauchy_der : UniformCauchySeqOn (fun n z => deriv (f n) z) atTop (ball z₀ (r / 4)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hε' : 0 < ε * (r / 2) / 2 := by positivity
    have hcauchy_f := hunif.uniformCauchySeqOn
    rw [Metric.uniformCauchySeqOn_iff] at hcauchy_f
    obtain ⟨N₀, hN₀⟩ := hcauchy_f (ε * (r / 2) / 2) hε'
    refine ⟨N₀, fun m hm n hn z hz => ?_⟩
    rw [dist_eq_norm]
    have hdiff_sub : DifferentiableOn ℂ (fun w => f m w - f n w) U := (hf m).sub (hf n)
    have hder_sub : deriv (fun w => f m w - f n w) z = deriv (f m) z - deriv (f n) z := by
      have hmem := hU.mem_nhds (hball (ball_subset_ball (by linarith : r / 4 ≤ r) hz))
      exact deriv_sub ((hf m).differentiableAt hmem) ((hf n).differentiableAt hmem)
    rw [← hder_sub]
    have hbnd := SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hdiff_sub hr2 (hcb_sub z hz)
      (fun w hw => by
        have hwU := hcb_sub z hz hw
        simpa only [dist_eq_norm] using (hN₀ m hm n hn w hwU).le)
    calc ‖deriv (fun w => f m w - f n w) z‖
        ≤ (ε * (r / 2) / 2) / (r / 2) := hbnd
      _ = ε / 2 := by field_simp [hr2.ne']
      _ < ε := half_lt_self hε
  let Λ : ℂ → ℂ := fun z => limUnder atTop (fun n => deriv (f n) z)
  have hpt_cauchy : ∀ z ∈ ball z₀ (r / 4), CauchySeq (fun n => deriv (f n) z) :=
    fun z hz => hcauchy_der.cauchySeq hz
  have hder_unif : TendstoUniformlyOn (fun n z => deriv (f n) z) Λ atTop (ball z₀ (r / 4)) :=
    hcauchy_der.tendstoUniformlyOn_of_tendsto (fun z hz => (hpt_cauchy z hz).tendsto_limUnder)
  have hball_sub : ball z₀ (r / 4) ⊆ U :=
    (ball_subset_ball (by linarith : r / 4 ≤ r)).trans hball
  have hres := (SmallParameterStandardMap.KAM.differentiableOn_of_tendstoUniformlyOn_deriv isOpen_ball
    (fun n => (hf n).mono hball_sub)
    (fun z hz => hunif.tendsto_at (hball_sub hz))
    hder_unif).1
  exact (hres.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr4))).differentiableWithinAt

/-- **Osgood's Lemma on `ℂ × ℂ`**: a continuous function `G : ℂ × ℂ → ℂ` on an open set `U` that is
1D complex differentiable in each coordinate separately is jointly `DifferentiableOn ℂ G U`. -/
theorem differentiableOn_prod_of_continuous_separately
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {G : ℂ × ℂ → ℂ}
    (hcont : ContinuousOn G U)
    (hd1 : ∀ z₀ ∈ U, DifferentiableAt ℂ (fun z₁ => G (z₁, z₀.2)) z₀.1)
    (hd2 : ∀ z₀ ∈ U, DifferentiableAt ℂ (fun z₂ => G (z₀.1, z₂)) z₀.2) :
    DifferentiableOn ℂ G U := by
  intro ζ₀ hζ₀
  have hcont_at : ContinuousAt G ζ₀ := hcont.continuousAt (hU.mem_nhds hζ₀)
  obtain ⟨δ₀, hδ₀_pos, hbounded₀⟩ :=
    Metric.eventually_nhds_iff.mp ((continuous_norm.continuousAt.comp hcont_at).eventually
      (gt_mem_nhds (lt_add_one ‖G ζ₀‖)))
  obtain ⟨δ₁, hδ₁_pos, hballU⟩ := Metric.isOpen_iff.mp hU ζ₀ hζ₀
  let r : ℝ := min δ₀ δ₁ / 4
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  let M : ℝ := ‖G ζ₀‖ + 1
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hG_le : ∀ w : ℂ × ℂ, dist w ζ₀ < 3 * r → w ∈ U ∧ ‖G w‖ ≤ M := by
    intro w hw
    have hlt0 : dist w ζ₀ < δ₀ := lt_of_lt_of_le hw (by dsimp only [r]; linarith [min_le_left δ₀ δ₁])
    have hlt1 : dist w ζ₀ < δ₁ := lt_of_lt_of_le hw (by dsimp only [r]; linarith [min_le_right δ₀ δ₁])
    exact ⟨hballU hlt1, le_of_lt (hbounded₀ hlt0)⟩
  let g₁ : ℂ → ℂ := fun z₂ => deriv (fun z₁ => G (z₁, z₂)) ζ₀.1
  let G₂ : ℂ := deriv (fun z₂ => G (ζ₀.1, z₂)) ζ₀.2
  have hslice1_diff : ∀ z₂ ∈ ball ζ₀.2 r,
      DifferentiableOn ℂ (fun z₁ => G (z₁, z₂)) (closedBall ζ₀.1 (2 * r)) := by
    intro z₂ hz₂ z₁ hz₁
    refine (hd1 (z₁, z₂) (hG_le (z₁, z₂) ?_).1).differentiableWithinAt
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt hz₁ (by linarith), lt_trans hz₂ (by linarith)⟩
  have hslice1_bnd : ∀ z₂ ∈ ball ζ₀.2 r, ∀ z₁ ∈ closedBall ζ₀.1 (2 * r), ‖G (z₁, z₂)‖ ≤ M := by
    intro z₂ hz₂ z₁ hz₁
    refine (hG_le (z₁, z₂) ?_).2
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt hz₁ (by linarith), lt_trans hz₂ (by linarith)⟩
  have hg₁_cont : ContinuousAt g₁ ζ₀.2 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let η : ℝ := min (r / 2) (ε * r ^ 2 / (24 * (M + 1)))
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hη_le : η ≤ r / 2 := min_le_left _ _
    have happrox : ∀ z₂ ∈ ball ζ₀.2 r,
        ‖((η : ℂ)⁻¹ * (G (ζ₀.1 + (η : ℂ), z₂) - G (ζ₀.1, z₂))) - g₁ z₂‖ ≤ ε / 4 := by
      intro z₂ hz₂
      have hrem := holomorphic_quadratic_taylor_remainder hr_pos hM_nn
        (hslice1_diff z₂ hz₂) (hslice1_bnd z₂ hz₂)
        (w := (η : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hη_pos.le]; exact hη_le)
      have hquot : (η : ℂ)⁻¹ * (G (ζ₀.1 + (η : ℂ), z₂) - G (ζ₀.1, z₂)) - g₁ z₂ =
          (η : ℂ)⁻¹ * (G (ζ₀.1 + (η : ℂ), z₂) - G (ζ₀.1, z₂) - g₁ z₂ * (η : ℂ)) := by
        have hne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
        field_simp [hne]
      rw [hquot, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      rw [Complex.norm_real, Real.norm_of_nonneg hη_pos.le] at hrem
      calc η⁻¹ * ‖G (ζ₀.1 + (η : ℂ), z₂) - G (ζ₀.1, z₂) - g₁ z₂ * (η : ℂ)‖
          ≤ η⁻¹ * ((6 * M / r ^ 2) * η ^ 2) :=
            mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hη_pos.le)
        _ = (6 * M / r ^ 2) * η := by field_simp [hη_pos.ne']
        _ ≤ (6 * (M + 1) / r ^ 2) * (ε * r ^ 2 / (24 * (M + 1))) := by
            apply mul_le_mul
            · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)
            · exact min_le_right _ _
            · exact hη_pos.le
            · positivity
        _ = ε / 4 := by
            have h1 : (M + 1 : ℝ) ≠ 0 := by positivity
            have h2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
            field_simp [h1, h2]; ring
    let q_fn : ℂ → ℂ := fun z₂ => (η : ℂ)⁻¹ * (G (ζ₀.1 + (η : ℂ), z₂) - G (ζ₀.1, z₂))
    have hq_cont : ContinuousAt q_fn ζ₀.2 := by
      have hm1 : (ζ₀.1 + (η : ℂ), ζ₀.2) ∈ U := (hG_le _ (by
        rw [Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left,
          Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
        exact max_lt (by linarith) (by positivity))).1
      have c1 : ContinuousAt (fun z₂ => G (ζ₀.1 + (η : ℂ), z₂)) ζ₀.2 :=
        (hcont.continuousAt (hU.mem_nhds hm1)).comp (continuousAt_const.prodMk continuousAt_id)
      have c2 : ContinuousAt (fun z₂ => G (ζ₀.1, z₂)) ζ₀.2 :=
        hcont_at.comp (continuousAt_const.prodMk continuousAt_id)
      exact continuousAt_const.mul (c1.sub c2)
    obtain ⟨δ_q, hδ_q_pos, hδ_q⟩ := Metric.continuousAt_iff.mp hq_cont (ε / 4) (by positivity)
    refine ⟨min r δ_q, lt_min hr_pos hδ_q_pos, fun z₂ hz₂ => ?_⟩
    have hz₂_r : z₂ ∈ ball ζ₀.2 r := lt_of_lt_of_le hz₂ (min_le_left _ _)
    have hz₂_q : dist z₂ ζ₀.2 < δ_q := lt_of_lt_of_le hz₂ (min_le_right _ _)
    have ha1 := happrox z₂ hz₂_r
    have ha0 := happrox ζ₀.2 (mem_ball_self hr_pos)
    have hq_d := hδ_q hz₂_q
    rw [dist_eq_norm] at hq_d ⊢
    calc ‖g₁ z₂ - g₁ ζ₀.2‖
        = ‖(g₁ z₂ - q_fn z₂) + (q_fn z₂ - q_fn ζ₀.2) + (q_fn ζ₀.2 - g₁ ζ₀.2)‖ := by congr 1; ring
      _ ≤ ‖g₁ z₂ - q_fn z₂‖ + ‖q_fn z₂ - q_fn ζ₀.2‖ + ‖q_fn ζ₀.2 - g₁ ζ₀.2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖q_fn z₂ - g₁ z₂‖ + ‖q_fn z₂ - q_fn ζ₀.2‖ + ‖q_fn ζ₀.2 - g₁ ζ₀.2‖ := by
          rw [norm_sub_rev (g₁ z₂)]
      _ < ε / 4 + ε / 4 + ε / 4 := by linarith
      _ < ε := by linarith
  -- Joint Fréchet derivative at `ζ₀`
  let L : (ℂ × ℂ) →L[ℂ] ℂ :=
    g₁ ζ₀.2 • ContinuousLinearMap.fst ℂ ℂ ℂ + G₂ • ContinuousLinearMap.snd ℂ ℂ ℂ
  suffices HasFDerivAt G L ζ₀ from this.differentiableAt.differentiableWithinAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  have hd2_zero :
      (fun h₂ : ℂ => G (ζ₀.1, ζ₀.2 + h₂) - G (ζ₀.1, ζ₀.2) - h₂ * G₂) =o[𝓝 0] (fun h₂ => h₂) :=
    hasDerivAt_iff_isLittleO_nhds_zero.mp (hd2 ζ₀ hζ₀).hasDerivAt
  obtain ⟨δ_a, hδ_a_pos, hδ_a⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hd2_zero (by positivity : 0 < c / 3))
  obtain ⟨δ_b, hδ_b_pos, hδ_b⟩ := Metric.continuousAt_iff.mp hg₁_cont (c / 3) (by positivity)
  let δ_tot : ℝ := min (min (r / 2) (c * r ^ 2 / (18 * (M + 1)))) (min δ_a δ_b)
  have hδ_tot_pos : 0 < δ_tot := by dsimp only [δ_tot]; positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ_tot, hδ_tot_pos, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh1_le : ‖h.1‖ ≤ ‖h‖ := le_max_left _ _
  have hh2_le : ‖h.2‖ ≤ ‖h‖ := le_max_right _ _
  have hh_r2 : ‖h‖ < r / 2 := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
  have hh_quad : ‖h‖ < c * r ^ 2 / (18 * (M + 1)) :=
    lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))
  have hh2_r : ζ₀.2 + h.2 ∈ ball ζ₀.2 r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith
  have hrem1 := holomorphic_quadratic_taylor_remainder hr_pos hM_nn
    (hslice1_diff (ζ₀.2 + h.2) hh2_r) (hslice1_bnd (ζ₀.2 + h.2) hh2_r)
    (w := h.1) (by linarith)
  have hrem2 : ‖G (ζ₀.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2) - G₂ * h.2‖ ≤ (c / 3) * ‖h‖ := by
    have hlt_a : dist h.2 0 < δ_a := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt hh2_le (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _)))
    rw [mul_comm G₂ h.2]
    calc ‖G (ζ₀.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2) - h.2 * G₂‖
        ≤ (c / 3) * ‖h.2‖ := hδ_a hlt_a
      _ ≤ (c / 3) * ‖h‖ := mul_le_mul_of_nonneg_left hh2_le (by positivity)
  have hrem3 : ‖(g₁ (ζ₀.2 + h.2) - g₁ ζ₀.2) * h.1‖ ≤ (c / 3) * ‖h‖ := by
    rw [norm_mul]
    by_cases hh10 : h.1 = 0
    · simp [hh10]; positivity
    · have hlt_b : dist (ζ₀.2 + h.2) ζ₀.2 < δ_b := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact lt_of_le_of_lt hh2_le (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _)))
      have hgb : ‖g₁ (ζ₀.2 + h.2) - g₁ ζ₀.2‖ ≤ c / 3 := by
        simpa only [dist_eq_norm] using (hδ_b hlt_b).le
      calc ‖g₁ (ζ₀.2 + h.2) - g₁ ζ₀.2‖ * ‖h.1‖
          ≤ (c / 3) * ‖h.1‖ := mul_le_mul_of_nonneg_right hgb (norm_nonneg _)
        _ ≤ (c / 3) * ‖h‖ := mul_le_mul_of_nonneg_left hh1_le (by positivity)
  have hrem1' : ‖G (ζ₀.1 + h.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2 + h.2) - g₁ (ζ₀.2 + h.2) * h.1‖ ≤
      (c / 3) * ‖h‖ := by
    calc ‖G (ζ₀.1 + h.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2 + h.2) - g₁ (ζ₀.2 + h.2) * h.1‖
        ≤ (6 * M / r ^ 2) * ‖h.1‖ ^ 2 := hrem1
      _ ≤ (6 * M / r ^ 2) * (‖h‖ * ‖h‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [sq]
          exact mul_le_mul hh1_le hh1_le (norm_nonneg _) (norm_nonneg _)
      _ = ((6 * M / r ^ 2) * ‖h‖) * ‖h‖ := by ring
      _ ≤ ((6 * (M + 1) / r ^ 2) * (c * r ^ 2 / (18 * (M + 1)))) * ‖h‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
          apply mul_le_mul
          · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)
          · exact hh_quad.le
          · exact norm_nonneg h
          · positivity
      _ = (c / 3) * ‖h‖ := by
          have h1 : (M + 1 : ℝ) ≠ 0 := by positivity
          have h2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
          field_simp [h1, h2]; ring
  have hL_eq : L h = g₁ ζ₀.2 * h.1 + G₂ * h.2 := by
    simp [L, mul_comm]
  have hsplit : G (ζ₀ + h) - G ζ₀ - L h =
      (G (ζ₀.1 + h.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2 + h.2) - g₁ (ζ₀.2 + h.2) * h.1) +
      ((g₁ (ζ₀.2 + h.2) - g₁ ζ₀.2) * h.1) +
      (G (ζ₀.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2) - G₂ * h.2) := by
    rw [hL_eq]
    change G (ζ₀.1 + h.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2) - (g₁ ζ₀.2 * h.1 + G₂ * h.2) = _
    ring
  rw [hsplit]
  calc ‖(G (ζ₀.1 + h.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2 + h.2) - g₁ (ζ₀.2 + h.2) * h.1) +
        ((g₁ (ζ₀.2 + h.2) - g₁ ζ₀.2) * h.1) +
        (G (ζ₀.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2) - G₂ * h.2)‖
      ≤ ‖G (ζ₀.1 + h.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2 + h.2) - g₁ (ζ₀.2 + h.2) * h.1‖ +
        ‖(g₁ (ζ₀.2 + h.2) - g₁ ζ₀.2) * h.1‖ +
        ‖G (ζ₀.1, ζ₀.2 + h.2) - G (ζ₀.1, ζ₀.2) - G₂ * h.2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (c / 3) * ‖h‖ + (c / 3) * ‖h‖ + (c / 3) * ‖h‖ :=
          add_le_add (add_le_add hrem1' hrem3) hrem2
    _ = c * ‖h‖ := by ring

/-- Joint holomorphicity of directional derivatives `ζ ↦ fderiv ℂ F ζ v` on open `U ⊆ ℂ × ℂ`. -/
theorem DifferentiableOn.fderiv_apply_prod
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {F : ℂ × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (v : ℂ × ℂ) :
    DifferentiableOn ℂ (fun ζ => fderiv ℂ F ζ v) U := by
  intro ζ₀ hζ₀
  have hcont_at : ContinuousAt F ζ₀ := (hF.differentiableAt (hU.mem_nhds hζ₀)).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hbounded₀⟩ :=
    Metric.eventually_nhds_iff.mp ((continuous_norm.continuousAt.comp hcont_at).eventually
      (gt_mem_nhds (lt_add_one ‖F ζ₀‖)))
  obtain ⟨δ₁, hδ₁_pos, hballU⟩ := Metric.isOpen_iff.mp hU ζ₀ hζ₀
  let r : ℝ := min δ₀ δ₁ / (4 * (‖v‖ + 1))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_mul : 3 * r * (‖v‖ + 1) < min δ₀ δ₁ := by
    dsimp only [r]
    have hpos : 0 < ‖v‖ + 1 := by positivity
    have hmin : 0 < min δ₀ δ₁ := lt_min hδ₀_pos hδ₁_pos
    calc 3 * (min δ₀ δ₁ / (4 * (‖v‖ + 1))) * (‖v‖ + 1)
        = (3 / 4 : ℝ) * min δ₀ δ₁ := by field_simp [hpos.ne']
      _ < min δ₀ δ₁ := by linarith
  let M : ℝ := ‖F ζ₀‖ + 1
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hF_le : ∀ w : ℂ × ℂ, dist w ζ₀ < 3 * r * (‖v‖ + 1) → w ∈ U ∧ ‖F w‖ ≤ M := by
    intro w hw
    have hmin := lt_trans hw hr_mul
    exact ⟨hballU (lt_of_lt_of_le hmin (min_le_right _ _)),
      le_of_lt (hbounded₀ (lt_of_lt_of_le hmin (min_le_left _ _)))⟩
  -- Approximate `ζ ↦ fderiv ℂ F ζ v` uniformly on `ball ζ₀ r` by holomorphic difference quotients
  let η : ℕ → ℝ := fun n => (r / 2) / (n + 1 : ℝ)
  have hη_pos : ∀ n, 0 < η n := fun n => by dsimp only [η]; positivity
  have hη_le : ∀ n, η n ≤ r / 2 := fun n => by
    dsimp only [η]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos n)
  let Q : ℕ → ℂ × ℂ → ℂ := fun n ζ => ((η n : ℂ)⁻¹) * (F (ζ + (η n : ℂ) • v) - F ζ)
  have hQ_diff : ∀ n, DifferentiableOn ℂ (Q n) (ball ζ₀ r) := by
    intro n
    have hsub1 : ∀ ζ ∈ ball ζ₀ r, ζ + (η n : ℂ) • v ∈ U := by
      intro ζ hζ
      apply (hF_le _ ?_).1
      rw [mem_ball] at hζ
      calc dist (ζ + (η n : ℂ) • v) ζ₀
          ≤ dist (ζ + (η n : ℂ) • v) ζ + dist ζ ζ₀ := dist_triangle _ _ _
        _ = ‖(η n : ℂ) • v‖ + dist ζ ζ₀ := by rw [dist_eq_norm, add_sub_cancel_left]
        _ = η n * ‖v‖ + dist ζ ζ₀ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hη_pos n).le]
        _ < (r / 2) * ‖v‖ + r := add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_right (hη_le n) (norm_nonneg v)) hζ
        _ < 3 * r * (‖v‖ + 1) := by nlinarith [hr_pos, norm_nonneg v]
    have hsub0 : ball ζ₀ r ⊆ U := fun ζ hζ =>
      (hF_le ζ (lt_trans hζ (by nlinarith [hr_pos, norm_nonneg v]))).1
    have hd_shift : DifferentiableOn ℂ (fun ζ => F (ζ + (η n : ℂ) • v)) (ball ζ₀ r) :=
      hF.comp (differentiable_id.add_const _).differentiableOn hsub1
    exact (hd_shift.sub (hF.mono hsub0)).const_mul _
  have hunif : TendstoUniformlyOn Q (fun ζ => fderiv ℂ F ζ v) atTop (ball ζ₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim0 : Tendsto (fun n : ℕ => (6 * M / r ^ 2) * η n) atTop (𝓝 0) := by
      have : (fun n : ℕ => (6 * M / r ^ 2) * η n) =
          fun n : ℕ => (3 * M / r) * ((n + 1 : ℝ)⁻¹) := by
        ext n; dsimp only [η]; field_simp [hr_pos.ne']; ring
      rw [this]
      have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      convert hinv.const_mul (3 * M / r) using 1
      congr 1
      ring
    filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with n hn ζ hζ
    rw [dist_eq_norm, norm_sub_rev]
    let g_ζ : ℂ → ℂ := fun t => F (ζ + t • v)
    have hg_diff : DifferentiableOn ℂ g_ζ (closedBall (0 : ℂ) (2 * r)) := by
      intro t ht
      rw [mem_closedBall, dist_zero_right] at ht
      have hmem : ζ + t • v ∈ U := by
        apply (hF_le _ ?_).1
        rw [mem_ball] at hζ
        calc dist (ζ + t • v) ζ₀ ≤ ‖t • v‖ + dist ζ ζ₀ := by
              simpa only [dist_eq_norm, add_sub_cancel_left] using dist_triangle (ζ + t • v) ζ ζ₀
          _ = ‖t‖ * ‖v‖ + dist ζ ζ₀ := by rw [norm_smul]
          _ < (2 * r) * ‖v‖ + r := add_lt_add_of_le_of_lt
              (mul_le_mul_of_nonneg_right ht (norm_nonneg v)) hζ
          _ < 3 * r * (‖v‖ + 1) := by nlinarith [hr_pos, norm_nonneg v]
      have hd_F : DifferentiableAt ℂ F (ζ + t • v) := hF.differentiableAt (hU.mem_nhds hmem)
      exact (hd_F.comp t (differentiableAt_const ζ |>.add
        (differentiableAt_id.smul_const v))).differentiableWithinAt
    have hg_bnd : ∀ t ∈ closedBall (0 : ℂ) (2 * r), ‖g_ζ t‖ ≤ M := by
      intro t ht
      rw [mem_closedBall, dist_zero_right] at ht
      apply (hF_le _ ?_).2
      rw [mem_ball] at hζ
      calc dist (ζ + t • v) ζ₀ ≤ ‖t • v‖ + dist ζ ζ₀ := by
            simpa only [dist_eq_norm, add_sub_cancel_left] using dist_triangle (ζ + t • v) ζ ζ₀
        _ = ‖t‖ * ‖v‖ + dist ζ ζ₀ := by rw [norm_smul]
        _ < (2 * r) * ‖v‖ + r := add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_right ht (norm_nonneg v)) hζ
        _ < 3 * r * (‖v‖ + 1) := by nlinarith [hr_pos, norm_nonneg v]
    have hg'0 : deriv g_ζ 0 = fderiv ℂ F ζ v := by
      have hmem : ζ ∈ U := (hF_le ζ (lt_trans hζ (by nlinarith [hr_pos, norm_nonneg v]))).1
      have hd_F : HasFDerivAt F (fderiv ℂ F ζ) (ζ + (0 : ℂ) • v) := by
        simpa only [zero_smul, add_zero] using (hF.differentiableAt (hU.mem_nhds hmem)).hasFDerivAt
      have hd_lin : HasDerivAt (fun t : ℂ => ζ + t • v) v 0 := by
        simpa only [one_smul, zero_add] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add ζ
      exact (hd_F.comp_hasDerivAt (0 : ℂ) hd_lin).deriv
    have hrem := holomorphic_quadratic_taylor_remainder hr_pos hM_nn hg_diff hg_bnd
      (w := (η n : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg (hη_pos n).le]; exact hη_le n)
    rw [zero_add, Complex.norm_real, Real.norm_of_nonneg (hη_pos n).le] at hrem
    have hquot : Q n ζ - fderiv ℂ F ζ v =
        (η n : ℂ)⁻¹ * (g_ζ (η n : ℂ) - g_ζ 0 - deriv g_ζ 0 * (η n : ℂ)) := by
      have hne : (η n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη_pos n).ne'
      dsimp only [Q, g_ζ]
      rw [hg'0]
      simp only [zero_smul, add_zero]
      field_simp [hne]
    rw [hquot, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hη_pos n).le]
    calc (η n)⁻¹ * ‖g_ζ (η n : ℂ) - g_ζ 0 - deriv g_ζ 0 * (η n : ℂ)‖
        ≤ (η n)⁻¹ * ((6 * M / r ^ 2) * (η n) ^ 2) :=
          mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr (hη_pos n).le)
      _ = (6 * M / r ^ 2) * η n := by field_simp [(hη_pos n).ne']
      _ < ε := hn
  have hcont_lim : ContinuousOn (fun ζ => fderiv ℂ F ζ v) (ball ζ₀ r) :=
    hunif.continuousOn (Frequently.of_forall fun n => (hQ_diff n).continuousOn)
  have hd_sep1 : ∀ w₀ ∈ ball ζ₀ r, DifferentiableAt ℂ (fun z₁ => fderiv ℂ F (z₁, w₀.2) v) w₀.1 := by
    intro w₀ hw₀
    let U₁ : Set ℂ := { z₁ | (z₁, w₀.2) ∈ ball ζ₀ r }
    have hU₁ : IsOpen U₁ := isOpen_ball.preimage (continuous_id.prodMk continuous_const)
    have hunif1 : TendstoUniformlyOn (fun n z₁ => Q n (z₁, w₀.2))
        (fun z₁ => fderiv ℂ F (z₁, w₀.2) v) atTop U₁ :=
      hunif.comp (fun z₁ => (z₁, w₀.2))
    have hQ1 : ∀ n, DifferentiableOn ℂ (fun z₁ => Q n (z₁, w₀.2)) U₁ :=
      fun n => (hQ_diff n).comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn
        (fun _ h => h)
    exact (differentiableOn_of_tendstoUniformlyOn_1d hU₁ hQ1 hunif1).differentiableAt
      (hU₁.mem_nhds hw₀)
  have hd_sep2 : ∀ w₀ ∈ ball ζ₀ r, DifferentiableAt ℂ (fun z₂ => fderiv ℂ F (w₀.1, z₂) v) w₀.2 := by
    intro w₀ hw₀
    let U₂ : Set ℂ := { z₂ | (w₀.1, z₂) ∈ ball ζ₀ r }
    have hU₂ : IsOpen U₂ := isOpen_ball.preimage (continuous_const.prodMk continuous_id)
    have hunif2 : TendstoUniformlyOn (fun n z₂ => Q n (w₀.1, z₂))
        (fun z₂ => fderiv ℂ F (w₀.1, z₂) v) atTop U₂ :=
      hunif.comp (fun z₂ => (w₀.1, z₂))
    have hQ2 : ∀ n, DifferentiableOn ℂ (fun z₂ => Q n (w₀.1, z₂)) U₂ :=
      fun n => (hQ_diff n).comp ((differentiable_const _).prodMk differentiable_id).differentiableOn
        (fun _ h => h)
    exact (differentiableOn_of_tendstoUniformlyOn_1d hU₂ hQ2 hunif2).differentiableAt
      (hU₂.mem_nhds hw₀)
  have hdiff_ball := differentiableOn_prod_of_continuous_separately isOpen_ball hcont_lim hd_sep1 hd_sep2
  exact (hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).differentiableWithinAt

/-- 2D complex analytic uniqueness from real displacements: two holomorphic functions on `cBall ρ`
that agree on all small real inputs `(u, v)` (`u² + v² < ρ₀²`, `0 < ρ₀ ≤ ρ`) agree on all of `cBall ρ`. -/
theorem eqOn_cBall_of_real
    {ρ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    {F₁ F₂ : ℂ × ℂ → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ (cBall ρ))
    (hF₂ : DifferentiableOn ℂ F₂ (cBall ρ))
    (hreal : ∀ u v : ℝ, u ^ 2 + v ^ 2 < ρ₀ ^ 2 → F₁ ((u : ℂ), (v : ℂ)) = F₂ ((u : ℂ), (v : ℂ))) :
    ∀ ζ ∈ cBall ρ, F₁ ζ = F₂ ζ := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ₀ hρ
  -- Step 1: extend from `(u, v) ∈ ℝ × ℝ` (`|v| < ρ₀ / 2`) to `(ζ₁, v) ∈ ℂ × ℝ` (`‖ζ₁‖² + v² < ρ²`)
  have hstep1 : ∀ (v : ℝ), |v| < ρ₀ / 2 → ∀ ζ₁ : ℂ, ‖ζ₁‖ ^ 2 + v ^ 2 < ρ ^ 2 →
      F₁ (ζ₁, (v : ℂ)) = F₂ (ζ₁, (v : ℂ)) := by
    intro v hv ζ₁ hζ₁
    have hv_sq : v ^ 2 < ρ ^ 2 := by
      have : |v| < ρ := lt_of_lt_of_le (lt_trans hv (half_lt_self hρ₀)) hρ
      rwa [← sq_abs, sq_lt_sq, abs_of_pos hρ_pos, abs_abs]
    let r₁ : ℝ := Real.sqrt (ρ ^ 2 - v ^ 2)
    have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by linarith)
    have hsub1 : ∀ z ∈ ball (0 : ℂ) r₁, (z, (v : ℂ)) ∈ cBall ρ := by
      intro z hz
      rw [mem_ball, dist_zero_right] at hz
      unfold cBall
      change ‖z‖ ^ 2 + ‖(v : ℂ)‖ ^ 2 < ρ ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsq : ‖z‖ ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ hz (norm_nonneg z) (by norm_num)
      dsimp only [r₁] at hsq
      rw [Real.sq_sqrt (by linarith)] at hsq
      linarith
    have ha1 : AnalyticOnNhd ℂ (fun z => F₁ (z, (v : ℂ))) (ball 0 r₁) :=
      (hF₁.comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn hsub1).analyticOnNhd
        isOpen_ball
    have ha2 : AnalyticOnNhd ℂ (fun z => F₂ (z, (v : ℂ))) (ball 0 r₁) :=
      (hF₂.comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn hsub1).analyticOnNhd
        isOpen_ball
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F₁ (z, (v : ℂ)) = F₂ (z, (v : ℂ)) := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hV_open, h0V, hVU⟩ := hU
      obtain ⟨δ, hδ_pos, hballV⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
      let u₀ : ℝ := min (δ / 2) (ρ₀ / 2)
      have hu₀_pos : 0 < u₀ := lt_min (half_pos hδ_pos) (half_pos hρ₀)
      refine ⟨(u₀ : ℂ), hVU ⟨hballV ?_, Complex.ofReal_ne_zero.mpr hu₀_pos.ne'⟩, ?_⟩
      · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu₀_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      · apply hreal u₀ v
        have hu_lt : u₀ ≤ ρ₀ / 2 := min_le_right _ _
        have hv_sq0 : v ^ 2 < (ρ₀ / 2) ^ 2 := by
          rw [← sq_abs]
          exact pow_lt_pow_left₀ hv (abs_nonneg v) (by norm_num)
        nlinarith
    have heq := ha1.eqOn_of_preconnected_of_frequently_eq ha2 (convex_ball 0 r₁).isPreconnected
      (mem_ball_self hr₁_pos) hfreq
    apply heq
    rw [mem_ball, dist_zero_right]
    rw [← Real.sqrt_sq (norm_nonneg ζ₁)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  -- Step 2: fix `(ζ₁, ζ₂) ∈ cBall ρ` and analytically continue in the second variable
  intro ⟨ζ₁, ζ₂⟩ hζ
  change ‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2 < ρ ^ 2 at hζ
  let r₂ : ℝ := Real.sqrt (ρ ^ 2 - ‖ζ₁‖ ^ 2)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖ζ₂‖])
  have hsub2 : ∀ w ∈ ball (0 : ℂ) r₂, (ζ₁, w) ∈ cBall ρ := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hw
    change ‖ζ₁‖ ^ 2 + ‖w‖ ^ 2 < ρ ^ 2
    have hsq : ‖w‖ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg w) (by norm_num)
    dsimp only [r₂] at hsq
    rw [Real.sq_sqrt (by linarith [sq_nonneg ‖ζ₂‖])] at hsq
    linarith
  have hb1 : AnalyticOnNhd ℂ (fun w => F₁ (ζ₁, w)) (ball 0 r₂) :=
    (hF₁.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn hsub2).analyticOnNhd
      isOpen_ball
  have hb2 : AnalyticOnNhd ℂ (fun w => F₂ (ζ₁, w)) (ball 0 r₂) :=
    (hF₂.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn hsub2).analyticOnNhd
      isOpen_ball
  have hfreq2 : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F₁ (ζ₁, w) = F₂ (ζ₁, w) := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := hU
    obtain ⟨δ, hδ_pos, hballV⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    let v₀ : ℝ := min (min (δ / 2) (r₂ / 2)) (ρ₀ / 4)
    have hv₀_pos : 0 < v₀ := lt_min (lt_min (half_pos hδ_pos) (half_pos hr₂_pos)) (by positivity)
    refine ⟨(v₀ : ℂ), hVU ⟨hballV ?_, Complex.ofReal_ne_zero.mpr hv₀_pos.ne'⟩, ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hv₀_pos.le]
      exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ_pos)
    · apply hstep1 v₀
      · rw [abs_of_pos hv₀_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · have hv_r₂ : v₀ < r₂ :=
          lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hr₂_pos)
        have hsq : v₀ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ hv_r₂ hv₀_pos.le (by norm_num)
        dsimp only [r₂] at hsq
        rw [Real.sq_sqrt (by linarith [sq_nonneg ‖ζ₂‖])] at hsq
        linarith
  have heq2 := hb1.eqOn_of_preconnected_of_frequently_eq hb2 (convex_ball 0 r₂).isPreconnected
    (mem_ball_self hr₂_pos) hfreq2
  apply heq2
  rw [mem_ball, dist_zero_right]
  rw [← Real.sqrt_sq (norm_nonneg ζ₂)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-! ### 3. Univariate Cauchy Taylor truncation and `ℂ[X]` root-avoidance ratio bound -/

/-- Degree-`D` Taylor polynomial approximation of `g : ℂ → ℂ` on `closedBall c (2 d)` from a bound
`‖g w‖ ≤ M` on `closedBall c (4 d)` (`g` holomorphic on `ball c (5 d)`), with error `≤ M * 2^{-D}`. -/
theorem taylor_poly_approx_on_closedBall
    {g : ℂ → ℂ} {c : ℂ} {d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (ball c (5 * d)))
    (hgb : ∀ w ∈ closedBall c (4 * d), ‖g w‖ ≤ M) (D : ℕ) :
    ∃ p : Polynomial ℂ,
      p.natDegree ≤ D ∧
      ∀ z ∈ closedBall c (2 * d),
        ‖g z - p.eval z‖ ≤ M * ((2 : ℝ)⁻¹) ^ D := by
  let a_n : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n g c
  let p : Polynomial ℂ :=
    ∑ n ∈ Finset.range (D + 1), Polynomial.C (a_n n) * (Polynomial.X - Polynomial.C c) ^ n
  have hdeg : p.natDegree ≤ D := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun n hn => ?_)
    rw [Finset.mem_range] at hn
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    omega
  refine ⟨p, hdeg, fun z hz => ?_⟩
  have hz_ball : z ∈ ball c (5 * d) := by
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hhasSum : HasSum (fun n : ℕ => a_n n * (z - c) ^ n) (g z) := by
    have H := Complex.hasSum_taylorSeries_on_ball hg hz_ball
    convert H using 1
    ext n
    simp only [a_n, smul_eq_mul]
    ring
  have hp_eval : p.eval z = ∑ n ∈ Finset.range (D + 1), a_n n * (z - c) ^ n := by
    simp [p, Polynomial.eval_finsetSum]
  have htail_sum : HasSum (fun m : ℕ => a_n (m + (D + 1)) * (z - c) ^ (m + (D + 1)))
      (g z - p.eval z) := by
    rw [hp_eval]
    refine (hasSum_nat_add_iff (f := fun n : ℕ => a_n n * (z - c) ^ n) (D + 1)).mpr ?_
    rw [sub_add_cancel]
    exact hhasSum
  have h4d_sub : closedBall c (4 * d) ⊆ ball c (5 * d) :=
    closedBall_subset_ball (by linarith)
  have hterm_le : ∀ m : ℕ,
      ‖a_n (m + (D + 1)) * (z - c) ^ (m + (D + 1))‖ ≤ M * ((2 : ℝ)⁻¹) ^ (m + (D + 1)) := by
    intro m
    let k := m + (D + 1)
    have hk_cauchy := SmallParameterStandardMap.KAM.norm_iteratedDeriv_le_of_closedBall
      (hg.mono h4d_sub) (by positivity : 0 < 4 * d) Subset.rfl hgb k
    have han_le : ‖a_n k‖ ≤ M / (4 * d) ^ k := by
      dsimp only [a_n]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k g c‖
          ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * M / (4 * d) ^ k) :=
            mul_le_mul_of_nonneg_left hk_cauchy (inv_nonneg.mpr hfac_pos.le)
        _ = M / (4 * d) ^ k := by field_simp [hfac_pos.ne']
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [norm_mul, norm_pow]
    calc ‖a_n k‖ * ‖z - c‖ ^ k
        ≤ (M / (4 * d) ^ k) * (2 * d) ^ k :=
          mul_le_mul han_le (pow_le_pow_left₀ (norm_nonneg _) hz k) (by positivity) (by positivity)
      _ = M * ((2 * d) / (4 * d)) ^ k := by rw [div_pow]; ring
      _ = M * ((2 : ℝ)⁻¹) ^ k := by
          congr 2
          field_simp [hd.ne']
          norm_num
  have hgeom : HasSum (fun m : ℕ => M * ((2 : ℝ)⁻¹) ^ (m + (D + 1))) (M * ((2 : ℝ)⁻¹) ^ D) := by
    have hg0 : HasSum (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) 2 := by
      convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) using 1
      norm_num
    have hrew : (fun m : ℕ => M * ((2 : ℝ)⁻¹) ^ (m + (D + 1))) =
        fun m : ℕ => (M * ((2 : ℝ)⁻¹) ^ (D + 1)) * ((2 : ℝ)⁻¹) ^ m := by
      ext m; rw [pow_add]; ring
    rw [hrew]
    have hmul := hg0.mul_left (M * ((2 : ℝ)⁻¹) ^ (D + 1))
    have hval : M * ((2 : ℝ)⁻¹) ^ (D + 1) * 2 = M * ((2 : ℝ)⁻¹) ^ D := by
      rw [pow_succ]; ring
    rwa [hval] at hmul
  rw [← htail_sum.tsum_eq]
  exact tsum_of_norm_bounded hgeom hterm_le

/-- Polynomial root-avoidance ratio bound (`R06` L48–49): for any `p : ℂ[X]` with `p.natDegree ≤ D`,
`0 < δ`, and `0 ≤ ρ`, outside a measurable union `badSet ⊆ ℝ` of at most `D` open intervals of length
`2 δ` (`volume badSet ≤ 2 D δ`), every `x ∉ badSet` and `‖w‖ ≤ ρ` satisfy
`‖p.eval (x + w)‖ ≤ exp(D * ρ / δ) * ‖p.eval x‖`. -/
theorem poly_root_avoidance_ratio_bound
    (p : Polynomial ℂ) {D : ℕ} (hdeg : p.natDegree ≤ D)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ) :
    ∃ badSet : Set ℝ,
      MeasurableSet badSet ∧
      volume badSet ≤ ENNReal.ofReal (2 * (D : ℝ) * δ) ∧
      ∀ (x : ℝ), x ∉ badSet → ∀ (w : ℂ), ‖w‖ ≤ ρ →
        ‖p.eval ((x : ℂ) + w)‖ ≤ Real.exp ((D : ℝ) * (ρ / δ)) * ‖p.eval (x : ℂ)‖ := by
  classical
  let badSet : Set ℝ := ⋃ α ∈ p.roots.toFinset, Set.Ioo (α.re - δ) (α.re + δ)
  have hmeas : MeasurableSet badSet :=
    Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioo)
  have hcard_roots : p.roots.card ≤ D := p.card_roots'.trans hdeg
  have hcard_fin : p.roots.toFinset.card ≤ D :=
    (Multiset.toFinset_card_le p.roots).trans hcard_roots
  have hvol : volume badSet ≤ ENNReal.ofReal (2 * (D : ℝ) * δ) := by
    calc volume badSet
        ≤ ∑ α ∈ p.roots.toFinset, volume (Set.Ioo (α.re - δ) (α.re + δ)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _α ∈ p.roots.toFinset, ENNReal.ofReal (2 * δ) := by
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [Real.volume_Ioo]
          congr 1; ring
      _ = (p.roots.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((p.roots.toFinset.card : ℝ) * (2 * δ)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * (D : ℝ) * δ) := by
          apply ENNReal.ofReal_le_ofReal
          have hc : (p.roots.toFinset.card : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hcard_fin
          nlinarith
  refine ⟨badSet, hmeas, hvol, fun x hx w hw => ?_⟩
  by_cases hp0 : p = 0
  · subst hp0; simp
  · have hsplit := (IsAlgClosed.splits p).eq_prod_roots
    have heval : ∀ z : ℂ, ‖p.eval z‖ =
        ‖p.leadingCoeff‖ * (p.roots.map (fun α : ℂ => ‖z - α‖)).prod := by
      intro z
      conv_lhs => rw [hsplit]
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      congr 1
      induction p.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          norm_mul, ← ih]
        simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [heval ((x : ℂ) + w), heval (x : ℂ)]
    have hdist : ∀ α ∈ p.roots, δ ≤ ‖(x : ℂ) - α‖ := by
      intro α hα
      have hnot : x ∉ Set.Ioo (α.re - δ) (α.re + δ) := by
        intro hmem
        exact hx (Set.mem_iUnion₂.mpr ⟨α, Multiset.mem_toFinset.mpr hα, hmem⟩)
      have habs : δ ≤ |x - α.re| := by
        rw [Set.mem_Ioo, not_and_or] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      calc δ ≤ |x - α.re| := habs
        _ = |((x : ℂ) - α).re| := by simp
        _ ≤ ‖(x : ℂ) - α‖ := Complex.abs_re_le_norm _
    have hfactor : ∀ α ∈ p.roots,
        ‖(x : ℂ) + w - α‖ ≤ Real.exp (ρ / δ) * ‖(x : ℂ) - α‖ := by
      intro α hα
      have hdα := hdist α hα
      have hdα_pos : 0 < ‖(x : ℂ) - α‖ := lt_of_lt_of_le hδ hdα
      have hw_rel : ‖w‖ ≤ (ρ / δ) * ‖(x : ℂ) - α‖ := by
        calc ‖w‖ ≤ ρ := hw
          _ = (ρ / δ) * δ := by field_simp [hδ.ne']
          _ ≤ (ρ / δ) * ‖(x : ℂ) - α‖ := mul_le_mul_of_nonneg_left hdα (div_nonneg hρ hδ.le)
      calc ‖(x : ℂ) + w - α‖ = ‖((x : ℂ) - α) + w‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ) - α‖ + ‖w‖ := norm_add_le _ _
        _ ≤ ‖(x : ℂ) - α‖ + (ρ / δ) * ‖(x : ℂ) - α‖ := add_le_add le_rfl hw_rel
        _ = (1 + ρ / δ) * ‖(x : ℂ) - α‖ := by ring
        _ ≤ Real.exp (ρ / δ) * ‖(x : ℂ) - α‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            linarith [Real.add_one_le_exp (ρ / δ)]
    have hprod_le :
        (p.roots.map (fun α : ℂ => ‖(x : ℂ) + w - α‖)).prod ≤
          (Real.exp (ρ / δ)) ^ p.roots.card *
            (p.roots.map (fun α : ℂ => ‖(x : ℂ) - α‖)).prod := by
      have : ∀ s : Multiset ℂ,
          (∀ α ∈ s, ‖(x : ℂ) + w - α‖ ≤ Real.exp (ρ / δ) * ‖(x : ℂ) - α‖) →
          (s.map (fun α : ℂ => ‖(x : ℂ) + w - α‖)).prod ≤
            (Real.exp (ρ / δ)) ^ s.card * (s.map (fun α : ℂ => ‖(x : ℂ) - α‖)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
          have ha := hs a (Multiset.mem_cons_self a s)
          have hrest := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
          have hprod_nn : 0 ≤ (s.map (fun α : ℂ => ‖(x : ℂ) + w - α‖)).prod :=
            Multiset.prod_nonneg (fun r hr => by
              obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg _)
          calc ‖(x : ℂ) + w - a‖ * (s.map (fun α : ℂ => ‖(x : ℂ) + w - α‖)).prod
              ≤ (Real.exp (ρ / δ) * ‖(x : ℂ) - a‖) *
                  ((Real.exp (ρ / δ)) ^ s.card * (s.map (fun α : ℂ => ‖(x : ℂ) - α‖)).prod) :=
                mul_le_mul ha hrest hprod_nn (by positivity)
            _ = Real.exp (ρ / δ) ^ s.card * Real.exp (ρ / δ) *
                  (‖(x : ℂ) - a‖ * (s.map (fun α : ℂ => ‖(x : ℂ) - α‖)).prod) := by ring
      exact this p.roots hfactor
    have hexp_pow : (Real.exp (ρ / δ)) ^ p.roots.card ≤ Real.exp ((D : ℝ) * (ρ / δ)) := by
      rw [← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_roots) (div_nonneg hρ hδ.le)
    calc ‖p.leadingCoeff‖ * (p.roots.map (fun α : ℂ => ‖(x : ℂ) + w - α‖)).prod
        ≤ ‖p.leadingCoeff‖ * ((Real.exp (ρ / δ)) ^ p.roots.card *
            (p.roots.map (fun α : ℂ => ‖(x : ℂ) - α‖)).prod) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ ≤ ‖p.leadingCoeff‖ * (Real.exp ((D : ℝ) * (ρ / δ)) *
            (p.roots.map (fun α : ℂ => ‖(x : ℂ) - α‖)).prod) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_right hexp_pow
          exact Multiset.prod_nonneg (fun r hr => by
            obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg _)
      _ = Real.exp ((D : ℝ) * (ρ / δ)) *
            (‖p.leadingCoeff‖ * (p.roots.map (fun α : ℂ => ‖(x : ℂ) - α‖)).prod) := by ring

/-! ### 4. Isotropic homogeneous Taylor expansion and `(4 D + 1)`-direction DFT bound (`R06` L52–56) -/

/-- The `l`-th radial derivative `iteratedDeriv l (fun w => G (w • v)) 0` of any 2-variable holomorphic
function `G` near `(0, 0)` expands in the isotropic basis `(v.1 + i v.2)^j (v.1 - i v.2)^{l - j}`. -/
lemma isotropic_radial_iteratedDeriv (l : ℕ) :
    ∀ {U : Set (ℂ × ℂ)}, IsOpen U → ((0 : ℂ), (0 : ℂ)) ∈ U →
      ∀ {G : ℂ × ℂ → ℂ}, DifferentiableOn ℂ G U →
        ∃ c : Fin (l + 1) → ℂ, ∀ v : ℂ × ℂ,
          iteratedDeriv l (fun w : ℂ => G (w • v)) 0 =
            ∑ j : Fin (l + 1),
              c j * (v.1 + Complex.I * v.2) ^ j.val * (v.1 - Complex.I * v.2) ^ (l - j.val) := by
  induction l with
  | zero =>
    intro U _ _ G _
    refine ⟨fun _ => G (0, 0), fun v => ?_⟩
    have h0v : (0 : ℂ) • v = ((0 : ℂ), (0 : ℂ)) := Prod.ext (zero_mul _) (zero_mul _)
    simp [h0v]
  | succ l ih =>
    intro U hU h0U G hG
    let G₁ : ℂ × ℂ → ℂ := fun ζ => fderiv ℂ G ζ (1, 0)
    let G₂ : ℂ × ℂ → ℂ := fun ζ => fderiv ℂ G ζ (0, 1)
    have hG₁ : DifferentiableOn ℂ G₁ U := DifferentiableOn.fderiv_apply_prod hU hG (1, 0)
    have hG₂ : DifferentiableOn ℂ G₂ U := DifferentiableOn.fderiv_apply_prod hU hG (0, 1)
    obtain ⟨c₁, hc₁⟩ := ih hU h0U hG₁
    obtain ⟨c₂, hc₂⟩ := ih hU h0U hG₂
    -- Build coefficients `c : Fin (l + 2) → ℂ`
    let α₁ : ℕ → ℂ := fun k => if hk : k ≤ l then c₁ ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    let α₂ : ℕ → ℂ := fun k => if hk : k ≤ l then c₂ ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    let c : Fin (l + 2) → ℂ := fun j =>
      ((2 : ℂ)⁻¹ * ((if 1 ≤ j.val then α₁ (j.val - 1) else 0) + α₁ j.val)) +
      ((-Complex.I * (2 : ℂ)⁻¹) * ((if 1 ≤ j.val then α₂ (j.val - 1) else 0) - α₂ j.val))
    refine ⟨c, fun v => ?_⟩
    -- Relate `deriv (fun w => G (w • v))` near `0` to `v.1 * G₁ (w • v) + v.2 * G₂ (w • v)`
    let W_v : Set ℂ := { w : ℂ | w • v ∈ U }
    have hWv_open : IsOpen W_v :=
      hU.preimage (continuous_id.smul continuous_const)
    have h0Wv : (0 : ℂ) ∈ W_v := by
      change (0 : ℂ) • v ∈ U
      have h0v : (0 : ℂ) • v = ((0 : ℂ), (0 : ℂ)) := Prod.ext (zero_mul _) (zero_mul _)
      rwa [h0v]
    have hder_eq : ∀ w ∈ W_v,
        deriv (fun u : ℂ => G (u • v)) w = v.1 * G₁ (w • v) + v.2 * G₂ (w • v) := by
      intro w hw
      have hd_G := (hG.differentiableAt (hU.mem_nhds hw)).hasFDerivAt
      have hd_smul : HasDerivAt (fun u : ℂ => u • v) v w := by
        simpa only [one_smul] using (hasDerivAt_id' w).smul_const v
      have hcomp := (hd_G.comp_hasDerivAt w hd_smul).deriv
      change deriv (fun u : ℂ => G (u • v)) w = (fderiv ℂ G (w • v)) v at hcomp
      rw [hcomp]
      have hv_split : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by
        ext <;> simp
      nth_rw 2 [hv_split]
      rw [(fderiv ℂ G (w • v)).map_add, (fderiv ℂ G (w • v)).map_smul,
        (fderiv ℂ G (w • v)).map_smul]
      rfl
    have hev : deriv (fun u : ℂ => G (u • v)) =ᶠ[𝓝 (0 : ℂ)]
        fun w => v.1 * G₁ (w • v) + v.2 * G₂ (w • v) :=
      Filter.eventually_of_mem (hWv_open.mem_nhds h0Wv) hder_eq
    have hsmul_diffOn : ∀ S : Set ℂ, DifferentiableOn ℂ (fun w : ℂ => w • v) S :=
      fun _ w _ => ((hasDerivAt_id' w).smul_const v).differentiableAt.differentiableWithinAt
    have hdiff_G1v : ContDiffAt ℂ l (fun w : ℂ => G₁ (w • v)) 0 := by
      have hd1 : DifferentiableOn ℂ (fun w : ℂ => G₁ (w • v)) W_v :=
        hG₁.comp (hsmul_diffOn W_v) (fun _ h => h)
      exact ((hd1.analyticOnNhd hWv_open) 0 h0Wv).contDiffAt
    have hdiff_G2v : ContDiffAt ℂ l (fun w : ℂ => G₂ (w • v)) 0 := by
      have hd2 : DifferentiableOn ℂ (fun w : ℂ => G₂ (w • v)) W_v :=
        hG₂.comp (hsmul_diffOn W_v) (fun _ h => h)
      exact ((hd2.analyticOnNhd hWv_open) 0 h0Wv).contDiffAt
    have hpi_add : (fun w : ℂ => v.1 * G₁ (w • v) + v.2 * G₂ (w • v)) =
        (fun w => v.1 * G₁ (w • v)) + (fun w => v.2 * G₂ (w • v)) := rfl
    have hcd1 : ContDiffAt ℂ l (fun w : ℂ => v.1 * G₁ (w • v)) 0 :=
      contDiffAt_const.mul hdiff_G1v
    have hcd2 : ContDiffAt ℂ l (fun w : ℂ => v.2 * G₂ (w • v)) 0 :=
      contDiffAt_const.mul hdiff_G2v
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, hpi_add,
      iteratedDeriv_add hcd1 hcd2,
      iteratedDeriv_const_mul v.1 hdiff_G1v, iteratedDeriv_const_mul v.2 hdiff_G2v, hc₁ v, hc₂ v]
    -- Algebraic polynomial identity in `z_+ = v.1 + I v.2` and `z_- = v.1 - I v.2`
    let zp : ℂ := v.1 + Complex.I * v.2
    let zm : ℂ := v.1 - Complex.I * v.2
    have hv1 : v.1 = (2 : ℂ)⁻¹ * (zp + zm) := by
      dsimp only [zp, zm]; ring
    have hv2 : v.2 = (-Complex.I * (2 : ℂ)⁻¹) * (zp - zm) := by
      dsimp only [zp, zm]
      calc v.2 = (-(Complex.I * Complex.I)) * v.2 := by rw [Complex.I_mul_I]; ring
        _ = (-Complex.I * (2 : ℂ)⁻¹) * ((v.1 + Complex.I * v.2) - (v.1 - Complex.I * v.2)) := by ring
    change v.1 * (∑ j : Fin (l + 1), c₁ j * zp ^ j.val * zm ^ (l - j.val)) +
        v.2 * (∑ j : Fin (l + 1), c₂ j * zp ^ j.val * zm ^ (l - j.val)) =
      ∑ j : Fin (l + 2), c j * zp ^ j.val * zm ^ (l + 1 - j.val)
    -- Shift-and-add helper for any `b : Fin (l + 1) → ℂ`
    have hshift : ∀ (b : Fin (l + 1) → ℂ),
        let β : ℕ → ℂ := fun k => if hk : k ≤ l then b ⟨k, Nat.lt_succ_of_le hk⟩ else 0
        (zp * ∑ j : Fin (l + 1), b j * zp ^ j.val * zm ^ (l - j.val) =
          ∑ j : Fin (l + 2), (if 1 ≤ j.val then β (j.val - 1) else 0) *
            zp ^ j.val * zm ^ (l + 1 - j.val)) ∧
        (zm * ∑ j : Fin (l + 1), b j * zp ^ j.val * zm ^ (l - j.val) =
          ∑ j : Fin (l + 2), β j.val * zp ^ j.val * zm ^ (l + 1 - j.val)) := by
      intro b β
      constructor
      · rw [Finset.mul_sum, Fin.sum_univ_succ (n := l + 1)]
        have h0_not : ¬ (1 ≤ (0 : ℕ)) := Nat.not_succ_le_zero 0
        simp only [Fin.val_zero, h0_not, ↓reduceIte, zero_mul, zero_add,
          Fin.val_succ, Nat.le_add_left, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj : j.val ≤ l := Nat.le_of_lt_succ j.isLt
        dsimp only [β]
        simp only [hj, ↓reduceDIte, Fin.eta, pow_succ, Nat.succ_sub_succ_eq_sub]
        ring
      · rw [Finset.mul_sum, Fin.sum_univ_castSucc (n := l + 1)]
        have hnot : ¬ (l + 1 ≤ l) := Nat.not_succ_le_self l
        dsimp only [β]
        simp only [Fin.val_last, hnot, ↓reduceDIte, zero_mul, add_zero, Fin.val_castSucc]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj : j.val ≤ l := Nat.le_of_lt_succ j.isLt
        simp only [hj, ↓reduceDIte, Fin.eta]
        have hsub_eq : l + 1 - j.val = (l - j.val) + 1 := by omega
        rw [hsub_eq, pow_succ]
        ring
    obtain ⟨hs1_p, hs1_m⟩ := hshift c₁
    obtain ⟨hs2_p, hs2_m⟩ := hshift c₂
    rw [hv1, hv2]
    have hexp1 : (2 : ℂ)⁻¹ * (zp + zm) * (∑ j : Fin (l + 1), c₁ j * zp ^ j.val * zm ^ (l - j.val)) =
        (2 : ℂ)⁻¹ * (zp * (∑ j : Fin (l + 1), c₁ j * zp ^ j.val * zm ^ (l - j.val)) +
          zm * (∑ j : Fin (l + 1), c₁ j * zp ^ j.val * zm ^ (l - j.val))) := by ring
    have hexp2 : (-Complex.I * (2 : ℂ)⁻¹) * (zp - zm) *
          (∑ j : Fin (l + 1), c₂ j * zp ^ j.val * zm ^ (l - j.val)) =
        (-Complex.I * (2 : ℂ)⁻¹) * (zp * (∑ j : Fin (l + 1), c₂ j * zp ^ j.val * zm ^ (l - j.val)) -
          zm * (∑ j : Fin (l + 1), c₂ j * zp ^ j.val * zm ^ (l - j.val))) := by ring
    rw [hexp1, hexp2, hs1_p, hs1_m, hs2_p, hs2_m,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [c, α₁, α₂]
    ring

/-- Discrete root-of-unity orthogonality on `Fin K` (`K ≥ 1`): for `m : ℤ` with `|m| < K`,
`∑_{k : Fin K} exp(2π i m k / K)` equals `K` if `m = 0` and `0` otherwise. -/
lemma dft_orthogonality_sum {K : ℕ} (hK : 1 ≤ K) {m : ℤ} (hm : m.natAbs < K) :
    (∑ k : Fin K, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k.val : ℂ) / (K : ℂ))) =
      if m = 0 then (K : ℂ) else 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · simp only [hm0, ↓reduceIte]
    let ω_m : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (K : ℂ))
    have hpow : ∀ k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (K : ℂ)) = ω_m ^ k := by
      intro k
      dsimp only [ω_m]
      rw [← Complex.exp_natCast_mul]
      congr 1; ring
    have hsum_range : (∑ k : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k.val : ℂ) / (K : ℂ))) =
        ∑ k ∈ Finset.range K, ω_m ^ k := by
      rw [Fin.sum_univ_eq_sum_range
        (fun n : ℕ => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (K : ℂ))) K]
      exact Finset.sum_congr rfl (fun k _ => hpow k)
    rw [hsum_range]
    have hω_ne1 : ω_m ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul_eq : (m : ℂ) = (n : ℂ) * (K : ℂ) := by
        have h1' : (2 * Real.pi * Complex.I) * ((m : ℂ) / (K : ℂ)) =
            (2 * Real.pi * Complex.I) * (n : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (K : ℂ))
              = 2 * Real.pi * Complex.I * (m : ℂ) / (K : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
        have h2' : (m : ℂ) / (K : ℂ) = (n : ℂ) := mul_left_cancel₀ h2pi_ne h1'
        exact (div_eq_iff hK_ne).mp h2'
      have hint : m = n * (K : ℤ) := by exact_mod_cast hmul_eq
      have habs : m.natAbs = n.natAbs * K := by
        rw [hint, Int.natAbs_mul, Int.natAbs_natCast]
      have hn0 : n.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        rw [h0, zero_mul] at hint
        exact hm0 hint
      have : K ≤ m.natAbs := by
        rw [habs]
        exact Nat.le_mul_of_pos_left K (Nat.pos_of_ne_zero hn0)
      omega
    have hω_K : ω_m ^ K = 1 := by
      rw [← hpow K]
      have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : 2 * Real.pi * Complex.I * (m : ℂ) * (K : ℂ) / (K : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hK_ne]
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hω_ne1, hω_K, sub_self, zero_div]

/-- **(4 D + 1)-Direction Isotropic DFT Variation Bound (`R06` L52–56)**:
If `h : ℂ × ℂ → ℂ` is holomorphic and bounded by `M_big` on `cBall R` (`0 < ρ ≤ R`), with high-order
tail `M_big * 900^{-D} ≤ 1/200` (`D ≥ 1`), and along each of the `4 D + 1` real unit directions
`u_k = (cos(2π k/(4D+1)), sin(2π k/(4D+1)))` satisfies `‖h (t • u_k)‖ ≤ 3 * T0` (`T0 ≥ 1`) for
`‖t‖ ≤ ρ`, then `‖h ζ - h (0, 0)‖ ≤ (1 / 25) * T0` for all `cNorm ζ ≤ ρ / 1000`. -/
theorem dft_isotropic_variation_bound
    {h : ℂ × ℂ → ℂ} {R ρ M_big T0 : ℝ} {D : ℕ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (_hM0 : 0 ≤ M_big) (hT0 : 1 ≤ T0) (hD : 1 ≤ D)
    (htail_small : M_big * ((900 : ℝ)⁻¹) ^ D ≤ (200 : ℝ)⁻¹)
    (hh_diff : DifferentiableOn ℂ h (cBall R))
    (hh_bnd : ∀ ζ ∈ cBall R, ‖h ζ‖ ≤ M_big)
    (hdir_bnd : ∀ k : Fin (4 * D + 1),
      let θ : ℝ := 2 * Real.pi * (k.val : ℝ) / ((4 * D + 1 : ℕ) : ℝ)
      let u_k : ℂ × ℂ := ((Real.cos θ : ℂ), (Real.sin θ : ℂ))
      ∀ t ∈ closedBall (0 : ℂ) ρ, ‖h (t • u_k)‖ ≤ 3 * T0) :
    ∀ ζ : ℂ × ℂ, cNorm ζ ≤ ρ / 1000 → ‖h ζ - h (0, 0)‖ ≤ (1 / 25 : ℝ) * T0 := by
  have hR_pos : 0 < R := lt_of_lt_of_le hρ hρR
  let K : ℕ := 4 * D + 1
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega
  let θ_of : Fin K → ℝ := fun k => 2 * Real.pi * (k.val : ℝ) / (K : ℝ)
  let u_of : Fin K → ℂ × ℂ := fun k => ((Real.cos (θ_of k) : ℂ), (Real.sin (θ_of k) : ℂ))
  have hu_cNorm : ∀ k : Fin K, cNorm (u_of k) = 1 := by
    intro k
    dsimp only [u_of, cNorm, cNormSq]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  -- Step 1: Bound each degree-`l` homogeneous Taylor term `p_l ζ` (`1 ≤ l ≤ D`)
  have hdeg_term : ∀ l : ℕ, 1 ≤ l → l ≤ D → ∀ ζ : ℂ × ℂ, cNorm ζ ≤ ρ / 1000 →
      ‖(l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun w : ℂ => h (w • ζ)) 0‖ ≤
        3 * T0 * ((250 : ℝ)⁻¹) ^ l := by
    intro l hl1 hlD ζ hζ
    obtain ⟨c_raw, hc_raw⟩ := isotropic_radial_iteratedDeriv l
      (isOpen_cBall R) (zero_mem_cBall hR_pos) hh_diff
    let c : Fin (l + 1) → ℂ := fun j => (l.factorial : ℂ)⁻¹ * c_raw j
    have hpl : ∀ v : ℂ × ℂ,
        (l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun w : ℂ => h (w • v)) 0 =
          ∑ j : Fin (l + 1),
            c j * (v.1 + Complex.I * v.2) ^ j.val * (v.1 - Complex.I * v.2) ^ (l - j.val) := by
      intro v
      rw [hc_raw v, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [c]; ring
    -- Cauchy bound along each direction `u_of k`: `‖p_l (u_of k)‖ ≤ 3 T0 / ρ^l`
    have hpl_dir : ∀ k : Fin K,
        ‖(l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun w : ℂ => h (w • u_of k)) 0‖ ≤
          3 * T0 / ρ ^ l := by
      intro k
      -- Use radius `(1 - ε)`? Wait: `closedBall 0 ρ` needs `h (w • u_of k)` differentiable on `closedBall 0 ρ`!
      -- Wait: if `ρ = R`, `‖w‖ = R` lies on the BOUNDARY of `cBall R`!
      -- So test on every `0 < r' < ρ` and let `r' → ρ`!
      have hfor_lt : ∀ r' : ℝ, 0 < r' → r' < ρ →
          ‖(l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun w : ℂ => h (w • u_of k)) 0‖ ≤
            3 * T0 / r' ^ l := by
        intro r' hr'0 hr'ρ
        have hsub : ∀ w ∈ closedBall (0 : ℂ) r', w • u_of k ∈ cBall R := by
          intro w hw
          rw [mem_cBall_iff hR_pos, cNorm_smul, hu_cNorm k, mul_one]
          rw [mem_closedBall, dist_zero_right] at hw
          linarith
        have hdiff_1d : DifferentiableOn ℂ (fun w : ℂ => h (w • u_of k)) (closedBall (0 : ℂ) r') :=
          hh_diff.comp
            (fun w _ => ((hasDerivAt_id' w).smul_const (u_of k)).differentiableAt.differentiableWithinAt)
            hsub
        have hcauchy := SmallParameterStandardMap.KAM.norm_iteratedDeriv_le_of_closedBall hdiff_1d hr'0 Subset.rfl
          (fun w hw => hdir_bnd k w (closedBall_subset_closedBall hr'ρ.le hw)) l
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
        calc (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l (fun w : ℂ => h (w • u_of k)) 0‖
            ≤ (l.factorial : ℝ)⁻¹ * ((l.factorial : ℝ) * (3 * T0) / r' ^ l) :=
              mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfac_pos.le)
          _ = 3 * T0 / r' ^ l := by field_simp [hfac_pos.ne']
      -- Pass `r'_n = ρ * (1 - (n + 2)⁻¹) → ρ`
      let r_seq : ℕ → ℝ := fun n => ρ * (1 - ((n + 2 : ℝ)⁻¹))
      have hr_tend : Tendsto r_seq atTop (𝓝 ρ) := by
        have : Tendsto (fun n : ℕ => 1 - ((n + 2 : ℝ)⁻¹)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa only [sub_zero, mul_one] using this.const_mul ρ
      have hlim_rhs : Tendsto (fun n => 3 * T0 / (r_seq n) ^ l) atTop (𝓝 (3 * T0 / ρ ^ l)) :=
        tendsto_const_nhds.div (hr_tend.pow l) (pow_ne_zero l hρ.ne')
      refine ge_of_tendsto' hlim_rhs (fun n => hfor_lt (r_seq n) ?_ ?_)
      · dsimp only [r_seq]
        have : ((n + 2 : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2))
        exact mul_pos hρ (by linarith)
      · dsimp only [r_seq]
        have : 0 < ((n + 2 : ℝ)⁻¹) := by positivity
        nlinarith
    -- DFT inversion formula for `c j₀`
    have hc_le : ∀ j₀ : Fin (l + 1), ‖c j₀‖ ≤ 3 * T0 / ρ ^ l := by
      intro j₀
      let freq : Fin (l + 1) → ℤ := fun j => 2 * (j.val : ℤ) - (l : ℤ)
      have hexp_basis : ∀ (k : Fin K) (j : Fin (l + 1)),
          ((u_of k).1 + Complex.I * (u_of k).2) ^ j.val *
            ((u_of k).1 - Complex.I * (u_of k).2) ^ (l - j.val) =
            Complex.exp (Complex.I * (freq j : ℂ) * (θ_of k : ℂ)) := by
        intro k j
        dsimp only [u_of]
        have h_pos : ((Real.cos (θ_of k) : ℂ) + Complex.I * (Real.sin (θ_of k) : ℂ)) =
            Complex.exp ((θ_of k : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          ring
        have h_neg : ((Real.cos (θ_of k) : ℂ) - Complex.I * (Real.sin (θ_of k) : ℂ)) =
            Complex.exp (-((θ_of k : ℂ) * Complex.I)) :=
          calc (Real.cos (θ_of k) : ℂ) - Complex.I * (Real.sin (θ_of k) : ℂ)
              = (Real.cos (-θ_of k) : ℂ) + (Real.sin (-θ_of k) : ℂ) * Complex.I := by
                rw [Real.cos_neg, Real.sin_neg]; push_cast; ring
            _ = Complex.cos ((-θ_of k : ℝ) : ℂ) + Complex.sin ((-θ_of k : ℝ) : ℂ) * Complex.I := by
                rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
            _ = Complex.exp (((-θ_of k : ℝ) : ℂ) * Complex.I) := (Complex.exp_mul_I _).symm
            _ = Complex.exp (-((θ_of k : ℂ) * Complex.I)) := by congr 1; push_cast; ring
        rw [h_pos, h_neg, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
        congr 1
        have hj_le : j.val ≤ l := Nat.le_of_lt_succ j.isLt
        dsimp only [freq]
        rw [Nat.cast_sub hj_le]
        push_cast
        ring
      have hdft : c j₀ = (K : ℂ)⁻¹ * ∑ k : Fin K,
          ((l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun w : ℂ => h (w • u_of k)) 0) *
            Complex.exp (-Complex.I * (freq j₀ : ℂ) * (θ_of k : ℂ)) := by
        have hpl_u : ∀ k : Fin K,
            (l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun w : ℂ => h (w • u_of k)) 0 =
              ∑ j : Fin (l + 1),
                c j * (((u_of k).1 + Complex.I * (u_of k).2) ^ j.val *
                  ((u_of k).1 - Complex.I * (u_of k).2) ^ (l - j.val)) := by
          intro k
          rw [hpl (u_of k)]
          exact Finset.sum_congr rfl (fun j _ => mul_assoc _ _ _)
        simp_rw [hpl_u, hexp_basis, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin (l + 1),
            (∑ k : Fin K, c j * Complex.exp (Complex.I * (freq j : ℂ) * (θ_of k : ℂ)) *
              Complex.exp (-Complex.I * (freq j₀ : ℂ) * (θ_of k : ℂ))) =
              if j = j₀ then (K : ℂ) * c j₀ else 0 := by
          intro j
          have hmerge : ∀ k : Fin K,
              c j * Complex.exp (Complex.I * (freq j : ℂ) * (θ_of k : ℂ)) *
                Complex.exp (-Complex.I * (freq j₀ : ℂ) * (θ_of k : ℂ)) =
              c j * Complex.exp (2 * Real.pi * Complex.I * ((freq j - freq j₀ : ℤ) : ℂ) *
                (k.val : ℂ) / (K : ℂ)) := by
            intro k
            rw [mul_assoc, ← Complex.exp_add]
            congr 2
            dsimp only [θ_of]
            push_cast
            ring
          simp_rw [hmerge, ← Finset.mul_sum]
          have hnatAbs : (freq j - freq j₀).natAbs < K := by
            dsimp only [freq, K]
            have hj1 := j.isLt
            have hj0 := j₀.isLt
            omega
          rw [dft_orthogonality_sum hK_pos hnatAbs]
          have hiff : (freq j - freq j₀ = 0) ↔ j = j₀ := by
            dsimp only [freq]
            rw [Fin.ext_iff]
            omega
          by_cases hjj : j = j₀
          · subst hjj
            simp only [sub_self, ↓reduceIte]
            ring
          · have hneq : freq j - freq j₀ ≠ 0 := fun h0 => hjj (hiff.mp h0)
            simp [hjj, hneq]
        simp_rw [hinner]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hK_ne]
      rw [hdft, norm_mul, norm_inv, Complex.norm_natCast]
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_le : ‖∑ k : Fin K,
          ((l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun w : ℂ => h (w • u_of k)) 0) *
            Complex.exp (-Complex.I * (freq j₀ : ℂ) * (θ_of k : ℂ))‖ ≤
          (K : ℝ) * (3 * T0 / ρ ^ l) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k : Fin K,
              ‖((l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun w : ℂ => h (w • u_of k)) 0) *
                Complex.exp (-Complex.I * (freq j₀ : ℂ) * (θ_of k : ℂ))‖
            ≤ ∑ _k : Fin K, (3 * T0 / ρ ^ l) := by
              refine Finset.sum_le_sum (fun k _ => ?_)
              rw [norm_mul]
              have hexp1 : ‖Complex.exp (-Complex.I * (freq j₀ : ℂ) * (θ_of k : ℂ))‖ = 1 := by
                have : -Complex.I * (freq j₀ : ℂ) * (θ_of k : ℂ) =
                    ((-(freq j₀ : ℝ) * θ_of k : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [this]
                exact Complex.norm_exp_ofReal_mul_I _
              rw [hexp1, mul_one]
              exact hpl_dir k
          _ = (K : ℝ) * (3 * T0 / ρ ^ l) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (K : ℝ)⁻¹ * ‖∑ k : Fin K,
            ((l.factorial : ℂ)⁻¹ * iteratedDeriv l (fun w : ℂ => h (w • u_of k)) 0) *
              Complex.exp (-Complex.I * (freq j₀ : ℂ) * (θ_of k : ℂ))‖
          ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (3 * T0 / ρ ^ l)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hK_pos_r.le)
        _ = 3 * T0 / ρ ^ l := inv_mul_cancel_left₀ hK_pos_r.ne' _
    -- Evaluate bound on `p_l ζ` for `cNorm ζ ≤ ρ / 1000`
    rw [hpl ζ]
    have hpm_le : ‖ζ.1 + Complex.I * ζ.2‖ ≤ (2 / 1000 : ℝ) * ρ ∧
        ‖ζ.1 - Complex.I * ζ.2‖ ≤ (2 / 1000 : ℝ) * ρ := by
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsum : ‖ζ.1‖ + ‖ζ.2‖ ≤ (2 / 1000 : ℝ) * ρ := by
        calc ‖ζ.1‖ + ‖ζ.2‖ ≤ Real.sqrt 2 * cNorm ζ := norm_fst_add_snd_le ζ
          _ ≤ 2 * (ρ / 1000) := mul_le_mul hsqrt2 hζ (cNorm_nonneg ζ) (by norm_num)
          _ = (2 / 1000 : ℝ) * ρ := by ring
      constructor
      · calc ‖ζ.1 + Complex.I * ζ.2‖ ≤ ‖ζ.1‖ + ‖Complex.I * ζ.2‖ := norm_add_le _ _
          _ = ‖ζ.1‖ + ‖ζ.2‖ := by rw [norm_mul, Complex.norm_I, one_mul]
          _ ≤ (2 / 1000 : ℝ) * ρ := hsum
      · calc ‖ζ.1 - Complex.I * ζ.2‖ ≤ ‖ζ.1‖ + ‖Complex.I * ζ.2‖ := norm_sub_le _ _
          _ = ‖ζ.1‖ + ‖ζ.2‖ := by rw [norm_mul, Complex.norm_I, one_mul]
          _ ≤ (2 / 1000 : ℝ) * ρ := hsum
    have hcard_le : ((l + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ l := by
      have hnat : l + 1 ≤ 2 ^ l := Nat.succ_le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
      exact_mod_cast hnat
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin (l + 1),
          ‖c j * (ζ.1 + Complex.I * ζ.2) ^ j.val * (ζ.1 - Complex.I * ζ.2) ^ (l - j.val)‖
        ≤ ∑ _j : Fin (l + 1), (3 * T0 / ρ ^ l) * ((2 / 1000 : ℝ) * ρ) ^ l := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          have hj_le : j.val ≤ l := Nat.le_of_lt_succ j.isLt
          have hpow1 : ‖ζ.1 + Complex.I * ζ.2‖ ^ j.val ≤ ((2 / 1000 : ℝ) * ρ) ^ j.val :=
            pow_le_pow_left₀ (norm_nonneg _) hpm_le.1 _
          have hpow2 : ‖ζ.1 - Complex.I * ζ.2‖ ^ (l - j.val) ≤ ((2 / 1000 : ℝ) * ρ) ^ (l - j.val) :=
            pow_le_pow_left₀ (norm_nonneg _) hpm_le.2 _
          calc ‖c j‖ * ‖ζ.1 + Complex.I * ζ.2‖ ^ j.val * ‖ζ.1 - Complex.I * ζ.2‖ ^ (l - j.val)
              = ‖c j‖ * (‖ζ.1 + Complex.I * ζ.2‖ ^ j.val * ‖ζ.1 - Complex.I * ζ.2‖ ^ (l - j.val)) := by ring
            _ ≤ (3 * T0 / ρ ^ l) *
                  (((2 / 1000 : ℝ) * ρ) ^ j.val * ((2 / 1000 : ℝ) * ρ) ^ (l - j.val)) := by
                apply mul_le_mul (hc_le j) (mul_le_mul hpow1 hpow2 (by positivity) (by positivity))
                  (by positivity) (by positivity)
            _ = (3 * T0 / ρ ^ l) * ((2 / 1000 : ℝ) * ρ) ^ l := by
                rw [← pow_add, Nat.add_sub_of_le hj_le]
      _ = ((l + 1 : ℕ) : ℝ) * (3 * T0 * (2 / 1000 : ℝ) ^ l) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
          have hρl : ρ ^ l ≠ 0 := pow_ne_zero l hρ.ne'
          field_simp [hρl]
      _ ≤ (2 : ℝ) ^ l * (3 * T0 * (2 / 1000 : ℝ) ^ l) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 3 * T0 * ((250 : ℝ)⁻¹) ^ l := by
          have : (2 : ℝ) ^ l * (2 / 1000 : ℝ) ^ l = ((250 : ℝ)⁻¹) ^ l := by
            rw [← mul_pow]; norm_num
          calc (2 : ℝ) ^ l * (3 * T0 * (2 / 1000 : ℝ) ^ l)
              = 3 * T0 * ((2 : ℝ) ^ l * (2 / 1000 : ℝ) ^ l) := by ring
            _ = 3 * T0 * ((250 : ℝ)⁻¹) ^ l := by rw [this]
  -- Step 2: Sum the radial Taylor series `f_ζ 1 - f_ζ 0` along `w ↦ h (w • ζ)` on `ball 0 950`
  intro ζ hζ
  let f_ζ : ℂ → ℂ := fun w => h (w • ζ)
  have hf_diff : DifferentiableOn ℂ f_ζ (ball (0 : ℂ) 950) := by
    refine hh_diff.comp
      (fun w _ => ((hasDerivAt_id' w).smul_const ζ).differentiableAt.differentiableWithinAt) ?_
    intro w hw
    rw [mem_ball, dist_zero_right] at hw
    rw [mem_cBall_iff hR_pos, cNorm_smul]
    calc ‖w‖ * cNorm ζ ≤ 950 * (ρ / 1000) :=
          mul_le_mul hw.le hζ (cNorm_nonneg ζ) (by norm_num)
      _ < ρ := by linarith
      _ ≤ R := hρR
  have hf_bnd900 : ∀ w ∈ closedBall (0 : ℂ) 900, ‖f_ζ w‖ ≤ M_big := by
    intro w hw
    apply hh_bnd
    rw [mem_closedBall, dist_zero_right] at hw
    rw [mem_cBall_iff hR_pos, cNorm_smul]
    calc ‖w‖ * cNorm ζ ≤ 900 * (ρ / 1000) :=
          mul_le_mul hw hζ (cNorm_nonneg ζ) (by norm_num)
      _ < ρ := by linarith
      _ ≤ R := hρR
  let a_n : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f_ζ 0
  have hhasSum1 : HasSum a_n (f_ζ 1) := by
    have H := Complex.hasSum_taylorSeries_on_ball hf_diff
      (z := (1 : ℂ)) (by rw [mem_ball, dist_zero_right, norm_one]; norm_num)
    convert H using 1
    ext n
    simp [a_n, smul_eq_mul]
  have htail_sum : HasSum (fun m : ℕ => a_n (m + (D + 1)))
      (f_ζ 1 - ∑ n ∈ Finset.range (D + 1), a_n n) := by
    refine (hasSum_nat_add_iff (f := a_n) (D + 1)).mpr ?_
    rw [sub_add_cancel]
    exact hhasSum1
  have htail_le : ‖f_ζ 1 - ∑ n ∈ Finset.range (D + 1), a_n n‖ ≤ (100 : ℝ)⁻¹ * T0 := by
    have hterm_m : ∀ m : ℕ, ‖a_n (m + (D + 1))‖ ≤ M_big * ((900 : ℝ)⁻¹) ^ (m + (D + 1)) := by
      intro m
      let k := m + (D + 1)
      have hcauchy := SmallParameterStandardMap.KAM.norm_iteratedDeriv_le_of_closedBall
        (hf_diff.mono (closedBall_subset_ball (by norm_num : (900 : ℝ) < 950)))
        (by norm_num : (0 : ℝ) < 900) Subset.rfl hf_bnd900 k
      dsimp only [a_n]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f_ζ 0‖
          ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * M_big / (900 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfac_pos.le)
        _ = M_big / (900 : ℝ) ^ k := by field_simp [hfac_pos.ne']
        _ = M_big * ((900 : ℝ)⁻¹) ^ k := by rw [inv_pow, div_eq_mul_inv]
    have hgeom900 : HasSum (fun m : ℕ => M_big * ((900 : ℝ)⁻¹) ^ (m + (D + 1)))
        (M_big * ((900 : ℝ)⁻¹) ^ (D + 1) * (900 / 899 : ℝ)) := by
      have hg0 : HasSum (fun m : ℕ => ((900 : ℝ)⁻¹) ^ m) (900 / 899 : ℝ) := by
        convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (900 : ℝ)⁻¹) (by norm_num) using 1
        norm_num
      have hrew : (fun m : ℕ => M_big * ((900 : ℝ)⁻¹) ^ (m + (D + 1))) =
          fun m : ℕ => (M_big * ((900 : ℝ)⁻¹) ^ (D + 1)) * ((900 : ℝ)⁻¹) ^ m := by
        ext m; rw [pow_add]; ring
      rw [hrew]
      exact hg0.mul_left _
    rw [← htail_sum.tsum_eq]
    calc ‖∑' m : ℕ, a_n (m + (D + 1))‖
        ≤ M_big * ((900 : ℝ)⁻¹) ^ (D + 1) * (900 / 899 : ℝ) :=
          tsum_of_norm_bounded hgeom900 hterm_m
      _ = (M_big * ((900 : ℝ)⁻¹) ^ D) * (1 / 899 : ℝ) := by rw [pow_succ]; ring
      _ ≤ (200 : ℝ)⁻¹ * 1 := mul_le_mul htail_small (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (100 : ℝ)⁻¹ * T0 := by linarith
  -- Sum low-order degrees `1 ≤ l ≤ D`
  have hsplit_range : ∑ n ∈ Finset.range (D + 1), a_n n =
      h (0, 0) + ∑ l ∈ Finset.Icc 1 D, a_n l := by
    have h0 : a_n 0 = h (0, 0) := by
      have h0ζ : (0 : ℂ) • ζ = ((0 : ℂ), (0 : ℂ)) := Prod.ext (zero_mul _) (zero_mul _)
      simp [a_n, f_ζ, h0ζ]
    have hunion : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 D := by simp
    rw [hunion, Finset.sum_insert hnot0, h0]
  have hlow_le : ‖∑ l ∈ Finset.Icc 1 D, a_n l‖ ≤ (3 / 249 : ℝ) * T0 := by
    have hgeom250 : HasSum (fun m : ℕ => 3 * T0 * ((250 : ℝ)⁻¹) ^ (m + 1))
        ((3 / 249 : ℝ) * T0) := by
      have hg0 : HasSum (fun m : ℕ => ((250 : ℝ)⁻¹) ^ m) (250 / 249 : ℝ) := by
        convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (250 : ℝ)⁻¹) (by norm_num) using 1
        norm_num
      have hrew : (fun m : ℕ => 3 * T0 * ((250 : ℝ)⁻¹) ^ (m + 1)) =
          fun m : ℕ => (3 * T0 * (250 : ℝ)⁻¹) * ((250 : ℝ)⁻¹) ^ m := by
        ext m; rw [pow_succ]; ring
      rw [hrew]
      convert hg0.mul_left (3 * T0 * (250 : ℝ)⁻¹) using 1
      ring
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ Finset.Icc 1 D, ‖a_n l‖
        ≤ ∑ l ∈ Finset.Icc 1 D, 3 * T0 * ((250 : ℝ)⁻¹) ^ l :=
          Finset.sum_le_sum (fun l hl =>
            hdeg_term l (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2 ζ hζ)
      _ = ∑ m ∈ Finset.range D, 3 * T0 * ((250 : ℝ)⁻¹) ^ (m + 1) := by
          refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
          · intro l hl
            have := Finset.mem_Icc.mp hl
            rw [Finset.mem_range]; omega
          · intro l₁ hl₁ l₂ hl₂ heq
            have h1 := (Finset.mem_Icc.mp hl₁).1
            have h2 := (Finset.mem_Icc.mp hl₂).1
            omega
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩
          · intro l hl
            have h1 := (Finset.mem_Icc.mp hl).1
            rw [Nat.sub_add_cancel h1]
      _ ≤ (3 / 249 : ℝ) * T0 :=
          hgeom250.summable.sum_le_tsum (Finset.range D) (fun _ _ => by positivity) |>.trans
            (le_of_eq hgeom250.tsum_eq)
  have hf1 : f_ζ 1 = h ζ := by simp [f_ζ]
  have hdiff_eq : h ζ - h (0, 0) =
      (f_ζ 1 - ∑ n ∈ Finset.range (D + 1), a_n n) + ∑ l ∈ Finset.Icc 1 D, a_n l := by
    rw [hf1, hsplit_range]; ring
  rw [hdiff_eq]
  calc ‖(f_ζ 1 - ∑ n ∈ Finset.range (D + 1), a_n n) + ∑ l ∈ Finset.Icc 1 D, a_n l‖
      ≤ ‖f_ζ 1 - ∑ n ∈ Finset.range (D + 1), a_n n‖ + ‖∑ l ∈ Finset.Icc 1 D, a_n l‖ :=
        norm_add_le _ _
    _ ≤ (100 : ℝ)⁻¹ * T0 + (3 / 249 : ℝ) * T0 := add_le_add htail_le hlow_le
    _ ≤ (1 / 25 : ℝ) * T0 := by linarith

end SmallParameterStandardMap.Excursions
