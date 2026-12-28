module

public import SmallParameterStandardMap.Defs
public import OAI.Dynamics.StandardMap.Entropy.FiniteBinCoding
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# Track 2 (`SmallParameterStandardMap/Tower/R02.lean`): Kac Return Tower and Finite-Window Law (`R02` Sec 1 & 7)

Proves the two Track 2 obligations in `SmallParameterStandardMap/Defs.lean`:
1. `towerReturnInequality_proof : TowerReturnInequalityProp` (`R02` (4)):
   for any `k ≥ 0` and genuine first-return section `S : ReturnSection k` with integrable return
   time and integrable one-step log norm, `m(A_k) * L_k ≤ H(k)`.
2. `finiteWindowLimsup_proof : FiniteWindowLimsupProp` (`R02` (4)):
   along any sequence `k_n ↓ 0` with `D_{i,k_n} → D_i`,
   `limsup_{n → ∞} L_{k_n} ≤ L_*(D_+, D_-, C)`.

Also exports reusable bridges (`H_eq_oai`, `eucOpNorm_cocycleProd_standardMap`,
`measurePreserving_limitingMap`, and `integrableOn_max_zero_neg_log_abs`) for `SmallParameterStandardMap/Top/`.
-/

set_option autoImplicit false

namespace SmallParameterStandardMap

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Exact bridge between `SmallParameterStandardMap` and `OAI.StandardMapEntropy` -/

lemma sine_eq_oai : SmallParameterStandardMap.sine = OAI.StandardMapEntropy.sine := rfl

lemma cosine_eq_oai : SmallParameterStandardMap.cosine = OAI.StandardMapEntropy.cosine := rfl

lemma standardMap_eq_oai (k : ℝ) :
    SmallParameterStandardMap.standardMap k = OAI.StandardMapEntropy.standardMap k := rfl

lemma area_eq_oai : SmallParameterStandardMap.area = OAI.StandardMapEntropy.area := rfl

lemma H_eq_oai (k : ℝ) :
    SmallParameterStandardMap.H k =
      OAI.StandardMapEntropy.metricEntropy
        OAI.StandardMapEntropy.area (OAI.StandardMapEntropy.standardMap k) := rfl

instance area_isProb : IsProbabilityMeasure SmallParameterStandardMap.area :=
  OAI.StandardMapEntropy.areaProbability

/-! ## 2. Euclidean `2 × 2` matrix operator norm, measurability, and `OAI` derivative identification -/

lemma measurable_matrix_fin2 {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j : Fin 2, Measurable (fun x => f x i j)) : Measurable f := by
  change Measurable (fun x (i : Fin 2) (j : Fin 2) => f x i j)
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  exact h i j

lemma measurable_matrix_entry {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin 2) (Fin 2) ℝ} (hf : Measurable f) (i j : Fin 2) :
    Measurable (fun x => f x i j) := by
  change Measurable (fun x (r : Fin 2) (s : Fin 2) => f x r s) at hf
  rw [measurable_pi_iff] at hf
  have hfi := hf i
  rw [measurable_pi_iff] at hfi
  exact hfi j

lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin 2) (Fin 2) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x * g x) := by
  refine measurable_matrix_fin2 fun i j => ?_
  have hfn : (fun x => (f x * g x) i j) =
      fun x => f x i 0 * g x 0 j + f x i 1 * g x 1 j := by
    ext x
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfn]
  exact ((measurable_matrix_entry hf i 0).mul (measurable_matrix_entry hg 0 j)).add
    ((measurable_matrix_entry hf i 1).mul (measurable_matrix_entry hg 1 j))

lemma continuous_eucOpNorm : Continuous eucOpNorm := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  exact L.continuous_of_finiteDimensional.norm

lemma eucOpNorm_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ eucOpNorm M :=
  norm_nonneg _

lemma eucOpNorm_one_le : eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
  unfold eucOpNorm
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ))
  apply ContinuousLinearMap.opNorm_le_bound L₁ zero_le_one
  intro v
  have hid : L₁ v = v := by
    ext i
    simp [L₁, Matrix.toEuclideanLin]
  rw [hid, one_mul]

lemma eucOpNorm_mul_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm (A * B) ≤ eucOpNorm A * eucOpNorm B := by
  unfold eucOpNorm
  have hmul :
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * B)) =
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).comp
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) := by
    ext v i
    simp [Matrix.toEuclideanLin]
  rw [hmul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

lemma eucBasisVec_norm_zero :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]‖ = (1 : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

lemma eucBasisVec_norm_one :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]‖ = (1 : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

lemma eucOpNorm_col_zero_sq_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M 0 0 ^ 2 + M 1 0 ^ 2 ≤ eucOpNorm M ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let LM := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  have hle : ‖LM e₀‖ ≤ eucOpNorm M := by
    have h1 := LM.le_opNorm e₀
    rw [eucBasisVec_norm_zero, mul_one] at h1
    exact h1
  have hsq : ‖LM e₀‖ ^ 2 ≤ eucOpNorm M ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self (norm_nonneg _) hle
  have hval : ‖LM e₀‖ ^ 2 = M 0 0 ^ 2 + M 1 0 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [LM, e₀, Matrix.toEuclideanLin, Fin.sum_univ_two]
  linarith

lemma eucOpNorm_col_one_sq_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M 0 1 ^ 2 + M 1 1 ^ 2 ≤ eucOpNorm M ^ 2 := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  let LM := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  have hle : ‖LM e₁‖ ≤ eucOpNorm M := by
    have h1 := LM.le_opNorm e₁
    rw [eucBasisVec_norm_one, mul_one] at h1
    exact h1
  have hsq : ‖LM e₁‖ ^ 2 ≤ eucOpNorm M ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self (norm_nonneg _) hle
  have hval : ‖LM e₁‖ ^ 2 = M 0 1 ^ 2 + M 1 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [LM, e₁, Matrix.toEuclideanLin, Fin.sum_univ_two]
  linarith

lemma eucOpNorm_ge_sqrt_abs_det (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Real.sqrt |M.det| ≤ eucOpNorm M := by
  have h0 := eucOpNorm_col_zero_sq_le M
  have h1 := eucOpNorm_col_one_sq_le M
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  have habs : |M.det| ≤ eucOpNorm M ^ 2 := by
    rw [abs_le, hdet]
    constructor
    · nlinarith [sq_nonneg (M 0 0 + M 1 1), sq_nonneg (M 0 1 - M 1 0)]
    · nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  calc
    Real.sqrt |M.det| ≤ Real.sqrt (eucOpNorm M ^ 2) := Real.sqrt_le_sqrt habs
    _ = eucOpNorm M := Real.sqrt_sq (eucOpNorm_nonneg M)

lemma eucOpNorm_ge_one_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    1 ≤ eucOpNorm M := by
  have h := eucOpNorm_ge_sqrt_abs_det M
  simpa [hdet] using h

lemma eucOpNorm_pos_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det ≠ 0) :
    0 < eucOpNorm M :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (abs_pos.mpr hdet)) (eucOpNorm_ge_sqrt_abs_det M)

lemma eucOpNorm_le_frob (M : Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm M ≤ Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) := by
  unfold eucOpNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hMv_sq :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) v‖ ^ 2 =
        (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 + (M 1 0 * v 0 + M 1 1 * v 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
  have hcs :
      (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 + (M 1 0 * v 0 + M 1 1 * v 1) ^ 2 ≤
        (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg (M 0 0 * v 1 - M 0 1 * v 0),
      sq_nonneg (M 1 0 * v 1 - M 1 1 * v 0)]
  have hF_nonneg : 0 ≤ M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by positivity
  have hsq :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) v‖ ^ 2 ≤
        (Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hF_nonneg, hv_sq, hMv_sq]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))

/-- Linear isometry identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
noncomputable def eucToComplexLI : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun w := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w.re, w.im]
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv w := by
    cases w
    rfl
  map_add' u v := by
    apply Complex.ext <;> rfl
  map_smul' c v := by
    apply Complex.ext <;> simp
  norm_map' v := by
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq]

lemma eucToComplexLI_standardDeriv (k : ℝ) (z : Torus) (v : EuclideanSpace ℝ (Fin 2)) :
    eucToComplexLI (Matrix.toEuclideanLin (standardDerivMat k z) v) =
      OAI.StandardMapEntropy.standardDerivative k z (eucToComplexLI v) := by
  have hv_re : (eucToComplexLI v).re = v 0 := rfl
  have hv_im : (eucToComplexLI v).im = v 1 := rfl
  apply Complex.ext
  · rw [OAI.StandardMapEntropy.standardDerivative_re, hv_re, hv_im]
    change (standardDerivMat k z).mulVec v 0 = _
    simp only [standardDerivMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, OAI.StandardMapEntropy.torusPotential,
      cosine_eq_oai]
    ring
  · rw [OAI.StandardMapEntropy.standardDerivative_im, hv_re, hv_im]
    change (standardDerivMat k z).mulVec v 1 = _
    simp only [standardDerivMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, OAI.StandardMapEntropy.torusPotential,
      cosine_eq_oai]
    ring

lemma eucToComplexLI_cocycleProd_standardMap (k : ℝ) (z : Torus) (n : ℕ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    eucToComplexLI
        (Matrix.toEuclideanLin (cocycleProd (standardMap k) (standardDerivMat k) z n) v) =
      OAI.StandardMapEntropy.standardDerivativeProduct k z n (eucToComplexLI v) := by
  induction n with
  | zero =>
    rw [OAI.StandardMapEntropy.standardDerivativeProduct_zero]
    apply Complex.ext <;> simp [cocycleProd, cocycleProdGen, eucToComplexLI,
      Matrix.toEuclideanLin]
  | succ n ih =>
    have hmul :
        Matrix.toEuclideanLin (cocycleProd (standardMap k) (standardDerivMat k) z (n + 1)) v =
          Matrix.toEuclideanLin (standardDerivMat k ((standardMap k)^[n] z))
            (Matrix.toEuclideanLin (cocycleProd (standardMap k) (standardDerivMat k) z n) v) := by
      ext i
      simp [cocycleProd, cocycleProdGen, Matrix.toEuclideanLin]
    rw [hmul, eucToComplexLI_standardDeriv, ih]
    rfl

lemma eucOpNorm_cocycleProd_standardMap (k : ℝ) (z : Torus) (n : ℕ) :
    eucOpNorm (cocycleProd (standardMap k) (standardDerivMat k) z n) =
      ‖OAI.StandardMapEntropy.standardDerivativeProduct k z n‖ := by
  unfold eucOpNorm
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (cocycleProd (standardMap k) (standardDerivMat k) z n))
  let L₂ : ℂ →L[ℝ] ℂ := OAI.StandardMapEntropy.standardDerivativeProduct k z n
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound L₁ (norm_nonneg L₂)
    intro v
    calc
      ‖L₁ v‖ = ‖eucToComplexLI (L₁ v)‖ := (eucToComplexLI.norm_map _).symm
      _ = ‖L₂ (eucToComplexLI v)‖ := by
        congr 1
        exact eucToComplexLI_cocycleProd_standardMap k z n v
      _ ≤ ‖L₂‖ * ‖eucToComplexLI v‖ := L₂.le_opNorm _
      _ = ‖L₂‖ * ‖v‖ := by rw [eucToComplexLI.norm_map]
  · apply ContinuousLinearMap.opNorm_le_bound L₂ (norm_nonneg L₁)
    intro w
    calc
      ‖L₂ w‖ = ‖L₂ (eucToComplexLI (eucToComplexLI.symm w))‖ := by
        rw [eucToComplexLI.apply_symm_apply]
      _ = ‖eucToComplexLI (L₁ (eucToComplexLI.symm w))‖ := by
        congr 1
        exact (eucToComplexLI_cocycleProd_standardMap k z n _).symm
      _ = ‖L₁ (eucToComplexLI.symm w)‖ := eucToComplexLI.norm_map _
      _ ≤ ‖L₁‖ * ‖eucToComplexLI.symm w‖ := L₁.le_opNorm _
      _ = ‖L₁‖ * ‖w‖ := by rw [eucToComplexLI.symm.norm_map]

/-! ## 3. Kac Return Tower Disjointness and `TowerReturnInequalityProp` (`R02` Sec 1 & (4)) -/

lemma cocycleProdGen_add {α : Type*} (T : α → α) (M : α → Matrix (Fin 2) (Fin 2) ℝ)
    (x : α) (a b : ℕ) :
    cocycleProdGen T M x (a + b) =
      cocycleProdGen T M (T^[a] x) b * cocycleProdGen T M x a := by
  induction b with
  | zero => simp [cocycleProdGen]
  | succ b ih =>
    calc
      cocycleProdGen T M x (a + (b + 1)) =
          M (T^[a + b] x) * cocycleProdGen T M x (a + b) := rfl
      _ = M (T^[b] (T^[a] x)) * (cocycleProdGen T M (T^[a] x) b * cocycleProdGen T M x a) := by
        rw [ih, add_comm a b, Function.iterate_add_apply]
      _ = (M (T^[b] (T^[a] x)) * cocycleProdGen T M (T^[a] x) b) * cocycleProdGen T M x a := by
        rw [Matrix.mul_assoc]
      _ = cocycleProdGen T M (T^[a] x) (b + 1) * cocycleProdGen T M x a := rfl

lemma cocycleProdGen_det_one {α : Type*} (T : α → α) (M : α → Matrix (Fin 2) (Fin 2) ℝ)
    (x : α) (n : ℕ) (hdet : ∀ j < n, (M (T^[j] x)).det = 1) :
    (cocycleProdGen T M x n).det = 1 := by
  induction n with
  | zero => simp [cocycleProdGen]
  | succ n ih =>
    simp only [cocycleProdGen, Matrix.det_mul, hdet n (Nat.lt_succ_self n),
      ih (fun j hj => hdet j (Nat.lt_succ_of_lt hj)), mul_one]

private lemma standardMap_bijective (k : ℝ) : Function.Bijective (standardMap k) :=
  ⟨Function.LeftInverse.injective (OAI.StandardMapEntropy.inverseMap_standardMap k),
    Function.RightInverse.surjective (OAI.StandardMapEntropy.standardMap_inverseMap k)⟩

private lemma inverseMap_iterate_standardMap_iterate (k : ℝ) (j m : ℕ) (hjm : j ≤ m)
    (z : Torus) :
    (OAI.StandardMapEntropy.inverseMap k)^[j] ((standardMap k)^[m] z) =
      (standardMap k)^[m - j] z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
  rw [Nat.add_sub_cancel_left]
  clear hjm
  induction j with
  | zero => rw [zero_add]; rfl
  | succ j ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply (OAI.StandardMapEntropy.inverseMap k) j,
      Function.iterate_succ_apply' (standardMap k) (j + d)]
    change (OAI.StandardMapEntropy.inverseMap k)^[j]
      (OAI.StandardMapEntropy.inverseMap k
        (OAI.StandardMapEntropy.standardMap k ((standardMap k)^[j + d] z))) = _
    rw [OAI.StandardMapEntropy.inverseMap_standardMap]
    exact ih

private lemma inverseMap_iterate_cancel (k : ℝ) (m : ℕ) (z : Torus) :
    (OAI.StandardMapEntropy.inverseMap k)^[m] ((standardMap k)^[m] z) = z := by
  simpa using inverseMap_iterate_standardMap_iterate k m m le_rfl z

private lemma standardMap_iterate_inverseMap_iterate (k : ℝ) (j : ℕ) (w : Torus) :
    (standardMap k)^[j] ((OAI.StandardMapEntropy.inverseMap k)^[j] w) = w := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    change (standardMap k)^[j]
      (OAI.StandardMapEntropy.standardMap k
        (OAI.StandardMapEntropy.inverseMap k ((OAI.StandardMapEntropy.inverseMap k)^[j] w))) = w
    rw [OAI.StandardMapEntropy.standardMap_inverseMap]
    exact ih w

private lemma measurable_returnMap {k : ℝ} (S : ReturnSection k) :
    Measurable S.returnMap := by
  intro E hE
  have hpre :
      S.returnMap ⁻¹' E =
        ⋃ m : ℕ, (S.returnTime ⁻¹' {m}) ∩ (((standardMap k)^[m]) ⁻¹' E) := by
    ext z
    simp [ReturnSection.returnMap]
  rw [hpre]
  refine MeasurableSet.iUnion fun m => ?_
  exact (S.measurable_returnTime (MeasurableSingletonClass.measurableSet_singleton m)).inter
    (((OAI.StandardMapEntropy.continuous_standardMap k).iterate m).measurable hE)

private lemma standardMap_image_eq_preimage_inv (k : ℝ) (j : ℕ) (E : Set Torus) :
    ((standardMap k)^[j]) '' E = ((OAI.StandardMapEntropy.inverseMap k)^[j]) ⁻¹' E := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change (OAI.StandardMapEntropy.inverseMap k)^[j] ((standardMap k)^[j] z) ∈ E
    rw [inverseMap_iterate_standardMap_iterate k j j le_rfl z, Nat.sub_self]
    exact hz
  · intro hw
    exact ⟨(OAI.StandardMapEntropy.inverseMap k)^[j] w, hw,
      standardMap_iterate_inverseMap_iterate k j w⟩

private lemma measurableSet_standardMap_image (k : ℝ) (j : ℕ) {E : Set Torus}
    (hE : MeasurableSet E) : MeasurableSet (((standardMap k)^[j]) '' E) := by
  rw [standardMap_image_eq_preimage_inv]
  exact (((OAI.StandardMapEntropy.continuous_inverseMap k).iterate j).measurable hE)

private lemma area_standardMap_image (k : ℝ) (j : ℕ) {E : Set Torus}
    (hE : MeasurableSet E) :
    SmallParameterStandardMap.area (((standardMap k)^[j]) '' E) = SmallParameterStandardMap.area E := by
  have hmp : MeasurePreserving ((standardMap k)^[j]) SmallParameterStandardMap.area SmallParameterStandardMap.area :=
    (OAI.StandardMapEntropy.measurePreserving_standardMap k).iterate j
  have hpre :
      ((standardMap k)^[j]) ⁻¹' (((standardMap k)^[j]) '' E) = E :=
    Set.preimage_image_eq E ((standardMap_bijective k).iterate j).injective
  calc
    SmallParameterStandardMap.area (((standardMap k)^[j]) '' E) =
        SmallParameterStandardMap.area (((standardMap k)^[j]) ⁻¹' (((standardMap k)^[j]) '' E)) :=
      (hmp.measure_preimage (measurableSet_standardMap_image k j hE).nullMeasurableSet).symm
    _ = SmallParameterStandardMap.area E := by rw [hpre]

private lemma measurePreserving_returnMap_restrict {k : ℝ} (S : ReturnSection k) :
    MeasurePreserving S.returnMap
      (SmallParameterStandardMap.area.restrict S.carrier) (SmallParameterStandardMap.area.restrict S.carrier) := by
  refine ⟨measurable_returnMap S, ?_⟩
  let P : Torus → Prop := fun z =>
    0 < S.returnTime z ∧
    (standardMap k)^[S.returnTime z] z ∈ S.carrier ∧
    ∀ j : ℕ, 0 < j → j < S.returnTime z → (standardMap k)^[j] z ∉ S.carrier
  have hae : ∀ᵐ z ∂(SmallParameterStandardMap.area.restrict S.carrier), P z := S.isFirstReturn
  have hnull : SmallParameterStandardMap.area ({ z ∈ S.carrier | ¬ P z }) = 0 := by
    rw [ae_restrict_iff' S.measurable_carrier] at hae
    rw [ae_iff] at hae
    have hsub : { z ∈ S.carrier | ¬ P z } ⊆ { z | ¬ (z ∈ S.carrier → P z) } := by
      intro z hz himp
      exact hz.2 (himp hz.1)
    exact measure_mono_null hsub hae
  let N := toMeasurable SmallParameterStandardMap.area { z ∈ S.carrier | ¬ P z }
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : SmallParameterStandardMap.area N = 0 := by
    dsimp [N]
    rw [measure_toMeasurable]
    exact hnull
  let A₀ : Set Torus := S.carrier \ N
  have hA₀_meas : MeasurableSet A₀ := S.measurable_carrier.diff hN_meas
  have hA₀_sub : A₀ ⊆ S.carrier := Set.sdiff_subset
  have hA₀_diff : SmallParameterStandardMap.area (S.carrier \ A₀) = 0 := by
    have hsub : S.carrier \ A₀ ⊆ N := by
      intro z hz
      by_contra hzn
      exact hz.2 ⟨hz.1, hzn⟩
    exact measure_mono_null hsub hN_zero
  have hA₀_P : ∀ z ∈ A₀, P z := by
    intro z hz
    by_contra hnot
    exact hz.2 (subset_toMeasurable SmallParameterStandardMap.area _ ⟨hz.1, hnot⟩)
  let B : ℕ → Set Torus := fun m => A₀ ∩ (S.returnTime ⁻¹' {m})
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m =>
    hA₀_meas.inter (S.measurable_returnTime (MeasurableSingletonClass.measurableSet_singleton m))
  have hB_disj : Pairwise (fun m₁ m₂ => Disjoint (B m₁) (B m₂)) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.mpr ?_
    intro z hz₁ hz₂
    exact hne (hz₁.2.symm.trans hz₂.2)
  have himg_disj :
      Pairwise (fun m₁ m₂ =>
        Disjoint (((standardMap k)^[m₁]) '' B m₁) (((standardMap k)^[m₂]) '' B m₂)) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hP₁ := hA₀_P z₁ hz₁.1
    have hP₂ := hA₀_P z₂ hz₂.1
    have hm₁ : S.returnTime z₁ = m₁ := hz₁.2
    have hm₂ : S.returnTime z₂ = m₂ := hz₂.2
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hinv := inverseMap_iterate_standardMap_iterate k m₁ m₂ hlt.le z₂
      have heq' : z₁ = (standardMap k)^[m₂ - m₁] z₂ := by
        calc
          z₁ = (OAI.StandardMapEntropy.inverseMap k)^[m₁] ((standardMap k)^[m₁] z₁) :=
            (inverseMap_iterate_cancel k m₁ z₁).symm
          _ = (OAI.StandardMapEntropy.inverseMap k)^[m₁] ((standardMap k)^[m₂] z₂) := by rw [heq]
          _ = (standardMap k)^[m₂ - m₁] z₂ := hinv
      have hnot := hP₂.2.2 (m₂ - m₁) (Nat.sub_pos_of_lt hlt)
        (by rw [hm₂]; exact Nat.sub_lt (hm₂ ▸ hP₂.1) (hm₁ ▸ hP₁.1))
      exact hnot (heq' ▸ hA₀_sub hz₁.1)
    · exact hne rfl
    · have hinv := inverseMap_iterate_standardMap_iterate k m₂ m₁ hgt.le z₁
      have heq' : z₂ = (standardMap k)^[m₁ - m₂] z₁ := by
        calc
          z₂ = (OAI.StandardMapEntropy.inverseMap k)^[m₂] ((standardMap k)^[m₂] z₂) :=
            (inverseMap_iterate_cancel k m₂ z₂).symm
          _ = (OAI.StandardMapEntropy.inverseMap k)^[m₂] ((standardMap k)^[m₁] z₁) := by
            rw [← heq]
          _ = (standardMap k)^[m₁ - m₂] z₁ := hinv
      have hnot := hP₁.2.2 (m₁ - m₂) (Nat.sub_pos_of_lt hgt)
        (by rw [hm₁]; exact Nat.sub_lt (hm₁ ▸ hP₁.1) (hm₂ ▸ hP₂.1))
      exact hnot (heq' ▸ hA₀_sub hz₂.1)
  have hsub_le : ∀ E : Set Torus, MeasurableSet E →
      (SmallParameterStandardMap.area.restrict S.carrier) (S.returnMap ⁻¹' E) ≤
        (SmallParameterStandardMap.area.restrict S.carrier) E := by
    intro E hE
    rw [Measure.restrict_apply ((measurable_returnMap S) hE), Measure.restrict_apply hE]
    have hA_eq :
        SmallParameterStandardMap.area (S.returnMap ⁻¹' E ∩ S.carrier) =
          SmallParameterStandardMap.area (S.returnMap ⁻¹' E ∩ A₀) := by
      apply le_antisymm
      · calc
          SmallParameterStandardMap.area (S.returnMap ⁻¹' E ∩ S.carrier) ≤
              SmallParameterStandardMap.area ((S.returnMap ⁻¹' E ∩ A₀) ∪ (S.carrier \ A₀)) := by
            apply measure_mono
            intro z hz
            by_cases hzA₀ : z ∈ A₀
            · exact Or.inl ⟨hz.1, hzA₀⟩
            · exact Or.inr ⟨hz.2, hzA₀⟩
          _ ≤ SmallParameterStandardMap.area (S.returnMap ⁻¹' E ∩ A₀) + SmallParameterStandardMap.area (S.carrier \ A₀) :=
            measure_union_le _ _
          _ = SmallParameterStandardMap.area (S.returnMap ⁻¹' E ∩ A₀) := by rw [hA₀_diff, add_zero]
      · exact measure_mono (Set.inter_subset_inter_right _ hA₀_sub)
    rw [hA_eq]
    have hdecomp :
        S.returnMap ⁻¹' E ∩ A₀ = ⋃ m : ℕ, (B m ∩ ((standardMap k)^[m]) ⁻¹' E) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, B, Set.mem_singleton_iff,
        ReturnSection.returnMap]
      constructor
      · rintro ⟨hzE, hzA₀⟩
        exact ⟨S.returnTime z, ⟨hzA₀, rfl⟩, hzE⟩
      · rintro ⟨m, ⟨hzA₀, rfl⟩, hzE⟩
        exact ⟨hzE, hzA₀⟩
    have hpiece_disj :
        Pairwise (fun m₁ m₂ =>
          Disjoint (B m₁ ∩ ((standardMap k)^[m₁]) ⁻¹' E) (B m₂ ∩ ((standardMap k)^[m₂]) ⁻¹' E)) :=
      fun _ _ hne => (hB_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hpiece_meas : ∀ m, MeasurableSet (B m ∩ ((standardMap k)^[m]) ⁻¹' E) := fun m =>
      (hB_meas m).inter (((OAI.StandardMapEntropy.continuous_standardMap k).iterate m).measurable hE)
    rw [hdecomp, measure_iUnion hpiece_disj hpiece_meas]
    have himg_eq : ∀ m,
        SmallParameterStandardMap.area (B m ∩ ((standardMap k)^[m]) ⁻¹' E) =
          SmallParameterStandardMap.area ((((standardMap k)^[m]) '' B m) ∩ E) := by
      intro m
      rw [← area_standardMap_image k m (hpiece_meas m)]
      congr 1
      ext w
      constructor
      · rintro ⟨z, ⟨hzB, hzE⟩, rfl⟩
        exact ⟨⟨z, hzB, rfl⟩, hzE⟩
      · rintro ⟨⟨z, hzB, rfl⟩, hwE⟩
        exact ⟨z, ⟨hzB, hwE⟩, rfl⟩
    simp_rw [himg_eq]
    have himgE_disj :
        Pairwise (fun m₁ m₂ =>
          Disjoint ((((standardMap k)^[m₁]) '' B m₁) ∩ E)
            ((((standardMap k)^[m₂]) '' B m₂) ∩ E)) :=
      fun _ _ hne => (himg_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have himgE_meas : ∀ m, MeasurableSet ((((standardMap k)^[m]) '' B m) ∩ E) := fun m =>
      (measurableSet_standardMap_image k m (hB_meas m)).inter hE
    rw [← measure_iUnion himgE_disj himgE_meas]
    apply measure_mono
    rintro w hw
    rw [Set.mem_iUnion] at hw
    rcases hw with ⟨m, ⟨z, hzB, rfl⟩, hwE⟩
    have hPz := hA₀_P z hzB.1
    have hmemC : (standardMap k)^[m] z ∈ S.carrier := hzB.2 ▸ hPz.2.1
    exact ⟨hwE, hmemC⟩
  ext E hE
  rw [Measure.map_apply (measurable_returnMap S) hE]
  have hle₁ := hsub_le E hE
  have hle₂ := hsub_le Eᶜ hE.compl
  have htot₁ :
      (SmallParameterStandardMap.area.restrict S.carrier) (S.returnMap ⁻¹' E) +
        (SmallParameterStandardMap.area.restrict S.carrier) (S.returnMap ⁻¹' Eᶜ) =
      SmallParameterStandardMap.area S.carrier := by
    have hcomp : S.returnMap ⁻¹' Eᶜ = (S.returnMap ⁻¹' E)ᶜ := rfl
    rw [hcomp, measure_add_measure_compl ((measurable_returnMap S) hE)]
    simp
  have htot₂ :
      (SmallParameterStandardMap.area.restrict S.carrier) E +
        (SmallParameterStandardMap.area.restrict S.carrier) Eᶜ =
      SmallParameterStandardMap.area S.carrier := by
    rw [measure_add_measure_compl hE]
    simp
  have hfin : SmallParameterStandardMap.area S.carrier ≠ ∞ := measure_ne_top SmallParameterStandardMap.area S.carrier
  apply le_antisymm hle₁
  refine le_of_not_gt fun hlt => ?_
  have hsum_lt :
      (SmallParameterStandardMap.area.restrict S.carrier) (S.returnMap ⁻¹' E) +
        (SmallParameterStandardMap.area.restrict S.carrier) (S.returnMap ⁻¹' Eᶜ) <
      (SmallParameterStandardMap.area.restrict S.carrier) E +
        (SmallParameterStandardMap.area.restrict S.carrier) Eᶜ := by
    have h2fin : (SmallParameterStandardMap.area.restrict S.carrier) Eᶜ ≠ ∞ :=
      measure_ne_top (SmallParameterStandardMap.area.restrict S.carrier) Eᶜ
    have h1fin : (SmallParameterStandardMap.area.restrict S.carrier) (S.returnMap ⁻¹' Eᶜ) ≠ ∞ :=
      ne_top_of_le_ne_top h2fin hle₂
    calc
      (SmallParameterStandardMap.area.restrict S.carrier) (S.returnMap ⁻¹' E) +
          (SmallParameterStandardMap.area.restrict S.carrier) (S.returnMap ⁻¹' Eᶜ)
        < (SmallParameterStandardMap.area.restrict S.carrier) E +
          (SmallParameterStandardMap.area.restrict S.carrier) (S.returnMap ⁻¹' Eᶜ) :=
        ENNReal.add_lt_add_right h1fin hlt
      _ ≤ (SmallParameterStandardMap.area.restrict S.carrier) E +
          (SmallParameterStandardMap.area.restrict S.carrier) Eᶜ :=
        add_le_add_right hle₂ _
  rw [htot₁, htot₂] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma standardDerivativeProduct_norm_le_pow (k : ℝ) (hk : 0 ≤ k) (z : Torus) (n : ℕ) :
    ‖OAI.StandardMapEntropy.standardDerivativeProduct k z n‖ ≤
      (9 * OAI.StandardMapEntropy.growthBase k) ^ n := by
  induction n with
  | zero =>
    rw [OAI.StandardMapEntropy.standardDerivativeProduct_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [OAI.StandardMapEntropy.standardDerivativeProduct_succ, pow_succ']
    have hstep : ‖OAI.StandardMapEntropy.standardDerivative k
        ((OAI.StandardMapEntropy.standardMap k)^[n] z)‖ ≤
        9 * OAI.StandardMapEntropy.growthBase k :=
      OAI.StandardMapEntropy.standardDerivative_norm_bound k hk _
    have hgb_nonneg : 0 ≤ 9 * OAI.StandardMapEntropy.growthBase k :=
      (norm_nonneg _).trans hstep
    calc
      ‖(OAI.StandardMapEntropy.standardDerivative k ((standardMap k)^[n] z)).comp
          (OAI.StandardMapEntropy.standardDerivativeProduct k z n)‖
        ≤ ‖OAI.StandardMapEntropy.standardDerivative k ((standardMap k)^[n] z)‖ *
            ‖OAI.StandardMapEntropy.standardDerivativeProduct k z n‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (9 * OAI.StandardMapEntropy.growthBase k) *
            (9 * OAI.StandardMapEntropy.growthBase k) ^ n :=
        mul_le_mul hstep ih (norm_nonneg _) hgb_nonneg

private lemma continuous_standardDerivativeProduct (k : ℝ) (m : ℕ) :
    Continuous (fun z : Torus => OAI.StandardMapEntropy.standardDerivativeProduct k z m) := by
  induction m with
  | zero =>
    simp only [OAI.StandardMapEntropy.standardDerivativeProduct_zero]
    exact continuous_const
  | succ r ihr =>
    simp only [OAI.StandardMapEntropy.standardDerivativeProduct_succ]
    exact ((OAI.StandardMapEntropy.continuous_standardDerivative k).comp
      ((OAI.StandardMapEntropy.continuous_standardMap k).iterate r)).clm_comp ihr

/-- Proof of `TowerReturnInequalityProp` (`R02` Sec 1 & (4)). -/
theorem towerReturnInequality_proof : TowerReturnInequalityProp := by
  intro k hk S h_int_tau _h_int_log
  let μA : Measure Torus := SmallParameterStandardMap.area.restrict S.carrier
  have hA_ne_zero : SmallParameterStandardMap.area S.carrier ≠ 0 := S.area_pos.ne'
  have hA_ne_top : SmallParameterStandardMap.area S.carrier ≠ ∞ := measure_ne_top SmallParameterStandardMap.area S.carrier
  have hA_toReal_pos : 0 < (SmallParameterStandardMap.area S.carrier).toReal :=
    ENNReal.toReal_pos hA_ne_zero hA_ne_top
  have h_tau_μA : Integrable (fun z => (S.returnTime z : ℝ)) μA := by
    have hc : (SmallParameterStandardMap.area S.carrier)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hA_ne_top
    exact (integrable_smul_measure hc (ENNReal.inv_ne_top.mpr hA_ne_zero)).mp h_int_tau
  let χ : Torus → ℝ := OAI.StandardMapEntropy.standardLyapunov k hk
  have hχ_meas : Measurable χ := OAI.StandardMapEntropy.measurable_standardLyapunov k hk
  have hχ_int : Integrable χ SmallParameterStandardMap.area :=
    OAI.StandardMapEntropy.integrable_standardLyapunov k hk
  have hχ_nonneg : ∀ z, 0 ≤ χ z := OAI.StandardMapEntropy.standardLyapunov_nonneg k hk
  have hχ_inv : ∀ z, χ (standardMap k z) = χ z :=
    OAI.StandardMapEntropy.standardLyapunov_invariant k hk
  have hχ_iter : ∀ (m : ℕ) (z : Torus), χ ((standardMap k)^[m] z) = χ z := by
    intro m z
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hχ_inv, ih]
  have hχ_R : ∀ z, χ (S.returnMap z) = χ z := fun z => hχ_iter (S.returnTime z) z
  have hχ_R_iter : ∀ (j : ℕ) (z : Torus), χ ((S.returnMap)^[j] z) = χ z := by
    intro j z
    induction j with
    | zero => rfl
    | succ r ihr => rw [Function.iterate_succ_apply', hχ_R, ihr]
  have hχ_bdd : ∀ z, χ z ≤ Real.log (OAI.StandardMapEntropy.growthBase k) :=
    OAI.StandardMapEntropy.standardLyapunov_le_log_growthBase k hk
  have hlog_gb_pos : 0 < Real.log (OAI.StandardMapEntropy.growthBase k) :=
    OAI.StandardMapEntropy.log_growthBase_pos k hk
  have h_tau_χ_int : Integrable (fun z => (S.returnTime z : ℝ) * χ z) μA := by
    refine (h_tau_μA.mul_const (Real.log (OAI.StandardMapEntropy.growthBase k))).mono'
      ((measurable_from_nat.comp S.measurable_returnTime).mul hχ_meas).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hχ_nonneg z))]
    exact mul_le_mul_of_nonneg_left (hχ_bdd z) (Nat.cast_nonneg _)
  -- Step 1: Kac tower lower bound `∫_A τ · χ dm ≤ ∫ χ dm` (so `ENNReal.ofReal (...) ≤ H(k)`).
  have h_kac :
      ENNReal.ofReal (∫ z, (S.returnTime z : ℝ) * χ z ∂μA) ≤ SmallParameterStandardMap.H k := by
    rw [H_eq_oai,
      OAI.StandardMapEntropy.metricEntropy_eq_integral_standardLyapunov k hk]
    apply ENNReal.ofReal_le_ofReal
    let P : Torus → Prop := fun z =>
      0 < S.returnTime z ∧
      (standardMap k)^[S.returnTime z] z ∈ S.carrier ∧
      ∀ j : ℕ, 0 < j → j < S.returnTime z → (standardMap k)^[j] z ∉ S.carrier
    have haeP : ∀ᵐ z ∂μA, P z := S.isFirstReturn
    have hnullP : SmallParameterStandardMap.area { z ∈ S.carrier | ¬ P z } = 0 := by
      rw [ae_restrict_iff' S.measurable_carrier] at haeP
      rw [ae_iff] at haeP
      have hsubP : { z ∈ S.carrier | ¬ P z } ⊆ { z | ¬ (z ∈ S.carrier → P z) } := by
        intro z hz himp
        exact hz.2 (himp hz.1)
      exact measure_mono_null hsubP haeP
    let N₀ := toMeasurable SmallParameterStandardMap.area { z ∈ S.carrier | ¬ P z }
    let A₀ : Set Torus := S.carrier \ N₀
    have hA₀_meas : MeasurableSet A₀ :=
      S.measurable_carrier.diff (measurableSet_toMeasurable _ _)
    have hA₀_sub : A₀ ⊆ S.carrier := Set.sdiff_subset
    have hA₀_diff : SmallParameterStandardMap.area (S.carrier \ A₀) = 0 := by
      refine measure_mono_null (fun z hz => ?_)
        ((measure_toMeasurable _).trans hnullP)
      by_contra hzn
      exact hz.2 ⟨hz.1, hzn⟩
    have hA₀_P : ∀ z ∈ A₀, P z := by
      intro z hz
      by_contra hnot
      exact hz.2 (subset_toMeasurable SmallParameterStandardMap.area _ ⟨hz.1, hnot⟩)
    let B : ℕ → Set Torus := fun m => A₀ ∩ (S.returnTime ⁻¹' {m})
    have hB_meas : ∀ m, MeasurableSet (B m) := fun m =>
      hA₀_meas.inter (S.measurable_returnTime (MeasurableSingletonClass.measurableSet_singleton m))
    have hB_disj : Pairwise (fun m₁ m₂ => Disjoint (B m₁) (B m₂)) := by
      intro m₁ m₂ hne
      exact Set.disjoint_left.mpr fun z h₁ h₂ => hne (h₁.2.symm.trans h₂.2)
    let idxType := Σ m : ℕ, Fin m
    let towerPiece : idxType → Set Torus := fun p => ((standardMap k)^[p.2.val]) '' B p.1
    have htower_meas : ∀ p : idxType, MeasurableSet (towerPiece p) := fun p =>
      measurableSet_standardMap_image k p.2.val (hB_meas p.1)
    have htower_disj : Pairwise (fun p₁ p₂ => Disjoint (towerPiece p₁) (towerPiece p₂)) := by
      intro p₁ p₂ hne
      refine Set.disjoint_left.mpr ?_
      rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      rcases le_total p₁.2.val p₂.2.val with hle | hge
      · have heq' : z₁ = (standardMap k)^[p₂.2.val - p₁.2.val] z₂ := by
          calc
            z₁ = (OAI.StandardMapEntropy.inverseMap k)^[p₁.2.val]
                  ((standardMap k)^[p₁.2.val] z₁) :=
              (inverseMap_iterate_cancel k p₁.2.val z₁).symm
            _ = (OAI.StandardMapEntropy.inverseMap k)^[p₁.2.val]
                  ((standardMap k)^[p₂.2.val] z₂) := by rw [heq]
            _ = (standardMap k)^[p₂.2.val - p₁.2.val] z₂ :=
              inverseMap_iterate_standardMap_iterate k p₁.2.val p₂.2.val hle z₂
        rcases eq_or_lt_of_le hle with hj_eq | hj_lt
        · rw [hj_eq, Nat.sub_self] at heq'
          have hz_eq : z₁ = z₂ := heq'
          have hm_eq : p₁.1 = p₂.1 := hz₁.2.symm.trans (hz_eq ▸ hz₂.2)
          apply hne
          cases p₁; cases p₂
          subst hm_eq
          congr
          exact Fin.ext hj_eq
        · have hP₂ := hA₀_P z₂ hz₂.1
          have hnot := hP₂.2.2 (p₂.2.val - p₁.2.val) (Nat.sub_pos_of_lt hj_lt)
            (by rw [hz₂.2]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) p₂.2.isLt)
          exact hnot (heq' ▸ hA₀_sub hz₁.1)
      · have heq' : z₂ = (standardMap k)^[p₁.2.val - p₂.2.val] z₁ := by
          calc
            z₂ = (OAI.StandardMapEntropy.inverseMap k)^[p₂.2.val]
                  ((standardMap k)^[p₂.2.val] z₂) :=
              (inverseMap_iterate_cancel k p₂.2.val z₂).symm
            _ = (OAI.StandardMapEntropy.inverseMap k)^[p₂.2.val]
                  ((standardMap k)^[p₁.2.val] z₁) := by rw [← heq]
            _ = (standardMap k)^[p₁.2.val - p₂.2.val] z₁ :=
              inverseMap_iterate_standardMap_iterate k p₂.2.val p₁.2.val hge z₁
        rcases eq_or_lt_of_le hge with hj_eq | hj_lt
        · rw [hj_eq, Nat.sub_self] at heq'
          have hz_eq : z₂ = z₁ := heq'
          have hm_eq : p₁.1 = p₂.1 := (hz_eq ▸ hz₁.2).symm.trans hz₂.2
          apply hne
          cases p₁; cases p₂
          subst hm_eq
          congr
          exact Fin.ext hj_eq.symm
        · have hP₁ := hA₀_P z₁ hz₁.1
          have hnot := hP₁.2.2 (p₁.2.val - p₂.2.val) (Nat.sub_pos_of_lt hj_lt)
            (by rw [hz₁.2]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) p₁.2.isLt)
          exact hnot (heq' ▸ hA₀_sub hz₂.1)
    have hpiece_lintegral : ∀ p : idxType,
        ∫⁻ w in towerPiece p, ENNReal.ofReal (χ w) ∂SmallParameterStandardMap.area =
          ∫⁻ z in B p.1, ENNReal.ofReal (χ z) ∂SmallParameterStandardMap.area := by
      intro p
      have hmp : MeasurePreserving ((standardMap k)^[p.2.val]) SmallParameterStandardMap.area SmallParameterStandardMap.area :=
        (OAI.StandardMapEntropy.measurePreserving_standardMap k).iterate p.2.val
      have hpre : ((standardMap k)^[p.2.val]) ⁻¹' towerPiece p = B p.1 :=
        Set.preimage_image_eq (B p.1) ((standardMap_bijective k).iterate p.2.val).injective
      have hmeas_f : Measurable fun w => ENNReal.ofReal (χ w) :=
        ENNReal.measurable_ofReal.comp hχ_meas
      calc
        ∫⁻ w in towerPiece p, ENNReal.ofReal (χ w) ∂SmallParameterStandardMap.area
          = ∫⁻ w, (towerPiece p).indicator (fun w => ENNReal.ofReal (χ w)) w ∂SmallParameterStandardMap.area := by
            rw [lintegral_indicator (htower_meas p)]
        _ = ∫⁻ z, (towerPiece p).indicator (fun w => ENNReal.ofReal (χ w))
              (((standardMap k)^[p.2.val]) z) ∂SmallParameterStandardMap.area := by
            symm
            exact hmp.lintegral_comp (hmeas_f.indicator (htower_meas p))
        _ = ∫⁻ z, (B p.1).indicator (fun z => ENNReal.ofReal (χ z)) z ∂SmallParameterStandardMap.area := by
            congr 1
            ext z
            by_cases hz : z ∈ B p.1
            · have himg : ((standardMap k)^[p.2.val]) z ∈ towerPiece p := ⟨z, hz, rfl⟩
              simp [Set.indicator_of_mem hz, Set.indicator_of_mem himg, hχ_iter]
            · have himg : ((standardMap k)^[p.2.val]) z ∉ towerPiece p := by
                intro hmem
                have : z ∈ ((standardMap k)^[p.2.val]) ⁻¹' towerPiece p := hmem
                rw [hpre] at this
                exact hz this
              simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem himg]
        _ = ∫⁻ z in B p.1, ENNReal.ofReal (χ z) ∂SmallParameterStandardMap.area :=
            lintegral_indicator (hB_meas p.1) _
    have hlintegral_le :
        ∫⁻ z, ENNReal.ofReal ((S.returnTime z : ℝ) * χ z) ∂μA ≤
          ∫⁻ w, ENNReal.ofReal (χ w) ∂SmallParameterStandardMap.area := by
      have hA_eq_A₀ :
          ∫⁻ z in S.carrier, ENNReal.ofReal ((S.returnTime z : ℝ) * χ z) ∂SmallParameterStandardMap.area =
            ∫⁻ z in A₀, ENNReal.ofReal ((S.returnTime z : ℝ) * χ z) ∂SmallParameterStandardMap.area := by
        apply setLIntegral_congr
        exact ae_eq_set.mpr ⟨hA₀_diff,
          by rw [Set.sdiff_eq_empty.mpr hA₀_sub]; exact measure_empty⟩
      change ∫⁻ z in S.carrier, ENNReal.ofReal ((S.returnTime z : ℝ) * χ z) ∂SmallParameterStandardMap.area ≤ _
      rw [hA_eq_A₀]
      have hA₀_union : A₀ = ⋃ m : ℕ, B m := by
        ext z
        simp [B]
      rw [hA₀_union, lintegral_iUnion hB_meas hB_disj]
      have hB_term : ∀ m : ℕ,
          ∫⁻ z in B m, ENNReal.ofReal ((S.returnTime z : ℝ) * χ z) ∂SmallParameterStandardMap.area =
            ∑ j : Fin m, ∫⁻ w in towerPiece ⟨m, j⟩, ENNReal.ofReal (χ w) ∂SmallParameterStandardMap.area := by
        intro m
        simp_rw [hpiece_lintegral]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc
          ∫⁻ z in B m, ENNReal.ofReal ((S.returnTime z : ℝ) * χ z) ∂SmallParameterStandardMap.area
            = ∫⁻ z in B m, ENNReal.ofReal ((m : ℝ) * χ z) ∂SmallParameterStandardMap.area := by
              refine setLIntegral_congr_fun (hB_meas m) fun z hz => ?_
              rw [hz.2]
          _ = ∫⁻ z in B m, (m : ℝ≥0∞) * ENNReal.ofReal (χ z) ∂SmallParameterStandardMap.area := by
              refine setLIntegral_congr_fun (hB_meas m) fun z _ => ?_
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
          _ = (m : ℝ≥0∞) * ∫⁻ z in B m, ENNReal.ofReal (χ z) ∂SmallParameterStandardMap.area :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hχ_meas)
      simp_rw [hB_term]
      have hsigma_sum :
          (∑' m : ℕ, ∑ j : Fin m,
              ∫⁻ w in towerPiece ⟨m, j⟩, ENNReal.ofReal (χ w) ∂SmallParameterStandardMap.area) =
            ∑' p : idxType,
              ∫⁻ w in towerPiece p, ENNReal.ofReal (χ w) ∂SmallParameterStandardMap.area := by
        rw [ENNReal.tsum_sigma']
        congr 1
        ext m
        exact (tsum_fintype _).symm
      rw [hsigma_sum, ← lintegral_iUnion htower_meas htower_disj]
      exact setLIntegral_le_lintegral _ _
    have h_lhs :
        ENNReal.ofReal (∫ z, (S.returnTime z : ℝ) * χ z ∂μA) =
          ∫⁻ z, ENNReal.ofReal ((S.returnTime z : ℝ) * χ z) ∂μA :=
      ofReal_integral_eq_lintegral_ofReal h_tau_χ_int
        (Eventually.of_forall fun z =>
          mul_nonneg (Nat.cast_nonneg _) (hχ_nonneg z))
    have h_rhs :
        ENNReal.ofReal (∫ w, χ w ∂OAI.StandardMapEntropy.area) =
          ∫⁻ w, ENNReal.ofReal (χ w) ∂SmallParameterStandardMap.area :=
      ofReal_integral_eq_lintegral_ofReal hχ_int (Eventually.of_forall hχ_nonneg)
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun w => hχ_nonneg w)]
    rw [h_lhs, h_rhs]
    exact hlintegral_le
  -- Step 2: Compare `area A * S.meanExponent` to `ENNReal.ofReal (∫_A τ · χ dm)`.
  refine le_trans ?_ h_kac
  have hmpR : MeasurePreserving S.returnMap μA μA := measurePreserving_returnMap_restrict S
  rcases S.chartFrame_bounded with ⟨M_fr, _hM_nonneg, hM_ae⟩
  have hrate_μA : ∀ᵐ z ∂μA,
      Tendsto (fun m : ℕ =>
          Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct k z m‖ / (m : ℝ))
        atTop (𝓝 (χ z)) :=
    ae_restrict_of_ae (OAI.StandardMapEntropy.ae_standardLyapunov_rate k hk)
  let Q1 : Torus → Prop := fun z =>
    0 < S.returnTime z ∧
    (S.returnDeriv z).det = 1 ∧
    (S.chartFrame z).det ≠ 0 ∧
    S.returnDeriv z * S.chartFrame z =
      S.chartFrame (S.returnMap z) *
        cocycleProd (standardMap k) (standardDerivMat k) z (S.returnTime z) ∧
    eucOpNorm (S.chartFrame z) ≤ Real.exp M_fr ∧
    eucOpNorm (S.chartFrame z)⁻¹ ≤ Real.exp M_fr ∧
    Tendsto (fun m : ℕ =>
        Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct k z m‖ / (m : ℝ))
      atTop (𝓝 (χ z))
  have hQ1_ae : ∀ᵐ z ∂μA, Q1 z := by
    filter_upwards [S.isFirstReturn, S.det_returnDeriv, S.chartFrame_det_ne_zero,
      S.chartFrame_intertwines, hM_ae, hrate_μA] with z h1 h2 h3 h4 h5 h6
    exact ⟨h1.1, h2, h3, h4, h5.1, h5.2, h6⟩
  have hQ_all : ∀ᵐ z ∂μA, ∀ j : ℕ, Q1 ((S.returnMap)^[j] z) := by
    rw [ae_all_iff]
    intro j
    exact (hmpR.iterate j).quasiMeasurePreserving.ae hQ1_ae
  let B₀ : ℝ := Real.log (9 * OAI.StandardMapEntropy.growthBase k)
  have hgb_ge : 4 ≤ OAI.StandardMapEntropy.growthBase k :=
    OAI.StandardMapEntropy.growthBase_ge_four k hk
  have hB₀_pos : 0 < B₀ := by
    dsimp [B₀]
    exact Real.log_pos (by linarith)
  let g_avg : ℕ → Torus → ℝ := fun m z =>
    if m = 0 then 0
    else Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct k z m‖ / (m : ℝ)
  have hg_bounds : ∀ (m : ℕ) (z : Torus), 0 ≤ g_avg m z ∧ g_avg m z ≤ B₀ := by
    intro m z
    dsimp [g_avg]
    split_ifs with hm
    · exact ⟨le_rfl, hB₀_pos.le⟩
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have h1 : 1 ≤ ‖OAI.StandardMapEntropy.standardDerivativeProduct k z m‖ :=
        OAI.StandardMapEntropy.standardDerivativeProduct_norm_ge_one k z m
      have h2 := standardDerivativeProduct_norm_le_pow k hk z m
      refine ⟨div_nonneg (Real.log_nonneg h1) hm_pos.le, ?_⟩
      rw [div_le_iff₀ hm_pos]
      calc
        Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct k z m‖
          ≤ Real.log ((9 * OAI.StandardMapEntropy.growthBase k) ^ m) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) h2
        _ = (m : ℝ) * B₀ := by rw [Real.log_pow]
        _ = B₀ * (m : ℝ) := mul_comm _ _
  have hg_meas : ∀ m : ℕ, Measurable (g_avg m) := by
    intro m
    by_cases hm : m = 0
    · have h0 : g_avg m = fun _ => (0 : ℝ) := by ext z; simp [g_avg, hm]
      rw [h0]
      exact measurable_const
    · have hfn : g_avg m = fun z =>
          Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct k z m‖ / (m : ℝ) := by
        ext z; simp [g_avg, hm]
      rw [hfn]
      exact (Real.measurable_log.comp
        (continuous_standardDerivativeProduct k m).norm.measurable).div_const _
  let T_sum : ℕ → Torus → ℕ := fun N z => ∑ j ∈ Finset.range N, S.returnTime ((S.returnMap)^[j] z)
  have hT_meas : ∀ N, Measurable (T_sum N) := fun N =>
    Finset.measurable_sum _ fun j _ =>
      S.measurable_returnTime.comp ((measurable_returnMap S).iterate j)
  have hR_iter_eq : ∀ (N : ℕ) (z : Torus), (S.returnMap)^[N] z = (standardMap k)^[T_sum N z] z := by
    intro N z
    induction N with
    | zero => simp [T_sum]
    | succ N ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp [ReturnSection.returnMap, T_sum]
      rw [Finset.sum_range_succ, add_comm (T_sum N z), Function.iterate_add_apply, ih]
  have hinter_all : ∀ (z : Torus), (∀ j : ℕ, Q1 ((S.returnMap)^[j] z)) →
      ∀ r : ℕ,
        cocycleProd S.returnMap S.returnDeriv z r * S.chartFrame z =
          S.chartFrame ((S.returnMap)^[r] z) *
            cocycleProd (standardMap k) (standardDerivMat k) z (T_sum r z) := by
    intro z hz r
    induction r with
    | zero => simp [cocycleProd, cocycleProdGen, T_sum]
    | succ m ihm =>
      have hstep := (hz m).2.2.2.1
      calc
        cocycleProd S.returnMap S.returnDeriv z (m + 1) * S.chartFrame z
          = S.returnDeriv ((S.returnMap)^[m] z) *
              (cocycleProd S.returnMap S.returnDeriv z m * S.chartFrame z) := by
            simp [cocycleProd, cocycleProdGen, Matrix.mul_assoc]
        _ = (S.returnDeriv ((S.returnMap)^[m] z) * S.chartFrame ((S.returnMap)^[m] z)) *
              cocycleProd (standardMap k) (standardDerivMat k) z (T_sum m z) := by
            rw [ihm, Matrix.mul_assoc]
        _ = S.chartFrame ((S.returnMap)^[m + 1] z) *
              (cocycleProd (standardMap k) (standardDerivMat k) ((S.returnMap)^[m] z)
                (S.returnTime ((S.returnMap)^[m] z)) *
              cocycleProd (standardMap k) (standardDerivMat k) z (T_sum m z)) := by
            rw [Function.iterate_succ_apply', hstep, Matrix.mul_assoc]
        _ = S.chartFrame ((S.returnMap)^[m + 1] z) *
              cocycleProd (standardMap k) (standardDerivMat k) z (T_sum (m + 1) z) := by
            congr 1
            have hadd := (cocycleProdGen_add (standardMap k) (standardDerivMat k) z (T_sum m z)
              (S.returnTime ((S.returnMap)^[m] z))).symm
            rw [← hR_iter_eq m z] at hadd
            simpa only [cocycleProd, T_sum, Finset.sum_range_succ] using hadd
  have hcocycle_bound : ∀ (N : ℕ), 0 < N → ∀ᵐ z ∂μA,
      0 ≤ Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z N)) ∧
      Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z N)) ≤
        2 * M_fr + (T_sum N z : ℝ) * g_avg (T_sum N z) z := by
    intro N hN_pos
    filter_upwards [hQ_all] with z hz
    have hdetN : (cocycleProd S.returnMap S.returnDeriv z N).det = 1 :=
      cocycleProdGen_det_one S.returnMap S.returnDeriv z N fun j _ => (hz j).2.1
    have hge1 : 1 ≤ eucOpNorm (cocycleProd S.returnMap S.returnDeriv z N) :=
      eucOpNorm_ge_one_of_det_eq_one hdetN
    refine ⟨Real.log_nonneg hge1, ?_⟩
    have hinterN := hinter_all z hz N
    have hunit : IsUnit (S.chartFrame z).det := isUnit_iff_ne_zero.mpr (hz 0).2.2.1
    have hinv_right : S.chartFrame z * (S.chartFrame z)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (S.chartFrame z) hunit
    have hprod_eq :
        cocycleProd S.returnMap S.returnDeriv z N =
          S.chartFrame ((S.returnMap)^[N] z) *
            cocycleProd (standardMap k) (standardDerivMat k) z (T_sum N z) *
            (S.chartFrame z)⁻¹ := by
      calc
        cocycleProd S.returnMap S.returnDeriv z N
          = (cocycleProd S.returnMap S.returnDeriv z N * S.chartFrame z) * (S.chartFrame z)⁻¹ := by
            rw [Matrix.mul_assoc, hinv_right, Matrix.mul_one]
        _ = S.chartFrame ((S.returnMap)^[N] z) *
              cocycleProd (standardMap k) (standardDerivMat k) z (T_sum N z) *
              (S.chartFrame z)⁻¹ := by
            rw [hinterN]
    have hnorm_le :
        eucOpNorm (cocycleProd S.returnMap S.returnDeriv z N) ≤
          Real.exp (2 * M_fr) *
            ‖OAI.StandardMapEntropy.standardDerivativeProduct k z (T_sum N z)‖ := by
      rw [hprod_eq]
      have hfrN : eucOpNorm (S.chartFrame ((S.returnMap)^[N] z)) ≤ Real.exp M_fr :=
        (hz N).2.2.2.2.1
      have hfr0 : eucOpNorm (S.chartFrame z)⁻¹ ≤ Real.exp M_fr :=
        (hz 0).2.2.2.2.2.1
      have hfr_mul :
          eucOpNorm (S.chartFrame ((S.returnMap)^[N] z)) * eucOpNorm (S.chartFrame z)⁻¹ ≤
            Real.exp M_fr * Real.exp M_fr :=
        mul_le_mul hfrN hfr0 (eucOpNorm_nonneg _) (Real.exp_pos _).le
      calc
        eucOpNorm (S.chartFrame ((S.returnMap)^[N] z) *
            cocycleProd (standardMap k) (standardDerivMat k) z (T_sum N z) *
            (S.chartFrame z)⁻¹)
          ≤ (eucOpNorm (S.chartFrame ((S.returnMap)^[N] z)) *
              eucOpNorm (cocycleProd (standardMap k) (standardDerivMat k) z (T_sum N z))) *
              eucOpNorm (S.chartFrame z)⁻¹ :=
            (eucOpNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (eucOpNorm_mul_le _ _) (eucOpNorm_nonneg _))
        _ = (eucOpNorm (S.chartFrame ((S.returnMap)^[N] z)) *
              eucOpNorm (S.chartFrame z)⁻¹) *
              ‖OAI.StandardMapEntropy.standardDerivativeProduct k z (T_sum N z)‖ := by
            rw [eucOpNorm_cocycleProd_standardMap]
            ring
        _ ≤ (Real.exp M_fr * Real.exp M_fr) *
              ‖OAI.StandardMapEntropy.standardDerivativeProduct k z (T_sum N z)‖ :=
            mul_le_mul_of_nonneg_right hfr_mul (norm_nonneg _)
        _ = Real.exp (2 * M_fr) *
              ‖OAI.StandardMapEntropy.standardDerivativeProduct k z (T_sum N z)‖ := by
            rw [← Real.exp_add, two_mul]
    have hTN_pos : 0 < T_sum N z := by
      have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN_pos
      have hle_sum :
          S.returnTime ((S.returnMap)^[0] z) ≤
            ∑ j ∈ Finset.range N, S.returnTime ((S.returnMap)^[j] z) :=
        Finset.single_le_sum (f := fun j => S.returnTime ((S.returnMap)^[j] z))
          (fun _ _ => Nat.zero_le _) h0
      exact lt_of_lt_of_le (hz 0).1 hle_sum
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hge1) hnorm_le
    have hD_pos : 0 < ‖OAI.StandardMapEntropy.standardDerivativeProduct k z (T_sum N z)‖ :=
      lt_of_lt_of_le zero_lt_one
        (OAI.StandardMapEntropy.standardDerivativeProduct_norm_ge_one k z (T_sum N z))
    rw [Real.log_mul (Real.exp_pos _).ne' hD_pos.ne', Real.log_exp] at hlog
    have hTN_ne : T_sum N z ≠ 0 := hTN_pos.ne'
    have hg_eq :
        Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct k z (T_sum N z)‖ =
          (T_sum N z : ℝ) * g_avg (T_sum N z) z := by
      dsimp [g_avg]
      rw [ite_eq_right_iff.mpr fun h => absurd h hTN_ne]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hTN_ne)]
    linarith
  have hprod_meas_all : ∀ r : ℕ,
      Measurable fun z => cocycleProd S.returnMap S.returnDeriv z r := by
    intro r
    induction r with
    | zero => exact measurable_const
    | succ m ihm =>
      exact measurable_matrix_mul
        (S.measurable_returnDeriv.comp ((measurable_returnMap S).iterate m)) ihm
  -- Show for every `ε > 0`, eventually `(∫_A log ‖DR^{n+1}‖ dm) / (n + 1) ≤ ∫_A τ χ dm + ε`.
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ,
        (∫ z, Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z (n + 1))) ∂μA) /
          (n + 1 : ℝ) ≤ (∫ z, (S.returnTime z : ℝ) * χ z ∂μA) + ε := by
    intro ε hε
    let tauHigh : ℕ → Torus → ℝ := fun K z =>
      if K < S.returnTime z then (S.returnTime z : ℝ) else 0
    have htauHigh_int : ∀ K : ℕ, Integrable (tauHigh K) μA := by
      intro K
      have hset : MeasurableSet { z : Torus | K < S.returnTime z } :=
        S.measurable_returnTime measurableSet_Ioi
      have hmeas : Measurable (tauHigh K) :=
        Measurable.ite hset (measurable_from_nat.comp S.measurable_returnTime) measurable_const
      refine h_tau_μA.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      dsimp [tauHigh]
      split_ifs <;> simp
    have htauHigh_tendsto : Tendsto (fun K : ℕ => ∫ z, tauHigh K z ∂μA) atTop (𝓝 0) := by
      have htd :=
        tendsto_integral_of_dominated_convergence (F := tauHigh) (f := fun _ => (0 : ℝ))
          (fun z => (S.returnTime z : ℝ))
          (fun K => (htauHigh_int K).aestronglyMeasurable) h_tau_μA
          (fun K => Eventually.of_forall fun z => by
            dsimp [tauHigh]
            split_ifs <;> simp)
          (Eventually.of_forall fun z => by
            apply tendsto_nhds_of_eventually_eq
            filter_upwards [eventually_ge_atTop (S.returnTime z)] with K hK
            simp [tauHigh, not_lt.mpr hK])
      simpa using htd
    have h_small_tail : ∀ᶠ K : ℕ in atTop,
        2 * B₀ * (∫ z, tauHigh K z ∂μA) < ε / 3 := by
      have h0 : Tendsto (fun K : ℕ => 2 * B₀ * (∫ z, tauHigh K z ∂μA)) atTop (𝓝 0) := by
        simpa using htauHigh_tendsto.const_mul (2 * B₀)
      exact h0.eventually (gt_mem_nhds (by positivity))
    rcases h_small_tail.exists with ⟨K, hK_tail⟩
    let diffN : ℕ → Torus → ℝ := fun N z => |g_avg (T_sum N z) z - χ z|
    have hg_comp_meas : ∀ N, Measurable fun z => g_avg (T_sum N z) z := by
      intro N E hE
      have hpre :
          (fun z => g_avg (T_sum N z) z) ⁻¹' E =
            ⋃ m : ℕ, (T_sum N ⁻¹' {m}) ∩ (g_avg m ⁻¹' E) := by
        ext z; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun m =>
        ((hT_meas N) (MeasurableSingletonClass.measurableSet_singleton m)).inter (hg_meas m hE)
    have hdiffN_meas : ∀ N, Measurable (diffN N) := fun N =>
      ((hg_comp_meas N).sub hχ_meas).abs
    have hdiffN_bdd : ∀ N z, diffN N z ≤ 2 * B₀ := by
      intro N z
      dsimp [diffN]
      have hg := hg_bounds (T_sum N z) z
      have hχ0 := hχ_nonneg z
      have hχB : χ z ≤ B₀ := (hχ_bdd z).trans (Real.log_le_log (by linarith) (by linarith))
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hdiffN_tendsto :
        Tendsto (fun N : ℕ => ∫ z, (K : ℝ) * diffN N z ∂μA) atTop (𝓝 0) := by
      have htd :=
        tendsto_integral_of_dominated_convergence
          (F := fun N z => (K : ℝ) * diffN N z) (f := fun _ => (0 : ℝ))
          (fun _ => (K : ℝ) * (2 * B₀))
          (fun N => ((hdiffN_meas N).const_mul (K : ℝ)).aestronglyMeasurable)
          (integrable_const _)
          (fun N => Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg K) (abs_nonneg _))]
            exact mul_le_mul_of_nonneg_left (hdiffN_bdd N z) (Nat.cast_nonneg K))
          (by
            filter_upwards [hQ_all] with z hz
            have hT_ge : ∀ N : ℕ, N ≤ T_sum N z := by
              intro N
              calc
                N = ∑ _j ∈ Finset.range N, 1 := by simp
                _ ≤ ∑ j ∈ Finset.range N, S.returnTime ((S.returnMap)^[j] z) :=
                  Finset.sum_le_sum fun j _ => (hz j).1
            have hT_atTop : Tendsto (fun N => T_sum N z) atTop atTop :=
              tendsto_atTop_mono hT_ge tendsto_id
            have hrate_z : Tendsto (fun m : ℕ => g_avg m z) atTop (𝓝 (χ z)) := by
              refine (hz 0).2.2.2.2.2.2.congr' ?_
              filter_upwards [eventually_ne_atTop 0] with m hm
              simp [g_avg, hm]
            have hsub0 : Tendsto (fun N => |g_avg (T_sum N z) z - χ z|) atTop (𝓝 0) := by
              have h1 := (hrate_z.comp hT_atTop).sub (tendsto_const_nhds (x := χ z))
              rw [sub_self] at h1
              simpa using h1.abs
            simpa using hsub0.const_mul (K : ℝ))
      simpa using htd
    have hM_tendsto :
        Tendsto (fun n : ℕ => (2 * M_fr * (SmallParameterStandardMap.area S.carrier).toReal) / (n + 1 : ℝ))
          atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_ev :
        ∀ᶠ n : ℕ in atTop,
          ∫ z, (K : ℝ) * diffN (n + 1) z ∂μA < ε / 3 ∧
          (2 * M_fr * (SmallParameterStandardMap.area S.carrier).toReal) / (n + 1 : ℝ) < ε / 3 :=
      ((hdiffN_tendsto.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (by positivity))).and
        (hM_tendsto.eventually (gt_mem_nhds (by positivity)))
    rcases h_ev.exists with ⟨n, hn₁, hn₂⟩
    refine ⟨n, ?_⟩
    let N := n + 1
    have hN_pos : 0 < N := Nat.succ_pos n
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hT_int : Integrable (fun z => (T_sum N z : ℝ)) μA := by
      have hfn : (fun z => (T_sum N z : ℝ)) =
          fun z => ∑ j ∈ Finset.range N, (S.returnTime ((S.returnMap)^[j] z) : ℝ) := by
        ext z; simp [T_sum]
      rw [hfn]
      exact integrable_finsetSum _ fun j _ =>
        (hmpR.iterate j).integrable_comp_of_integrable h_tau_μA
    have h_upper_int : Integrable (fun z => 2 * M_fr + (T_sum N z : ℝ) * g_avg (T_sum N z) z) μA := by
      refine (integrable_const (2 * M_fr)).add ?_
      refine (hT_int.mul_const B₀).mono'
        ((measurable_from_nat.comp (hT_meas N)).mul (hg_comp_meas N)).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg_bounds _ z).1)]
      exact mul_le_mul_of_nonneg_left (hg_bounds _ z).2 (Nat.cast_nonneg _)
    have hlog_meas :
        Measurable fun z => Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z N)) :=
      Real.measurable_log.comp (continuous_eucOpNorm.measurable.comp (hprod_meas_all N))
    have hlog_int :
        Integrable (fun z => Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z N))) μA := by
      refine h_upper_int.mono' hlog_meas.aestronglyMeasurable ?_
      filter_upwards [hcocycle_bound N hN_pos] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
      exact hz.2
    have h_int_le₁ :
        (∫ z, Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z N)) ∂μA) ≤
          ∫ z, (2 * M_fr + (T_sum N z : ℝ) * g_avg (T_sum N z) z) ∂μA :=
      integral_mono_ae hlog_int h_upper_int
        (by filter_upwards [hcocycle_bound N hN_pos] with z hz; exact hz.2)
    have hTχ_fn : (fun z => (T_sum N z : ℝ) * χ z) =
        fun z => ∑ j ∈ Finset.range N,
          (S.returnTime ((S.returnMap)^[j] z) : ℝ) * χ ((S.returnMap)^[j] z) := by
      ext z
      simp only [T_sum, Nat.cast_sum, Finset.sum_mul, hχ_R_iter]
    have hTχ_int : Integrable (fun z => (T_sum N z : ℝ) * χ z) μA := by
      rw [hTχ_fn]
      exact integrable_finsetSum _ fun j _ =>
        (hmpR.iterate j).integrable_comp_of_integrable h_tau_χ_int
    have hTχ_eq :
        (∫ z, (T_sum N z : ℝ) * χ z ∂μA) = (N : ℝ) * ∫ z, (S.returnTime z : ℝ) * χ z ∂μA := by
      rw [hTχ_fn]
      have hsum_eq := integral_finsetSum (Finset.range N)
        (f := fun j z => (S.returnTime ((S.returnMap)^[j] z) : ℝ) * χ ((S.returnMap)^[j] z))
        (μ := μA) (fun j _ => (hmpR.iterate j).integrable_comp_of_integrable h_tau_χ_int)
      rw [hsum_eq]
      have hterm : ∀ j : ℕ,
          (∫ z, (S.returnTime ((S.returnMap)^[j] z) : ℝ) * χ ((S.returnMap)^[j] z) ∂μA) =
            ∫ z, (S.returnTime z : ℝ) * χ z ∂μA := fun j =>
        OAI.BoundedSubadditive.integral_comp (hmpR.iterate j) h_tau_χ_int.aestronglyMeasurable
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h_pointwise : ∀ z,
        2 * M_fr + (T_sum N z : ℝ) * g_avg (T_sum N z) z ≤
          ((2 * M_fr + (T_sum N z : ℝ) * χ z) + (N : ℝ) * ((K : ℝ) * diffN N z)) +
            2 * B₀ * ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z) := by
      intro z
      have hT_split : (T_sum N z : ℝ) ≤
          (N : ℝ) * (K : ℝ) + ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z) := by
        calc
          (T_sum N z : ℝ) = ∑ j ∈ Finset.range N, (S.returnTime ((S.returnMap)^[j] z) : ℝ) := by
            simp [T_sum]
          _ ≤ ∑ j ∈ Finset.range N, ((K : ℝ) + tauHigh K ((S.returnMap)^[j] z)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            dsimp [tauHigh]
            split_ifs with hlt
            · linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
            · exact_mod_cast le_of_not_gt hlt
          _ = (N : ℝ) * (K : ℝ) + ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hdiff_le : g_avg (T_sum N z) z - χ z ≤ diffN N z := le_abs_self _
      have h1 :
          (T_sum N z : ℝ) * (g_avg (T_sum N z) z - χ z) ≤ (T_sum N z : ℝ) * diffN N z :=
        mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)
      have h2 :
          (T_sum N z : ℝ) * diffN N z ≤
            ((N : ℝ) * (K : ℝ) + ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z)) *
              diffN N z :=
        mul_le_mul_of_nonneg_right hT_split (abs_nonneg _)
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z) :=
        Finset.sum_nonneg fun j _ => by dsimp [tauHigh]; split_ifs <;> positivity
      have h3 :
          (∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z)) * diffN N z ≤
            2 * B₀ * ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z) := by
        have hb := hdiffN_bdd N z
        nlinarith
      nlinarith
    have hi1 : Integrable (fun _ : Torus => (2 * M_fr : ℝ)) μA := integrable_const (2 * M_fr)
    have hi3 : Integrable (fun z => (N : ℝ) * ((K : ℝ) * diffN N z)) μA := by
      refine (integrable_const ((N : ℝ) * ((K : ℝ) * (2 * B₀)))).mono'
        (((hdiffN_meas N).const_mul (K : ℝ)).const_mul (N : ℝ)).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hdiffN_bdd N z) (Nat.cast_nonneg K)) (Nat.cast_nonneg N)
    have hi4 : Integrable (fun z =>
        2 * B₀ * ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z)) μA :=
      (integrable_finsetSum _ fun j _ =>
        (hmpR.iterate j).integrable_comp_of_integrable (htauHigh_int K)).const_mul (2 * B₀)
    have h_rhs_int : Integrable
        (fun z => ((2 * M_fr + (T_sum N z : ℝ) * χ z) + (N : ℝ) * ((K : ℝ) * diffN N z)) +
          2 * B₀ * ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z)) μA :=
      ((hi1.add hTχ_int).add hi3).add hi4
    have h_int_le₂ :
        (∫ z, (2 * M_fr + (T_sum N z : ℝ) * g_avg (T_sum N z) z) ∂μA) ≤
          2 * M_fr * (SmallParameterStandardMap.area S.carrier).toReal +
            (N : ℝ) * (∫ z, (S.returnTime z : ℝ) * χ z ∂μA) +
            (N : ℝ) * (∫ z, (K : ℝ) * diffN N z ∂μA) +
            (N : ℝ) * (2 * B₀ * ∫ z, tauHigh K z ∂μA) := by
      have hm := integral_mono h_upper_int h_rhs_int h_pointwise
      have hsplit1 :
          (∫ z, (((2 * M_fr + (T_sum N z : ℝ) * χ z) + (N : ℝ) * ((K : ℝ) * diffN N z)) +
              2 * B₀ * ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z)) ∂μA) =
            (∫ z, ((2 * M_fr + (T_sum N z : ℝ) * χ z) + (N : ℝ) * ((K : ℝ) * diffN N z)) ∂μA) +
              ∫ z, 2 * B₀ * ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z) ∂μA :=
        integral_add ((hi1.add hTχ_int).add hi3) hi4
      have hsplit2 :
          (∫ z, ((2 * M_fr + (T_sum N z : ℝ) * χ z) + (N : ℝ) * ((K : ℝ) * diffN N z)) ∂μA) =
            (∫ z, (2 * M_fr + (T_sum N z : ℝ) * χ z) ∂μA) +
              ∫ z, (N : ℝ) * ((K : ℝ) * diffN N z) ∂μA :=
        integral_add (hi1.add hTχ_int) hi3
      have hsplit3 :
          (∫ z, (2 * M_fr + (T_sum N z : ℝ) * χ z) ∂μA) =
            (∫ _, (2 * M_fr : ℝ) ∂μA) + ∫ z, (T_sum N z : ℝ) * χ z ∂μA :=
        integral_add hi1 hTχ_int
      rw [hsplit1, hsplit2, hsplit3] at hm
      have hc1 : (∫ _, (2 * M_fr : ℝ) ∂μA) = 2 * M_fr * (SmallParameterStandardMap.area S.carrier).toReal := by
        rw [integral_const]
        simp [μA, Measure.real, smul_eq_mul, mul_comm]
      have hc3 :
          (∫ z, (N : ℝ) * ((K : ℝ) * diffN N z) ∂μA) =
            (N : ℝ) * ∫ z, (K : ℝ) * diffN N z ∂μA := integral_const_mul _ _
      have hc4 :
          (∫ z, 2 * B₀ * ∑ j ∈ Finset.range N, tauHigh K ((S.returnMap)^[j] z) ∂μA) =
            (N : ℝ) * (2 * B₀ * ∫ z, tauHigh K z ∂μA) := by
        rw [integral_const_mul]
        have hsum_eq := integral_finsetSum (Finset.range N)
          (f := fun j z => tauHigh K ((S.returnMap)^[j] z)) (μ := μA)
          (fun j _ => (hmpR.iterate j).integrable_comp_of_integrable (htauHigh_int K))
        rw [hsum_eq]
        have hterm : ∀ j : ℕ,
            (∫ z, tauHigh K ((S.returnMap)^[j] z) ∂μA) = ∫ z, tauHigh K z ∂μA := fun j =>
          OAI.BoundedSubadditive.integral_comp (hmpR.iterate j)
            (htauHigh_int K).aestronglyMeasurable
        simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [hc1, hTχ_eq, hc3, hc4] at hm
      exact hm
    have h_div :
        (∫ z, Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z N)) ∂μA) / (N : ℝ) ≤
          (2 * M_fr * (SmallParameterStandardMap.area S.carrier).toReal) / (N : ℝ) +
            (∫ z, (S.returnTime z : ℝ) * χ z ∂μA) +
            (∫ z, (K : ℝ) * diffN N z ∂μA) +
            2 * B₀ * (∫ z, tauHigh K z ∂μA) := by
      have htot := h_int_le₁.trans h_int_le₂
      rw [div_le_iff₀ hN_real_pos]
      have hN_ne : (N : ℝ) ≠ 0 := hN_real_pos.ne'
      calc
        ∫ z, Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z N)) ∂μA
          ≤ 2 * M_fr * (SmallParameterStandardMap.area S.carrier).toReal +
              (N : ℝ) * (∫ z, (S.returnTime z : ℝ) * χ z ∂μA) +
              (N : ℝ) * (∫ z, (K : ℝ) * diffN N z ∂μA) +
              (N : ℝ) * (2 * B₀ * ∫ z, tauHigh K z ∂μA) := htot
        _ = ((2 * M_fr * (SmallParameterStandardMap.area S.carrier).toReal) / (N : ℝ) +
              (∫ z, (S.returnTime z : ℝ) * χ z ∂μA) +
              (∫ z, (K : ℝ) * diffN N z ∂μA) +
              2 * B₀ * (∫ z, tauHigh K z ∂μA)) * (N : ℝ) := by
            field_simp [hN_ne]
    have hN_cast : (N : ℝ) = (n : ℝ) + 1 := by simp [N]
    rw [hN_cast] at h_div
    linarith
  have hA_ofReal : SmallParameterStandardMap.area S.carrier = ENNReal.ofReal (SmallParameterStandardMap.area S.carrier).toReal :=
    (ENNReal.ofReal_toReal hA_ne_top).symm
  have hmean_le : ∀ ε : ℝ, 0 < ε →
      SmallParameterStandardMap.area S.carrier * S.meanExponent ≤
        ENNReal.ofReal ((∫ z, (S.returnTime z : ℝ) * χ z ∂μA) + ε) := by
    intro ε hε
    rcases h_eps ε hε with ⟨n, hn⟩
    have hle_n :
        S.meanExponent ≤
          ENNReal.ofReal
            ((∫ z in S.carrier,
                Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z (n + 1)))
              ∂SmallParameterStandardMap.area) /
            ((SmallParameterStandardMap.area S.carrier).toReal * (n + 1 : ℝ))) := by
      rw [S.meanExponent_eq]
      exact iInf_le _ n
    calc
      SmallParameterStandardMap.area S.carrier * S.meanExponent
        ≤ SmallParameterStandardMap.area S.carrier *
            ENNReal.ofReal
              ((∫ z in S.carrier,
                  Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z (n + 1)))
                ∂SmallParameterStandardMap.area) /
              ((SmallParameterStandardMap.area S.carrier).toReal * (n + 1 : ℝ))) :=
        mul_le_mul_right hle_n _
      _ = ENNReal.ofReal (SmallParameterStandardMap.area S.carrier).toReal *
            ENNReal.ofReal
              ((∫ z in S.carrier,
                  Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z (n + 1)))
                ∂SmallParameterStandardMap.area) /
              ((SmallParameterStandardMap.area S.carrier).toReal * (n + 1 : ℝ))) := by
        rw [← hA_ofReal]
      _ = ENNReal.ofReal
            ((∫ z, Real.log (eucOpNorm (cocycleProd S.returnMap S.returnDeriv z (n + 1))) ∂μA) /
              (n + 1 : ℝ)) := by
        rw [← ENNReal.ofReal_mul hA_toReal_pos.le]
        congr 1
        have hne : (SmallParameterStandardMap.area S.carrier).toReal ≠ 0 := hA_toReal_pos.ne'
        field_simp [hne]
        rfl
      _ ≤ ENNReal.ofReal ((∫ z, (S.returnTime z : ℝ) * χ z ∂μA) + ε) :=
        ENNReal.ofReal_le_ofReal hn
  have hI_nonneg : 0 ≤ ∫ z, (S.returnTime z : ℝ) * χ z ∂μA :=
    integral_nonneg fun z => mul_nonneg (Nat.cast_nonneg _) (hχ_nonneg z)
  by_cases hprod_top : SmallParameterStandardMap.area S.carrier * S.meanExponent = ∞
  · have h1 := hmean_le 1 zero_lt_one
    rw [hprod_top] at h1
    exact absurd (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top) (lt_irrefl _)
  · rw [← ENNReal.ofReal_toReal hprod_top]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_forall_pos_le_add
    intro ε hε
    have h1 := hmean_le ε hε
    have hpos : 0 ≤ (∫ z, (S.returnTime z : ℝ) * χ z ∂μA) + ε := by linarith
    exact ENNReal.toReal_le_of_le_ofReal hpos h1

/-! ## 4. Measure Preservation of `limitingMap` and `FiniteWindowLimsupProp` (`R02` Sec 7 & (4)) -/

instance radianHaar_isProb : IsProbabilityMeasure radianHaar := by
  refine ⟨?_⟩
  unfold radianHaar
  simp only [Measure.smul_apply, smul_eq_mul, AddCircle.measure_univ]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

instance radianArea_isProb : IsProbabilityMeasure radianArea := by
  unfold radianArea
  infer_instance

lemma measurable_sineRad : Measurable sineRad := by
  have hcont : Continuous sineRad := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr
    exact Real.continuous_sin
  exact hcont.measurable

lemma measurable_cosRad : Measurable cosRad := by
  have hcont : Continuous cosRad := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr
    exact Real.continuous_cos
  exact hcont.measurable

/-- One-step radian standard shear `(q, p) ↦ (2q - p + c sin q, q)` on `(ℝ / 2πℤ)²`. -/
noncomputable def radianShear (c : ℝ) (z : RadianTorus) : RadianTorus :=
  (z.1 + z.1 - z.2 + ((c * sineRad z.1 : ℝ) : RadianCircle), z.1)

lemma measurable_radianShear_uncurry :
    Measurable (fun p : ℝ × RadianTorus => radianShear p.1 p.2) := by
  have hcoe : Measurable (fun x : ℝ => (x : RadianCircle)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  have hq' : Measurable (fun p : ℝ × RadianTorus =>
      p.2.1 + p.2.1 - p.2.2 + ((p.1 * sineRad p.2.1 : ℝ) : RadianCircle)) :=
    (((measurable_fst.comp measurable_snd).add (measurable_fst.comp measurable_snd)).sub
      (measurable_snd.comp measurable_snd)).add
      (hcoe.comp (measurable_fst.mul (measurable_sineRad.comp (measurable_fst.comp measurable_snd))))
  exact hq'.prodMk (measurable_fst.comp measurable_snd)

lemma measurePreserving_radianShear (c : ℝ) :
    MeasurePreserving (radianShear c) radianArea radianArea := by
  unfold radianArea
  have hneg : MeasurePreserving (fun p : RadianCircle => -p) radianHaar radianHaar := by
    refine ⟨measurable_neg, ?_⟩
    unfold radianHaar
    ext E hE
    rw [Measure.map_apply measurable_neg hE, Measure.smul_apply, Measure.smul_apply,
      ← Measure.map_apply measurable_neg hE, Measure.map_neg_eq_self (volume : Measure RadianCircle)]
  have hprod_neg :
      MeasurePreserving (fun z : RadianTorus => (z.1, -z.2))
        (radianHaar.prod radianHaar) (radianHaar.prod radianHaar) :=
    (MeasurePreserving.id radianHaar).prod hneg
  let g : RadianCircle → RadianCircle → RadianCircle :=
    fun q p => p + (q + q + ((c * sineRad q : ℝ) : RadianCircle))
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp [Function.uncurry, g]
    have hcoe : Continuous (fun x : ℝ => (x : RadianCircle)) :=
      AddCircle.continuous_mk' (2 * Real.pi)
    exact measurable_snd.add ((measurable_fst.add measurable_fst).add
      (hcoe.measurable.comp (measurable_const.mul (measurable_sineRad.comp measurable_fst))))
  have hg_map : ∀ q : RadianCircle, Measure.map (g q) radianHaar = radianHaar := by
    intro q
    have hgq : Measurable (g q) := measurable_id.add measurable_const
    ext E hE
    unfold radianHaar
    rw [Measure.map_apply hgq hE, Measure.smul_apply, Measure.smul_apply,
      ← Measure.map_apply hgq hE]
    congr 1
    exact congrArg (fun ν => ν E) (map_add_right_eq_self (volume : Measure RadianCircle) _)
  have hskew :
      MeasurePreserving (fun z : RadianTorus => (z.1, g z.1 z.2))
        (radianHaar.prod radianHaar) (radianHaar.prod radianHaar) :=
    (MeasurePreserving.id radianHaar).skew_product hg_meas (Eventually.of_forall hg_map)
  have hcomp :=
    (Measure.measurePreserving_swap (μ := radianHaar) (ν := radianHaar)).comp
      (hskew.comp hprod_neg)
  convert hcomp using 1
  funext z
  simp only [Function.comp_apply, Prod.swap, radianShear, g]
  congr 1
  abel

lemma measurable_limitingMap (D_plus D_minus : ℝ) :
    Measurable (limitingMap D_plus D_minus) := by
  unfold limitingMap
  have hs0 : MeasurableSet { x : LimitingState | x.1 = 0 } :=
    measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0)
  refine Measurable.ite hs0 measurable_id ?_
  have hs_pos : MeasurableSet { x : LimitingState | 0 < x.1 } :=
    measurable_fst measurableSet_Ioi
  have hi' : Measurable (fun x : LimitingState => if 0 < x.1 then x.2.1 else !x.2.1) :=
    Measurable.ite hs_pos (measurable_fst.comp measurable_snd)
      ((measurable_of_finite Bool.not).comp (measurable_fst.comp measurable_snd))
  have hc : Measurable (fun x : LimitingState =>
      2 * Real.pi * (sheetD D_plus D_minus x.2.1 / |x.1|)) :=
    measurable_const.mul
      (((measurable_of_finite (sheetD D_plus D_minus)).comp
        (measurable_fst.comp measurable_snd)).div measurable_fst.abs)
  have hrad : Measurable (fun x : LimitingState =>
      radianShear (2 * Real.pi * (sheetD D_plus D_minus x.2.1 / |x.1|)) x.2.2) :=
    measurable_radianShear_uncurry.comp (hc.prodMk (measurable_snd.comp measurable_snd))
  exact measurable_fst.prodMk (hi'.prodMk hrad)

lemma measurePreserving_limitingMap (D_plus D_minus C : ℝ) :
    MeasurePreserving (limitingMap D_plus D_minus) (limitingMeasure C) (limitingMeasure C) := by
  unfold limitingMeasure
  let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • (volume.restrict (Ioo (-C) C))
  let μ_b : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)
  have hμ_b_prob : IsProbabilityMeasure μ_b := by
    refine ⟨?_⟩
    simp only [μ_b, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let g : ℝ → Bool × RadianTorus → Bool × RadianTorus := fun s y =>
    if s = 0 then y
    else
      (if 0 < s then y.1 else !y.1,
        radianShear (2 * Real.pi * (sheetD D_plus D_minus y.1 / |s|)) y.2)
  have hg_meas : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g = fun x : LimitingState => (limitingMap D_plus D_minus x).2 := by
      funext x
      rcases x with ⟨s, i, q, p⟩
      by_cases hs : s = 0 <;> simp [Function.uncurry, g, limitingMap, hs, radianShear]
    rw [heq]
    exact measurable_snd.comp (measurable_limitingMap D_plus D_minus)
  have hboolNot_mp : MeasurePreserving Bool.not μ_b μ_b := by
    refine ⟨measurable_of_finite _, ?_⟩
    ext E _
    rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
    dsimp [μ_b]
    simp only [Measure.smul_apply, smul_eq_mul]
    apply congrArg ((2 : ℝ≥0∞)⁻¹ * ·)
    have hbij : Function.Bijective Bool.not := Equiv.boolNot.bijective
    rw [Measure.count_apply_finite _ (Set.toFinite _),
      Measure.count_apply_finite _ (Set.toFinite _)]
    congr 1
    apply Finset.card_bij (fun b _ => !b)
    · intro b hb
      simpa using hb
    · intro b₁ _ b₂ _ h
      exact hbij.injective h
    · intro b hb
      exact ⟨!b, by simpa using hb, Bool.not_not b⟩
  have hg_map : ∀ s : ℝ, s ≠ 0 →
      Measure.map (g s) (μ_b.prod radianArea) = μ_b.prod radianArea := by
    intro s hs
    let h_inner : Bool → RadianTorus → RadianTorus :=
      fun i z => radianShear (2 * Real.pi * (sheetD D_plus D_minus i / |s|)) z
    have hstep1 :
        MeasurePreserving (fun y : Bool × RadianTorus => (y.1, h_inner y.1 y.2))
          (μ_b.prod radianArea) (μ_b.prod radianArea) := by
      have hm_inner : Measurable (Function.uncurry h_inner) :=
        measurable_radianShear_uncurry.comp
          ((measurable_const.mul
            (((measurable_of_finite (sheetD D_plus D_minus)).comp measurable_fst).div
              measurable_const)).prodMk measurable_snd)
      exact (MeasurePreserving.id μ_b).skew_product hm_inner
        (Eventually.of_forall fun i => (measurePreserving_radianShear _).map_eq)
    by_cases hpos : 0 < s
    · have hgs : g s = fun y : Bool × RadianTorus => (y.1, h_inner y.1 y.2) := by
        funext y
        simp [g, h_inner, hs, hpos]
      rw [hgs]
      exact hstep1.map_eq
    · have hgs : g s =
          (Prod.map Bool.not id) ∘ (fun y : Bool × RadianTorus => (y.1, h_inner y.1 y.2)) := by
        funext y
        simp [g, h_inner, hs, hpos, Prod.map]
      rw [hgs]
      exact ((hboolNot_mp.prod (MeasurePreserving.id radianArea)).comp hstep1).map_eq
  have hs_ne_ae : ∀ᵐ s ∂μ_s, s ≠ 0 := by
    have hvol0 : (volume : Measure ℝ) ({0} : Set ℝ) = 0 := Real.volume_singleton
    have hrest0 : (volume.restrict (Ioo (-C) C)) ({0} : Set ℝ) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hvol0.le)
    rw [ae_iff]
    have hset : { s : ℝ | ¬ s ≠ 0 } = ({0} : Set ℝ) := by ext s; simp
    rw [hset]
    simp [μ_s, hrest0]
  have hskew :
      MeasurePreserving (fun x : LimitingState => (x.1, g x.1 x.2))
        (μ_s.prod (μ_b.prod radianArea)) (μ_s.prod (μ_b.prod radianArea)) :=
    (MeasurePreserving.id μ_s).skew_product hg_meas (hs_ne_ae.mono fun s hs => hg_map s hs)
  convert hskew using 1
  funext x
  rcases x with ⟨s, i, q, p⟩
  by_cases hs : s = 0 <;> simp [g, limitingMap, hs, radianShear]

/-- Elementary integrability of `s ↦ max 0 (-Real.log |s|)` on `(-C, C)` via exponential level sets. -/
lemma integrableOn_max_zero_neg_log_abs (C : ℝ) :
    IntegrableOn (fun s : ℝ => max 0 (-Real.log |s|)) (Ioo (-C) C) (volume : Measure ℝ) := by
  have hmeas : Measurable (fun s : ℝ => max (0 : ℝ) (-Real.log |s|)) :=
    measurable_const.max (Real.measurable_log.comp measurable_id.abs).neg
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let E : ℕ → Set ℝ := fun n => Icc (-Real.exp (-(n : ℝ))) (Real.exp (-(n : ℝ)))
  have hE_meas : ∀ n, MeasurableSet (E n) := fun _ => measurableSet_Icc
  have hbound : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (-C) C)),
      (‖max (0 : ℝ) (-Real.log |s|)‖₊ : ℝ≥0∞) ≤
        ∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) s := by
    have hs_ne : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (-C) C)), s ≠ 0 := by
      rw [ae_iff]
      have hset : { s : ℝ | ¬ s ≠ 0 } = ({0} : Set ℝ) := by ext s; simp
      rw [hset]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le)
    filter_upwards [hs_ne] with s hs
    have habs_pos : 0 < |s| := abs_pos.mpr hs
    have hy_nonneg : 0 ≤ max (0 : ℝ) (-Real.log |s|) := le_max_left _ _
    have hcoe_eq :
        (‖max (0 : ℝ) (-Real.log |s|)‖₊ : ℝ≥0∞) =
          ENNReal.ofReal (max (0 : ℝ) (-Real.log |s|)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hy_nonneg]
      congr 1
      ext
      simp [Real.norm_eq_abs]
    rw [hcoe_eq]
    rcases le_or_gt 1 |s| with h1 | h1
    · have hlog_nonneg : 0 ≤ Real.log |s| := Real.log_nonneg h1
      have hmax0 : max (0 : ℝ) (-Real.log |s|) = 0 := max_eq_left (by linarith)
      rw [hmax0, ENNReal.ofReal_zero]
      exact bot_le
    · let y : ℝ := -Real.log |s|
      have hy_pos : 0 < y := neg_pos.mpr (Real.log_neg habs_pos h1)
      have hmax_y : max (0 : ℝ) (-Real.log |s|) = y := max_eq_right hy_pos.le
      rw [hmax_y]
      let m : ℕ := ⌊y⌋₊
      have hy_le : y ≤ (m + 1 : ℝ) := (Nat.lt_floor_add_one y).le
      have hmem : ∀ n ∈ Finset.range (m + 1), s ∈ E n := by
        intro n hn
        have hn_le : (n : ℝ) ≤ y := by
          have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          exact (Nat.cast_le.mpr hnm).trans (Nat.floor_le hy_pos.le)
        have hlog_le : Real.log |s| ≤ -(n : ℝ) := by dsimp [y] at hn_le; linarith
        have habs_le : |s| ≤ Real.exp (-(n : ℝ)) := by
          rw [← Real.exp_log habs_pos]
          exact Real.exp_le_exp.mpr hlog_le
        exact abs_le.mp habs_le
      calc
        ENNReal.ofReal y ≤ ENNReal.ofReal ((m + 1 : ℕ) : ℝ) := by
          push_cast; exact ENNReal.ofReal_le_ofReal hy_le
        _ = ((m + 1 : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast (m + 1)
        _ = ∑ n ∈ Finset.range (m + 1), (E n).indicator (fun _ => (1 : ℝ≥0∞)) s := by
          rw [Finset.sum_congr rfl fun n hn =>
            Set.indicator_of_mem (hmem n hn) (fun _ => (1 : ℝ≥0∞))]
          simp
        _ ≤ ∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) s :=
          ENNReal.sum_le_tsum (Finset.range (m + 1))
  calc
    (∫⁻ s, ‖max (0 : ℝ) (-Real.log |s|)‖₊ ∂((volume : Measure ℝ).restrict (Ioo (-C) C)))
      ≤ ∫⁻ s, (∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) s)
          ∂((volume : Measure ℝ).restrict (Ioo (-C) C)) := lintegral_mono_ae hbound
    _ ≤ ∫⁻ s, (∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) s) ∂(volume : Measure ℝ) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∑' n : ℕ, ∫⁻ s, (E n).indicator (fun _ => (1 : ℝ≥0∞)) s ∂(volume : Measure ℝ) :=
      lintegral_tsum fun n => (measurable_const.indicator (hE_meas n)).aemeasurable
    _ = ∑' n : ℕ, (volume : Measure ℝ) (E n) := by
      congr 1; ext n
      change ∫⁻ s, (E n).indicator 1 s ∂(volume : Measure ℝ) = _
      exact lintegral_indicator_one (hE_meas n)
    _ = ∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (-1) ^ n) := by
      congr 1; ext n
      dsimp [E]
      rw [Real.volume_Icc]
      congr 1
      have hexp : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
        rw [← Real.exp_natCast_mul]
        ring_nf
      linarith [hexp]
    _ = ENNReal.ofReal 2 * ∑' n : ℕ, (ENNReal.ofReal (Real.exp (-1))) ^ n := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_pow (Real.exp_pos (-1)).le]
      rw [ENNReal.tsum_mul_left]
    _ < ∞ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [ENNReal.tsum_geometric]
      rw [ENNReal.inv_lt_top]
      have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hof_lt : ENNReal.ofReal (Real.exp (-1)) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hexp_lt
      exact tsub_pos_of_lt hof_lt

lemma isProbabilityMeasure_limitingMeasure {C : ℝ} (hC : 0 < C) :
    IsProbabilityMeasure (limitingMeasure C) := by
  unfold limitingMeasure
  have h1 : IsProbabilityMeasure
      ((ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_neg_eq_add, smul_eq_mul]
    rw [show C + C = 2 * C by ring]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top
  have h2 : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  infer_instance

lemma integrable_max_zero_neg_log_abs_limitingMeasure {C : ℝ} (hC : 0 < C) :
    Integrable (fun x : LimitingState => max 0 (-Real.log |x.1|)) (limitingMeasure C) := by
  let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))
  have hne_top : (ENNReal.ofReal (2 * C))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h_s : Integrable (fun s : ℝ => max 0 (-Real.log |s|)) μ_s :=
    (integrableOn_max_zero_neg_log_abs C).smul_measure hne_top
  have h_fst : MeasurePreserving Prod.fst (limitingMeasure C) μ_s := by
    unfold limitingMeasure
    have h2 : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
      refine ⟨?_⟩
      simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ,
        ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    exact measurePreserving_fst
  exact h_fst.integrable_comp_of_integrable h_s

lemma limitingAngleDeriv_det_one (D_plus D_minus : ℝ) (x : LimitingState) :
    (limitingAngleDeriv D_plus D_minus x).det = 1 := by
  unfold limitingAngleDeriv
  dsimp only
  split_ifs
  · exact Matrix.det_one
  · rw [Matrix.det_fin_two_of]
    ring

lemma limitingAngleDerivProd_det_one (D_plus D_minus : ℝ) (x : LimitingState) (n : ℕ) :
    (limitingAngleDerivProd D_plus D_minus x n).det = 1 :=
  cocycleProdGen_det_one _ _ x n fun _ _ => limitingAngleDeriv_det_one D_plus D_minus _

lemma measurable_limitingAngleDeriv (D_plus D_minus : ℝ) :
    Measurable (limitingAngleDeriv D_plus D_minus) := by
  unfold limitingAngleDeriv
  have hs0 : MeasurableSet { x : LimitingState | x.1 = 0 } :=
    measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0)
  refine Measurable.ite hs0 measurable_const ?_
  refine measurable_matrix_fin2 fun i j => ?_
  fin_cases i <;> fin_cases j
  · simp only [Matrix.of_apply]
    exact measurable_const.add
      ((measurable_const.mul
        (((measurable_of_finite (sheetD D_plus D_minus)).comp
          (measurable_fst.comp measurable_snd)).div measurable_fst.abs)).mul
        (measurable_cosRad.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  · simp only [Matrix.of_apply]
    exact measurable_const
  · simp only [Matrix.of_apply]
    exact measurable_const
  · simp only [Matrix.of_apply]
    exact measurable_const

lemma measurable_limitingAngleDerivProd (D_plus D_minus : ℝ) (n : ℕ) :
    Measurable (fun x => limitingAngleDerivProd D_plus D_minus x n) := by
  induction n with
  | zero => exact measurable_const
  | succ r ihr =>
    exact measurable_matrix_mul
      ((measurable_limitingAngleDeriv D_plus D_minus).comp
        ((measurable_limitingMap D_plus D_minus).iterate r)) ihr

lemma integrable_log_limitingAngleDerivProd (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) (n : ℕ) :
    Integrable
      (fun x => Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x n)))
      (limitingMeasure C) := by
  have hprob := isProbabilityMeasure_limitingMeasure hC
  have hmeas :
      Measurable (fun x => Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x n))) :=
    Real.measurable_log.comp
      (continuous_eucOpNorm.measurable.comp (measurable_limitingAngleDerivProd D_plus D_minus n))
  let D_max : ℝ := max (|D_plus|) (|D_minus|)
  let c₀ : ℝ := Real.log (4 + 2 * Real.pi * D_max)
  have hdom : Integrable (fun x : LimitingState => (n : ℝ) * (c₀ + max 0 (-Real.log |x.1|)))
      (limitingMeasure C) :=
    ((integrable_const c₀).add (integrable_max_zero_neg_log_abs_limitingMeasure hC)).const_mul _
  have hstep_fst : ∀ (x : LimitingState) (r : ℕ), ((limitingMap D_plus D_minus)^[r] x).1 = x.1 := by
    intro x r
    induction r with
    | zero => rfl
    | succ r ihr =>
      rw [Function.iterate_succ_apply']
      unfold limitingMap
      dsimp only
      split_ifs <;> exact ihr
  have hstep_norm : ∀ y : LimitingState,
      eucOpNorm (limitingAngleDeriv D_plus D_minus y) ≤
        Real.exp (c₀ + max 0 (-Real.log |y.1|)) := by
    intro y
    by_cases hy0 : y.1 = 0
    · have h1 : limitingAngleDeriv D_plus D_minus y = 1 := by simp [limitingAngleDeriv, hy0]
      rw [h1]
      have hc₀_ge : Real.log 4 ≤ c₀ + max 0 (-Real.log |y.1|) := by
        have hD : 0 ≤ 2 * Real.pi * D_max :=
          mul_nonneg Real.two_pi_pos.le (le_max_of_le_left (abs_nonneg _))
        have h1' : Real.log 4 ≤ c₀ := Real.log_le_log (by norm_num) (by linarith)
        linarith [le_max_left (0 : ℝ) (-Real.log |y.1|)]
      calc
        eucOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := eucOpNorm_one_le
        _ ≤ 4 := by norm_num
        _ = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (c₀ + max 0 (-Real.log |y.1|)) := Real.exp_le_exp.mpr hc₀_ge
    · have hy_pos : 0 < |y.1| := abs_pos.mpr hy0
      have hcos_le : |cosRad y.2.2.1| ≤ 1 := by
        induction y.2.2.1 using QuotientAddGroup.induction_on with
        | H t => exact Real.abs_cos_le_one t
      have hD_le : |sheetD D_plus D_minus y.2.1| ≤ D_max := by
        cases y.2.1 <;> simp [sheetD, D_max]
      let a := 2 + 2 * Real.pi * (sheetD D_plus D_minus y.2.1 / |y.1|) * cosRad y.2.2.1
      have ha_abs : |a| ≤ 2 + 2 * Real.pi * D_max * |y.1|⁻¹ := by
        dsimp [a]
        calc
          |2 + 2 * Real.pi * (sheetD D_plus D_minus y.2.1 / |y.1|) * cosRad y.2.2.1|
            ≤ |2| + |2 * Real.pi * (sheetD D_plus D_minus y.2.1 / |y.1|) * cosRad y.2.2.1| :=
            abs_add_le _ _
          _ = 2 + 2 * Real.pi * (|sheetD D_plus D_minus y.2.1| * |y.1|⁻¹) * |cosRad y.2.2.1| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul,
              abs_of_pos Real.two_pi_pos, abs_div, abs_abs, div_eq_mul_inv]
          _ ≤ 2 + 2 * Real.pi * (D_max * |y.1|⁻¹) * 1 := by
            gcongr
          _ = 2 + 2 * Real.pi * D_max * |y.1|⁻¹ := by ring
      have hfrob := eucOpNorm_le_frob (limitingAngleDeriv D_plus D_minus y)
      have hfrob_eq :
          (limitingAngleDeriv D_plus D_minus y) 0 0 ^ 2 +
            (limitingAngleDeriv D_plus D_minus y) 0 1 ^ 2 +
            (limitingAngleDeriv D_plus D_minus y) 1 0 ^ 2 +
            (limitingAngleDeriv D_plus D_minus y) 1 1 ^ 2 = a ^ 2 + 2 := by
        simp [limitingAngleDeriv, hy0, a]
        ring
      rw [hfrob_eq] at hfrob
      have hsqrt_le : Real.sqrt (a ^ 2 + 2) ≤ |a| + 2 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ |a| + 2)]
        apply Real.sqrt_le_sqrt
        nlinarith [sq_abs a, abs_nonneg a]
      have hinv_le : |y.1|⁻¹ ≤ Real.exp (max 0 (-Real.log |y.1|)) := by
        have heq_inv : |y.1|⁻¹ = Real.exp (-Real.log |y.1|) := by
          rw [Real.exp_neg, Real.exp_log hy_pos]
        rw [heq_inv]
        exact Real.exp_le_exp.mpr (le_max_right 0 (-Real.log |y.1|))
      have hD_nonneg : 0 ≤ 2 * Real.pi * D_max :=
        mul_nonneg Real.two_pi_pos.le (le_max_of_le_left (abs_nonneg _))
      calc
        eucOpNorm (limitingAngleDeriv D_plus D_minus y)
          ≤ |a| + 2 := hfrob.trans hsqrt_le
        _ ≤ 4 + 2 * Real.pi * D_max * |y.1|⁻¹ := by linarith
        _ ≤ (4 + 2 * Real.pi * D_max) * Real.exp (max 0 (-Real.log |y.1|)) := by
          have h1 : (1 : ℝ) ≤ Real.exp (max 0 (-Real.log |y.1|)) :=
            Real.one_le_exp (le_max_left _ _)
          nlinarith
        _ = Real.exp (c₀ + max 0 (-Real.log |y.1|)) := by
          rw [Real.exp_add, Real.exp_log (by positivity)]
  have hprod_le_all : ∀ (r : ℕ) (x : LimitingState),
      eucOpNorm (limitingAngleDerivProd D_plus D_minus x r) ≤
        Real.exp ((r : ℝ) * (c₀ + max 0 (-Real.log |x.1|))) := by
    intro r
    induction r with
    | zero =>
      intro x
      simp only [limitingAngleDerivProd, cocycleProdGen, Nat.cast_zero, zero_mul, Real.exp_zero]
      exact eucOpNorm_one_le
    | succ r ihr =>
      intro x
      have hst :
          eucOpNorm (limitingAngleDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[r] x)) ≤
            Real.exp (c₀ + max 0 (-Real.log |x.1|)) := by
        simpa only [hstep_fst x r] using hstep_norm ((limitingMap D_plus D_minus)^[r] x)
      calc
        eucOpNorm (limitingAngleDerivProd D_plus D_minus x (r + 1))
          ≤ eucOpNorm (limitingAngleDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[r] x)) *
              eucOpNorm (limitingAngleDerivProd D_plus D_minus x r) :=
          eucOpNorm_mul_le _ _
        _ ≤ Real.exp (c₀ + max 0 (-Real.log |x.1|)) *
              Real.exp ((r : ℝ) * (c₀ + max 0 (-Real.log |x.1|))) :=
          mul_le_mul hst (ihr x) (eucOpNorm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (((r + 1 : ℕ) : ℝ) * (c₀ + max 0 (-Real.log |x.1|))) := by
          rw [← Real.exp_add]
          push_cast
          ring_nf
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hge1 : 1 ≤ eucOpNorm (limitingAngleDerivProd D_plus D_minus x n) :=
    eucOpNorm_ge_one_of_det_eq_one (limitingAngleDerivProd_det_one D_plus D_minus x n)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1)]
  calc
    Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x n))
      ≤ Real.log (Real.exp ((n : ℝ) * (c₀ + max 0 (-Real.log |x.1|)))) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one hge1) (hprod_le_all n x)
    _ = (n : ℝ) * (c₀ + max 0 (-Real.log |x.1|)) := Real.log_exp _

/-- Proof of `FiniteWindowLimsupProp` (`R02` Sec 7 & (4)). -/
theorem finiteWindowLimsup_proof : FiniteWindowLimsupProp := by
  intro d_plus d_minus h_mult b C F ks D_plus D_minus hC hks_pos hks_zero hDp hDm
  have hprob := isProbabilityMeasure_limitingMeasure hC
  let b_lim : ℕ → ℝ := fun m =>
    (∫ x, Real.log (eucOpNorm (actionFrame x.1 *
        limitingAngleDerivProd D_plus D_minus x (m + 1) * (actionFrame x.1)⁻¹))
      ∂limitingMeasure C) / (m + 1 : ℝ)
  -- Step 1: For every `m : ℕ`, `limsup L_{k_n} ≤ ENNReal.ofReal (b_lim m)`.
  have hlimsup_le_b : ∀ m : ℕ,
      Filter.limsup (fun n => (F.sec (ks n)).meanExponent) atTop ≤ ENNReal.ofReal (b_lim m) := by
    intro m
    have hconv := F.finiteWindow_converges ks D_plus D_minus hks_pos hks_zero hDp hDm m
    have hconv_enn :
        Tendsto
          (fun n => ENNReal.ofReal
            ((∫ z in (F.sec (ks n)).carrier,
                Real.log (eucOpNorm (cocycleProd (F.sec (ks n)).returnMap
                  (F.sec (ks n)).returnDeriv z (m + 1)))
              ∂SmallParameterStandardMap.area) /
            ((SmallParameterStandardMap.area (F.sec (ks n)).carrier).toReal * (m + 1 : ℝ))))
          atTop (𝓝 (ENNReal.ofReal (b_lim m))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hconv
    have hle_m : ∀ n,
        (F.sec (ks n)).meanExponent ≤
          ENNReal.ofReal
            ((∫ z in (F.sec (ks n)).carrier,
                Real.log (eucOpNorm (cocycleProd (F.sec (ks n)).returnMap
                  (F.sec (ks n)).returnDeriv z (m + 1)))
              ∂SmallParameterStandardMap.area) /
            ((SmallParameterStandardMap.area (F.sec (ks n)).carrier).toReal * (m + 1 : ℝ))) := by
      intro n
      rw [(F.sec (ks n)).meanExponent_eq]
      exact iInf_le _ m
    calc
      Filter.limsup (fun n => (F.sec (ks n)).meanExponent) atTop
        ≤ Filter.limsup
            (fun n => ENNReal.ofReal
              ((∫ z in (F.sec (ks n)).carrier,
                  Real.log (eucOpNorm (cocycleProd (F.sec (ks n)).returnMap
                    (F.sec (ks n)).returnDeriv z (m + 1)))
                ∂SmallParameterStandardMap.area) /
              ((SmallParameterStandardMap.area (F.sec (ks n)).carrier).toReal * (m + 1 : ℝ)))) atTop :=
        limsup_le_limsup (Eventually.of_forall hle_m)
      _ = ENNReal.ofReal (b_lim m) := hconv_enn.limsup_eq
  -- Step 2: Integrable action-frame overhead `φ_frame(x)` on `(-C, C)`.
  let φ_frame : LimitingState → ℝ := fun x =>
    Real.log (1 + 6 * Real.pi + 4 * C) + max 0 (-Real.log |x.1|)
  have hφ_int : Integrable φ_frame (limitingMeasure C) :=
    (integrable_const _).add (integrable_max_zero_neg_log_abs_limitingMeasure hC)
  have hs_mem_ae : ∀ᵐ x ∂(limitingMeasure C), x.1 ∈ Ioo (-C) C ∧ x.1 ≠ 0 := by
    let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))
    have h_s : ∀ᵐ s ∂μ_s, s ∈ Ioo (-C) C ∧ s ≠ 0 := by
      have h1 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (-C) C)), s ∈ Ioo (-C) C :=
        ae_restrict_mem measurableSet_Ioo
      have h2 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (-C) C)), s ≠ 0 := by
        rw [ae_iff]
        have hset : { s : ℝ | ¬ s ≠ 0 } = ({0} : Set ℝ) := by ext s; simp
        rw [hset]
        exact nonpos_iff_eq_zero.mp
          ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le)
      have h12 := h1.and h2
      rw [ae_iff] at h12 ⊢
      change (ENNReal.ofReal (2 * C))⁻¹ *
        ((volume : Measure ℝ).restrict (Ioo (-C) C)) { a | ¬(a ∈ Ioo (-C) C ∧ a ≠ 0) } = 0
      rw [h12, mul_zero]
    have h_fst : MeasurePreserving Prod.fst (limitingMeasure C) μ_s := by
      unfold limitingMeasure
      have h2 : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
        refine ⟨?_⟩
        simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ,
          ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      exact measurePreserving_fst
    exact h_fst.quasiMeasurePreserving.ae h_s
  have hconj_le : ∀ N : ℕ, 0 < N → ∀ᵐ x ∂(limitingMeasure C),
      0 ≤ Real.log (eucOpNorm (actionFrame x.1 *
        limitingAngleDerivProd D_plus D_minus x N * (actionFrame x.1)⁻¹)) ∧
      Real.log (eucOpNorm (actionFrame x.1 *
        limitingAngleDerivProd D_plus D_minus x N * (actionFrame x.1)⁻¹)) ≤
        Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x N)) + 2 * φ_frame x := by
    intro N _hN
    filter_upwards [hs_mem_ae] with x ⟨hxIoo, hx0⟩
    have hdet_af : (actionFrame x.1).det = -x.1 / (2 * Real.pi) ^ 2 := by
      unfold actionFrame
      rw [Matrix.det_fin_two_of]
      field_simp [Real.two_pi_pos.ne']
      ring
    have hdet_af_ne : (actionFrame x.1).det ≠ 0 := by
      rw [hdet_af]
      exact div_ne_zero (neg_ne_zero.mpr hx0) (pow_ne_zero 2 Real.two_pi_pos.ne')
    have hunit : IsUnit (actionFrame x.1).det := isUnit_iff_ne_zero.mpr hdet_af_ne
    have hdet_inv : (actionFrame x.1)⁻¹.det = ((actionFrame x.1).det)⁻¹ := by
      have hmul_det : ((actionFrame x.1)⁻¹).det * (actionFrame x.1).det = 1 := by
        rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hunit, Matrix.det_one]
      exact eq_inv_of_mul_eq_one_left hmul_det
    have hdet_conj :
        (actionFrame x.1 * limitingAngleDerivProd D_plus D_minus x N *
          (actionFrame x.1)⁻¹).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, limitingAngleDerivProd_det_one, mul_one,
        hdet_inv, mul_inv_cancel₀ hdet_af_ne]
    have hge1 := eucOpNorm_ge_one_of_det_eq_one hdet_conj
    refine ⟨Real.log_nonneg hge1, ?_⟩
    have haf_le : eucOpNorm (actionFrame x.1) ≤ Real.exp (φ_frame x) := by
      have hfrob := eucOpNorm_le_frob (actionFrame x.1)
      have hsum :
          (actionFrame x.1) 0 0 ^ 2 + (actionFrame x.1) 0 1 ^ 2 +
            (actionFrame x.1) 1 0 ^ 2 + (actionFrame x.1) 1 1 ^ 2 ≤
            ((2 * Real.pi)⁻¹ + 2 * C * (2 * Real.pi)⁻¹) ^ 2 := by
        unfold actionFrame
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hx2 : x.1 ^ 2 ≤ C ^ 2 := sq_le_sq' hxIoo.1.le hxIoo.2.le
        have hpi : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
        nlinarith
      have h1 : eucOpNorm (actionFrame x.1) ≤ (2 * Real.pi)⁻¹ + 2 * C * (2 * Real.pi)⁻¹ := by
        refine hfrob.trans ?_
        calc
          Real.sqrt _ ≤ Real.sqrt (((2 * Real.pi)⁻¹ + 2 * C * (2 * Real.pi)⁻¹) ^ 2) :=
            Real.sqrt_le_sqrt hsum
          _ = (2 * Real.pi)⁻¹ + 2 * C * (2 * Real.pi)⁻¹ :=
            Real.sqrt_sq (by positivity)
      have h2 : (2 * Real.pi)⁻¹ + 2 * C * (2 * Real.pi)⁻¹ ≤ 1 + 6 * Real.pi + 4 * C := by
        have hpi_gt : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi_gt
        have hC_mul : 2 * C * (2 * Real.pi)⁻¹ ≤ 2 * C * 1 :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
        linarith [Real.two_pi_pos]
      calc
        eucOpNorm (actionFrame x.1)
          ≤ 1 + 6 * Real.pi + 4 * C := h1.trans h2
        _ = Real.exp (Real.log (1 + 6 * Real.pi + 4 * C)) :=
          (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (φ_frame x) :=
          Real.exp_le_exp.mpr (le_add_of_nonneg_right (le_max_left 0 _))
    let M_inv : Matrix (Fin 2) (Fin 2) ℝ :=
      !![2 * Real.pi, (0 : ℝ); 2 * Real.pi, -(2 * Real.pi / x.1)]
    have haf_inv_eq : (actionFrame x.1)⁻¹ = M_inv := by
      have hmul_id : actionFrame x.1 * M_inv = 1 := by
        ext r s
        fin_cases r <;> fin_cases s <;>
          simp [actionFrame, M_inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
          field_simp [Real.two_pi_pos.ne', hx0]
      calc
        (actionFrame x.1)⁻¹ = (actionFrame x.1)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (actionFrame x.1)⁻¹ * (actionFrame x.1 * M_inv) := by rw [hmul_id]
        _ = ((actionFrame x.1)⁻¹ * actionFrame x.1) * M_inv := by rw [Matrix.mul_assoc]
        _ = M_inv := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
    have haf_inv_le : eucOpNorm (actionFrame x.1)⁻¹ ≤ Real.exp (φ_frame x) := by
      rw [haf_inv_eq]
      have hfrob := eucOpNorm_le_frob M_inv
      have hx_pos : 0 < |x.1| := abs_pos.mpr hx0
      have hsum :
          M_inv 0 0 ^ 2 + M_inv 0 1 ^ 2 + M_inv 1 0 ^ 2 + M_inv 1 1 ^ 2 ≤
            (4 * Real.pi + 2 * Real.pi * |x.1|⁻¹) ^ 2 := by
        simp only [M_inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (-(2 * Real.pi / x.1)) ^ 2 = (2 * Real.pi * |x.1|⁻¹) ^ 2 := by
          simp only [neg_sq, div_eq_mul_inv, mul_pow, inv_pow, sq_abs]
        rw [h1]
        nlinarith [Real.two_pi_pos, inv_pos.mpr hx_pos]
      have h1 : eucOpNorm M_inv ≤ 4 * Real.pi + 2 * Real.pi * |x.1|⁻¹ := by
        refine hfrob.trans ?_
        calc
          Real.sqrt _ ≤ Real.sqrt ((4 * Real.pi + 2 * Real.pi * |x.1|⁻¹) ^ 2) :=
            Real.sqrt_le_sqrt hsum
          _ = 4 * Real.pi + 2 * Real.pi * |x.1|⁻¹ := Real.sqrt_sq (by positivity)
      have hinv_exp : |x.1|⁻¹ ≤ Real.exp (max 0 (-Real.log |x.1|)) := by
        have heq_inv : |x.1|⁻¹ = Real.exp (-Real.log |x.1|) := by
          rw [Real.exp_neg, Real.exp_log hx_pos]
        rw [heq_inv]
        exact Real.exp_le_exp.mpr (le_max_right 0 (-Real.log |x.1|))
      have hexp_ge1 : 1 ≤ Real.exp (max 0 (-Real.log |x.1|)) :=
        Real.one_le_exp (le_max_left 0 _)
      have hmul_bound :
          4 * Real.pi + 2 * Real.pi * |x.1|⁻¹ ≤
            (1 + 6 * Real.pi + 4 * C) * Real.exp (max 0 (-Real.log |x.1|)) := by
        have h_a : 4 * Real.pi ≤ 4 * Real.pi * Real.exp (max 0 (-Real.log |x.1|)) := by
          nlinarith [Real.two_pi_pos]
        have h_b : 2 * Real.pi * |x.1|⁻¹ ≤ 2 * Real.pi * Real.exp (max 0 (-Real.log |x.1|)) :=
          mul_le_mul_of_nonneg_left hinv_exp Real.two_pi_pos.le
        have h_c : 6 * Real.pi * Real.exp (max 0 (-Real.log |x.1|)) ≤
            (1 + 6 * Real.pi + 4 * C) * Real.exp (max 0 (-Real.log |x.1|)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        linarith
      calc
        eucOpNorm M_inv
          ≤ 4 * Real.pi + 2 * Real.pi * |x.1|⁻¹ := h1
        _ ≤ (1 + 6 * Real.pi + 4 * C) * Real.exp (max 0 (-Real.log |x.1|)) := hmul_bound
        _ = Real.exp (φ_frame x) := by
          dsimp [φ_frame]
          rw [Real.exp_add, Real.exp_log (by positivity)]
    have hnorm_prod :
        eucOpNorm (actionFrame x.1 * limitingAngleDerivProd D_plus D_minus x N *
          (actionFrame x.1)⁻¹) ≤
          eucOpNorm (limitingAngleDerivProd D_plus D_minus x N) * Real.exp (2 * φ_frame x) := by
      have hfr_mul :
          eucOpNorm (actionFrame x.1) * eucOpNorm (actionFrame x.1)⁻¹ ≤
            Real.exp (φ_frame x) * Real.exp (φ_frame x) :=
        mul_le_mul haf_le haf_inv_le (eucOpNorm_nonneg _) (Real.exp_pos _).le
      calc
        eucOpNorm (actionFrame x.1 * limitingAngleDerivProd D_plus D_minus x N *
            (actionFrame x.1)⁻¹)
          ≤ (eucOpNorm (actionFrame x.1) *
              eucOpNorm (limitingAngleDerivProd D_plus D_minus x N)) *
              eucOpNorm (actionFrame x.1)⁻¹ :=
          (eucOpNorm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (eucOpNorm_mul_le _ _) (eucOpNorm_nonneg _))
        _ = eucOpNorm (limitingAngleDerivProd D_plus D_minus x N) *
              (eucOpNorm (actionFrame x.1) * eucOpNorm (actionFrame x.1)⁻¹) := by ring
        _ ≤ eucOpNorm (limitingAngleDerivProd D_plus D_minus x N) *
              (Real.exp (φ_frame x) * Real.exp (φ_frame x)) :=
          mul_le_mul_of_nonneg_left hfr_mul (eucOpNorm_nonneg _)
        _ = eucOpNorm (limitingAngleDerivProd D_plus D_minus x N) * Real.exp (2 * φ_frame x) := by
          rw [← Real.exp_add, two_mul]
    have hA_ge1 := eucOpNorm_ge_one_of_det_eq_one (limitingAngleDerivProd_det_one D_plus D_minus x N)
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hge1) hnorm_prod
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hA_ge1).ne' (Real.exp_pos _).ne',
      Real.log_exp] at hlog
    exact hlog
  -- Step 3: Measurability of `actionFrame x.1` and `(actionFrame x.1)⁻¹`, and block subadditivity.
  have hmeas_af : Measurable (fun x : LimitingState => actionFrame x.1) := by
    refine measurable_matrix_fin2 fun i j => ?_
    fin_cases i <;> fin_cases j
    · simp only [actionFrame, Matrix.of_apply]
      exact measurable_const
    · simp only [actionFrame, Matrix.of_apply]
      exact measurable_const
    · simp only [actionFrame, Matrix.of_apply]
      exact measurable_fst.mul measurable_const
    · simp only [actionFrame, Matrix.of_apply]
      exact measurable_fst.neg.mul measurable_const
  have hmeas_af_inv : Measurable (fun x : LimitingState => (actionFrame x.1)⁻¹) := by
    refine measurable_matrix_fin2 fun i j => ?_
    have hadj : Measurable (fun x : LimitingState => (actionFrame x.1).adjugate i j) := by
      have hadj_eq : (fun x : LimitingState => (actionFrame x.1).adjugate i j) =
          fun x => !![(actionFrame x.1) 1 1, -(actionFrame x.1) 0 1;
            -(actionFrame x.1) 1 0, (actionFrame x.1) 0 0] i j := by
        ext x
        rw [Matrix.adjugate_fin_two]
      rw [hadj_eq]
      fin_cases i <;> fin_cases j
      · simp only [Matrix.of_apply]
        exact measurable_matrix_entry hmeas_af 1 1
      · simp only [Matrix.of_apply]
        exact (measurable_matrix_entry hmeas_af 0 1).neg
      · simp only [Matrix.of_apply]
        exact (measurable_matrix_entry hmeas_af 1 0).neg
      · simp only [Matrix.of_apply]
        exact measurable_matrix_entry hmeas_af 0 0
    have hdet_m : Measurable (fun x : LimitingState => (actionFrame x.1).det) := by
      have hfn : (fun x : LimitingState => (actionFrame x.1).det) =
          fun x => (actionFrame x.1) 0 0 * (actionFrame x.1) 1 1 -
            (actionFrame x.1) 0 1 * (actionFrame x.1) 1 0 := by
        ext x; exact Matrix.det_fin_two _
      rw [hfn]
      exact ((measurable_matrix_entry hmeas_af 0 0).mul
        (measurable_matrix_entry hmeas_af 1 1)).sub
        ((measurable_matrix_entry hmeas_af 0 1).mul (measurable_matrix_entry hmeas_af 1 0))
    have hinv_fn : (fun x : LimitingState => (actionFrame x.1)⁻¹ i j) =
        fun x => if (actionFrame x.1).det ≠ 0
          then ((actionFrame x.1).det)⁻¹ * (actionFrame x.1).adjugate i j else 0 := by
      ext x
      by_cases h0 : (actionFrame x.1).det ≠ 0
      · have hu : IsUnit (actionFrame x.1).det := isUnit_iff_ne_zero.mpr h0
        simp [h0, Matrix.inv_def, Ring.inverse_of_isUnit hu]
      · have hu : ¬ IsUnit (actionFrame x.1).det := fun h => h0 (isUnit_iff_ne_zero.mp h)
        simp [h0, Matrix.nonsing_inv_apply_not_isUnit _ hu]
    rw [hinv_fn]
    have hus : MeasurableSet { x : LimitingState | (actionFrame x.1).det ≠ 0 } :=
      (hdet_m (MeasurableSingletonClass.measurableSet_singleton 0)).compl
    exact Measurable.ite hus (hdet_m.inv.mul hadj) measurable_const
  have hblock_pw_all : ∀ (p : ℕ) (q : ℕ) (x : LimitingState),
      Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x ((q + 1) * p))) ≤
        ∑ r ∈ Finset.range (q + 1),
          Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus
            ((limitingMap D_plus D_minus)^[r * p] x) p)) := by
    intro p q
    induction q with
    | zero =>
      intro x
      simp only [zero_add, one_mul, Finset.range_one, Finset.sum_singleton, zero_mul,
        Function.iterate_zero, id_eq, le_refl]
    | succ r ihr =>
      intro x
      have hsplit : (r + 1 + 1) * p = (r + 1) * p + p := by ring
      rw [hsplit]
      have hmul :
          limitingAngleDerivProd D_plus D_minus x ((r + 1) * p + p) =
            limitingAngleDerivProd D_plus D_minus
              ((limitingMap D_plus D_minus)^[(r + 1) * p] x) p *
              limitingAngleDerivProd D_plus D_minus x ((r + 1) * p) :=
        cocycleProdGen_add _ _ x ((r + 1) * p) p
      have hgeA := eucOpNorm_ge_one_of_det_eq_one
        (limitingAngleDerivProd_det_one D_plus D_minus x ((r + 1) * p + p))
      have hge1 := eucOpNorm_ge_one_of_det_eq_one
        (limitingAngleDerivProd_det_one D_plus D_minus
          ((limitingMap D_plus D_minus)^[(r + 1) * p] x) p)
      have hge2 := eucOpNorm_ge_one_of_det_eq_one
        (limitingAngleDerivProd_det_one D_plus D_minus x ((r + 1) * p))
      have hle_norm :
          eucOpNorm (limitingAngleDerivProd D_plus D_minus x ((r + 1) * p + p)) ≤
            eucOpNorm (limitingAngleDerivProd D_plus D_minus
              ((limitingMap D_plus D_minus)^[(r + 1) * p] x) p) *
              eucOpNorm (limitingAngleDerivProd D_plus D_minus x ((r + 1) * p)) := by
        rw [hmul]; exact eucOpNorm_mul_le _ _
      have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hgeA) hle_norm
      rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hge1).ne'
        (lt_of_lt_of_le zero_lt_one hge2).ne'] at hlog
      rw [Finset.sum_range_succ]
      linarith [ihr x]
  -- Evaluate along `m = (q + 1) * p - 1` (`p = k₀ + 1`) and send `q → ∞`.
  rw [limitingMeanExponent]
  refine le_iInf fun k₀ => ?_
  let p : ℕ := k₀ + 1
  have hp_pos : 0 < p := Nat.succ_pos k₀
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  let Ip : ℝ :=
    ∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x p)) ∂limitingMeasure C
  have hIp_int := integrable_log_limitingAngleDerivProd D_plus D_minus hC p
  have hmp_lim := measurePreserving_limitingMap D_plus D_minus C
  have hsub_qp : ∀ q : ℕ,
      b_lim ((q + 1) * p - 1) ≤
        Ip / (p : ℝ) + (2 * ∫ x, φ_frame x ∂limitingMeasure C) / (((q + 1) * p : ℕ) : ℝ) := by
    intro q
    let N : ℕ := (q + 1) * p
    have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos q) hp_pos
    have hN_sub : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
    change (∫ x, Real.log (eucOpNorm (actionFrame x.1 *
        limitingAngleDerivProd D_plus D_minus x (N - 1 + 1) * (actionFrame x.1)⁻¹))
      ∂limitingMeasure C) / ((N - 1 : ℕ) + 1 : ℝ) ≤ _
    have hN_cast : ((N - 1 : ℕ) + 1 : ℝ) = (N : ℝ) := by exact_mod_cast hN_sub
    rw [hN_sub, hN_cast]
    have hconj_meas : Measurable (fun x =>
        Real.log (eucOpNorm (actionFrame x.1 *
          limitingAngleDerivProd D_plus D_minus x N * (actionFrame x.1)⁻¹))) :=
      Real.measurable_log.comp (continuous_eucOpNorm.measurable.comp
        (measurable_matrix_mul
          (measurable_matrix_mul hmeas_af (measurable_limitingAngleDerivProd D_plus D_minus N))
          hmeas_af_inv))
    have hIN_int := integrable_log_limitingAngleDerivProd D_plus D_minus hC N
    have hconj_int :
        Integrable (fun x => Real.log (eucOpNorm (actionFrame x.1 *
          limitingAngleDerivProd D_plus D_minus x N * (actionFrame x.1)⁻¹)))
          (limitingMeasure C) := by
      refine (hIN_int.add (hφ_int.const_mul 2)).mono' hconj_meas.aestronglyMeasurable ?_
      filter_upwards [hconj_le N hN_pos] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    have h_int1 :
        (∫ x, Real.log (eucOpNorm (actionFrame x.1 *
            limitingAngleDerivProd D_plus D_minus x N * (actionFrame x.1)⁻¹))
          ∂limitingMeasure C) ≤
          (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x N))
            ∂limitingMeasure C) + 2 * ∫ x, φ_frame x ∂limitingMeasure C := by
      calc
        _ ≤ ∫ x, (Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x N)) +
              2 * φ_frame x) ∂limitingMeasure C :=
          integral_mono_ae hconj_int (hIN_int.add (hφ_int.const_mul 2))
            (by filter_upwards [hconj_le N hN_pos] with x hx; exact hx.2)
        _ = (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x N))
              ∂limitingMeasure C) + 2 * ∫ x, φ_frame x ∂limitingMeasure C := by
          rw [integral_add hIN_int (hφ_int.const_mul 2), integral_const_mul]
    have h_int2 :
        (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x N))
          ∂limitingMeasure C) ≤ ((q + 1 : ℕ) : ℝ) * Ip := by
      calc
        _ ≤ ∫ x, (∑ r ∈ Finset.range (q + 1),
              Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus
                ((limitingMap D_plus D_minus)^[r * p] x) p))) ∂limitingMeasure C :=
          integral_mono hIN_int
            (integrable_finsetSum _ fun r _ =>
              (hmp_lim.iterate (r * p)).integrable_comp_of_integrable hIp_int)
            (hblock_pw_all p q)
        _ = ∑ r ∈ Finset.range (q + 1),
              ∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus
                ((limitingMap D_plus D_minus)^[r * p] x) p)) ∂limitingMeasure C :=
          integral_finsetSum (Finset.range (q + 1))
            (f := fun r x => Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus
              ((limitingMap D_plus D_minus)^[r * p] x) p)))
            (μ := limitingMeasure C)
            (fun r _ => (hmp_lim.iterate (r * p)).integrable_comp_of_integrable hIp_int)
        _ = ((q + 1 : ℕ) : ℝ) * Ip := by
          have hterm : ∀ r : ℕ,
              (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus
                ((limitingMap D_plus D_minus)^[r * p] x) p)) ∂limitingMeasure C) = Ip := fun r =>
            OAI.BoundedSubadditive.integral_comp (hmp_lim.iterate (r * p))
              hIp_int.aestronglyMeasurable
          simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_le_iff₀ hN_real_pos]
    have hq_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    have hp_ne : (p : ℝ) ≠ 0 := hp_real_pos.ne'
    have hN_eq : (N : ℝ) = ((q + 1 : ℕ) : ℝ) * (p : ℝ) := by simp [N]
    calc
      (∫ x, Real.log (eucOpNorm (actionFrame x.1 *
          limitingAngleDerivProd D_plus D_minus x N * (actionFrame x.1)⁻¹))
        ∂limitingMeasure C)
        ≤ ((q + 1 : ℕ) : ℝ) * Ip + 2 * ∫ x, φ_frame x ∂limitingMeasure C := by linarith
      _ = (Ip / (p : ℝ) + (2 * ∫ x, φ_frame x ∂limitingMeasure C) / (N : ℝ)) * (N : ℝ) := by
        rw [hN_eq]
        field_simp [hq_ne, hp_ne]
  have h_tendsto_q :
      Tendsto
        (fun q : ℕ => ENNReal.ofReal
          (Ip / (p : ℝ) +
            (2 * ∫ x, φ_frame x ∂limitingMeasure C) / (((q + 1) * p : ℕ) : ℝ)))
        atTop (𝓝 (ENNReal.ofReal (Ip / (p : ℝ)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hden : Tendsto (fun q : ℕ => (((q + 1) * p : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun q : ℕ => ((q + 1 : ℕ) : ℝ) * (p : ℝ)) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hp_real_pos)
      exact h1.congr fun q => by push_cast; rfl
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  have h_le_all_q : ∀ q : ℕ,
      Filter.limsup (fun n => (F.sec (ks n)).meanExponent) atTop ≤
        ENNReal.ofReal
          (Ip / (p : ℝ) +
            (2 * ∫ x, φ_frame x ∂limitingMeasure C) / (((q + 1) * p : ℕ) : ℝ)) := fun q =>
    (hlimsup_le_b ((q + 1) * p - 1)).trans (ENNReal.ofReal_le_ofReal (hsub_qp q))
  have hp_cast_eq : (p : ℝ) = (k₀ : ℝ) + 1 := by simp [p]
  have hres := ge_of_tendsto h_tendsto_q (Eventually.of_forall h_le_all_q)
  simpa only [Ip, p, hp_cast_eq] using hres

end SmallParameterStandardMap
