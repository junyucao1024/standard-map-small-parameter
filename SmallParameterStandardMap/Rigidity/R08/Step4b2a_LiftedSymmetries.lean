module

public import SmallParameterStandardMap.Rigidity.R08
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Track 5 (`R08`, Stage 4b2a, `≤ 600` lines): Lifted Symmetries & Hyperbolic Diagonalization

Helper infrastructure shared by `Step4b2b_FourPhaseOrientation` and `R10`:
1. `matAppCLM` and `linearMap_det_eq_matrix_det`: identifies `LinearMap.det` on `ℝ × ℝ` with
   `Matrix.det` in the standard basis.
2. `exists_sl2_diag_of_hyperbolic`: explicit `SL₂(ℝ)` diagonalization `S⁻¹ M S = diag(lam, lam⁻¹)`
   with `0 < |lam| < 1` for any `M ∈ SL₂(ℝ)` with `2 < |M.trace|`.
3. Global analyticity, exact derivatives, determinant `1`, two-sided exact inverses
   (`scheduleLiftPast` / `scheduleLiftIter`), symmetry lifts (`negLift`, `revLift`), and
   `(2π ℤ)²`-lattice shift identities for `scheduleLiftIter` and `scheduleLiftPast`.
-/
set_option autoImplicit false
noncomputable section
namespace SmallParameterStandardMap.Rigidity.R08
open Filter Set Topology

section LinearMapDetAndDiag

/-- Explicit continuous linear map on `ℝ × ℝ` induced by a `2 × 2` matrix `M`. -/
def matAppCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
   (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] lemma matAppCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matAppCLM M v = matApp M v := rfl

lemma matApp_mul_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matApp (A * B) v = matApp A (matApp B v) := by
  ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `LinearMap.det` of any linear endomorphism on `ℝ × ℝ` equals the determinant of its `2 × 2`
matrix in the standard basis `((1, 0), (0, 1))`. -/
lemma linearMap_det_eq_matrix_det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hL : ∀ v : ℝ × ℝ, L v = matApp M v) : LinearMap.det L = M.det := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![v.1, v.2]
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by funext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by funext i; fin_cases i <;> rfl }
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun e
  have hb0 : b 0 = (1, 0) := e.injective (by
    funext k
    change b.repr (b 0) k = e (1, 0) k
    rw [b.repr_self]; fin_cases k <;> simp [e])
  have hb1 : b 1 = (0, 1) := e.injective (by
    funext k
    change b.repr (b 1) k = e (0, 1) k
    rw [b.repr_self]; fin_cases k <;> simp [e])
  rw [← LinearMap.det_toMatrix b]
  congr 1; ext i j
  rw [LinearMap.toMatrix_apply, hL]
  fin_cases i <;> fin_cases j <;>
    simp [b, e, hb0, hb1, Module.Basis.ofEquivFun_repr_apply, matApp]

/-- `SL₂(ℝ)` diagonalization of any hyperbolic matrix `M ∈ SL₂(ℝ)` (`2 < |tr M|`). -/
lemma exists_sl2_diag_of_hyperbolic (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M.det = 1) (hhyp : 2 < |M.trace|) :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      S.det = 1 ∧ lam ≠ 0 ∧ |lam| < 1 ∧ lam + lam⁻¹ = M.trace ∧
      S⁻¹ * M * S = !![lam, 0; 0, lam⁻¹] := by
  set t := M.trace
  have htsq : 4 < t ^ 2 := by
    have : 2 ^ 2 < |t| ^ 2 := sq_lt_sq' (by linarith) hhyp
    rw [sq_abs] at this; linarith
  have hΔ : 0 < t ^ 2 - 4 := by linarith
  set s := Real.sqrt (t ^ 2 - 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs_sq : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt hΔ.le
  set lam := if 0 < t then (t - s) / 2 else (t + s) / 2
  have hlam_eq : lam ^ 2 - t * lam + 1 = 0 := by
    dsimp only [lam]; split_ifs <;> nlinarith [hs_sq]
  have hlam0 : lam ≠ 0 := fun h => by rw [h] at hlam_eq; norm_num at hlam_eq
  have hlam_tr : lam + lam⁻¹ = t := by field_simp [hlam0]; linarith [hlam_eq]
  have hlam_lt : |lam| < 1 := by
    dsimp only [lam]; split_ifs with ht
    · have ht2 : 2 < t := by rwa [abs_of_pos ht] at hhyp
      have hs_gt : t - 2 < s := by nlinarith [hs_sq]
      have hs_lt : s < t := by nlinarith [hs_sq]
      rw [abs_of_pos (by linarith)]; linarith
    · have ht_neg : t < -2 := by
        have := abs_of_nonpos (not_lt.mp ht); linarith
      have hs_gt : -t - 2 < s := by nlinarith [hs_sq]
      have hs_lt : s < -t := by nlinarith [hs_sq]
      rw [abs_of_neg (by linarith)]; linarith
  have hlam_ne_inv : lam ≠ lam⁻¹ := fun h => by
    have hsq : lam ^ 2 = 1 := by
      have := congrArg (· * lam) h; field_simp [hlam0] at this; linarith
    have : |lam| ^ 2 = 1 := by rw [sq_abs, hsq]
    nlinarith [abs_nonneg lam]
  have hMdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hMtr : M 0 0 + M 1 1 = t := by simp [Matrix.trace_fin_two, t]
  have heig : ∀ (μ : ℝ), μ ^ 2 - t * μ + 1 = 0 →
      (M 0 0 - μ) * (M 1 1 - μ) - M 0 1 * M 1 0 = 0 := fun μ hμ => by
    rw [← hMtr] at hμ
    calc (M 0 0 - μ) * (M 1 1 - μ) - M 0 1 * M 1 0
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) * μ + μ ^ 2 := by ring
      _ = 1 - (M 0 0 + M 1 1) * μ + μ ^ 2 := by rw [hMdet]
      _ = 0 := by linarith
  have hinv_eq : (lam⁻¹) ^ 2 - t * lam⁻¹ + 1 = 0 := by field_simp [hlam0]; linarith [hlam_eq]
  have hv_ex : ∃ v1 v2 : ℝ × ℝ, det2 v1 v2 ≠ 0 ∧
      matApp M v1 = lam • v1 ∧ matApp M v2 = lam⁻¹ • v2 := by
    by_cases h01 : M 0 1 ≠ 0
    · refine ⟨(M 0 1, lam - M 0 0), (M 0 1, lam⁻¹ - M 0 0), ?_, ?_, ?_⟩
      · simp only [det2]
        rw [show M 0 1 * (lam⁻¹ - M 0 0) - (lam - M 0 0) * M 0 1 = M 0 1 * (lam⁻¹ - lam) by ring]
        exact mul_ne_zero h01 (sub_ne_zero.mpr hlam_ne_inv.symm)
      · ext <;> simp only [matApp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · ring
        · nlinarith [heig lam hlam_eq]
      · ext <;> simp only [matApp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · ring
        · nlinarith [heig lam⁻¹ hinv_eq]
    · push Not at h01
      by_cases h10 : M 1 0 ≠ 0
      · refine ⟨(lam - M 1 1, M 1 0), (lam⁻¹ - M 1 1, M 1 0), ?_, ?_, ?_⟩
        · simp only [det2]
          rw [show (lam - M 1 1) * M 1 0 - M 1 0 * (lam⁻¹ - M 1 1) = (lam - lam⁻¹) * M 1 0 by ring]
          exact mul_ne_zero (sub_ne_zero.mpr hlam_ne_inv) h10
        · ext <;> simp only [matApp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · nlinarith [heig lam hlam_eq]
          · ring
        · ext <;> simp only [matApp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · nlinarith [heig lam⁻¹ hinv_eq]
          · ring
      · push Not at h10
        have hfact : (M 0 0 - lam) * (M 1 1 - lam) = 0 := by
          have := heig lam hlam_eq; rw [h01, h10] at this; linarith
        rcases mul_eq_zero.mp hfact with h1 | h2
        · have hM0 : M 0 0 = lam := sub_eq_zero.mp h1
          have hM1 : M 1 1 = lam⁻¹ := by linarith
          refine ⟨(1, 0), (0, 1), by simp [det2], ?_, ?_⟩ <;>
            (ext <;> simp [matApp, h01, h10, hM0, hM1])
        · have hM1 : M 1 1 = lam := sub_eq_zero.mp h2
          have hM0 : M 0 0 = lam⁻¹ := by linarith
          refine ⟨(0, 1), (-1, 0), by simp [det2], ?_, ?_⟩ <;>
            (ext <;> simp [matApp, h01, h10, hM0, hM1])
  obtain ⟨v1, v2, hdet_v, hv1, hv2⟩ := hv_ex
  set d := det2 v1 v2
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![v1.1, d⁻¹ * v2.1; v1.2, d⁻¹ * v2.2]
  have hSdet : S.det = 1 := by
    simp only [S, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show v1.1 * (d⁻¹ * v2.2) - d⁻¹ * v2.1 * v1.2 = d⁻¹ * (v1.1 * v2.2 - v1.2 * v2.1) by ring]
    exact inv_mul_cancel₀ hdet_v
  have hMS : M * S = S * !![lam, 0; 0, lam⁻¹] := by
    have h11 : M 0 0 * v1.1 + M 0 1 * v1.2 = lam * v1.1 := by simpa [matApp] using congrArg Prod.fst hv1
    have h12 : M 1 0 * v1.1 + M 1 1 * v1.2 = lam * v1.2 := by simpa [matApp] using congrArg Prod.snd hv1
    have h21 : M 0 0 * v2.1 + M 0 1 * v2.2 = lam⁻¹ * v2.1 := by simpa [matApp] using congrArg Prod.fst hv2
    have h22 : M 1 0 * v2.1 + M 1 1 * v2.2 = lam⁻¹ * v2.2 := by simpa [matApp] using congrArg Prod.snd hv2
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h11
    · linear_combination d⁻¹ * h21
    · linear_combination h12
    · linear_combination d⁻¹ * h22
  have hS_inv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (by rw [hSdet]; exact isUnit_one)
  refine ⟨S, lam, hSdet, hlam0, hlam_lt, hlam_tr, ?_⟩
  calc S⁻¹ * M * S = S⁻¹ * (M * S) := Matrix.mul_assoc _ _ _
    _ = S⁻¹ * (S * !![lam, 0; 0, lam⁻¹]) := by rw [hMS]
    _ = (S⁻¹ * S) * !![lam, 0; 0, lam⁻¹] := (Matrix.mul_assoc _ _ _).symm
    _ = !![lam, 0; 0, lam⁻¹] := by rw [hS_inv, Matrix.one_mul]

end LinearMapDetAndDiag

section LiftedSymmetries

def negLift (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, -z.2)
def revLift (z : ℝ × ℝ) : ℝ × ℝ := (z.2, z.1)

lemma scheduleLift_analyticAt (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    AnalyticAt ℝ (scheduleLift A d j) z := by
  unfold scheduleLift
  have h1 : AnalyticAt ℝ (fun w : ℝ × ℝ => w.1) z := analyticAt_fst
  have h2 : AnalyticAt ℝ (fun w : ℝ × ℝ => w.2) z := analyticAt_snd
  have hsin : AnalyticAt ℝ (fun w : ℝ × ℝ => Real.sin w.1) z :=
    (Real.analyticAt_sin (x := z.1)).comp h1
  exact (((analyticAt_const.mul h1).add (analyticAt_const.mul hsin)).sub h2).prod h1

lemma scheduleLiftInv_analyticAt (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    AnalyticAt ℝ (scheduleLiftInv A d j) z := by
  unfold scheduleLiftInv
  have h1 : AnalyticAt ℝ (fun w : ℝ × ℝ => w.1) z := analyticAt_fst
  have h2 : AnalyticAt ℝ (fun w : ℝ × ℝ => w.2) z := analyticAt_snd
  have hsin : AnalyticAt ℝ (fun w : ℝ × ℝ => Real.sin w.2) z :=
    (Real.analyticAt_sin (x := z.2)).comp h2
  exact h2.prod (((analyticAt_const.mul h2).add (analyticAt_const.mul hsin)).sub h1)

lemma scheduleLiftIter_analyticAt_all (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (n : ℕ) (z : ℝ × ℝ), AnalyticAt ℝ (scheduleLiftIter A d i₀ n) z
  | 0, _ => analyticAt_id
  | n + 1, z => (scheduleLift_analyticAt A d (i₀ + n) _).comp (scheduleLiftIter_analyticAt_all A d i₀ n z)

lemma scheduleLiftPast_analyticAt_all (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (k : ℕ) (z : ℝ × ℝ), AnalyticAt ℝ (scheduleLiftPast A d i₀ k) z
  | 0, _ => analyticAt_id
  | k + 1, z =>
      (scheduleLiftInv_analyticAt A d (i₀ - ((k + 1 : ℕ) : ℤ)) _).comp
        (scheduleLiftPast_analyticAt_all A d i₀ k z)

lemma scheduleLift_hasFDerivAt (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    HasFDerivAt (scheduleLift A d j) (matAppCLM (scheduleLiftDeriv A d j z)) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hsin : HasFDerivAt (fun w : ℝ × ℝ => Real.sin w.1)
      ((Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (Real.hasDerivAt_sin z.1).comp_hasFDerivAt z h1
  have hfst : HasFDerivAt (fun w : ℝ × ℝ => 2 * w.1 + A * d.entry j.natAbs * Real.sin w.1 - w.2)
      ((2 + A * d.entry j.natAbs * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert ((h1.const_mul 2).fun_add (hsin.const_mul (A * d.entry j.natAbs))).fun_sub h2 using 1
    exact ContinuousLinearMap.ext fun v => by simp; ring
  have hprod := hfst.prodMk h1
  have hclm : ((2 + A * d.entry j.natAbs * Real.cos z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) =
      matAppCLM (scheduleLiftDeriv A d j z) :=
    ContinuousLinearMap.ext fun v => by ext <;> simp [matAppCLM, scheduleLiftDeriv]
  rw [← hclm]; exact hprod

lemma scheduleLiftIter_hasFDerivAt (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (n : ℕ) (z : ℝ × ℝ),
      HasFDerivAt (scheduleLiftIter A d i₀ n) (matAppCLM (scheduleLiftDerivIter A d i₀ n z)) z
  | 0, z => by
      have hclm : ContinuousLinearMap.id ℝ (ℝ × ℝ) = matAppCLM (scheduleLiftDerivIter A d i₀ 0 z) :=
        ContinuousLinearMap.ext fun v => by ext <;> simp [scheduleLiftDerivIter, matApp]
      rw [← hclm]; exact hasFDerivAt_id z
  | n + 1, z => by
      have h1 := scheduleLift_hasFDerivAt A d (i₀ + n) (scheduleLiftIter A d i₀ n z)
      have h2 := scheduleLiftIter_hasFDerivAt A d i₀ n z
      have hclm : (matAppCLM (scheduleLiftDeriv A d (i₀ + n) (scheduleLiftIter A d i₀ n z))).comp
            (matAppCLM (scheduleLiftDerivIter A d i₀ n z)) =
          matAppCLM (scheduleLiftDerivIter A d i₀ (n + 1) z) :=
        ContinuousLinearMap.ext fun v => by simp [scheduleLiftDerivIter, matApp_mul_eq]
      rw [← hclm]; exact h1.comp z h2

lemma scheduleLiftDerivIter_det_one (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (n : ℕ) (z : ℝ × ℝ), (scheduleLiftDerivIter A d i₀ n z).det = 1
  | 0, _ => by simp [scheduleLiftDerivIter]
  | n + 1, z => by
      rw [scheduleLiftDerivIter, Matrix.det_mul, scheduleLiftDerivIter_det_one A d i₀ n z, mul_one]
      simp [scheduleLiftDeriv, Matrix.det_fin_two]

lemma scheduleLiftDerivIter_continuous (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ k : ℕ, Continuous (scheduleLiftDerivIter A d i₀ k)
  | 0 => by simp [scheduleLiftDerivIter]; exact continuous_const
  | k + 1 => by
      simp only [scheduleLiftDerivIter]
      have hiter : Continuous (scheduleLiftIter A d i₀ k) :=
        continuous_iff_continuousAt.mpr fun w => (scheduleLiftIter_analyticAt_all A d i₀ k w).continuousAt
      refine Continuous.matrix_mul ?_ (scheduleLiftDerivIter_continuous A d i₀ k)
      apply continuous_pi; intro a; apply continuous_pi; intro b
      fin_cases a <;> fin_cases b <;> simp [scheduleLiftDeriv] <;> fun_prop

lemma scheduleLiftInv_scheduleLift (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    scheduleLiftInv A d j (scheduleLift A d j z) = z := by
  ext <;> simp [scheduleLift, scheduleLiftInv]

lemma scheduleLift_scheduleLiftInv (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) :
    scheduleLift A d j (scheduleLiftInv A d j w) = w := by
  ext <;> simp [scheduleLift, scheduleLiftInv]

lemma scheduleLift_congr_entry (A : ℝ) (d : SineSchedule) {i j : ℤ}
    (h : d.entry i.natAbs = d.entry j.natAbs) (z : ℝ × ℝ) :
    scheduleLift A d i z = scheduleLift A d j z := by simp [scheduleLift, h]

lemma scheduleLiftInv_congr_entry (A : ℝ) (d : SineSchedule) {i j : ℤ}
    (h : d.entry i.natAbs = d.entry j.natAbs) (z : ℝ × ℝ) :
    scheduleLiftInv A d i z = scheduleLiftInv A d j z := by simp [scheduleLiftInv, h]

lemma scheduleLiftIter_congr_nat (A : ℝ) (d : SineSchedule) {i₁ i₂ : ℕ}
    (hmod : i₁ % d.period = i₂ % d.period) :
    ∀ (n : ℕ) (z : ℝ × ℝ), scheduleLiftIter A d i₁ n z = scheduleLiftIter A d i₂ n z
  | 0, _ => rfl
  | n + 1, z => by
      simp only [scheduleLiftIter]
      rw [scheduleLiftIter_congr_nat A d hmod n z]
      apply scheduleLift_congr_entry
      have h1 : ((i₁ : ℤ) + n).natAbs = i₁ + n := by omega
      have h2 : ((i₂ : ℤ) + n).natAbs = i₂ + n := by omega
      rw [h1, h2, ← SineSchedule.entry_mod_period d (i₁ + n), ← SineSchedule.entry_mod_period d (i₂ + n)]
      congr 1; rw [Nat.add_mod, hmod, ← Nat.add_mod]

lemma scheduleLiftIter_add (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (m : ℕ) :
    ∀ (n : ℕ) (z : ℝ × ℝ),
      scheduleLiftIter A d i₀ (m + n) z =
        scheduleLiftIter A d (i₀ + m) n (scheduleLiftIter A d i₀ m z)
  | 0, _ => rfl
  | n + 1, z => by
      rw [← Nat.add_assoc, scheduleLiftIter, scheduleLiftIter_add A d i₀ m n z, scheduleLiftIter]
      congr 1; push_cast; ring

private lemma scheduleLiftPast_step_back (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (k : ℕ) (z : ℝ × ℝ),
      scheduleLiftPast A d (i₀ + 1) (k + 1) (scheduleLift A d i₀ z) =
        scheduleLiftPast A d i₀ k z
  | 0, z => by
      rw [scheduleLiftPast, scheduleLiftPast, scheduleLiftPast]
      have hidx : i₀ + 1 - ((0 + 1 : ℕ) : ℤ) = i₀ := by push_cast; ring
      rw [hidx]; exact scheduleLiftInv_scheduleLift A d i₀ z
  | k + 1, z => by
      change scheduleLiftInv A d (i₀ + 1 - ((k + 2 : ℕ) : ℤ))
          (scheduleLiftPast A d (i₀ + 1) (k + 1) (scheduleLift A d i₀ z)) =
        scheduleLiftInv A d (i₀ - ((k + 1 : ℕ) : ℤ)) (scheduleLiftPast A d i₀ k z)
      rw [scheduleLiftPast_step_back A d i₀ k z]
      congr 1; push_cast; ring

lemma scheduleLiftPast_scheduleLiftIter_exact (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (l : ℕ) (z : ℝ × ℝ),
      scheduleLiftPast A d (i₀ + l) l (scheduleLiftIter A d i₀ l z) = z
  | 0, _ => rfl
  | l + 1, z => by
      simp only [scheduleLiftIter]
      have hcast : i₀ + ((l + 1 : ℕ) : ℤ) = (i₀ + l) + 1 := by push_cast; ring
      rw [hcast, scheduleLiftPast_step_back, scheduleLiftPast_scheduleLiftIter_exact A d i₀ l z]

lemma scheduleLiftIter_scheduleLiftPast_exact (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (l : ℕ) (w : ℝ × ℝ),
      scheduleLiftIter A d i₀ l (scheduleLiftPast A d (i₀ + l) l w) = w
  | 0, _ => rfl
  | l + 1, w => by
      have hcast : i₀ + ((l + 1 : ℕ) : ℤ) = (i₀ + l) + 1 := by push_cast; ring
      rw [hcast]
      have h1 : scheduleLiftIter A d i₀ (l + 1) (scheduleLiftPast A d ((i₀ + l) + 1) (l + 1) w) =
          scheduleLift A d (i₀ + l) (scheduleLiftIter A d i₀ l
            (scheduleLiftPast A d (i₀ + l) l (scheduleLiftInv A d (i₀ + l) w))) := by
        simp only [scheduleLiftIter]
        congr 2
        have hstep : ∀ (k : ℕ) (j : ℤ) (u : ℝ × ℝ),
            scheduleLiftPast A d (j + 1) (k + 1) u =
              scheduleLiftPast A d j k (scheduleLiftInv A d j u) := by
          intro k; induction k with
          | zero =>
              intro j u; rw [scheduleLiftPast, scheduleLiftPast, scheduleLiftPast]
              have hidx : j + 1 - ((0 + 1 : ℕ) : ℤ) = j := by push_cast; ring
              rw [hidx]
          | succ k ih =>
              intro j u
              change scheduleLiftInv A d (j + 1 - ((k + 2 : ℕ) : ℤ))
                  (scheduleLiftPast A d (j + 1) (k + 1) u) =
                scheduleLiftInv A d (j - ((k + 1 : ℕ) : ℤ))
                  (scheduleLiftPast A d j k (scheduleLiftInv A d j u))
              rw [ih]; congr 1; push_cast; ring
        exact hstep l (i₀ + l) w
      rw [h1, scheduleLiftIter_scheduleLiftPast_exact A d i₀ l, scheduleLift_scheduleLiftInv]

private lemma natAbs_mod_two_eq (m : ℤ) : (m.natAbs % 2 : ℤ) = m % 2 := by
  rcases Int.natAbs_eq m with h | h <;> omega

lemma scheduleLiftPast_congr_period {γ : ℝ} {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) (A : ℝ) {i₁ i₂ : ℤ}
    (hmod : i₁.natAbs % d.period = i₂.natAbs % d.period) :
    ∀ (k : ℕ) (z : ℝ × ℝ), scheduleLiftPast A d i₁ k z = scheduleLiftPast A d i₂ k z
  | 0, _ => rfl
  | k + 1, z => by
      simp only [scheduleLiftPast]
      rw [scheduleLiftPast_congr_period hd A hmod k z]
      apply scheduleLiftInv_congr_entry
      conv_lhs => rw [← SineSchedule.entry_mod_period]
      conv_rhs => rw [← SineSchedule.entry_mod_period]
      congr 1
      rcases hd with rfl | rfl
      · simp [SineSchedule.period, Nat.mod_one]
      · simp only [SineSchedule.period] at hmod ⊢
        have h1 := natAbs_mod_two_eq i₁
        have h2 := natAbs_mod_two_eq i₂
        have h3 := natAbs_mod_two_eq (i₁ - ((k + 1 : ℕ) : ℤ))
        have h4 := natAbs_mod_two_eq (i₂ - ((k + 1 : ℕ) : ℤ))
        omega

lemma negLift_scheduleLift (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    negLift (scheduleLift A d j z) = scheduleLift A d j (negLift z) := by
  ext
  · simp [negLift, scheduleLift, Real.sin_neg]; ring
  · simp [negLift, scheduleLift]

lemma negLift_scheduleLiftIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (n : ℕ) (z : ℝ × ℝ),
      negLift (scheduleLiftIter A d i₀ n z) = scheduleLiftIter A d i₀ n (negLift z)
  | 0, _ => rfl
  | n + 1, z => by
      simp only [scheduleLiftIter, negLift_scheduleLift, negLift_scheduleLiftIter A d i₀ n z]

lemma revLift_scheduleLiftInv (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    scheduleLift A d j (revLift z) = revLift (scheduleLiftInv A d j z) := by
  ext <;> simp [revLift, scheduleLift, scheduleLiftInv]

lemma scheduleLiftIter_revLift {γ : ℝ} {d : SineSchedule}
    (hd : d = .constant ∨ d = .alternating γ) (A : ℝ) (i₁ : ℕ) :
    ∀ (n : ℕ) (z : ℝ × ℝ),
      scheduleLiftIter A d (((i₁ + d.period - 1) % d.period : ℕ) : ℤ) n (revLift z) =
        revLift (scheduleLiftPast A d (i₁ : ℤ) n z)
  | 0, _ => rfl
  | n + 1, z => by
      simp only [scheduleLiftIter, scheduleLiftPast]
      rw [scheduleLiftIter_revLift hd A i₁ n z, revLift_scheduleLiftInv]
      congr 1; apply scheduleLiftInv_congr_entry
      conv_lhs => rw [← SineSchedule.entry_mod_period]
      conv_rhs => rw [← SineSchedule.entry_mod_period]
      congr 1
      rcases hd with rfl | rfl
      · simp [SineSchedule.period, Nat.mod_one]
      · simp only [SineSchedule.period]
        have h1 := natAbs_mod_two_eq ((((i₁ + 2 - 1) % 2 : ℕ) : ℤ) + (n : ℤ))
        have h2 := natAbs_mod_two_eq ((i₁ : ℤ) - ((n + 1 : ℕ) : ℤ))
        omega

lemma scheduleLift_shift (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) (k : ℤ × ℤ) :
    scheduleLift A d j (z + (2 * Real.pi * k.1, 2 * Real.pi * k.2)) =
      scheduleLift A d j z + (2 * Real.pi * (2 * k.1 - k.2 : ℤ), 2 * Real.pi * k.1) := by
  ext
  · simp only [scheduleLift, Prod.fst_add, Prod.snd_add]
    have hsin : Real.sin (z.1 + 2 * Real.pi * (k.1 : ℝ)) = Real.sin z.1 := by
      rw [show 2 * Real.pi * (k.1 : ℝ) = (k.1 : ℝ) * (2 * Real.pi) by ring]
      exact Real.sin_add_int_mul_two_pi z.1 k.1
    rw [hsin]; push_cast; ring
  · simp [scheduleLift]

lemma scheduleLiftIter_shift (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (n : ℕ) (k : ℤ × ℤ), ∃ k' : ℤ × ℤ, ∀ z : ℝ × ℝ,
      scheduleLiftIter A d i₀ n (z + (2 * Real.pi * k.1, 2 * Real.pi * k.2)) =
        scheduleLiftIter A d i₀ n z + (2 * Real.pi * k'.1, 2 * Real.pi * k'.2)
  | 0, k => ⟨k, fun _ => rfl⟩
  | n + 1, k => by
      obtain ⟨k₁, hk₁⟩ := scheduleLiftIter_shift A d i₀ n k
      refine ⟨(2 * k₁.1 - k₁.2, k₁.1), fun z => ?_⟩
      simp only [scheduleLiftIter, hk₁ z, scheduleLift_shift]

lemma scheduleLiftPast_shift (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    ∀ (n : ℕ) (k : ℤ × ℤ), ∃ k' : ℤ × ℤ, ∀ z : ℝ × ℝ,
      scheduleLiftPast A d i₀ n (z + (2 * Real.pi * k.1, 2 * Real.pi * k.2)) =
        scheduleLiftPast A d i₀ n z + (2 * Real.pi * k'.1, 2 * Real.pi * k'.2)
  | 0, k => ⟨k, fun _ => rfl⟩
  | n + 1, k => by
      obtain ⟨k₁, hk₁⟩ := scheduleLiftPast_shift A d i₀ n k
      refine ⟨(k₁.2, 2 * k₁.2 - k₁.1), fun z => ?_⟩
      simp only [scheduleLiftPast, hk₁ z]
      ext
      · simp [scheduleLiftInv]
      · simp only [scheduleLiftInv, Prod.fst_add, Prod.snd_add]
        have hsin : Real.sin ((scheduleLiftPast A d i₀ n z).2 + 2 * Real.pi * (k₁.2 : ℝ)) =
            Real.sin (scheduleLiftPast A d i₀ n z).2 := by
          rw [show 2 * Real.pi * (k₁.2 : ℝ) = (k₁.2 : ℝ) * (2 * Real.pi) by ring]
          exact Real.sin_add_int_mul_two_pi _ k₁.2
        rw [hsin]; push_cast; ring

end LiftedSymmetries

end SmallParameterStandardMap.Rigidity.R08
