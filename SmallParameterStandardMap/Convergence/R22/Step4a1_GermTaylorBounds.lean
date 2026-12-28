module

public import SmallParameterStandardMap.Convergence.R22.Step1a_TransferBounds
public import SmallParameterStandardMap.Convergence.R22.Step5a1_TaylorAndVandermonde
public import SmallParameterStandardMap.Excursions.AnalyticDiskTools
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

@[expose] public section

/-!
# R22 Step 4a1: Norm Helpers & One-Step Holomorphic Germ Real Taylor Bounds

Establishes:
1. Elementary `norm2` and `eucOpNorm` algebra (`norm2_add_le`, `norm2_smul`, `eucOpNorm_add_le`,
   `eucOpNorm_smul`, `eucOpNorm_inv_eq_of_det_one`, `eucOpNorm_le_sum_abs_entries`).
2. Real evaluation `germRealVal`, Jacobian `germRealMat`, and directional second derivative
   `germRealD2` of a holomorphic one-step germ `g : ℂ × ℂ → ℂ × ℂ` on
   `U_r = { ζ | ‖ζ.1‖^2 + ‖ζ.2‖^2 < r^2 }` (`r = B⁻¹`, `‖fderiv ℂ g‖ ≤ B`), with quantitative
   Cauchy Taylor bounds (`germ_taylor_bounds`) on `norm2 p ≤ B⁻¹ / 4`.
-/

namespace SmallParameterStandardMap.R22.Step4a

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Elementary `norm2` & `eucOpNorm` Helpers -/

lemma norm2_smul (c : ℝ) (v : ℝ × ℝ) : norm2 (c • v) = |c| * norm2 v := by
  unfold norm2 normSq2
  have h : (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring
  change Real.sqrt ((c * v.1) ^ 2 + (c * v.2) ^ 2) = |c| * Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma norm2_add_le (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have h1 : 0 ≤ norm2 u + norm2 v := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : normSq2 (u + v) ≤ (norm2 u + norm2 v) ^ 2 := by
    have hcs : u.1 * v.1 + u.2 * v.2 ≤ norm2 u * norm2 v := by
      have h2 : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ normSq2 u * normSq2 v := by
        unfold normSq2; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h3
      exact (le_abs_self _).trans h3
    have hu : norm2 u ^ 2 = normSq2 u := Real.sq_sqrt (by unfold normSq2; positivity)
    have hv : norm2 v ^ 2 = normSq2 v := Real.sq_sqrt (by unfold normSq2; positivity)
    unfold normSq2 at hcs hu hv ⊢
    change (u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2 ≤ (norm2 u + norm2 v) ^ 2
    nlinarith [hu, hv, hcs]
  exact Real.sqrt_le_iff.mpr ⟨h1, hsq⟩

lemma norm2_sub_le (u v : ℝ × ℝ) : norm2 (u - v) ≤ norm2 u + norm2 v := by
  have hneg : norm2 (-v) = norm2 v := by
    unfold norm2 normSq2; congr 1; change (-v.1) ^ 2 + (-v.2) ^ 2 = v.1 ^ 2 + v.2 ^ 2; ring
  rw [sub_eq_add_neg]; exact (norm2_add_le u (-v)).trans_eq (by rw [hneg])

lemma eucOpNorm_zero : eucOpNorm (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  refine le_antisymm (eucOpNorm_le_of_norm2_le 0 le_rfl fun v => ?_) (eucOpNorm_nonneg 0)
  simp [matApp, norm2, normSq2]

lemma eucOpNorm_add_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm (A + B) ≤ eucOpNorm A + eucOpNorm B := by
  refine eucOpNorm_le_of_norm2_le (A + B) (add_nonneg (eucOpNorm_nonneg A) (eucOpNorm_nonneg B)) fun v => ?_
  have hadd : matApp (A + B) v = matApp A v + matApp B v := by
    ext <;> simp [matApp, Matrix.add_apply] <;> ring
  rw [hadd, add_mul]
  exact (norm2_add_le _ _).trans (add_le_add (norm2_matApp_le_eucOpNorm A v) (norm2_matApp_le_eucOpNorm B v))

lemma eucOpNorm_neg (A : Matrix (Fin 2) (Fin 2) ℝ) : eucOpNorm (-A) = eucOpNorm A := by
  have hle : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, eucOpNorm (-M) ≤ eucOpNorm M := fun M =>
    eucOpNorm_le_of_norm2_le (-M) (eucOpNorm_nonneg M) fun v => by
      have h : matApp (-M) v = -(matApp M v) := by ext <;> simp [matApp] <;> ring
      rw [h]
      have hneg : norm2 (-(matApp M v)) = norm2 (matApp M v) := by
        unfold norm2 normSq2; congr 1
        change (-(matApp M v).1) ^ 2 + (-(matApp M v).2) ^ 2 = _; ring
      rw [hneg]; exact norm2_matApp_le_eucOpNorm M v
  exact le_antisymm (hle A) (by simpa using hle (-A))

lemma eucOpNorm_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm (c • A) = |c| * eucOpNorm A := by
  have hle : ∀ (t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ), eucOpNorm (t • M) ≤ |t| * eucOpNorm M :=
    fun t M => eucOpNorm_le_of_norm2_le (t • M) (mul_nonneg (abs_nonneg t) (eucOpNorm_nonneg M)) fun v => by
      have h : matApp (t • M) v = t • matApp M v := by ext <;> simp [matApp] <;> ring
      rw [h, norm2_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm M v) (abs_nonneg t)
  by_cases hc : c = 0
  · subst hc; simp [eucOpNorm_zero]
  · refine le_antisymm (hle c A) ?_
    have h2 := hle c⁻¹ (c • A)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h2
    have hpos : 0 < |c| := abs_pos.mpr hc
    have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h3

lemma eucOpNorm_inv_eq_of_det_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    eucOpNorm M⁻¹ = eucOpNorm M := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  have hJ_le : eucOpNorm J ≤ 1 := eucOpNorm_le_of_norm2_le J zero_le_one fun v => by
    rw [one_mul]; unfold norm2 normSq2 J matApp
    exact le_of_eq (congrArg Real.sqrt (by simp; ring))
  have hJ_det : J.det = 1 := by simp [J, Matrix.det_fin_two]
  have hconj : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det = 1 → eucOpNorm A⁻¹ ≤ eucOpNorm A := fun A hA => by
    have hinv : A⁻¹ = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
      rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
    have htr : A⁻¹ = (-J) * Aᵀ * J := by
      rw [hinv]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    have hT_eq : eucOpNorm Aᵀ ≤ eucOpNorm A := by
      refine eucOpNorm_le_of_norm2_le Aᵀ (eucOpNorm_nonneg A) fun v => ?_
      by_cases hv : norm2 (matApp Aᵀ v) = 0
      · rw [hv]; exact mul_nonneg (eucOpNorm_nonneg A) (Real.sqrt_nonneg _)
      · have hpos : 0 < norm2 (matApp Aᵀ v) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
        let w : ℝ × ℝ := matApp Aᵀ v
        have hdot : normSq2 w = v.1 * (matApp A w).1 + v.2 * (matApp A w).2 := by
          dsimp [w, matApp, normSq2]; ring
        have hcs : v.1 * (matApp A w).1 + v.2 * (matApp A w).2 ≤ norm2 v * norm2 (matApp A w) := by
          have h2 : (v.1 * (matApp A w).1 + v.2 * (matApp A w).2) ^ 2 ≤ normSq2 v * normSq2 (matApp A w) := by
            unfold normSq2; nlinarith [sq_nonneg (v.1 * (matApp A w).2 - v.2 * (matApp A w).1)]
          have h3 := Real.sqrt_le_sqrt h2
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h3
          exact (le_abs_self _).trans h3
        have hsq : norm2 w ^ 2 = normSq2 w := Real.sq_sqrt (by unfold normSq2; positivity)
        have hbound : norm2 w ^ 2 ≤ (eucOpNorm A * norm2 v) * norm2 w := by
          calc norm2 w ^ 2 = normSq2 w := hsq
            _ ≤ norm2 v * norm2 (matApp A w) := hdot ▸ hcs
            _ ≤ norm2 v * (eucOpNorm A * norm2 w) :=
                mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm A w) (Real.sqrt_nonneg _)
            _ = (eucOpNorm A * norm2 v) * norm2 w := by ring
        nlinarith [hpos]
    rw [htr]
    calc eucOpNorm ((-J) * Aᵀ * J)
        ≤ eucOpNorm ((-J) * Aᵀ) * eucOpNorm J := eucOpNorm_mul_le _ _
      _ ≤ (eucOpNorm (-J) * eucOpNorm Aᵀ) * eucOpNorm J :=
          mul_le_mul_of_nonneg_right (eucOpNorm_mul_le _ _) (eucOpNorm_nonneg _)
      _ = (eucOpNorm J * eucOpNorm Aᵀ) * eucOpNorm J := by rw [eucOpNorm_neg]
      _ ≤ (1 * eucOpNorm A) * 1 :=
          mul_le_mul (mul_le_mul hJ_le hT_eq (eucOpNorm_nonneg _) zero_le_one) hJ_le
            (eucOpNorm_nonneg _) (mul_nonneg zero_le_one (eucOpNorm_nonneg A))
      _ = eucOpNorm A := by ring
  have hdet_inv : M⁻¹.det = 1 := by rw [Matrix.det_nonsing_inv, hdet, Ring.inverse_one]
  have hinv_inv : (M⁻¹)⁻¹ = M := Matrix.nonsing_inv_nonsing_inv M (by rw [hdet]; exact isUnit_one)
  exact le_antisymm (hconj M hdet) (by simpa [hinv_inv] using hconj M⁻¹ hdet_inv)

lemma eucOpNorm_le_sum_abs_entries (M : Matrix (Fin 2) (Fin 2) ℝ) :
    eucOpNorm M ≤ |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| := by
  refine eucOpNorm_le_of_norm2_le M (by positivity) fun v => ?_
  have h1 : |v.1| ≤ norm2 v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith [sq_nonneg v.2])
  have h2 : |v.2| ≤ norm2 v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold normSq2; nlinarith [sq_nonneg v.1])
  have hA : |(matApp M v).1| ≤ (|M 0 0| + |M 0 1|) * norm2 v := by
    dsimp [matApp]
    calc |M 0 0 * v.1 + M 0 1 * v.2| ≤ |M 0 0| * |v.1| + |M 0 1| * |v.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |M 0 0| * norm2 v + |M 0 1| * norm2 v :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = (|M 0 0| + |M 0 1|) * norm2 v := by ring
  have hB : |(matApp M v).2| ≤ (|M 1 0| + |M 1 1|) * norm2 v := by
    dsimp [matApp]
    calc |M 1 0 * v.1 + M 1 1 * v.2| ≤ |M 1 0| * |v.1| + |M 1 1| * |v.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |M 1 0| * norm2 v + |M 1 1| * norm2 v :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = (|M 1 0| + |M 1 1|) * norm2 v := by ring
  have hnv : norm2 (matApp M v) ≤ |(matApp M v).1| + |(matApp M v).2| := by
    unfold norm2 normSq2
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs (matApp M v).1, sq_abs (matApp M v).2, abs_nonneg (matApp M v).1,
      abs_nonneg (matApp M v).2]
  linarith

/-! ## 2. Holomorphic Germ Real Derivatives & Cauchy Taylor Bounds -/

/-- Real-valued restriction of a holomorphic germ `g : ℂ × ℂ → ℂ × ℂ` on `ℝ × ℝ`. -/
def germRealVal (g : ℂ × ℂ → ℂ × ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((g ((p.1 : ℂ), (p.2 : ℂ))).1.re, (g ((p.1 : ℂ), (p.2 : ℂ))).2.re)

/-- Complex `2 × 2` Jacobian matrix of `g : ℂ × ℂ → ℂ × ℂ` at `ζ`. -/
def germMatC (g : ℂ × ℂ → ℂ × ℂ) (ζ : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(fderiv ℂ g ζ (1, 0)).1, (fderiv ℂ g ζ (0, 1)).1;
     (fderiv ℂ g ζ (1, 0)).2, (fderiv ℂ g ζ (0, 1)).2]

/-- Real `2 × 2` Jacobian matrix of a real-preserving holomorphic germ at `p ∈ ℝ × ℝ`. -/
def germRealMat (g : ℂ × ℂ → ℂ × ℂ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => (germMatC g ((p.1 : ℂ), (p.2 : ℂ)) a b).re

/-- Directional derivative `DA[u]` of the real Jacobian of `g` at `(0, 0)` in direction `u : ℝ × ℝ`. -/
def germRealD2 (g : ℂ × ℂ → ℂ × ℂ) (u : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b =>
    (fderiv ℂ (fun ζ : ℂ × ℂ => germMatC g ζ a b) ((0 : ℂ), (0 : ℂ)) ((u.1 : ℂ), (u.2 : ℂ))).re

lemma germRealD2_add (g : ℂ × ℂ → ℂ × ℂ) (u v : ℝ × ℝ) :
    germRealD2 g (u + v) = germRealD2 g u + germRealD2 g v := by
  ext a b
  simp only [germRealD2, Matrix.of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add,
    Complex.ofReal_add]
  have hpair : (((u.1 : ℂ) + (v.1 : ℂ)), ((u.2 : ℂ) + (v.2 : ℂ))) =
      ((u.1 : ℂ), (u.2 : ℂ)) + ((v.1 : ℂ), (v.2 : ℂ)) := rfl
  rw [hpair, map_add, Complex.add_re]

lemma germRealD2_smul (g : ℂ × ℂ → ℂ × ℂ) (c : ℝ) (u : ℝ × ℝ) :
    germRealD2 g (c • u) = c • germRealD2 g u := by
  ext a b
  simp only [germRealD2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Prod.smul_fst, Prod.smul_snd, Complex.ofReal_mul]
  have hpair : ((c : ℂ) * (u.1 : ℂ), (c : ℂ) * (u.2 : ℂ)) =
      (c : ℂ) • ((u.1 : ℂ), (u.2 : ℂ)) := rfl
  rw [hpair, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma germRealD2_sub (g : ℂ × ℂ → ℂ × ℂ) (u v : ℝ × ℝ) :
    germRealD2 g (u - v) = germRealD2 g u - germRealD2 g v := by
  rw [sub_eq_add_neg, germRealD2_add, show -v = (-1 : ℝ) • v by ext <;> simp,
    germRealD2_smul]; simp [sub_eq_add_neg]

lemma germRealD2_zero (g : ℂ × ℂ → ℂ × ℂ) : germRealD2 g (0, 0) = 0 := by
  have h := germRealD2_smul g 0 (0, 0)
  have h0 : (0 : ℝ) • ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [h0, zero_smul] at h; exact h

lemma isOpen_eucBallC (r : ℝ) :
    IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 } :=
  isOpen_lt (by fun_prop) continuous_const

lemma differentiableOn_germMatC_entry {g : ℂ × ℂ → ℂ × ℂ} {r : ℝ}
    (hdiff : DifferentiableOn ℂ g { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 })
    (a b : Fin 2) :
    DifferentiableOn ℂ (fun ζ : ℂ × ℂ => germMatC g ζ a b)
      { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 } := by
  have ho := isOpen_eucBallC r
  have h1 : DifferentiableOn ℂ (fun ζ => (g ζ).1) _ := differentiable_fst.comp_differentiableOn hdiff
  have h2 : DifferentiableOn ℂ (fun ζ => (g ζ).2) _ := differentiable_snd.comp_differentiableOn hdiff
  let v : ℂ × ℂ := if b = 0 then (1, 0) else (0, 1)
  have heq : ∀ ζ ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 },
      germMatC g ζ a b =
        if a = 0 then fderiv ℂ (fun w => (g w).1) ζ v else fderiv ℂ (fun w => (g w).2) ζ v := by
    intro ζ hζ
    have ha : DifferentiableAt ℂ g ζ := hdiff.differentiableAt (ho.mem_nhds hζ)
    have hf1 : fderiv ℂ (fun w => (g w).1) ζ = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ g ζ) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    have hf2 : fderiv ℂ (fun w => (g w).2) ζ = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ g ζ) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp ζ ha.hasFDerivAt).fderiv
    fin_cases a <;> fin_cases b <;>
      simp [germMatC, v, hf1, hf2, ContinuousLinearMap.comp_apply]
  refine DifferentiableOn.congr ?_ heq
  fin_cases a
  · simpa using SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod ho h1 v
  · simpa using SmallParameterStandardMap.Excursions.DifferentiableOn.fderiv_apply_prod ho h2 v

lemma norm_germMatC_entry_le {g : ℂ × ℂ → ℂ × ℂ} {B : ℝ} {ζ : ℂ × ℂ}
    (hfd : ‖fderiv ℂ g ζ‖ ≤ B) (a b : Fin 2) :
    ‖germMatC g ζ a b‖ ≤ B := by
  have hle : ∀ v : ℂ × ℂ, ‖v‖ ≤ 1 → ‖(fderiv ℂ g ζ v).1‖ ≤ B ∧ ‖(fderiv ℂ g ζ v).2‖ ≤ B :=
    fun v hv => by
      have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℂ g ζ) v).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hfd)
      exact max_le_iff.mp (by rwa [Prod.norm_def] at h1)
  have h10 := hle (1, 0) (by simp [Prod.norm_def])
  have h01 := hle (0, 1) (by simp [Prod.norm_def])
  fin_cases a <;> fin_cases b <;> dsimp [germMatC]
  · exact h10.1
  · exact h01.1
  · exact h10.2
  · exact h01.2

lemma germRealMat_zero {g : ℂ × ℂ → ℂ × ℂ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hderiv0 : ∀ u v : ℝ,
      let w := matApp A (u, v)
      fderiv ℂ g (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) :
    germRealMat g (0, 0) = A := by
  have h10 := hderiv0 1 0
  have h01 := hderiv0 0 1
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at h10 h01
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [germRealMat, germMatC, h10, h01, matApp]

private lemma germMatC_slice_diff {g : ℂ × ℂ → ℂ × ℂ} {r : ℝ}
    (hdiff : DifferentiableOn ℂ g { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 })
    (a b : Fin 2) {u : ℝ × ℝ} (hu : norm2 u = 1) :
    DifferentiableOn ℂ (fun z : ℂ => germMatC g (z * (u.1 : ℂ), z * (u.2 : ℂ)) a b) (ball 0 r) := by
  refine (differentiableOn_germMatC_entry hdiff a b).comp
    ((differentiable_id.mul_const (u.1 : ℂ)).prodMk (differentiable_id.mul_const (u.2 : ℂ))).differentiableOn ?_
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  show ‖z * (u.1 : ℂ)‖ ^ 2 + ‖z * (u.2 : ℂ)‖ ^ 2 < r ^ 2
  have husq : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hu
    rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at h1
    exact h1
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show ‖z‖ ^ 2 * u.1 ^ 2 + ‖z‖ ^ 2 * u.2 ^ 2 = ‖z‖ ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
    husq, mul_one]
  exact pow_lt_pow_left₀ hz (norm_nonneg z) (by norm_num)

private lemma germMatC_slice_deriv_zero {g : ℂ × ℂ → ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ g { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 })
    (a b : Fin 2) (u : ℝ × ℝ) :
    deriv (fun z : ℂ => germMatC g (z * (u.1 : ℂ), z * (u.2 : ℂ)) a b) 0 =
      fderiv ℂ (fun ζ : ℂ × ℂ => germMatC g ζ a b) (0, 0) ((u.1 : ℂ), (u.2 : ℂ)) := by
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 } := by
    show ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < r ^ 2; simp [sq_pos_of_pos hr]
  have hdf : HasFDerivAt (fun ζ : ℂ × ℂ => germMatC g ζ a b)
      (fderiv ℂ (fun ζ : ℂ × ℂ => germMatC g ζ a b) (0, 0)) (0, 0) :=
    ((differentiableOn_germMatC_entry hdiff a b).differentiableAt
      ((isOpen_eucBallC r).mem_nhds h0)).hasFDerivAt
  have hlin : HasDerivAt (fun z : ℂ => (z * (u.1 : ℂ), z * (u.2 : ℂ))) ((u.1 : ℂ), (u.2 : ℂ)) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => z * (u.1 : ℂ)) (u.1 : ℂ) 0 := by
      simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const (u.1 : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => z * (u.2 : ℂ)) (u.2 : ℂ) 0 := by
      simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const (u.2 : ℂ)
    exact h1.prodMk h2
  have h0eq : ((0 : ℂ) * (u.1 : ℂ), (0 : ℂ) * (u.2 : ℂ)) = ((0 : ℂ), (0 : ℂ)) := by simp
  have hcomp := (h0eq.symm ▸ hdf).comp_hasDerivAt 0 hlin
  simpa only [Function.comp_def, h0eq] using hcomp.deriv

/-- **Cauchy Taylor bounds for one-step holomorphic germs on `U_r` (`r = B⁻¹`):**
for `norm2 p ≤ B⁻¹ / 4`, gives `O(B²)` linear bound on `germRealD2`, `O(B² |p|)` Jacobian Lipschitz
bound, `O(B³ |p|²)` quadratic Jacobian remainder, and `O(B² |p|²)` quadratic map remainder. -/
theorem germ_taylor_bounds {g : ℂ × ℂ → ℂ × ℂ} {A : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ}
    (hB : 2 ≤ B)
    (hdiff : DifferentiableOn ℂ g { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (B⁻¹) ^ 2 })
    (hg0 : g (0, 0) = (0, 0))
    (hfd : ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (B⁻¹) ^ 2 → ‖fderiv ℂ g ζ‖ ≤ B)
    (hderiv0 : ∀ u v : ℝ,
      let w := matApp A (u, v)
      fderiv ℂ g (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) :
    (∀ u : ℝ × ℝ, eucOpNorm (germRealD2 g u) ≤ 16 * B ^ 2 * norm2 u) ∧
    (∀ p : ℝ × ℝ, norm2 p ≤ B⁻¹ / 4 →
      eucOpNorm (germRealMat g p - A) ≤ 16 * B ^ 2 * norm2 p ∧
      eucOpNorm (germRealMat g p - A - germRealD2 g p) ≤ 64 * B ^ 3 * norm2 p ^ 2 ∧
      norm2 (germRealVal g p - matApp A p) ≤ 16 * B ^ 2 * norm2 p ^ 2) := by
  have hB_pos : 0 < B := by linarith
  have hr_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
  have hA0 : germRealMat g (0, 0) = A := germRealMat_zero hderiv0
  have hentry_unit : ∀ (a b : Fin 2) (u : ℝ × ℝ), norm2 u = 1 →
      |germRealD2 g u a b| ≤ 4 * B ^ 2 ∧
      ∀ s : ℝ, |s| ≤ B⁻¹ / 4 →
        |(germRealMat g (s • u) - A) a b| ≤ 4 * B ^ 2 * |s| ∧
        |(germRealMat g (s • u) - A - germRealD2 g (s • u)) a b| ≤ 16 * B ^ 3 * s ^ 2 := by
    intro a b u hu
    let ψ : ℂ → ℂ := fun z => germMatC g (z * (u.1 : ℂ), z * (u.2 : ℂ)) a b
    have hψ_diff : DifferentiableOn ℂ ψ (ball 0 B⁻¹) := germMatC_slice_diff hdiff a b hu
    have hψ_bdd : ∀ z ∈ closedBall (0 : ℂ) (B⁻¹ / 2), ‖ψ z‖ ≤ B := fun z hz => by
      have hz_lt : ‖z‖ < B⁻¹ := by rw [mem_closedBall, dist_zero_right] at hz; linarith
      have husq : u.1 ^ 2 + u.2 ^ 2 = 1 := by
        have h1 := congrArg (· ^ 2) hu
        rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at h1; exact h1
      refine norm_germMatC_entry_le (hfd _ ?_) a b
      show ‖z * (u.1 : ℂ)‖ ^ 2 + ‖z * (u.2 : ℂ)‖ ^ 2 < (B⁻¹) ^ 2
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [show ‖z‖ ^ 2 * u.1 ^ 2 + ‖z‖ ^ 2 * u.2 ^ 2 = ‖z‖ ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
        husq, mul_one]
      exact pow_lt_pow_left₀ hz_lt (norm_nonneg z) (by norm_num)
    have hψ_d0 : deriv ψ 0 = fderiv ℂ (fun ζ => germMatC g ζ a b) (0, 0) ((u.1 : ℂ), (u.2 : ℂ)) :=
      germMatC_slice_deriv_zero hr_pos hdiff a b u
    have hψ_d0_bd : ‖deriv ψ 0‖ ≤ 4 * B ^ 2 := by
      have h1 := norm_iteratedDslope_le_of_closedBall isOpen_ball (by linarith : 0 < B⁻¹ / 2)
        (closedBall_subset_ball (by linarith)) hψ_diff hψ_bdd 1 0
        (mem_closedBall_self (by positivity))
      have h10 : iteratedDslope ψ 1 0 = deriv ψ 0 := by simp [iteratedDslope, dslope_same]
      rw [h10, pow_one] at h1
      have hcalc : 2 / (B⁻¹ / 2) * B = 4 * B ^ 2 := by field_simp [hB_pos.ne']; ring
      rwa [hcalc] at h1
    refine ⟨?_, fun s hs => ?_⟩
    · change |(fderiv ℂ (fun ζ => germMatC g ζ a b) (0, 0) ((u.1 : ℂ), (u.2 : ℂ))).re| ≤ 4 * B ^ 2
      rw [← hψ_d0]
      exact (Complex.abs_re_le_norm _).trans hψ_d0_bd
    · have hs_cb : (s : ℂ) ∈ closedBall (0 : ℂ) (B⁻¹ / 2) := by
        rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
      have hψ_s : (ψ (s : ℂ)).re = germRealMat g (s • u) a b := by
        simp [ψ, germRealMat, Complex.ofReal_mul]
      have hψ_0 : (ψ 0).re = A a b := by
        have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M a b) hA0
        simpa [ψ, germRealMat] using h0
      have hrem0 := norm_taylorRemZero_le_of_closedBall isOpen_ball (by linarith : 0 < B⁻¹ / 2)
        (closedBall_subset_ball (by linarith)) hψ_diff hψ_bdd 0 hs_cb
      have hrem1 := norm_taylorRemZero_le_of_closedBall isOpen_ball (by linarith : 0 < B⁻¹ / 2)
        (closedBall_subset_ball (by linarith)) hψ_diff hψ_bdd 1 hs_cb
      have h0eq : taylorRemZero ψ 0 (s : ℂ) = ψ (s : ℂ) - ψ 0 := by
        simp [taylorRemZero, taylorPolyZero, iteratedDslope]
      have h1eq : taylorRemZero ψ 1 (s : ℂ) = ψ (s : ℂ) - ψ 0 - (s : ℂ) * deriv ψ 0 := by
        simp only [taylorRemZero, taylorPolyZero, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, pow_zero, mul_one, pow_one, iteratedDslope, dslope_same]
        ring
      constructor
      · have hre : ((germRealMat g (s • u) - A) a b) = (taylorRemZero ψ 0 (s : ℂ)).re := by
          rw [h0eq, Complex.sub_re, hψ_s, hψ_0]; rfl
        rw [hre]
        refine (Complex.abs_re_le_norm _).trans (hrem0.trans ?_)
        rw [zero_add, pow_one, pow_one, Complex.norm_real, Real.norm_eq_abs]
        have hcalc : B * (2 / (B⁻¹ / 2)) * |s| = 4 * B ^ 2 * |s| := by field_simp [hB_pos.ne']; ring
        linarith
      · have hre : ((germRealMat g (s • u) - A - germRealD2 g (s • u)) a b) =
            (taylorRemZero ψ 1 (s : ℂ)).re := by
          rw [h1eq, Complex.sub_re, Complex.sub_re, hψ_s, hψ_0, Complex.re_ofReal_mul, hψ_d0]
          have hsm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M a b) (germRealD2_smul g s u)
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, germRealD2,
            Matrix.of_apply] at hsm ⊢
          linarith
        rw [hre]
        refine (Complex.abs_re_le_norm _).trans (hrem1.trans ?_)
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hcalc : B * (2 / (B⁻¹ / 2)) ^ 2 * s ^ 2 = 16 * B ^ 3 * s ^ 2 := by
          field_simp [hB_pos.ne']; ring
        linarith
  have hD2_bd : ∀ u : ℝ × ℝ, eucOpNorm (germRealD2 g u) ≤ 16 * B ^ 2 * norm2 u := by
    intro u
    by_cases hu0 : norm2 u = 0
    · have hu_eq : u = (0, 0) := by
        have hsq : u.1 ^ 2 + u.2 ^ 2 = 0 := by
          have := congrArg (· ^ 2) hu0
          rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity), zero_pow (by norm_num)] at this
          exact this
        ext <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      subst hu_eq
      rw [germRealD2_zero, eucOpNorm_zero, hu0, mul_zero]
    · have hpos : 0 < norm2 u := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hu0)
      let e : ℝ × ℝ := (norm2 u)⁻¹ • u
      have he : norm2 e = 1 := by
        dsimp [e]; rw [norm2_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hu_eq : u = norm2 u • e := by
        dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have h1 : eucOpNorm (germRealD2 g e) ≤ 16 * B ^ 2 := by
        refine (eucOpNorm_le_sum_abs_entries _).trans ?_
        have h00 := (hentry_unit 0 0 e he).1
        have h01 := (hentry_unit 0 1 e he).1
        have h10 := (hentry_unit 1 0 e he).1
        have h11 := (hentry_unit 1 1 e he).1
        linarith
      calc eucOpNorm (germRealD2 g u)
          = eucOpNorm (germRealD2 g (norm2 u • e)) := by rw [← hu_eq]
        _ = eucOpNorm (norm2 u • germRealD2 g e) := by rw [germRealD2_smul]
        _ = |norm2 u| * eucOpNorm (germRealD2 g e) := eucOpNorm_smul _ _
        _ = norm2 u * eucOpNorm (germRealD2 g e) := by rw [abs_of_pos hpos]
        _ ≤ norm2 u * (16 * B ^ 2) := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = 16 * B ^ 2 * norm2 u := by ring
  refine ⟨hD2_bd, fun p hp => ?_⟩
  by_cases hp0 : norm2 p = 0
  · have hp_eq : p = (0, 0) := by
      have hsq : p.1 ^ 2 + p.2 ^ 2 = 0 := by
        have := congrArg (· ^ 2) hp0
        rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity), zero_pow (by norm_num)] at this
        exact this
      ext <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    subst hp_eq
    have hV0 : germRealVal g (0, 0) = (0, 0) := by simp [germRealVal, hg0]
    have hM0 : matApp A (0, 0) = (0, 0) := by simp [matApp]
    simp only [hA0, sub_self, germRealD2_zero, hV0, hM0, hp0, mul_zero,
      zero_pow (by norm_num : 2 ≠ 0), eucOpNorm_zero]
    exact ⟨le_rfl, le_rfl, by simp [norm2, normSq2]⟩
  · have hpos : 0 < norm2 p := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hp0)
    let e : ℝ × ℝ := (norm2 p)⁻¹ • p
    have he : norm2 e = 1 := by
      dsimp [e]; rw [norm2_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hp_eq : p = norm2 p • e := by
      dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hlip : ∀ s : ℝ, |s| ≤ B⁻¹ / 4 →
        eucOpNorm (germRealMat g (s • e) - A) ≤ 16 * B ^ 2 * |s| ∧
        eucOpNorm (germRealMat g (s • e) - A - germRealD2 g (s • e)) ≤ 64 * B ^ 3 * s ^ 2 :=
      fun s hs => by
        refine ⟨(eucOpNorm_le_sum_abs_entries _).trans ?_, (eucOpNorm_le_sum_abs_entries _).trans ?_⟩
        · have h00 := ((hentry_unit 0 0 e he).2 s hs).1
          have h01 := ((hentry_unit 0 1 e he).2 s hs).1
          have h10 := ((hentry_unit 1 0 e he).2 s hs).1
          have h11 := ((hentry_unit 1 1 e he).2 s hs).1
          linarith
        · have h00 := ((hentry_unit 0 0 e he).2 s hs).2
          have h01 := ((hentry_unit 0 1 e he).2 s hs).2
          have h10 := ((hentry_unit 1 0 e he).2 s hs).2
          have h11 := ((hentry_unit 1 1 e he).2 s hs).2
          linarith
    have hlip_p := hlip (norm2 p) (by rw [abs_of_pos hpos]; exact hp)
    rw [abs_of_pos hpos, ← hp_eq] at hlip_p
    refine ⟨hlip_p.1, hlip_p.2, ?_⟩
    -- Integrate `s ↦ germRealVal g (s • p) - matApp A (s • p)` on `[0, 1]` via real MVT
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s =>
      !₂[(germRealVal g (s • p) - matApp A (s • p)).1,
         (germRealVal g (s • p) - matApp A (s • p)).2]
    have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ
          !₂[(matApp (germRealMat g (s • p) - A) p).1,
             (matApp (germRealMat g (s • p) - A) p).2]
          (Icc 0 1) s := fun s hs => by
      have hsp_in : ‖((s * p.1 : ℝ) : ℂ)‖ ^ 2 + ‖((s * p.2 : ℝ) : ℂ)‖ ^ 2 < (B⁻¹) ^ 2 := by
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hsq : p.1 ^ 2 + p.2 ^ 2 = norm2 p ^ 2 := by
          rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)]; rfl
        have hs1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        rw [show (s * p.1) ^ 2 + (s * p.2) ^ 2 = s ^ 2 * norm2 p ^ 2 by rw [← hsq]; ring]
        calc s ^ 2 * norm2 p ^ 2 ≤ 1 * (B⁻¹ / 4) ^ 2 :=
              mul_le_mul hs1 (pow_le_pow_left₀ hpos.le hp 2) (sq_nonneg _) zero_le_one
          _ < (B⁻¹) ^ 2 := by nlinarith [sq_pos_of_pos hr_pos]
      have hdg : HasFDerivAt g (fderiv ℂ g (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ)))
          (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ)) :=
        (hdiff.differentiableAt ((isOpen_eucBallC B⁻¹).mem_nhds hsp_in)).hasFDerivAt
      have hray : HasDerivAt (fun t : ℝ => (((t * p.1 : ℝ) : ℂ), ((t * p.2 : ℝ) : ℂ)))
          ((p.1 : ℂ), (p.2 : ℂ)) s := by
        have h1 : HasDerivAt (fun t : ℝ => ((t * p.1 : ℝ) : ℂ)) (p.1 : ℂ) s := by
          have := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
            (by simpa only [one_mul] using (hasDerivAt_id' s).mul_const p.1)
          simpa only [Function.comp_def, Complex.ofRealCLM_apply] using this
        have h2 : HasDerivAt (fun t : ℝ => ((t * p.2 : ℝ) : ℂ)) (p.2 : ℂ) s := by
          have := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
            (by simpa only [one_mul] using (hasDerivAt_id' s).mul_const p.2)
          simpa only [Function.comp_def, Complex.ofRealCLM_apply] using this
        exact h1.prodMk h2
      have hcomp := (hdg.restrictScalars ℝ).comp_hasDerivAt s hray
      have hlin : ((p.1 : ℂ), (p.2 : ℂ)) = (p.1 : ℂ) • ((1 : ℂ), (0 : ℂ)) +
          (p.2 : ℂ) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      have hval1 : (fderiv ℂ g (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ)) ((p.1 : ℂ), (p.2 : ℂ))).1.re =
          (matApp (germRealMat g (s • p)) p).1 := by
        rw [hlin, map_add, map_smul, map_smul]
        simp [germRealMat, germMatC, matApp, Prod.smul_fst]; ring
      have hval2 : (fderiv ℂ g (((s * p.1 : ℝ) : ℂ), ((s * p.2 : ℝ) : ℂ)) ((p.1 : ℂ), (p.2 : ℂ))).2.re =
          (matApp (germRealMat g (s • p)) p).2 := by
        rw [hlin, map_add, map_smul, map_smul]
        simp [germRealMat, germMatC, matApp, Prod.smul_snd]; ring
      have hre1 : HasDerivAt (fun t : ℝ => (germRealVal g (t • p) - matApp A (t • p)).1)
          (matApp (germRealMat g (s • p) - A) p).1 s := by
        have hg1 : HasDerivAt (fun t : ℝ => (g (((t * p.1 : ℝ) : ℂ), ((t * p.2 : ℝ) : ℂ))).1.re)
            (matApp (germRealMat g (s • p)) p).1 s := by
          rw [← hval1]
          exact (Complex.reCLM.hasFDerivAt.comp _ (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).comp_hasDerivAt
            s hcomp
        have ha1 : HasDerivAt (fun t : ℝ => (matApp A (t • p)).1) (matApp A p).1 s := by
          have : (fun t : ℝ => (matApp A (t • p)).1) = fun t => t * (matApp A p).1 := by
            funext t; dsimp [matApp]; ring
          rw [this]; simpa only [one_mul] using (hasDerivAt_id' s).mul_const (matApp A p).1
        have hsub : HasDerivAt (fun t : ℝ => (g (((t * p.1 : ℝ) : ℂ), ((t * p.2 : ℝ) : ℂ))).1.re -
              (matApp A (t • p)).1)
            ((matApp (germRealMat g (s • p)) p).1 - (matApp A p).1) s := hg1.sub ha1
        have hfeq : (fun t : ℝ => (germRealVal g (t • p) - matApp A (t • p)).1) =
            fun t : ℝ => (g (((t * p.1 : ℝ) : ℂ), ((t * p.2 : ℝ) : ℂ))).1.re - (matApp A (t • p)).1 := by
          funext t; rfl
        have hdeq : (matApp (germRealMat g (s • p) - A) p).1 =
            (matApp (germRealMat g (s • p)) p).1 - (matApp A p).1 := by
          dsimp [matApp, Matrix.sub_apply]; ring
        rw [hfeq, hdeq]; exact hsub
      have hre2 : HasDerivAt (fun t : ℝ => (germRealVal g (t • p) - matApp A (t • p)).2)
          (matApp (germRealMat g (s • p) - A) p).2 s := by
        have hg2 : HasDerivAt (fun t : ℝ => (g (((t * p.1 : ℝ) : ℂ), ((t * p.2 : ℝ) : ℂ))).2.re)
            (matApp (germRealMat g (s • p)) p).2 s := by
          rw [← hval2]
          exact (Complex.reCLM.hasFDerivAt.comp _ (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt).comp_hasDerivAt
            s hcomp
        have ha2 : HasDerivAt (fun t : ℝ => (matApp A (t • p)).2) (matApp A p).2 s := by
          have : (fun t : ℝ => (matApp A (t • p)).2) = fun t => t * (matApp A p).2 := by
            funext t; dsimp [matApp]; ring
          rw [this]; simpa only [one_mul] using (hasDerivAt_id' s).mul_const (matApp A p).2
        have hsub : HasDerivAt (fun t : ℝ => (g (((t * p.1 : ℝ) : ℂ), ((t * p.2 : ℝ) : ℂ))).2.re -
              (matApp A (t • p)).2)
            ((matApp (germRealMat g (s • p)) p).2 - (matApp A p).2) s := hg2.sub ha2
        have hfeq : (fun t : ℝ => (germRealVal g (t • p) - matApp A (t • p)).2) =
            fun t : ℝ => (g (((t * p.1 : ℝ) : ℂ), ((t * p.2 : ℝ) : ℂ))).2.re - (matApp A (t • p)).2 := by
          funext t; rfl
        have hdeq : (matApp (germRealMat g (s • p) - A) p).2 =
            (matApp (germRealMat g (s • p)) p).2 - (matApp A p).2 := by
          dsimp [matApp, Matrix.sub_apply]; ring
        rw [hfeq, hdeq]; exact hsub
      have hpi : HasDerivAt (fun t : ℝ =>
          ![(germRealVal g (t • p) - matApp A (t • p)).1,
            (germRealVal g (t • p) - matApp A (t • p)).2])
          ![(matApp (germRealMat g (s • p) - A) p).1,
            (matApp (germRealMat g (s • p) - A) p).2] s := by
        rw [hasDerivAt_pi]; intro j; fin_cases j
        · exact hre1
        · exact hre2
      exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
        s hpi).hasDerivWithinAt
    have hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(!₂[(matApp (germRealMat g (s • p) - A) p).1,
             (matApp (germRealMat g (s • p) - A) p).2] : EuclideanSpace ℝ (Fin 2))‖ ≤
          16 * B ^ 2 * norm2 p ^ 2 := fun s hs => by
      have hnorm : ‖(!₂[(matApp (germRealMat g (s • p) - A) p).1,
             (matApp (germRealMat g (s • p) - A) p).2] : EuclideanSpace ℝ (Fin 2))‖ =
          norm2 (matApp (germRealMat g (s • p) - A) p) := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, norm2, normSq2]
      rw [hnorm]
      have hsp_eq : s • p = (s * norm2 p) • e := by
        conv_lhs => rw [hp_eq]
        rw [smul_smul]
      have hs_le : |s * norm2 p| ≤ B⁻¹ / 4 := by
        rw [abs_of_nonneg (mul_nonneg hs.1 hpos.le)]
        calc s * norm2 p ≤ 1 * norm2 p := mul_le_mul_of_nonneg_right hs.2 hpos.le
          _ = norm2 p := one_mul _
          _ ≤ B⁻¹ / 4 := hp
      have hmat := (hlip (s * norm2 p) hs_le).1
      rw [← hsp_eq, abs_of_nonneg (mul_nonneg hs.1 hpos.le)] at hmat
      calc norm2 (matApp (germRealMat g (s • p) - A) p)
          ≤ eucOpNorm (germRealMat g (s • p) - A) * norm2 p := norm2_matApp_le_eucOpNorm _ _
        _ ≤ (16 * B ^ 2 * (s * norm2 p)) * norm2 p := mul_le_mul_of_nonneg_right hmat hpos.le
        _ ≤ (16 * B ^ 2 * (1 * norm2 p)) * norm2 p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 hpos.le) (by positivity))
              hpos.le
        _ = 16 * B ^ 2 * norm2 p ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hφ0 : φ 0 = 0 := by
      ext j; fin_cases j <;> simp [φ, germRealVal, hg0, matApp]
    have hφ1 : ‖φ 1‖ = norm2 (germRealVal g p - matApp A p) := by
      rw [EuclideanSpace.norm_eq]; simp [φ, Fin.sum_univ_two, norm2, normSq2]
    rw [hφ0, sub_zero, hφ1, sub_zero, norm_one, mul_one] at hmvt
    exact hmvt

end

end SmallParameterStandardMap.R22.Step4a
