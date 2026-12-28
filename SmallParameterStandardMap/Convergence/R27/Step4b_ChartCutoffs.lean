module

public import SmallParameterStandardMap.Convergence.R27.Step3_Elimination
public import SmallParameterStandardMap.Convergence.R27.Step4a_HolomorphicMontel
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# R27 Step 4b (`R25` Part 2a Charts & Cutoffs): Abstract Chart System & Dyadic Cutoff Restrictions
Formalizes `R25ChartSystem R α` (`R25` L19–42), `matrixOfFrameR`, `F_val_lip_of_cutoff`, and
`exists_dyadic_cutoff_pieces` (`R25` L95–100), without importing `SmallParameterStandardMap.Defs`.
-/

namespace SmallParameterStandardMap.R27.Step4

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3

/-! ## 1. Elementary `2 × 2` real frame algebra -/

/-- Ordinary `2 × 2` determinant `u.1 * v.2 - u.2 * v.1` on `ℝ × ℝ`. -/
def det2R (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Action of a `2 × 2` real matrix on `ℝ × ℝ`. -/
def matAppR (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

/-- Explicit `2 × 2` matrix sending `D ↦ v_D` and `Y ↦ v_Y` when `det2R D Y ≠ 0` (`R25` L120). -/
noncomputable def matrixOfFrameR (D Y v_D v_Y : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := det2R D Y
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (v_D.1 * Y.2 - v_Y.1 * D.2) / d else (-v_D.1 * Y.1 + v_Y.1 * D.1) / d)
    else (if j = 0 then (v_D.2 * Y.2 - v_Y.2 * D.2) / d else (-v_D.2 * Y.1 + v_Y.2 * D.1) / d)

lemma matrixOfFrameR_app_left {D Y v_D v_Y : ℝ × ℝ} (hd : det2R D Y ≠ 0) :
    matAppR (matrixOfFrameR D Y v_D v_Y) D = v_D := by
  ext <;> simp only [matrixOfFrameR, matAppR, Matrix.of_apply, one_ne_zero, ↓reduceIte]
  · have h : (v_D.1 * Y.2 - v_Y.1 * D.2) / det2R D Y * D.1 +
        (-v_D.1 * Y.1 + v_Y.1 * D.1) / det2R D Y * D.2 = v_D.1 * (det2R D Y / det2R D Y) := by
      unfold det2R; ring
    rw [h, div_self hd, mul_one]
  · have h : (v_D.2 * Y.2 - v_Y.2 * D.2) / det2R D Y * D.1 +
        (-v_D.2 * Y.1 + v_Y.2 * D.1) / det2R D Y * D.2 = v_D.2 * (det2R D Y / det2R D Y) := by
      unfold det2R; ring
    rw [h, div_self hd, mul_one]

lemma matrixOfFrameR_app_right {D Y v_D v_Y : ℝ × ℝ} (hd : det2R D Y ≠ 0) :
    matAppR (matrixOfFrameR D Y v_D v_Y) Y = v_Y := by
  ext <;> simp only [matrixOfFrameR, matAppR, Matrix.of_apply, one_ne_zero, ↓reduceIte]
  · have h : (v_D.1 * Y.2 - v_Y.1 * D.2) / det2R D Y * Y.1 +
        (-v_D.1 * Y.1 + v_Y.1 * D.1) / det2R D Y * Y.2 = v_Y.1 * (det2R D Y / det2R D Y) := by
      unfold det2R; ring
    rw [h, div_self hd, mul_one]
  · have h : (v_D.2 * Y.2 - v_Y.2 * D.2) / det2R D Y * Y.1 +
        (-v_D.2 * Y.1 + v_Y.2 * D.1) / det2R D Y * Y.2 = v_Y.2 * (det2R D Y / det2R D Y) := by
      unfold det2R; ring
    rw [h, div_self hd, mul_one]

lemma analyticOnNhd_matrixOfFrameR {U : Set ℝ} {D Y v_D v_Y : ℝ → ℝ × ℝ}
    (hD : AnalyticOnNhd ℝ D U) (hY : AnalyticOnNhd ℝ Y U)
    (hvD : AnalyticOnNhd ℝ v_D U) (hvY : AnalyticOnNhd ℝ v_Y U)
    (hd : ∀ x ∈ U, det2R (D x) (Y x) ≠ 0) :
    ∀ i j : Fin 2, AnalyticOnNhd ℝ (fun x => matrixOfFrameR (D x) (Y x) (v_D x) (v_Y x) i j) U := by
  have hf1 : ∀ {g : ℝ → ℝ × ℝ}, AnalyticOnNhd ℝ g U → AnalyticOnNhd ℝ (fun x => (g x).1) U :=
    fun hg x hx => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hg x hx)
  have hf2 : ∀ {g : ℝ → ℝ × ℝ}, AnalyticOnNhd ℝ g U → AnalyticOnNhd ℝ (fun x => (g x).2) U :=
    fun hg x hx => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (hg x hx)
  have hdet : AnalyticOnNhd ℝ (fun x => det2R (D x) (Y x)) U :=
    fun x hx => ((hf1 hD x hx).mul (hf2 hY x hx)).sub ((hf2 hD x hx).mul (hf1 hY x hx))
  intro i j x hx; fin_cases i <;> fin_cases j <;>
    simp only [matrixOfFrameR, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
      div_eq_mul_inv]
  · exact (((hf1 hvD x hx).mul (hf2 hY x hx)).sub ((hf1 hvY x hx).mul (hf2 hD x hx))).mul
      ((hdet x hx).inv (hd x hx))
  · exact (((hf1 hvD x hx).neg.mul (hf1 hY x hx)).add ((hf1 hvY x hx).mul (hf1 hD x hx))).mul
      ((hdet x hx).inv (hd x hx))
  · exact (((hf2 hvD x hx).mul (hf2 hY x hx)).sub ((hf2 hvY x hx).mul (hf2 hD x hx))).mul
      ((hdet x hx).inv (hd x hx))
  · exact (((hf2 hvD x hx).neg.mul (hf1 hY x hx)).add ((hf2 hvY x hx).mul (hf1 hD x hx))).mul
      ((hdet x hx).inv (hd x hx))

/-! ## 2. Abstract `R25` chart, cutoff, secant, and rigidity system -/

/-- Abstract Borel chart system for `R25` (`R25` Statement L19–42) on a mark space `α` over
`[-R, R]`. The five complex analytic components `(Γ₁, Γ₂, D₁, D₂, G)` are packed into
`Φ_C : α → ℂ → (Fin 5 → ℂ)` on `openComplexBox R (r_chart (chartIdx u))`, while the 7-component
real jet `(k_U, Γ_U(0), Γ_U'(0), Γ_U''(0))` is represented by `jet : α → (Fin 7 → ℝ)`. -/
structure R25ChartSystem (R : ℝ) (α : Type*) [MeasurableSpace α] where
  GoodMark : Set α
  meas_goodMark : MeasurableSet GoodMark
  GoodEval : Set (α × ℝ)
  meas_goodEval : MeasurableSet GoodEval
  ae_goodEval : ∀ u ∈ GoodMark, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc (-R) R → (u, x) ∈ GoodEval
  chartIdx : α → ℕ
  meas_chartIdx : Measurable chartIdx
  k_scale : α → ℝ
  meas_k_scale : Measurable k_scale
  k_scale_pos : ∀ u ∈ GoodMark, 0 < k_scale u
  jet : α → (Fin 7 → ℝ)
  meas_jet : Measurable jet
  r_chart : ℕ → ℝ
  r_chart_pos : ∀ k, 0 < r_chart k
  L_chart : ℕ → ℝ
  L_chart_nonneg : ∀ k, 0 ≤ L_chart k
  Φ_C : α → ℂ → (Fin 5 → ℂ)
  meas_Φ_C_eval : ∀ w : ℂ, Measurable (fun u : α => Φ_C u w)
  meas_Φ_C_Icc : Measurable (fun p : α × ℝ =>
    if p.1 ∈ GoodMark ∧ p.2 ∈ Icc (-R) R then Φ_C p.1 (p.2 : ℂ) else 0)
  meas_deriv_Φ_C_Icc : Measurable (fun p : α × ℝ =>
    if p.1 ∈ GoodMark ∧ p.2 ∈ Icc (-R) R then deriv (Φ_C p.1) (p.2 : ℂ) else 0)
  meas_deriv2_Φ_C_Icc : Measurable (fun p : α × ℝ =>
    if p.1 ∈ GoodMark ∧ p.2 ∈ Icc (-R) R then deriv (deriv (Φ_C p.1)) (p.2 : ℂ) else 0)
  Φ_holo : ∀ u ∈ GoodMark, DifferentiableOn ℂ (Φ_C u) (openComplexBox R (r_chart (chartIdx u)))
  Φ_real : ∀ u ∈ GoodMark, ∀ x ∈ Ioo (-R - r_chart (chartIdx u)) (R + r_chart (chartIdx u)),
    ∀ m : Fin 5, (Φ_C u (x : ℂ) m).im = 0
  Φ_bound : ∀ u ∈ GoodMark, ∀ w ∈ openComplexBox R (r_chart (chartIdx u)),
    ‖Φ_C u w‖ ≤ L_chart (chartIdx u)
  jet_eq : ∀ u ∈ GoodMark, jet u 0 = k_scale u ∧
    jet u 1 = (Φ_C u 0 0).re ∧ jet u 2 = (Φ_C u 0 1).re ∧
    jet u 3 = (deriv (Φ_C u) 0 0).re ∧ jet u 4 = (deriv (Φ_C u) 0 1).re ∧
    jet u 5 = (deriv (deriv (Φ_C u)) 0 0).re ∧ jet u 6 = (deriv (deriv (Φ_C u)) 0 1).re
  frame_det_ne : ∀ u ∈ GoodMark, ∀ x ∈ Icc (-R) R,
    det2R ((Φ_C u (x : ℂ) 2).re, (Φ_C u (x : ℂ) 3).re)
      ((deriv (Φ_C u) (x : ℂ) 0).re, (deriv (Φ_C u) (x : ℂ) 1).re) ≠ 0
  Φ_lip : ∀ u ∈ GoodMark, ∀ u' ∈ GoodMark, chartIdx u' = chartIdx u →
    ∀ w ∈ openComplexBox R (r_chart (chartIdx u)),
      ‖Φ_C u' w - Φ_C u w‖ ≤ L_chart (chartIdx u) * ‖jet u' - jet u‖
  c_coeff : α → ℝ → ℝ
  meas_c_coeff : Measurable (fun p : α × ℝ => c_coeff p.1 p.2)
  m_cut : α → ℝ → ℕ
  meas_m_cut : Measurable (fun p : α × ℝ => m_cut p.1 p.2)
  L_past : ℕ → ℕ → ℝ
  L_past_nonneg : ∀ k M, 0 ≤ L_past k M
  c_lip : ∀ {u u' : α} {x x' : ℝ} {k M : ℕ},
    u ∈ GoodMark → u' ∈ GoodMark → (u, x) ∈ GoodEval → (u', x') ∈ GoodEval →
    x ∈ Icc (-R) R → x' ∈ Icc (-R) R → chartIdx u = k → chartIdx u' = k →
    m_cut u x ≤ M → m_cut u' x' ≤ M →
    |c_coeff u' x' - c_coeff u x| ≤ L_past k M * (‖jet u' - jet u‖ + |x' - x|)
  W_form : α → ℝ → ((ℝ × ℝ) × ℝ →ₗ[ℝ] ℝ)
  meas_W_form : ∀ (v : ℝ × ℝ) (a : ℝ), Measurable (fun p : α × ℝ => W_form p.1 p.2 (v, a))
  secant_test : ∀ {u : α} {x : ℝ} {k M : ℕ},
    u ∈ GoodMark → (u, x) ∈ GoodEval → x ∈ Icc (-R) R → chartIdx u = k → m_cut u x ≤ M →
    ∀ (u_seq : ℕ → α) (x_seq ρ_seq : ℕ → ℝ) (V : ℝ × ℝ) (a K_lip : ℝ),
      (∀ n, u_seq n ∈ GoodMark ∧ (u_seq n, x_seq n) ∈ GoodEval ∧ x_seq n ∈ Icc (-R) R ∧
        ρ_seq n ≠ 0 ∧ chartIdx (u_seq n) = k ∧ m_cut (u_seq n) (x_seq n) ≤ M ∧
        ‖jet (u_seq n) - jet u‖ + |x_seq n - x| ≤ K_lip * |ρ_seq n|) →
      Tendsto ρ_seq atTop (𝓝 0) →
      Tendsto (fun n => (ρ_seq n)⁻¹ •
        (((Φ_C (u_seq n) (x_seq n : ℂ) 0).re, (Φ_C (u_seq n) (x_seq n : ℂ) 1).re) -
          ((Φ_C u (x : ℂ) 0).re, (Φ_C u (x : ℂ) 1).re))) atTop (𝓝 V) →
      Tendsto (fun n => (k_scale (u_seq n) - k_scale u) / (k_scale u * ρ_seq n)) atTop (𝓝 a) →
      Tendsto (fun n => det2R (((Φ_C u (x : ℂ) 2).re, (Φ_C u (x : ℂ) 3).re) +
          c_coeff u x • ((deriv (Φ_C u) (x : ℂ) 0).re, (deriv (Φ_C u) (x : ℂ) 1).re))
        (((Φ_C (u_seq n) (x_seq n : ℂ) 2).re, (Φ_C (u_seq n) (x_seq n : ℂ) 3).re) +
          c_coeff (u_seq n) (x_seq n) • ((deriv (Φ_C (u_seq n)) (x_seq n : ℂ) 0).re,
            (deriv (Φ_C (u_seq n)) (x_seq n : ℂ) 1).re)) / ρ_seq n) atTop (𝓝 (W_form u x (V, a)))
  rigidity_test : ∀ {u : α}, u ∈ GoodMark → ∀ {α₀ β₀ : ℝ}, α₀ < β₀ →
    Ioo α₀ β₀ ⊆ Ioo (-R - r_chart (chartIdx u) / 2) (R + r_chart (chartIdx u) / 2) →
    ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Ioo α₀ β₀ → (∀ x ∈ S, (u, x) ∈ GoodEval) →
      0 < volume S → ∀ (V : ℝ → ℝ × ℝ) (N : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ),
        AnalyticOnNhd ℝ V (Ioo α₀ β₀) → (∀ i j, AnalyticOnNhd ℝ (fun x => N x i j) (Ioo α₀ β₀)) →
        (∀ x ∈ S, W_form u x (V x, a) =
          det2R (((Φ_C u (x : ℂ) 2).re, (Φ_C u (x : ℂ) 3).re) +
              c_coeff u x • ((deriv (Φ_C u) (x : ℂ) 0).re, (deriv (Φ_C u) (x : ℂ) 1).re))
            (matAppR (N x) (((Φ_C u (x : ℂ) 2).re, (Φ_C u (x : ℂ) 3).re) +
              c_coeff u x • ((deriv (Φ_C u) (x : ℂ) 0).re, (deriv (Φ_C u) (x : ℂ) 1).re)))) →
        (∀ x ∈ Ioo α₀ β₀, V x = (0, 0)) ∧ a = 0

namespace R25ChartSystem

variable {R : ℝ} {α : Type*} [MeasurableSpace α] (C : R25ChartSystem R α)

/-- Borel-truncated real evaluations of `Φ_C`, `deriv Φ_C`, `deriv (deriv Φ_C)` on `GoodMark × [-R, R]`. -/
noncomputable def Φ_Icc (u : α) (x : ℝ) : Fin 5 → ℂ :=
  if u ∈ C.GoodMark ∧ x ∈ Icc (-R) R then C.Φ_C u (x : ℂ) else 0
noncomputable def deriv_Φ_Icc (u : α) (x : ℝ) : Fin 5 → ℂ :=
  if u ∈ C.GoodMark ∧ x ∈ Icc (-R) R then deriv (C.Φ_C u) (x : ℂ) else 0
noncomputable def deriv2_Φ_Icc (u : α) (x : ℝ) : Fin 5 → ℂ :=
  if u ∈ C.GoodMark ∧ x ∈ Icc (-R) R then deriv (deriv (C.Φ_C u)) (x : ℂ) else 0
noncomputable def Γ_R (u : α) (x : ℝ) : ℝ × ℝ := ((C.Φ_Icc u x 0).re, (C.Φ_Icc u x 1).re)
noncomputable def Y_R (u : α) (x : ℝ) : ℝ × ℝ := ((C.deriv_Φ_Icc u x 0).re, (C.deriv_Φ_Icc u x 1).re)
noncomputable def D_R (u : α) (x : ℝ) : ℝ × ℝ := ((C.Φ_Icc u x 2).re, (C.Φ_Icc u x 3).re)
noncomputable def G_R (u : α) (x : ℝ) : ℝ := (C.Φ_Icc u x 4).re
noncomputable def D'_R (u : α) (x : ℝ) : ℝ × ℝ := ((C.deriv_Φ_Icc u x 2).re, (C.deriv_Φ_Icc u x 3).re)
noncomputable def G'_R (u : α) (x : ℝ) : ℝ := (C.deriv_Φ_Icc u x 4).re
noncomputable def Y'_R (u : α) (x : ℝ) : ℝ × ℝ := ((C.deriv2_Φ_Icc u x 0).re, (C.deriv2_Φ_Icc u x 1).re)
noncomputable def E_vec (u : α) (x : ℝ) : ℝ × ℝ := C.D_R u x + C.c_coeff u x • C.Y_R u x
noncomputable def F_val (u : α) (x : ℝ) : ℝ := C.c_coeff u x + C.G_R u x

lemma Γ_R_eq {u : α} {x : ℝ} (hu : u ∈ C.GoodMark) (hx : x ∈ Icc (-R) R) :
    C.Γ_R u x = ((C.Φ_C u (x : ℂ) 0).re, (C.Φ_C u (x : ℂ) 1).re) := by simp [Γ_R, Φ_Icc, hu, hx]
lemma Y_R_eq {u : α} {x : ℝ} (hu : u ∈ C.GoodMark) (hx : x ∈ Icc (-R) R) :
    C.Y_R u x = ((deriv (C.Φ_C u) (x : ℂ) 0).re, (deriv (C.Φ_C u) (x : ℂ) 1).re) := by
  simp [Y_R, deriv_Φ_Icc, hu, hx]
lemma D_R_eq {u : α} {x : ℝ} (hu : u ∈ C.GoodMark) (hx : x ∈ Icc (-R) R) :
    C.D_R u x = ((C.Φ_C u (x : ℂ) 2).re, (C.Φ_C u (x : ℂ) 3).re) := by simp [D_R, Φ_Icc, hu, hx]
lemma G_R_eq {u : α} {x : ℝ} (hu : u ∈ C.GoodMark) (hx : x ∈ Icc (-R) R) :
    C.G_R u x = (C.Φ_C u (x : ℂ) 4).re := by simp [G_R, Φ_Icc, hu, hx]
lemma D'_R_eq {u : α} {x : ℝ} (hu : u ∈ C.GoodMark) (hx : x ∈ Icc (-R) R) :
    C.D'_R u x = ((deriv (C.Φ_C u) (x : ℂ) 2).re, (deriv (C.Φ_C u) (x : ℂ) 3).re) := by
  simp [D'_R, deriv_Φ_Icc, hu, hx]
lemma G'_R_eq {u : α} {x : ℝ} (hu : u ∈ C.GoodMark) (hx : x ∈ Icc (-R) R) :
    C.G'_R u x = (deriv (C.Φ_C u) (x : ℂ) 4).re := by simp [G'_R, deriv_Φ_Icc, hu, hx]
lemma Y'_R_eq {u : α} {x : ℝ} (hu : u ∈ C.GoodMark) (hx : x ∈ Icc (-R) R) :
    C.Y'_R u x = ((deriv (deriv (C.Φ_C u)) (x : ℂ) 0).re, (deriv (deriv (C.Φ_C u)) (x : ℂ) 1).re) := by
  simp [Y'_R, deriv2_Φ_Icc, hu, hx]
lemma E_vec_eq {u : α} {x : ℝ} (hu : u ∈ C.GoodMark) (hx : x ∈ Icc (-R) R) :
    C.E_vec u x = ((C.Φ_C u (x : ℂ) 2).re, (C.Φ_C u (x : ℂ) 3).re) +
      C.c_coeff u x • ((deriv (C.Φ_C u) (x : ℂ) 0).re, (deriv (C.Φ_C u) (x : ℂ) 1).re) := by
  rw [E_vec, C.D_R_eq hu hx, C.Y_R_eq hu hx]

lemma measurable_G_R : Measurable (fun p : α × ℝ => C.G_R p.1 p.2) :=
  Complex.continuous_re.measurable.comp ((measurable_pi_apply 4).comp C.meas_Φ_C_Icc)
lemma measurable_G'_R : Measurable (fun p : α × ℝ => C.G'_R p.1 p.2) :=
  Complex.continuous_re.measurable.comp ((measurable_pi_apply 4).comp C.meas_deriv_Φ_C_Icc)
lemma measurable_D_R : Measurable (fun p : α × ℝ => C.D_R p.1 p.2) :=
  (Complex.continuous_re.measurable.comp ((measurable_pi_apply 2).comp C.meas_Φ_C_Icc)).prodMk
    (Complex.continuous_re.measurable.comp ((measurable_pi_apply 3).comp C.meas_Φ_C_Icc))
lemma measurable_Y_R : Measurable (fun p : α × ℝ => C.Y_R p.1 p.2) :=
  (Complex.continuous_re.measurable.comp ((measurable_pi_apply 0).comp C.meas_deriv_Φ_C_Icc)).prodMk
    (Complex.continuous_re.measurable.comp ((measurable_pi_apply 1).comp C.meas_deriv_Φ_C_Icc))
lemma measurable_D'_R : Measurable (fun p : α × ℝ => C.D'_R p.1 p.2) :=
  (Complex.continuous_re.measurable.comp ((measurable_pi_apply 2).comp C.meas_deriv_Φ_C_Icc)).prodMk
    (Complex.continuous_re.measurable.comp ((measurable_pi_apply 3).comp C.meas_deriv_Φ_C_Icc))
lemma measurable_Y'_R : Measurable (fun p : α × ℝ => C.Y'_R p.1 p.2) :=
  (Complex.continuous_re.measurable.comp ((measurable_pi_apply 0).comp C.meas_deriv2_Φ_C_Icc)).prodMk
    (Complex.continuous_re.measurable.comp ((measurable_pi_apply 1).comp C.meas_deriv2_Φ_C_Icc))
lemma measurable_F_val : Measurable (fun p : α × ℝ => C.F_val p.1 p.2) :=
  C.meas_c_coeff.add C.measurable_G_R
lemma measurable_E_vec : Measurable (fun p : α × ℝ => C.E_vec p.1 p.2) :=
  (C.measurable_D_R.fst.add (C.meas_c_coeff.mul C.measurable_Y_R.fst)).prodMk
    (C.measurable_D_R.snd.add (C.meas_c_coeff.mul C.measurable_Y_R.snd))

lemma measurable_W_form_comp {X : Type*} [MeasurableSpace X]
    {fu : X → α} {fx : X → ℝ} {fv : X → ℝ × ℝ} {fa : X → ℝ}
    (hu : Measurable fu) (hx : Measurable fx) (hv : Measurable fv) (ha : Measurable fa) :
    Measurable (fun z : X => C.W_form (fu z) (fx z) (fv z, fa z)) := by
  have hlin : ∀ z : X, C.W_form (fu z) (fx z) (fv z, fa z) =
      (fv z).1 * C.W_form (fu z) (fx z) ((1, 0), 0) +
      (fv z).2 * C.W_form (fu z) (fx z) ((0, 1), 0) +
      fa z * C.W_form (fu z) (fx z) ((0, 0), 1) := fun z => by
    have hd : ((fv z, fa z) : (ℝ × ℝ) × ℝ) = (fv z).1 • (((1, 0), 0) : (ℝ × ℝ) × ℝ) +
        (fv z).2 • (((0, 1), 0) : (ℝ × ℝ) × ℝ) + (fa z) • (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hd]
    rw [map_add, map_add, map_smul, map_smul, map_smul]; simp [smul_eq_mul]
  simp_rw [hlin]
  exact ((hv.fst.mul ((C.meas_W_form (1, 0) 0).comp (hu.prodMk hx))).add
    (hv.snd.mul ((C.meas_W_form (0, 1) 0).comp (hu.prodMk hx)))).add
    (ha.mul ((C.meas_W_form (0, 0) 1).comp (hu.prodMk hx)))

/-- Cauchy derivative bound on `openComplexBox R (r_chart k / 2)` for `u ∈ GoodMark`. -/
lemma norm_deriv_Φ_C_le {u : α} {k : ℕ} (hu : u ∈ C.GoodMark) (hk : C.chartIdx u = k)
    {w : ℂ} (hw : w ∈ openComplexBox R (C.r_chart k / 2)) :
    ‖deriv (C.Φ_C u) w‖ ≤ C.L_chart k / (C.r_chart k / 2) := by
  have hrk : 0 < C.r_chart k := C.r_chart_pos k
  have hcb : closedBall w (C.r_chart k / 2) ⊆ openComplexBox R (C.r_chart (C.chartIdx u)) := by
    rw [hk]; exact closedBall_subset_openComplexBox hw (by linarith)
  rw [← Complex.cderiv_eq_deriv (isOpen_openComplexBox R _) (C.Φ_holo u hu) (half_pos hrk) hcb]
  exact Complex.norm_cderiv_le (half_pos hrk) fun z hz => by
    rw [← hk]; exact C.Φ_bound u hu z (hcb (sphere_subset_closedBall hz))

/-- Cauchy derivative difference bound on `openComplexBox R (r_chart k / 2)` in the same chart `k`. -/
lemma norm_deriv_Φ_C_sub_le {u u' : α} {k : ℕ} (hu : u ∈ C.GoodMark) (hu' : u' ∈ C.GoodMark)
    (hk : C.chartIdx u = k) (hk' : C.chartIdx u' = k)
    {w : ℂ} (hw : w ∈ openComplexBox R (C.r_chart k / 2)) :
    ‖deriv (C.Φ_C u') w - deriv (C.Φ_C u) w‖ ≤
      (C.L_chart k / (C.r_chart k / 2)) * ‖C.jet u' - C.jet u‖ := by
  have hrk : 0 < C.r_chart k := C.r_chart_pos k
  have hU_open := isOpen_openComplexBox R (C.r_chart k)
  have hcb : closedBall w (C.r_chart k / 2) ⊆ openComplexBox R (C.r_chart k) :=
    closedBall_subset_openComplexBox hw (by linarith)
  have hholo : DifferentiableOn ℂ (C.Φ_C u') (openComplexBox R (C.r_chart k)) := by
    simpa [hk'] using C.Φ_holo u' hu'
  have hholo0 : DifferentiableOn ℂ (C.Φ_C u) (openComplexBox R (C.r_chart k)) := by
    simpa [hk] using C.Φ_holo u hu
  have hw_in : w ∈ openComplexBox R (C.r_chart k) := hcb (mem_closedBall_self (half_pos hrk).le)
  have hsub_holo : DifferentiableOn ℂ (fun z => C.Φ_C u' z - C.Φ_C u z)
      (openComplexBox R (C.r_chart k)) := hholo.sub hholo0
  have hder_eq : deriv (fun z => C.Φ_C u' z - C.Φ_C u z) w = deriv (C.Φ_C u') w - deriv (C.Φ_C u) w :=
    ((hholo.differentiableAt (hU_open.mem_nhds hw_in)).hasDerivAt.fun_sub
      (hholo0.differentiableAt (hU_open.mem_nhds hw_in)).hasDerivAt).deriv
  rw [← hder_eq, ← Complex.cderiv_eq_deriv hU_open hsub_holo (half_pos hrk) hcb, div_mul_eq_mul_div]
  refine Complex.norm_cderiv_le (half_pos hrk) fun z hz => ?_
  simpa [hk] using C.Φ_lip u hu u' hu' (hk'.trans hk.symm) z
    (by simpa [hk] using hcb (sphere_subset_closedBall hz))

/-- Uniform Lipschitz constant of `F_val` in `(jet, x)` over all charts `k ≤ M` at cutoff `M`. -/
noncomputable def maxLip (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), (C.L_past k M + C.L_chart k + C.L_chart k / (C.r_chart k / 2))

lemma maxLip_nonneg (M : ℕ) : 0 ≤ C.maxLip M :=
  Finset.sum_nonneg fun k _ =>
    add_nonneg (add_nonneg (C.L_past_nonneg k M) (C.L_chart_nonneg k))
      (div_nonneg (C.L_chart_nonneg k) (half_pos (C.r_chart_pos k)).le)

/-- **Uniform Lipschitz bound on `F_val` under chart and past cutoffs `≤ M` (`R25` Proof L99)**:
For `u, u' ∈ GoodMark` in the same chart `k ≤ M` and `(u, x), (u', x') ∈ GoodEval` with
`x, x' ∈ [-R, R]` and `m_cut ≤ M`, `|F_val u' x' - F_val u x| ≤ maxLip M * (‖jet u' - jet u‖ + |x' - x|)`. -/
lemma F_val_lip_of_cutoff {u u' : α} {x x' : ℝ} {M : ℕ}
    (hu : u ∈ C.GoodMark) (hu' : u' ∈ C.GoodMark)
    (he : (u, x) ∈ C.GoodEval) (he' : (u', x') ∈ C.GoodEval)
    (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R)
    (hchart_eq : C.chartIdx u' = C.chartIdx u) (hchart_le : C.chartIdx u ≤ M)
    (hm : C.m_cut u x ≤ M) (hm' : C.m_cut u' x' ≤ M) :
    |C.F_val u' x' - C.F_val u x| ≤ C.maxLip M * (‖C.jet u' - C.jet u‖ + |x' - x|) := by
  set k := C.chartIdx u
  have hrk : 0 < C.r_chart k := C.r_chart_pos k
  have hc_bd : |C.c_coeff u' x' - C.c_coeff u x| ≤
      C.L_past k M * (‖C.jet u' - C.jet u‖ + |x' - x|) :=
    C.c_lip hu hu' he he' hx hx' rfl hchart_eq hm hm'
  have hx'_U2 : (x' : ℂ) ∈ openComplexBox R (C.r_chart k / 2) :=
    (complexBox_subset_openComplexBox (half_pos hrk)) (ofReal_mem_complexBox le_rfl hx')
  have hx_U2 : (x : ℂ) ∈ openComplexBox R (C.r_chart k / 2) :=
    (complexBox_subset_openComplexBox (half_pos hrk)) (ofReal_mem_complexBox le_rfl hx)
  have hx'_U : (x' : ℂ) ∈ openComplexBox R (C.r_chart k) :=
    (complexBox_subset_openComplexBox hrk) (ofReal_mem_complexBox le_rfl hx')
  have hG_u : |C.G_R u' x' - C.G_R u x'| ≤ C.L_chart k * ‖C.jet u' - C.jet u‖ := by
    calc |C.G_R u' x' - C.G_R u x'|
        = |(C.Φ_C u' (x' : ℂ) 4 - C.Φ_C u (x' : ℂ) 4).re| := by
            rw [C.G_R_eq hu' hx', C.G_R_eq hu hx', ← Complex.sub_re]
      _ ≤ ‖C.Φ_C u' (x' : ℂ) 4 - C.Φ_C u (x' : ℂ) 4‖ := Complex.abs_re_le_norm _
      _ ≤ ‖C.Φ_C u' (x' : ℂ) - C.Φ_C u (x' : ℂ)‖ :=
          norm_le_pi_norm (C.Φ_C u' (x' : ℂ) - C.Φ_C u (x' : ℂ)) 4
      _ ≤ C.L_chart k * ‖C.jet u' - C.jet u‖ := C.Φ_lip u hu u' hu' hchart_eq (x' : ℂ) hx'_U
  have hG_x : |C.G_R u x' - C.G_R u x| ≤ (C.L_chart k / (C.r_chart k / 2)) * |x' - x| := by
    have hdiff_at : ∀ z ∈ openComplexBox R (C.r_chart k / 2), DifferentiableAt ℂ (C.Φ_C u) z :=
      fun z hz => (C.Φ_holo u hu).differentiableAt ((isOpen_openComplexBox R _).mem_nhds
        ((complexBox_subset_openComplexBox (by linarith : C.r_chart k / 2 < C.r_chart k))
          ⟨hz.1.le, hz.2.le⟩))
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_at
      (fun z hz => C.norm_deriv_Φ_C_le hu rfl hz) (convex_openComplexBox R _) hx_U2 hx'_U2
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmv
    calc |C.G_R u x' - C.G_R u x|
        = |(C.Φ_C u (x' : ℂ) 4 - C.Φ_C u (x : ℂ) 4).re| := by
            rw [C.G_R_eq hu hx', C.G_R_eq hu hx, ← Complex.sub_re]
      _ ≤ ‖C.Φ_C u (x' : ℂ) 4 - C.Φ_C u (x : ℂ) 4‖ := Complex.abs_re_le_norm _
      _ ≤ ‖C.Φ_C u (x' : ℂ) - C.Φ_C u (x : ℂ)‖ :=
          norm_le_pi_norm (C.Φ_C u (x' : ℂ) - C.Φ_C u (x : ℂ)) 4
      _ ≤ (C.L_chart k / (C.r_chart k / 2)) * |x' - x| := hmv
  have hterm_le : C.L_past k M + C.L_chart k + C.L_chart k / (C.r_chart k / 2) ≤ C.maxLip M :=
    Finset.single_le_sum (f := fun j => C.L_past j M + C.L_chart j + C.L_chart j / (C.r_chart j / 2))
      (fun j _ => add_nonneg (add_nonneg (C.L_past_nonneg j M) (C.L_chart_nonneg j))
        (div_nonneg (C.L_chart_nonneg j) (half_pos (C.r_chart_pos j)).le))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hchart_le))
  calc |C.F_val u' x' - C.F_val u x|
      = |(C.c_coeff u' x' - C.c_coeff u x) +
          ((C.G_R u' x' - C.G_R u x') + (C.G_R u x' - C.G_R u x))| := by dsimp [F_val]; ring_nf
    _ ≤ |C.c_coeff u' x' - C.c_coeff u x| + (|C.G_R u' x' - C.G_R u x'| + |C.G_R u x' - C.G_R u x|) :=
        (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ C.L_past k M * (‖C.jet u' - C.jet u‖ + |x' - x|) +
          (C.L_chart k * ‖C.jet u' - C.jet u‖ + (C.L_chart k / (C.r_chart k / 2)) * |x' - x|) :=
        add_le_add hc_bd (add_le_add hG_u hG_x)
    _ ≤ (C.L_past k M + C.L_chart k + C.L_chart k / (C.r_chart k / 2)) *
          (‖C.jet u' - C.jet u‖ + |x' - x|) := by
        have := C.L_chart_nonneg k; have := div_nonneg this (half_pos hrk).le
        have := norm_nonneg (C.jet u' - C.jet u); have := abs_nonneg (x' - x); nlinarith
    _ ≤ C.maxLip M * (‖C.jet u' - C.jet u‖ + |x' - x|) :=
        mul_le_mul_of_nonneg_right hterm_le (add_nonneg (norm_nonneg _) (abs_nonneg _))

end R25ChartSystem

/-! ## 3. Symmetric dyadic uniform cutoff-and-chart pieces (`R25` Proof L95–100) -/

/-- Good cross-evaluation and cutoff event `max(m₁(u₁, x₂), m₂(u₂, x₁), chartIdx₂(u₂)) ≤ M` (`R25` L96). -/
def GoodPairCut {R : ℝ} {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂) (M : ℕ) : Set ((ℝ × α₁) × (ℝ × α₂)) :=
  { rb | rb.1.2 ∈ C₁.GoodMark ∧ rb.2.2 ∈ C₂.GoodMark ∧ rb.1.1 ∈ Icc (-R) R ∧ rb.2.1 ∈ Icc (-R) R ∧
    (rb.1.2, rb.2.1) ∈ C₁.GoodEval ∧ (rb.2.2, rb.1.1) ∈ C₂.GoodEval ∧
    C₁.m_cut rb.1.2 rb.2.1 ≤ M ∧ C₂.m_cut rb.2.2 rb.1.1 ≤ M ∧ C₂.chartIdx rb.2.2 ≤ M }

lemma measurableSet_goodPairCut {R : ℝ} {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂) (M : ℕ) :
    MeasurableSet (GoodPairCut C₁ C₂ M) := by
  let P := (ℝ × α₁) × (ℝ × α₂)
  have hs : Measurable (fun p : P => p.1.1) := measurable_fst.comp measurable_fst
  have hu₁ : Measurable (fun p : P => p.1.2) := measurable_snd.comp measurable_fst
  have ht : Measurable (fun p : P => p.2.1) := measurable_fst.comp measurable_snd
  have hu₂ : Measurable (fun p : P => p.2.2) := measurable_snd.comp measurable_snd
  exact (hu₁ C₁.meas_goodMark).inter <| (hu₂ C₂.meas_goodMark).inter <|
    (hs measurableSet_Icc).inter <| (ht measurableSet_Icc).inter <|
    ((hu₁.prodMk ht) C₁.meas_goodEval).inter <| ((hu₂.prodMk hs) C₂.meas_goodEval).inter <|
    (measurableSet_le (C₁.meas_m_cut.comp (hu₁.prodMk ht)) measurable_const).inter <|
    (measurableSet_le (C₂.meas_m_cut.comp (hu₂.prodMk hs)) measurable_const).inter <|
    (measurableSet_le (C₂.meas_chartIdx.comp hu₂) measurable_const)

lemma goodPairCut_mono {R : ℝ} {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    GoodPairCut C₁ C₂ M₁ ⊆ GoodPairCut C₁ C₂ M₂ :=
  fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7.trans h, h8.trans h, h9.trans h⟩

private lemma ae_fst_mem_Ioo_of_unif {α : Type*} [MeasurableSpace α] {μ : Measure (ℝ × α)}
    {a b : ℝ} (hab : a < b) (hunif : μ.map Prod.fst = unifIooMeasure a b) :
    ∀ᵐ r ∂μ, r.1 ∈ Ioo a b := by
  rw [ae_iff]; change μ (Prod.fst ⁻¹' (Ioo a b)ᶜ) = 0
  rw [← Measure.map_apply measurable_fst measurableSet_Ioo.compl, hunif, unifIooMeasure_of_lt hab]; simp

/-- **Dyadic Uniform Cutoff-and-Chart Exhaustion (`R25` Proof L95–100)**. -/
theorem exists_dyadic_cutoff_pieces
    {H α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {R : ℝ} (P_H : Measure H) [IsProbabilityMeasure P_H]
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁] (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    (C₁ : R25ChartSystem R α₁) (C₂ : R25ChartSystem R α₂) {a₁ b₁ a₂ b₂ : H → ℝ}
    (ha₁ : Measurable a₁) (hb₁ : Measurable b₁)
    (hiv : ∀ᵐ h ∂P_H, -R ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ R ∧ -R ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ R ∧
      (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h) ∧
      (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h) ∧
      (∀ᵐ r ∂(κ₁ h), r.2 ∈ C₁.GoodMark) ∧ (∀ᵐ b ∂(κ₂ h), b.2 ∈ C₂.GoodMark)) :
    ∃ M_cut : ℕ → ℕ → ℕ,
      let Piece : ℕ → ℕ → Set (H × (ℝ × α₁)) := fun d k =>
        { hr | hr.2.2 ∈ C₁.GoodMark ∧ hr.2.1 ∈ Ioo (a₁ hr.1) (b₁ hr.1) ∧ C₁.chartIdx hr.2.2 = k ∧
          ∀ l : ℕ, κ₂ hr.1 { b | (hr.2, b) ∉ GoodPairCut C₁ C₂ (M_cut d l) } ≤
            (1 / 2 : ℝ≥0∞) ^ (l + 1) }
      (∀ d k, MeasurableSet (Piece d k)) ∧
      (∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), ∃ d k : ℕ, (h, r) ∈ Piece d k) := by
  let μ₁ : Measure (H × (ℝ × α₁)) := P_H ⊗ₘ κ₁
  let κ₂' : Kernel (H × (ℝ × α₁)) (ℝ × α₂) := κ₂.comap Prod.fst measurable_fst
  let failMass : (H × (ℝ × α₁)) → ℕ → ℝ≥0∞ :=
    fun hr M => κ₂ hr.1 (Prod.mk hr.2 ⁻¹' (GoodPairCut C₁ C₂ M)ᶜ)
  have hfail_meas : ∀ M : ℕ, Measurable (fun hr => failMass hr M) := fun M =>
    Kernel.measurable_kernel_prodMk_left (κ := κ₂')
      (t := { p : (H × (ℝ × α₁)) × (ℝ × α₂) | (p.1.2, p.2) ∉ GoodPairCut C₁ C₂ M })
      (((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        (measurableSet_goodPairCut C₁ C₂ M).compl)
  let G_inf : Set ((ℝ × α₁) × (ℝ × α₂)) := ⋃ M : ℕ, GoodPairCut C₁ C₂ M
  have hGinf_meas : MeasurableSet G_inf :=
    MeasurableSet.iUnion fun M => measurableSet_goodPairCut C₁ C₂ M
  have hae_Ginf : ∀ᵐ h ∂P_H, ((κ₁ h).prod (κ₂ h)) G_infᶜ = 0 := by
    filter_upwards [hiv] with h ⟨ha1_lo, hab1, hb1_hi, ha2_lo, hab2, hb2_hi, hκ1_u, hκ2_u, hgm1, hgm2⟩
    have hIoo1 := ae_fst_mem_Ioo_of_unif hab1 hκ1_u
    have hIoo2 := ae_fst_mem_Ioo_of_unif hab2 hκ2_u
    have hB1 : ((κ₁ h).prod (κ₂ h)) { rb | rb.1.2 ∉ C₁.GoodMark ∨ rb.1.1 ∉ Icc (-R) R } = 0 := by
      have hs : { rb : (ℝ × α₁) × (ℝ × α₂) | rb.1.2 ∉ C₁.GoodMark ∨ rb.1.1 ∉ Icc (-R) R } =
          { r : ℝ × α₁ | r.2 ∉ C₁.GoodMark ∨ r.1 ∉ Icc (-R) R } ×ˢ Set.univ := by ext; simp
      rw [hs, Measure.prod_prod, measure_univ, mul_one]
      refine measure_mono_null (fun r hr => ?_) (ae_iff.mp (hgm1.and hIoo1))
      rintro ⟨h1, h2⟩; exact hr.elim (· h1) (· ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    have hB2 : ((κ₁ h).prod (κ₂ h)) { rb | rb.2.2 ∉ C₂.GoodMark ∨ rb.2.1 ∉ Icc (-R) R } = 0 := by
      have hs : { rb : (ℝ × α₁) × (ℝ × α₂) | rb.2.2 ∉ C₂.GoodMark ∨ rb.2.1 ∉ Icc (-R) R } =
          Set.univ ×ˢ { b : ℝ × α₂ | b.2 ∉ C₂.GoodMark ∨ b.1 ∉ Icc (-R) R } := by ext; simp
      rw [hs, Measure.prod_prod, measure_univ, one_mul]
      refine measure_mono_null (fun b hb => ?_) (ae_iff.mp (hgm2.and hIoo2))
      rintro ⟨h1, h2⟩; exact hb.elim (· h1) (· ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    let E1 : Set ((ℝ × α₁) × (ℝ × α₂)) :=
      { rb | rb.1.2 ∈ C₁.GoodMark ∧ rb.2.1 ∈ Icc (-R) R ∧ (rb.1.2, rb.2.1) ∉ C₁.GoodEval }
    have hE1_meas : MeasurableSet E1 := ((measurable_snd.comp measurable_fst) C₁.meas_goodMark).inter <|
      ((measurable_fst.comp measurable_snd) measurableSet_Icc).inter <|
      (((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
        C₁.meas_goodEval.compl)
    have hB3 : ((κ₁ h).prod (κ₂ h)) E1 = 0 := by
      rw [Measure.prod_apply hE1_meas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hE1_meas)]
      refine Eventually.of_forall fun r => ?_; change (κ₂ h) (Prod.mk r ⁻¹' E1) = 0
      by_cases hr : r.2 ∈ C₁.GoodMark
      · have hS : MeasurableSet { t ∈ Icc (-R) R | (r.2, t) ∉ C₁.GoodEval } :=
          measurableSet_Icc.inter ((measurable_const.prodMk measurable_id) C₁.meas_goodEval.compl)
        have hsec : Prod.mk r ⁻¹' E1 = Prod.fst ⁻¹' { t ∈ Icc (-R) R | (r.2, t) ∉ C₁.GoodEval } := by
          ext b; simp [E1, hr]
        rw [hsec, ← Measure.map_apply measurable_fst hS, hκ2_u]
        refine unifIooMeasure_null_of_volume_null hab2
          (measure_mono_null (fun t ⟨h1, h2⟩ => ?_) (ae_iff.mp (C₁.ae_goodEval r.2 hr)))
        exact fun hg => h2 (hg h1)
      · have hsec : Prod.mk r ⁻¹' E1 = ∅ := by ext b; simp [E1, hr]
        simp [hsec]
    let E2 : Set ((ℝ × α₁) × (ℝ × α₂)) :=
      { rb | rb.2.2 ∈ C₂.GoodMark ∧ rb.1.1 ∈ Icc (-R) R ∧ (rb.2.2, rb.1.1) ∉ C₂.GoodEval }
    have hE2_meas : MeasurableSet E2 := ((measurable_snd.comp measurable_snd) C₂.meas_goodMark).inter <|
      ((measurable_fst.comp measurable_fst) measurableSet_Icc).inter <|
      (((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))
        C₂.meas_goodEval.compl)
    have hB4 : ((κ₁ h).prod (κ₂ h)) E2 = 0 := by
      rw [Measure.prod_apply_symm hE2_meas,
        lintegral_eq_zero_iff (measurable_measure_prodMk_right hE2_meas)]
      refine Eventually.of_forall fun b => ?_; change (κ₁ h) ((fun r => (r, b)) ⁻¹' E2) = 0
      by_cases hb : b.2 ∈ C₂.GoodMark
      · have hS : MeasurableSet { s ∈ Icc (-R) R | (b.2, s) ∉ C₂.GoodEval } :=
          measurableSet_Icc.inter ((measurable_const.prodMk measurable_id) C₂.meas_goodEval.compl)
        have hsec : (fun r => (r, b)) ⁻¹' E2 =
            Prod.fst ⁻¹' { s ∈ Icc (-R) R | (b.2, s) ∉ C₂.GoodEval } := by ext r; simp [E2, hb]
        rw [hsec, ← Measure.map_apply measurable_fst hS, hκ1_u]
        refine unifIooMeasure_null_of_volume_null hab1
          (measure_mono_null (fun s ⟨h1, h2⟩ => ?_) (ae_iff.mp (C₂.ae_goodEval b.2 hb)))
        exact fun hg => h2 (hg h1)
      · have hsec : (fun r => (r, b)) ⁻¹' E2 = ∅ := by ext r; simp [E2, hb]
        simp [hsec]
    have hcov : G_infᶜ ⊆ { rb | rb.1.2 ∉ C₁.GoodMark ∨ rb.1.1 ∉ Icc (-R) R } ∪
        { rb | rb.2.2 ∉ C₂.GoodMark ∨ rb.2.1 ∉ Icc (-R) R } ∪ E1 ∪ E2 := by
      intro rb hnot
      by_cases h1 : rb.1.2 ∉ C₁.GoodMark ∨ rb.1.1 ∉ Icc (-R) R; · exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2 : rb.2.2 ∉ C₂.GoodMark ∨ rb.2.1 ∉ Icc (-R) R; · exact Or.inl (Or.inl (Or.inr h2))
      push Not at h1 h2
      by_cases h3 : (rb.1.2, rb.2.1) ∉ C₁.GoodEval; · exact Or.inl (Or.inr ⟨h1.1, h2.2, h3⟩)
      by_cases h4 : (rb.2.2, rb.1.1) ∉ C₂.GoodEval; · exact Or.inr ⟨h2.1, h1.2, h4⟩
      push Not at h3 h4
      exact False.elim (hnot (Set.mem_iUnion.mpr ⟨max (C₁.m_cut rb.1.2 rb.2.1)
        (max (C₂.m_cut rb.2.2 rb.1.1) (C₂.chartIdx rb.2.2)),
        h1.1, h2.1, h1.2, h2.2, h3, h4, le_max_left _ _,
        (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩))
    exact measure_mono_null hcov
      (measure_union_null (measure_union_null (measure_union_null hB1 hB2) hB3) hB4)
  have hae_tend0 : ∀ᵐ hr ∂μ₁, Tendsto (fun M => failMass hr M) atTop (𝓝 0) := by
    have hae_fib : ∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), κ₂ h (Prod.mk r ⁻¹' G_infᶜ) = 0 := by
      filter_upwards [hae_Ginf] with h h0
      rw [Measure.prod_apply hGinf_meas.compl,
        lintegral_eq_zero_iff (measurable_measure_prodMk_left hGinf_meas.compl)] at h0
      change ∀ᵐ r ∂(κ₁ h), κ₂ h (Prod.mk r ⁻¹' G_infᶜ) = 0 at h0; exact h0
    have hS0_meas : MeasurableSet { hr : H × (ℝ × α₁) | κ₂ hr.1 (Prod.mk hr.2 ⁻¹' G_infᶜ) ≠ 0 } :=
      (Kernel.measurable_kernel_prodMk_left (κ := κ₂')
        (t := { p : (H × (ℝ × α₁)) × (ℝ × α₂) | (p.1.2, p.2) ∉ G_inf })
        (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hGinf_meas.compl))
        (measurableSet_singleton 0).compl
    have hae_μ1 : ∀ᵐ hr ∂μ₁, κ₂ hr.1 (Prod.mk hr.2 ⁻¹' G_infᶜ) = 0 := by
      rw [ae_iff]; change (P_H ⊗ₘ κ₁) { hr | κ₂ hr.1 (Prod.mk hr.2 ⁻¹' G_infᶜ) ≠ 0 } = 0
      rw [Measure.compProd_apply hS0_meas,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS0_meas)]
      change ∀ᵐ h ∂P_H, κ₁ h (Prod.mk h ⁻¹' { hr | κ₂ hr.1 (Prod.mk hr.2 ⁻¹' G_infᶜ) ≠ 0 }) = 0
      filter_upwards [hae_fib] with h hh; exact ae_iff.mp hh
    filter_upwards [hae_μ1] with hr h0
    have hInter : (⋂ M : ℕ, Prod.mk hr.2 ⁻¹' (GoodPairCut C₁ C₂ M)ᶜ) = Prod.mk hr.2 ⁻¹' G_infᶜ := by
      ext b; simp [G_inf]
    have htend := tendsto_measure_iInter_atTop
      (μ := κ₂ hr.1) (s := fun M => Prod.mk hr.2 ⁻¹' (GoodPairCut C₁ C₂ M)ᶜ)
      (fun M => ((measurable_const.prodMk measurable_id)
        (measurableSet_goodPairCut C₁ C₂ M).compl).nullMeasurableSet)
      (fun M₁ M₂ h b hb hM₁ => hb (goodPairCut_mono C₁ C₂ h hM₁)) ⟨0, measure_ne_top _ _⟩
    rwa [hInter, h0] at htend
  have hex_M : ∀ d l : ℕ, ∃ M : ℕ,
      μ₁ { hr | (1 / 2 : ℝ≥0∞) ^ (l + 1) < failMass hr M } ≤ (1 / 2 : ℝ≥0∞) ^ (d + l + 2) := by
    intro d l
    let B_seq : ℕ → Set (H × (ℝ × α₁)) := fun M => { hr | (1 / 2 : ℝ≥0∞) ^ (l + 1) < failMass hr M }
    have hhalf : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
    have hInter_null : μ₁ (⋂ M : ℕ, B_seq M) = 0 := by
      refine measure_mono_null (fun hr hmem => ?_) (ae_iff.mp hae_tend0); intro htend
      obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (ENNReal.pow_pos hhalf _)))
      exact not_lt_of_ge (hM M le_rfl).le (Set.mem_iInter.mp hmem M)
    have : IsProbabilityMeasure μ₁ := by dsimp [μ₁]; infer_instance
    have htend := tendsto_measure_iInter_atTop (μ := μ₁) (s := B_seq)
      (fun M => (measurableSet_lt measurable_const (hfail_meas M)).nullMeasurableSet)
      (fun M₁ M₂ h hr hlt =>
        lt_of_lt_of_le hlt (measure_mono (t := Prod.mk hr.2 ⁻¹' (GoodPairCut C₁ C₂ M₁)ᶜ)
          fun _ hb hM₁ => hb (goodPairCut_mono C₁ C₂ h hM₁)))
      ⟨0, measure_ne_top μ₁ _⟩
    rw [hInter_null] at htend
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (ENNReal.pow_pos hhalf _)))
    exact ⟨M, (hM M le_rfl).le⟩
  choose M_cut hM_cut using hex_M
  let Piece : ℕ → ℕ → Set (H × (ℝ × α₁)) := fun d k =>
    { hr | hr.2.2 ∈ C₁.GoodMark ∧ hr.2.1 ∈ Ioo (a₁ hr.1) (b₁ hr.1) ∧ C₁.chartIdx hr.2.2 = k ∧
      ∀ l : ℕ, failMass hr (M_cut d l) ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1) }
  have hPiece_meas : ∀ d k : ℕ, MeasurableSet (Piece d k) := fun d k => by
    have hm4 : MeasurableSet { hr : H × (ℝ × α₁) |
        ∀ l : ℕ, failMass hr (M_cut d l) ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1) } := by
      have heq : { hr : H × (ℝ × α₁) | ∀ l : ℕ, failMass hr (M_cut d l) ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1) } =
          ⋂ l : ℕ, { hr : H × (ℝ × α₁) | failMass hr (M_cut d l) ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1) } := by
        ext hr; simp
      rw [heq]; exact MeasurableSet.iInter fun l => measurableSet_le (hfail_meas _) measurable_const
    exact ((measurable_snd.comp measurable_snd) C₁.meas_goodMark).inter <|
      ((measurableSet_lt (ha₁.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd) (hb₁.comp measurable_fst))).inter <|
      (measurableSet_eq_fun (C₁.meas_chartIdx.comp (measurable_snd.comp measurable_snd))
        measurable_const).inter hm4
  refine ⟨M_cut, hPiece_meas, ?_⟩
  let FailAll : Set (H × (ℝ × α₁)) :=
    ⋂ d : ℕ, ⋃ l : ℕ, { hr | (1 / 2 : ℝ≥0∞) ^ (l + 1) < failMass hr (M_cut d l) }
  have hFailAll_meas : MeasurableSet FailAll := MeasurableSet.iInter fun d =>
    MeasurableSet.iUnion fun l => measurableSet_lt measurable_const (hfail_meas (M_cut d l))
  have hFailAll_null : μ₁ FailAll = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (by positivity)
    rw [zero_add]
    have htend_pow : Tendsto (fun d : ℕ => (1 / 2 : ℝ≥0∞) ^ (d + 1)) atTop (𝓝 0) := by
      simpa [pow_succ'] using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr (by simp))
    obtain ⟨d, hd⟩ := eventually_atTop.mp (htend_pow.eventually (gt_mem_nhds hε))
    calc μ₁ FailAll
        ≤ μ₁ (⋃ l : ℕ, { hr | (1 / 2 : ℝ≥0∞) ^ (l + 1) < failMass hr (M_cut d l) }) :=
          measure_mono (Set.iInter_subset _ d)
      _ ≤ ∑' l : ℕ, μ₁ { hr | (1 / 2 : ℝ≥0∞) ^ (l + 1) < failMass hr (M_cut d l) } :=
          measure_iUnion_le _
      _ ≤ ∑' l : ℕ, (1 / 2 : ℝ≥0∞) ^ (d + l + 2) := ENNReal.tsum_le_tsum (hM_cut d)
      _ = (1 / 2 : ℝ≥0∞) ^ (d + 1) := by
          have hrew : (fun l : ℕ => (1 / 2 : ℝ≥0∞) ^ (d + l + 2)) =
              fun l : ℕ => ((1 / 2 : ℝ≥0∞) ^ (d + 2)) * (1 / 2 : ℝ≥0∞) ^ l := by
            ext l; rw [← pow_add]; congr 1; omega
          rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
            have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
            rw [one_div, h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_inv_of_pos zero_lt_two,
              ← ENNReal.ofReal_sub _ (by positivity)]; norm_num
          rw [hsub, ENNReal.inv_div (Or.inr (by norm_num)) (Or.inr one_ne_zero), div_one, pow_succ,
            mul_assoc, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
      _ ≤ ε := (hd d le_rfl).le
  rw [Measure.compProd_apply hFailAll_meas,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hFailAll_meas)] at hFailAll_null
  change ∀ᵐ h ∂P_H, κ₁ h (Prod.mk h ⁻¹' FailAll) = 0 at hFailAll_null
  filter_upwards [hiv, hFailAll_null] with h ⟨_, hab1, _, _, _, _, hκ1_u, _, hgm1, _⟩ hfail_h
  have hae_ok : ∀ᵐ r ∂(κ₁ h), (h, r) ∉ FailAll := by
    rw [ae_iff]; convert hfail_h using 2; ext r; simp
  filter_upwards [hgm1, ae_fst_mem_Ioo_of_unif hab1 hκ1_u, hae_ok] with r hr_gm hr_Ioo hr_ok
  have hnot_all : ∃ d : ℕ, ∀ l : ℕ, failMass (h, r) (M_cut d l) ≤ (1 / 2 : ℝ≥0∞) ^ (l + 1) := by
    by_contra hbad; push Not at hbad
    exact hr_ok (Set.mem_iInter.mpr fun d => Set.mem_iUnion.mpr (hbad d))
  obtain ⟨d, hd⟩ := hnot_all; exact ⟨d, C₁.chartIdx r.2, hr_gm, hr_Ioo, rfl, hd⟩

end SmallParameterStandardMap.R27.Step4
