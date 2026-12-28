module

public import SmallParameterStandardMap.Convergence.R27.Step4_JetGraphsAndDerivs
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
# R27 Step 5a1 (`R25` Proof L78–83 & L134–140): Determinant Derivative Formulas

Formalizes:
1. Jointly measurable argument derivatives `c_dag`, `F_dag` (`R25` Proof L80–82) and part-position
   derivatives `c_dot`, `F_dot` (`R25` Proof L136–140, eq. `(2)`).
2. Unified deterministic determinant-secant solver `tendsto_c_secant_of_det_tendsto`, yielding
   both `tendsto_F_val_arg_secant` and `tendsto_F_val_part_secant`.
3. `tendsto_poly_eval_secant` and `eq_interpolate_of_lagrangeWeights_snoc_zero`.
-/

namespace SmallParameterStandardMap.R27.Step5

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset Polynomial
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3 SmallParameterStandardMap.R27.Step4

/-! ## 1. Jointly measurable determinant derivative formulas `(c_dag, F_dag)` and `(c_dot, F_dot)` -/

/-- Argument determinant derivative `c_U^\dagger(x)` (`R25` Proof L80–82). -/
noncomputable def _root_.SmallParameterStandardMap.R27.Step4.R25ChartSystem.c_dag
    {R : ℝ} {α : Type*} [MeasurableSpace α] (C : R25ChartSystem R α) (u : α) (x : ℝ) : ℝ :=
  (C.W_form u x (C.Y_R u x, 0) -
    det2R (C.E_vec u x) (C.D'_R u x + C.c_coeff u x • C.Y'_R u x)) /
  det2R (C.D_R u x) (C.Y_R u x)

/-- Argument profile derivative `F_U^\dagger(x) = c_U^\dagger(x) + G'_U(x)` (`R25` Proof L83). -/
noncomputable def _root_.SmallParameterStandardMap.R27.Step4.R25ChartSystem.F_dag
    {R : ℝ} {α : Type*} [MeasurableSpace α] (C : R25ChartSystem R α) (u : α) (x : ℝ) : ℝ :=
  C.c_dag u x + C.G'_R u x

lemma measurable_c_dag {R : ℝ} {α : Type*} [MeasurableSpace α] (C : R25ChartSystem R α) :
    Measurable (fun p : α × ℝ => C.c_dag p.1 p.2) := by
  have hW : Measurable (fun p : α × ℝ => C.W_form p.1 p.2 (C.Y_R p.1 p.2, 0)) :=
    C.measurable_W_form_comp measurable_fst measurable_snd C.measurable_Y_R measurable_const
  have hV : Measurable (fun p : α × ℝ => C.D'_R p.1 p.2 + C.c_coeff p.1 p.2 • C.Y'_R p.1 p.2) :=
    (C.measurable_D'_R.fst.add (C.meas_c_coeff.mul C.measurable_Y'_R.fst)).prodMk
      (C.measurable_D'_R.snd.add (C.meas_c_coeff.mul C.measurable_Y'_R.snd))
  have hdet1 : Measurable (fun p : α × ℝ =>
      det2R (C.E_vec p.1 p.2) (C.D'_R p.1 p.2 + C.c_coeff p.1 p.2 • C.Y'_R p.1 p.2)) :=
    (C.measurable_E_vec.fst.mul hV.snd).sub (C.measurable_E_vec.snd.mul hV.fst)
  have hdet2 : Measurable (fun p : α × ℝ => det2R (C.D_R p.1 p.2) (C.Y_R p.1 p.2)) :=
    (C.measurable_D_R.fst.mul C.measurable_Y_R.snd).sub
      (C.measurable_D_R.snd.mul C.measurable_Y_R.fst)
  exact (hW.sub hdet1).div hdet2

lemma measurable_F_dag {R : ℝ} {α : Type*} [MeasurableSpace α] (C : R25ChartSystem R α) :
    Measurable (fun p : α × ℝ => C.F_dag p.1 p.2) :=
  (measurable_c_dag C).add C.measurable_G'_R

/-- Part-position determinant derivative `\dot c_B(s)` (`R25` Proof L136–139, eq. `(2)`). -/
noncomputable def _root_.SmallParameterStandardMap.R27.Step4.R25PartSystem.c_dot
    {H α : Type*} [MeasurableSpace H] [MeasurableSpace α] {R : ℝ}
    {C : R25ChartSystem R α} {a b : H → ℝ}
    (P : R25PartSystem H R α C a b) (hr : H × (ℝ × α)) (x : ℝ) : ℝ :=
  (C.W_form hr.2.2 x (P.Γ_dot hr x, P.k_dot hr / C.k_scale hr.2.2) -
    det2R (C.E_vec hr.2.2 x) (P.D_dot hr x + C.c_coeff hr.2.2 x • P.Y_dot hr x)) /
  det2R (C.D_R hr.2.2 x) (C.Y_R hr.2.2 x)

/-- Part-position profile derivative `\dot F_B(s) = \dot c_B(s) + \dot G_B(s)` (`R25` Proof L140). -/
noncomputable def _root_.SmallParameterStandardMap.R27.Step4.R25PartSystem.F_dot
    {H α : Type*} [MeasurableSpace H] [MeasurableSpace α] {R : ℝ}
    {C : R25ChartSystem R α} {a b : H → ℝ}
    (P : R25PartSystem H R α C a b) (hr : H × (ℝ × α)) (x : ℝ) : ℝ :=
  P.c_dot hr x + P.G_dot hr x

lemma measurable_c_dot {H α : Type*} [MeasurableSpace H] [MeasurableSpace α] {R : ℝ}
    {C : R25ChartSystem R α} {a b : H → ℝ} (P : R25PartSystem H R α C a b) :
    Measurable (fun q : (H × (ℝ × α)) × ℝ => P.c_dot q.1 q.2) := by
  let Z := (H × (ℝ × α)) × ℝ
  have hu : Measurable (fun q : Z => q.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable (fun q : Z => q.2) := measurable_snd
  have hux : Measurable (fun q : Z => (q.1.2.2, q.2)) := hu.prodMk hx
  have hW : Measurable (fun q : Z =>
      C.W_form q.1.2.2 q.2 (P.Γ_dot q.1 q.2, P.k_dot q.1 / C.k_scale q.1.2.2)) :=
    C.measurable_W_form_comp hu hx P.measurable_Γ_dot
      ((P.meas_k_dot.comp measurable_fst).div (C.meas_k_scale.comp hu))
  have hE : Measurable (fun q : Z => C.E_vec q.1.2.2 q.2) := C.measurable_E_vec.comp hux
  have hc : Measurable (fun q : Z => C.c_coeff q.1.2.2 q.2) := C.meas_c_coeff.comp hux
  have hV : Measurable (fun q : Z => P.D_dot q.1 q.2 + C.c_coeff q.1.2.2 q.2 • P.Y_dot q.1 q.2) :=
    (P.measurable_D_dot.fst.add (hc.mul P.measurable_Y_dot.fst)).prodMk
      (P.measurable_D_dot.snd.add (hc.mul P.measurable_Y_dot.snd))
  have hdet1 : Measurable (fun q : Z =>
      det2R (C.E_vec q.1.2.2 q.2) (P.D_dot q.1 q.2 + C.c_coeff q.1.2.2 q.2 • P.Y_dot q.1 q.2)) :=
    (hE.fst.mul hV.snd).sub (hE.snd.mul hV.fst)
  have hD : Measurable (fun q : Z => C.D_R q.1.2.2 q.2) := C.measurable_D_R.comp hux
  have hY : Measurable (fun q : Z => C.Y_R q.1.2.2 q.2) := C.measurable_Y_R.comp hux
  have hdet2 : Measurable (fun q : Z => det2R (C.D_R q.1.2.2 q.2) (C.Y_R q.1.2.2 q.2)) :=
    (hD.fst.mul hY.snd).sub (hD.snd.mul hY.fst)
  exact (hW.sub hdet1).div hdet2

lemma measurable_F_dot {H α : Type*} [MeasurableSpace H] [MeasurableSpace α] {R : ℝ}
    {C : R25ChartSystem R α} {a b : H → ℝ} (P : R25PartSystem H R α C a b) :
    Measurable (fun q : (H × (ℝ × α)) × ℝ => P.F_dot q.1 q.2) :=
  (measurable_c_dot P).add P.measurable_G_dot

/-! ## 2. Unified deterministic determinant-secant solver (`R25` Proof L80–83 & L136–140) -/

/-- Solving `[D₀ + c₀ Y₀, D_n + c_n Y_n] / ρ_n → W_lim` for `(c_n - c₀) / ρ_n` whenever
`|(c_n - c₀) / ρ_n|` is bounded and `[D₀, Y₀] ≠ 0`. -/
lemma tendsto_c_secant_of_det_tendsto
    {D₀ Y₀ D_lim Y_lim : ℝ × ℝ} {c₀ W_lim B_c : ℝ}
    (hd : det2R D₀ Y₀ ≠ 0)
    {D_n Y_n : ℕ → ℝ × ℝ} {c_n ρ_n : ℕ → ℝ}
    (hρ_ne : ∀ n, ρ_n n ≠ 0)
    (hc_bd : ∀ n, |(c_n n - c₀) / ρ_n n| ≤ B_c)
    (hY_cont : Tendsto Y_n atTop (𝓝 Y₀))
    (hD_sec : Tendsto (fun n => (ρ_n n)⁻¹ • (D_n n - D₀)) atTop (𝓝 D_lim))
    (hY_sec : Tendsto (fun n => (ρ_n n)⁻¹ • (Y_n n - Y₀)) atTop (𝓝 Y_lim))
    (hdet_sec : Tendsto (fun n => det2R (D₀ + c₀ • Y₀) (D_n n + c_n n • Y_n n) / ρ_n n)
      atTop (𝓝 W_lim)) :
    Tendsto (fun n => (c_n n - c₀) / ρ_n n) atTop
      (𝓝 ((W_lim - det2R (D₀ + c₀ • Y₀) (D_lim + c₀ • Y_lim)) / det2R D₀ Y₀)) := by
  let E₀ : ℝ × ℝ := D₀ + c₀ • Y₀
  let q_err : ℕ → ℝ × ℝ := fun n => ((c_n n - c₀) / ρ_n n) • (Y_n n - Y₀)
  have hq_tend : Tendsto q_err atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => max B_c 0 * ‖Y_n n - Y₀‖) (fun n => ?_) ?_
    · dsimp [q_err]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hc_bd n).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
    · have hYn0 : Tendsto (fun n => ‖Y_n n - Y₀‖) atTop (𝓝 0) := by
        simpa using (hY_cont.sub (tendsto_const_nhds (x := Y₀))).norm
      simpa [mul_zero] using tendsto_const_nhds.mul hYn0
  have hvec_tend : Tendsto
      (fun n => ((ρ_n n)⁻¹ • (D_n n - D₀) + c₀ • ((ρ_n n)⁻¹ • (Y_n n - Y₀))) + q_err n)
      atTop (𝓝 (D_lim + c₀ • Y_lim)) := by
    simpa [add_zero] using (hD_sec.add (hY_sec.const_smul c₀)).add hq_tend
  have hdet_vec_tend : Tendsto
      (fun n => det2R E₀ (((ρ_n n)⁻¹ • (D_n n - D₀) + c₀ • ((ρ_n n)⁻¹ • (Y_n n - Y₀))) + q_err n))
      atTop (𝓝 (det2R E₀ (D_lim + c₀ • Y_lim))) := by
    have hcont : Continuous (fun v : ℝ × ℝ => det2R E₀ v) :=
      (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)
    exact (hcont.tendsto _).comp hvec_tend
  refine ((hdet_sec.sub hdet_vec_tend).div_const (det2R D₀ Y₀)).congr fun n => ?_
  have hρ : ρ_n n ≠ 0 := hρ_ne n
  dsimp [E₀, q_err]
  rw [div_eq_iff hd]
  unfold det2R
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Real secant limit of a differentiable scalar function `f` along any `x_seq → x₀` (`x_seq n ≠ x₀`). -/
lemma tendsto_secant_of_hasDerivAt {f : ℝ → ℝ} {f' x₀ : ℝ} (hd : HasDerivAt f f' x₀)
    {x_seq : ℕ → ℝ} (hne : ∀ n, x_seq n ≠ x₀) (htend : Tendsto x_seq atTop (𝓝 x₀)) :
    Tendsto (fun n => (f (x_seq n) - f x₀) / (x_seq n - x₀)) atTop (𝓝 f') := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hd.hasFDerivAt.isLittleO.bound (half_pos hε))
  filter_upwards [Metric.tendsto_nhds.mp htend δ hδ_pos] with n hn
  have hne0 : x_seq n - x₀ ≠ 0 := sub_ne_zero.mpr (hne n)
  have hbd : |f (x_seq n) - f x₀ - f' * (x_seq n - x₀)| ≤ (ε / 2) * |x_seq n - x₀| := by
    simpa [ContinuousLinearMap.smulRight_apply, mul_comm] using hδ hn
  rw [← div_le_iff₀ (abs_pos.mpr hne0)] at hbd
  have hrew : (f (x_seq n) - f x₀) / (x_seq n - x₀) - f' =
      (f (x_seq n) - f x₀ - f' * (x_seq n - x₀)) / (x_seq n - x₀) := by
    rw [eq_div_iff hne0, sub_mul, div_mul_cancel₀ _ hne0]
  rw [Real.dist_eq, hrew, abs_div]
  exact lt_of_le_of_lt hbd (half_lt_self hε)

/-- **Deterministic Argument Secant Limit (`R25` Proof L80–83)**:
For fixed `u ∈ C.GoodMark` and `x ∈ [-R, R]` with `(u, x) ∈ C.GoodEval` and `C.m_cut u x ≤ M`,
`(C.F_val u (x_seq n) - C.F_val u x) / (x_seq n - x) → C.F_dag u x` along EVERY sequence
`x_seq → x` (`x_seq n ≠ x`) in `{ x' ∈ [-R, R] | (u, x') ∈ C.GoodEval ∧ C.m_cut u x' ≤ M }`. -/
theorem tendsto_F_val_arg_secant {R : ℝ} {α : Type*} [MeasurableSpace α]
    (C : R25ChartSystem R α) {u : α} {x : ℝ} {M : ℕ}
    (hu : u ∈ C.GoodMark) (he : (u, x) ∈ C.GoodEval) (hx : x ∈ Icc (-R) R) (hm : C.m_cut u x ≤ M)
    {x_seq : ℕ → ℝ}
    (hseq : ∀ n, x_seq n ∈ Icc (-R) R ∧ (u, x_seq n) ∈ C.GoodEval ∧
      C.m_cut u (x_seq n) ≤ M ∧ x_seq n ≠ x)
    (htend : Tendsto x_seq atTop (𝓝 x)) :
    Tendsto (fun n => (C.F_val u (x_seq n) - C.F_val u x) / (x_seq n - x))
      atTop (𝓝 (C.F_dag u x)) := by
  set k := C.chartIdx u
  set r_k := C.r_chart k
  have hrk : 0 < r_k := C.r_chart_pos k
  have hx_Ioo : x ∈ Ioo (-R - r_k) (R + r_k) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let ρ : ℕ → ℝ := fun n => x_seq n - x
  have hρ_ne : ∀ n, ρ n ≠ 0 := fun n => sub_ne_zero.mpr (hseq n).2.2.2
  have hρ_tend : Tendsto ρ atTop (𝓝 0) := by
    simpa [ρ, sub_self] using htend.sub (tendsto_const_nhds (x := x))
  have hx_U : (x : ℂ) ∈ openComplexBox R r_k := ofReal_mem_openComplexBox hrk hx_Ioo
  have hΦ_holo : DifferentiableOn ℂ (C.Φ_C u) (openComplexBox R r_k) := C.Φ_holo u hu
  have hdΦ_holo : DifferentiableOn ℂ (deriv (C.Φ_C u)) (openComplexBox R r_k) :=
    (hΦ_holo.analyticOnNhd (isOpen_openComplexBox R r_k)).deriv.differentiableOn
  have hΦ_hd : ∀ j : Fin 5,
      HasDerivAt (fun s : ℝ => (C.Φ_C u (s : ℂ) j).re) ((deriv (C.Φ_C u) (x : ℂ) j).re) x := by
    intro j
    let π_j : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j
    have hproj : deriv (fun w => C.Φ_C u w j) (x : ℂ) = deriv (C.Φ_C u) (x : ℂ) j :=
      (π_j.hasFDerivAt.comp_hasDerivAt (x : ℂ)
        (hΦ_holo.differentiableAt ((isOpen_openComplexBox R r_k).mem_nhds hx_U)).hasDerivAt).deriv
    rcases analyticOnNhd_re_of_differentiableOn_box hrk (differentiableOn_pi.mp hΦ_holo j)
      with ⟨han, hder⟩
    have hd1 := (han x hx_Ioo).differentiableAt.hasDerivAt
    rwa [hder x hx_Ioo, hproj] at hd1
  have hdΦ_hd : ∀ j : Fin 5,
      HasDerivAt (fun s : ℝ => (deriv (C.Φ_C u) (s : ℂ) j).re)
        ((deriv (deriv (C.Φ_C u)) (x : ℂ) j).re) x := by
    intro j
    let π_j : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j
    have hproj : deriv (fun w => deriv (C.Φ_C u) w j) (x : ℂ) =
        deriv (deriv (C.Φ_C u)) (x : ℂ) j :=
      (π_j.hasFDerivAt.comp_hasDerivAt (x : ℂ)
        (hdΦ_holo.differentiableAt ((isOpen_openComplexBox R r_k).mem_nhds hx_U)).hasDerivAt).deriv
    rcases analyticOnNhd_re_of_differentiableOn_box hrk (differentiableOn_pi.mp hdΦ_holo j)
      with ⟨han, hder⟩
    have hd1 := (han x hx_Ioo).differentiableAt.hasDerivAt
    rwa [hder x hx_Ioo, hproj] at hd1
  have hΦ_sec : ∀ j : Fin 5, Tendsto
      (fun n => ((C.Φ_C u (x_seq n : ℂ) j).re - (C.Φ_C u (x : ℂ) j).re) / ρ n)
      atTop (𝓝 ((deriv (C.Φ_C u) (x : ℂ) j).re)) :=
    fun j => tendsto_secant_of_hasDerivAt (hΦ_hd j) (fun n => (hseq n).2.2.2) htend
  have hdΦ_sec : ∀ j : Fin 5, Tendsto
      (fun n => ((deriv (C.Φ_C u) (x_seq n : ℂ) j).re - (deriv (C.Φ_C u) (x : ℂ) j).re) / ρ n)
      atTop (𝓝 ((deriv (deriv (C.Φ_C u)) (x : ℂ) j).re)) :=
    fun j => tendsto_secant_of_hasDerivAt (hdΦ_hd j) (fun n => (hseq n).2.2.2) htend
  have hY_cont : Tendsto (fun n => C.Y_R u (x_seq n)) atTop (𝓝 (C.Y_R u x)) := by
    rw [C.Y_R_eq hu hx]
    refine (((hdΦ_hd 0).continuousAt.tendsto.comp htend).prodMk_nhds
      ((hdΦ_hd 1).continuousAt.tendsto.comp htend)).congr fun n => ?_
    simp only [Function.comp_def]; rw [C.Y_R_eq hu (hseq n).1]
  have hΓ_sec : Tendsto (fun n => (ρ n)⁻¹ •
      (((C.Φ_C u (x_seq n : ℂ) 0).re, (C.Φ_C u (x_seq n : ℂ) 1).re) -
        ((C.Φ_C u (x : ℂ) 0).re, (C.Φ_C u (x : ℂ) 1).re))) atTop (𝓝 (C.Y_R u x)) := by
    rw [C.Y_R_eq hu hx]
    refine ((hΦ_sec 0).prodMk_nhds (hΦ_sec 1)).congr fun n => ?_
    ext <;> simp [div_eq_inv_mul]
  have hD_sec : Tendsto (fun n => (ρ n)⁻¹ • (C.D_R u (x_seq n) - C.D_R u x))
      atTop (𝓝 (C.D'_R u x)) := by
    rw [C.D'_R_eq hu hx]
    refine ((hΦ_sec 2).prodMk_nhds (hΦ_sec 3)).congr fun n => ?_
    rw [C.D_R_eq hu (hseq n).1, C.D_R_eq hu hx]; ext <;> simp [div_eq_inv_mul]
  have hY_sec : Tendsto (fun n => (ρ n)⁻¹ • (C.Y_R u (x_seq n) - C.Y_R u x))
      atTop (𝓝 (C.Y'_R u x)) := by
    rw [C.Y'_R_eq hu hx]
    refine ((hdΦ_sec 0).prodMk_nhds (hdΦ_sec 1)).congr fun n => ?_
    rw [C.Y_R_eq hu (hseq n).1, C.Y_R_eq hu hx]; ext <;> simp [div_eq_inv_mul]
  have hG_sec : Tendsto (fun n => (C.G_R u (x_seq n) - C.G_R u x) / ρ n)
      atTop (𝓝 (C.G'_R u x)) := by
    rw [C.G'_R_eq hu hx]
    refine (hΦ_sec 4).congr fun n => ?_
    rw [C.G_R_eq hu (hseq n).1, C.G_R_eq hu hx]
  have hsec := C.secant_test hu he hx rfl hm (fun _ => u) x_seq ρ (C.Y_R u x) 0 1
    (fun n => ⟨hu, (hseq n).2.1, (hseq n).1, hρ_ne n, rfl, (hseq n).2.2.1, by
      rw [sub_self, norm_zero, zero_add, one_mul]⟩)
    hρ_tend hΓ_sec (by simp only [sub_self, zero_div]; exact tendsto_const_nhds)
  have hdet_sec : Tendsto
      (fun n => det2R (C.D_R u x + C.c_coeff u x • C.Y_R u x)
        (C.D_R u (x_seq n) + C.c_coeff u (x_seq n) • C.Y_R u (x_seq n)) / ρ n)
      atTop (𝓝 (C.W_form u x (C.Y_R u x, 0))) := by
    refine hsec.congr fun n => ?_
    rw [C.D_R_eq hu hx, C.Y_R_eq hu hx, C.D_R_eq hu (hseq n).1, C.Y_R_eq hu (hseq n).1]
  have hc_bd : ∀ n, |(C.c_coeff u (x_seq n) - C.c_coeff u x) / ρ n| ≤ C.L_past k M := fun n => by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (hρ_ne n))]
    have h1 := C.c_lip hu hu he (hseq n).2.1 hx (hseq n).1 rfl rfl hm (hseq n).2.2.1
    simpa [ρ] using h1
  have hd_ne : det2R (C.D_R u x) (C.Y_R u x) ≠ 0 := by
    rw [C.D_R_eq hu hx, C.Y_R_eq hu hx]; exact C.frame_det_ne u hu x hx
  have hc_sec := tendsto_c_secant_of_det_tendsto hd_ne hρ_ne hc_bd hY_cont hD_sec hY_sec hdet_sec
  refine (hc_sec.add hG_sec).congr fun n => ?_
  dsimp [R25ChartSystem.F_val, ρ]; rw [← add_div]; congr 1; ring

/-- **Deterministic Part-Position Secant Limit (`R25` Proof L136–140, eq. `(2)`)**:
For `(h, b₀) ∈ P.Part p` satisfying `P.HasPartDerivsAt h b₀` and fixed `s ∈ [-R, R]` with
`(b₀.2, s) ∈ C.GoodEval` and `C.m_cut b₀.2 s ≤ M`,
`(C.F_val (b_seq n).2 s - C.F_val b₀.2 s) / ((b_seq n).1 - b₀.1) → P.F_dot (h, b₀) s` along
EVERY sequence `b_seq` on `P.Part p` with `(b_seq n).1 → b₀.1` (`(b_seq n).1 ≠ b₀.1`),
`((b_seq n).2, s) ∈ C.GoodEval`, and `C.m_cut (b_seq n).2 s ≤ M`. -/
theorem tendsto_F_val_part_secant
    {H α : Type*} [MeasurableSpace H] [MeasurableSpace α] {R : ℝ}
    {C : R25ChartSystem R α} {a b : H → ℝ}
    (P : R25PartSystem H R α C a b) {p M : ℕ} {h : H} {b₀ : ℝ × α} {s : ℝ}
    (hb₀_part : (h, b₀) ∈ P.Part p) (hder : P.HasPartDerivsAt h b₀)
    (hs : s ∈ Icc (-R) R) (he₀ : (b₀.2, s) ∈ C.GoodEval) (hm₀ : C.m_cut b₀.2 s ≤ M)
    {b_seq : ℕ → ℝ × α}
    (hseq : ∀ n, (h, b_seq n) ∈ P.Part p ∧ ((b_seq n).2, s) ∈ C.GoodEval ∧
      C.m_cut (b_seq n).2 s ≤ M ∧ (b_seq n).1 ≠ b₀.1)
    (htend : Tendsto (fun n => (b_seq n).1) atTop (𝓝 b₀.1)) :
    Tendsto (fun n => (C.F_val (b_seq n).2 s - C.F_val b₀.2 s) / ((b_seq n).1 - b₀.1))
      atTop (𝓝 (P.F_dot (h, b₀) s)) := by
  set k := P.chart_part p
  set r_k := C.r_chart k
  have hrk : 0 < r_k := C.r_chart_pos k
  rcases P.part_mem hb₀_part with ⟨hu₀, _, hk₀⟩
  obtain ⟨Φ_dot_C, _, _, hΦ_dot_eq, hdΦ_dot_eq, hTay⟩ := hder p hb₀_part
  let ρ : ℕ → ℝ := fun n => (b_seq n).1 - b₀.1
  have hρ_ne : ∀ n, ρ n ≠ 0 := fun n => sub_ne_zero.mpr (hseq n).2.2.2
  have hρ_tend : Tendsto ρ atTop (𝓝 0) := by
    simpa [ρ, sub_self] using htend.sub (tendsto_const_nhds (x := b₀.1))
  have hs_K3 : (s : ℂ) ∈ complexBox R (r_k / 3) := ofReal_mem_complexBox (by positivity) hs
  have hk_sec : Tendsto (fun n => (C.k_scale (b_seq n).2 - C.k_scale b₀.2) / ρ n)
      atTop (𝓝 (P.k_dot (h, b₀))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := hTay (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp htend δ hδ_pos] with n hn
    rw [Real.dist_eq] at hn
    have h1 := (hδ (b_seq n) (hseq n).1 hn).1
    rw [← div_le_iff₀ (abs_pos.mpr (hρ_ne n))] at h1
    have hrew : (C.k_scale (b_seq n).2 - C.k_scale b₀.2) / ρ n - P.k_dot (h, b₀) =
        (C.k_scale (b_seq n).2 - C.k_scale b₀.2 - P.k_dot (h, b₀) * ρ n) / ρ n := by
      rw [eq_div_iff (hρ_ne n), sub_mul, div_mul_cancel₀ _ (hρ_ne n)]
    rw [Real.dist_eq, hrew, abs_div]
    exact lt_of_le_of_lt h1 (half_lt_self hε)
  have hΦ_sec : ∀ j : Fin 5, Tendsto
      (fun n => ((C.Φ_C (b_seq n).2 (s : ℂ) j).re - (C.Φ_C b₀.2 (s : ℂ) j).re) / ρ n)
      atTop (𝓝 (P.Φ_dot_R (h, b₀) s j)) := fun j => by
    rw [hΦ_dot_eq s hs]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := hTay (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp htend δ hδ_pos] with n hn
    rw [Real.dist_eq] at hn
    have h1 := (Complex.abs_re_le_norm _).trans
      ((norm_le_pi_norm _ j).trans ((hδ (b_seq n) (hseq n).1 hn).2.1 (s : ℂ) hs_K3))
    rw [← div_le_iff₀ (abs_pos.mpr (hρ_ne n))] at h1
    have hrew : ((C.Φ_C (b_seq n).2 (s : ℂ) j).re - (C.Φ_C b₀.2 (s : ℂ) j).re) / ρ n -
        (Φ_dot_C (s : ℂ) j).re =
        (((C.Φ_C (b_seq n).2 (s : ℂ) - C.Φ_C b₀.2 (s : ℂ) -
          ((ρ n : ℝ) : ℂ) • Φ_dot_C (s : ℂ)) j).re) / ρ n := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [eq_div_iff (hρ_ne n), sub_mul, div_mul_cancel₀ _ (hρ_ne n)]; ring
    rw [Real.dist_eq, hrew, abs_div]
    exact lt_of_le_of_lt h1 (half_lt_self hε)
  have hdΦ_sec : ∀ j : Fin 5, Tendsto
      (fun n => ((deriv (C.Φ_C (b_seq n).2) (s : ℂ) j).re -
        (deriv (C.Φ_C b₀.2) (s : ℂ) j).re) / ρ n)
      atTop (𝓝 (P.deriv_Φ_dot_R (h, b₀) s j)) := fun j => by
    rw [hdΦ_dot_eq s hs]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := hTay (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp htend δ hδ_pos] with n hn
    rw [Real.dist_eq] at hn
    have h1 := (Complex.abs_re_le_norm _).trans
      ((norm_le_pi_norm _ j).trans ((hδ (b_seq n) (hseq n).1 hn).2.2 (s : ℂ) hs_K3))
    rw [← div_le_iff₀ (abs_pos.mpr (hρ_ne n))] at h1
    have hrew : ((deriv (C.Φ_C (b_seq n).2) (s : ℂ) j).re -
        (deriv (C.Φ_C b₀.2) (s : ℂ) j).re) / ρ n - (deriv Φ_dot_C (s : ℂ) j).re =
        (((deriv (C.Φ_C (b_seq n).2) (s : ℂ) - deriv (C.Φ_C b₀.2) (s : ℂ) -
          ((ρ n : ℝ) : ℂ) • deriv Φ_dot_C (s : ℂ)) j).re) / ρ n := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [eq_div_iff (hρ_ne n), sub_mul, div_mul_cancel₀ _ (hρ_ne n)]; ring
    rw [Real.dist_eq, hrew, abs_div]
    exact lt_of_le_of_lt h1 (half_lt_self hε)
  have hΓ_sec : Tendsto (fun n => (ρ n)⁻¹ •
      (((C.Φ_C (b_seq n).2 (s : ℂ) 0).re, (C.Φ_C (b_seq n).2 (s : ℂ) 1).re) -
        ((C.Φ_C b₀.2 (s : ℂ) 0).re, (C.Φ_C b₀.2 (s : ℂ) 1).re)))
      atTop (𝓝 (P.Γ_dot (h, b₀) s)) :=
    ((hΦ_sec 0).prodMk_nhds (hΦ_sec 1)).congr fun n => by ext <;> simp [div_eq_inv_mul]
  have hD_sec : Tendsto (fun n => (ρ n)⁻¹ • (C.D_R (b_seq n).2 s - C.D_R b₀.2 s))
      atTop (𝓝 (P.D_dot (h, b₀) s)) := by
    refine ((hΦ_sec 2).prodMk_nhds (hΦ_sec 3)).congr fun n => ?_
    rw [C.D_R_eq (P.part_mem (hseq n).1).1 hs, C.D_R_eq hu₀ hs]; ext <;> simp [div_eq_inv_mul]
  have hY_sec : Tendsto (fun n => (ρ n)⁻¹ • (C.Y_R (b_seq n).2 s - C.Y_R b₀.2 s))
      atTop (𝓝 (P.Y_dot (h, b₀) s)) := by
    refine ((hdΦ_sec 0).prodMk_nhds (hdΦ_sec 1)).congr fun n => ?_
    rw [C.Y_R_eq (P.part_mem (hseq n).1).1 hs, C.Y_R_eq hu₀ hs]; ext <;> simp [div_eq_inv_mul]
  have hY_cont : Tendsto (fun n => C.Y_R (b_seq n).2 s) atTop (𝓝 (C.Y_R b₀.2 s)) := by
    have hdiff0 : Tendsto (fun n => ρ n • ((ρ n)⁻¹ • (C.Y_R (b_seq n).2 s - C.Y_R b₀.2 s)))
        atTop (𝓝 0) := by
      simpa using hρ_tend.smul hY_sec
    have hsub0 : Tendsto (fun n => C.Y_R (b_seq n).2 s - C.Y_R b₀.2 s) atTop (𝓝 0) :=
      hdiff0.congr fun n => smul_inv_smul₀ (hρ_ne n) _
    simpa using hsub0.add (tendsto_const_nhds (x := C.Y_R b₀.2 s))
  have hG_sec : Tendsto (fun n => (C.G_R (b_seq n).2 s - C.G_R b₀.2 s) / ρ n)
      atTop (𝓝 (P.G_dot (h, b₀) s)) :=
    (hΦ_sec 4).congr fun n => by rw [C.G_R_eq (P.part_mem (hseq n).1).1 hs, C.G_R_eq hu₀ hs]
  have ha_sec : Tendsto
      (fun n => (C.k_scale (b_seq n).2 - C.k_scale b₀.2) / (C.k_scale b₀.2 * ρ n))
      atTop (𝓝 (P.k_dot (h, b₀) / C.k_scale b₀.2)) := by
    refine (hk_sec.div_const (C.k_scale b₀.2)).congr fun n => ?_
    rw [div_div, mul_comm (ρ n)]
  have hsec := C.secant_test hu₀ he₀ hs hk₀ hm₀
    (fun n => (b_seq n).2) (fun _ => s) ρ (P.Γ_dot (h, b₀) s)
    (P.k_dot (h, b₀) / C.k_scale b₀.2) (P.lip_part p)
    (fun n => by
      rcases P.part_mem (hseq n).1 with ⟨hun, _, hkn⟩
      exact ⟨hun, (hseq n).2.1, hs, hρ_ne n, hkn, (hseq n).2.2.1, by
        rw [sub_self, abs_zero, add_zero]; exact P.part_jet_lip hb₀_part (hseq n).1⟩)
    hρ_tend hΓ_sec ha_sec
  have hdet_sec : Tendsto
      (fun n => det2R (C.D_R b₀.2 s + C.c_coeff b₀.2 s • C.Y_R b₀.2 s)
        (C.D_R (b_seq n).2 s + C.c_coeff (b_seq n).2 s • C.Y_R (b_seq n).2 s) / ρ n)
      atTop (𝓝 (C.W_form b₀.2 s (P.Γ_dot (h, b₀) s, P.k_dot (h, b₀) / C.k_scale b₀.2))) := by
    refine hsec.congr fun n => ?_
    rcases P.part_mem (hseq n).1 with ⟨hun, _, _⟩
    rw [C.D_R_eq hu₀ hs, C.Y_R_eq hu₀ hs, C.D_R_eq hun hs, C.Y_R_eq hun hs]
  have hc_bd : ∀ n, |(C.c_coeff (b_seq n).2 s - C.c_coeff b₀.2 s) / ρ n| ≤
      C.L_past k M * P.lip_part p := fun n => by
    rcases P.part_mem (hseq n).1 with ⟨hun, _, hkn⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (hρ_ne n))]
    calc |C.c_coeff (b_seq n).2 s - C.c_coeff b₀.2 s|
        ≤ C.L_past k M * (‖C.jet (b_seq n).2 - C.jet b₀.2‖ + |s - s|) :=
          C.c_lip hu₀ hun he₀ (hseq n).2.1 hs hs hk₀ hkn hm₀ (hseq n).2.2.1
      _ ≤ C.L_past k M * (P.lip_part p * |ρ n| + 0) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (P.part_jet_lip hb₀_part (hseq n).1) (by simp))
            (C.L_past_nonneg k M)
      _ = (C.L_past k M * P.lip_part p) * |ρ n| := by ring
  have hd_ne : det2R (C.D_R b₀.2 s) (C.Y_R b₀.2 s) ≠ 0 := by
    rw [C.D_R_eq hu₀ hs, C.Y_R_eq hu₀ hs]; exact C.frame_det_ne b₀.2 hu₀ s hs
  have hc_sec := tendsto_c_secant_of_det_tendsto hd_ne hρ_ne hc_bd hY_cont hD_sec hY_sec hdet_sec
  refine (hc_sec.add hG_sec).congr fun n => ?_
  dsimp [R25ChartSystem.F_val, ρ]; rw [← add_div]; congr 1; ring

/-! ## 3. Polynomial secant & Lagrange `snoc` interpolation (`R25` Proof L144–147) -/

lemma tendsto_poly_eval_secant (P : Polynomial ℝ) {x₀ : ℝ} {x_seq : ℕ → ℝ}
    (hne : ∀ n, x_seq n ≠ x₀) (htend : Tendsto x_seq atTop (𝓝 x₀)) :
    Tendsto (fun n => (P.eval (x_seq n) - P.eval x₀) / (x_seq n - x₀))
      atTop (𝓝 ((Polynomial.derivative P).eval x₀)) :=
  tendsto_secant_of_hasDerivAt (P.hasDerivAt x₀) hne htend

/-- If `s₀ : Fin (q + 1) → ℝ` is injective, `x ∉ range s₀`, and the `(q + 2)`-point
`lagrangeWeights` sum of `g` on `Fin.snoc s₀ x` vanishes, then `g x` equals the degree-`≤ q`
Lagrange interpolant of `g` on `s₀` evaluated at `x` (`R25` Proof L147). -/
lemma eq_interpolate_of_lagrangeWeights_snoc_zero {q : ℕ}
    {s₀ : Fin (q + 1) → ℝ} (hs₀ : Function.Injective s₀) {g : ℝ → ℝ} {x : ℝ}
    (hx : ∀ k : Fin (q + 1), x ≠ s₀ k)
    (hsum : ∑ i : Fin (q + 2),
      lagrangeWeights q (Fin.snoc (α := fun _ => ℝ) s₀ x) i *
        g (Fin.snoc (α := fun _ => ℝ) s₀ x i) = 0) :
    g x = (Lagrange.interpolate Finset.univ s₀ (fun k => g (s₀ k))).eval x := by
  let s : Fin (q + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) s₀ x
  have hs_inj : Function.Injective s := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast k =>
            simp only [s, Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact False.elim (hx k hij)
    | cast k₁ =>
        induction j using Fin.lastCases with
        | last =>
            simp only [s, Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact False.elim (hx k₁ hij.symm)
        | cast k₂ =>
            simp only [s, Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hs₀ hij)
  let Q : Polynomial ℝ := Lagrange.interpolate Finset.univ s₀ (fun k => g (s₀ k))
  have hQ_zero : ∑ i : Fin (q + 2), lagrangeWeights q s i * Q.eval (s i) = 0 :=
    lagrangeWeights_sum_eq_zero q s hs_inj Q (natDegree_interpolate_le_uncond _ _)
  have hdiff : ∑ i : Fin (q + 2), lagrangeWeights q s i * (g (s i) - Q.eval (s i)) = 0 := by
    have h1 : (∑ i : Fin (q + 2), lagrangeWeights q s i * (g (s i) - Q.eval (s i))) =
        (∑ i : Fin (q + 2), lagrangeWeights q s i * g (s i)) -
          (∑ i : Fin (q + 2), lagrangeWeights q s i * Q.eval (s i)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hsum, hQ_zero, sub_self]
  rw [Fin.sum_univ_castSucc] at hdiff
  have hfirst0 : (∑ k : Fin (q + 1),
      lagrangeWeights q s k.castSucc * (g (s k.castSucc) - Q.eval (s k.castSucc))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [s, Fin.snoc_castSucc]
    rw [Lagrange.eval_interpolate_at_node (r := fun j => g (s₀ j)) hs₀.injOn (Finset.mem_univ k),
      sub_self, mul_zero]
  rw [hfirst0, zero_add] at hdiff
  simp only [s, Fin.snoc_last] at hdiff
  have hw_ne : lagrangeWeights q (Fin.snoc (α := fun _ => ℝ) s₀ x) (Fin.last (q + 1)) ≠ 0 := by
    unfold lagrangeWeights
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr ?_)
    have hne_l : l ≠ Fin.last (q + 1) := (Finset.mem_erase.mp hl).1
    induction l using Fin.lastCases with
    | last => exact False.elim (hne_l rfl)
    | cast k => simpa [Fin.snoc_last, Fin.snoc_castSucc] using hx k
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hw_ne)

end SmallParameterStandardMap.R27.Step5
