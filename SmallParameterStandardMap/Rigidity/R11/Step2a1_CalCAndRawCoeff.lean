module

public import SmallParameterStandardMap.Rigidity.R11.Step1d3b2d_FixedLabelReduction

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2a1): Orthogonal Frame `B_orth`, Combined Profile `calC`, and Borel Taylor Coefficients

1. Constructs `B_orth a : Matrix (Fin 2) (Fin 2) ℝ` with `(B_orth a).det = a` and
   `frameComp (B_orth a) y = (a * normSq2 y)⁻¹ • (y.2, -y.1)` for every `a ≠ 0` (both signs),
   identifying `curveC (B_orth a) C t` with `orthShear γ X.encode t` at all regular `t`.
2. Defines `calC B C t := curveC B C t + curveShearSeries B C t`.
3. Proves the forward finite-difference MVT convergence `tendsto_fwdDiffAt_iteratedDeriv`
   for every `AnalyticOnNhd ℝ f univ` and constructs Borel-measurable raw evaluators
   `curveShearStepRaw`, `curveShearSeriesRaw`, and `G_taylorCoeff` on `CrossingCode`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Orthogonal frame `B_orth` and combined profile `calC` -/

/-- Diagonal frame matrix with determinant `a` whose `frameComp` is the orthogonal complement. -/
def B_orth (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt |a|, 0; 0, (if 0 ≤ a then (1 : ℝ) else -1) * Real.sqrt |a|]

lemma det_B_orth (a : ℝ) : (B_orth a).det = a := by
  unfold B_orth
  rw [Matrix.det_fin_two_of]
  have hsq : Real.sqrt |a| * Real.sqrt |a| = |a| := Real.mul_self_sqrt (abs_nonneg a)
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte, one_mul, mul_zero, sub_zero]
    rw [hsq, abs_of_nonneg ha]
  · simp only [ha, ↓reduceIte, mul_zero, sub_zero]
    have h1 : Real.sqrt |a| * (-1 * Real.sqrt |a|) = -|a| := by linarith [hsq]
    rw [h1, abs_of_neg (not_le.mp ha), neg_neg]

lemma inv_B_orth {a : ℝ} (ha : a ≠ 0) :
    (B_orth a)⁻¹ =
      !![(Real.sqrt |a|)⁻¹, 0; 0, (if 0 ≤ a then (1 : ℝ) else -1) * (Real.sqrt |a|)⁻¹] := by
  have hs_ne : Real.sqrt |a| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr ha)).ne'
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B_orth, Matrix.mul_apply, Fin.sum_univ_two]
  · exact mul_inv_cancel₀ hs_ne
  · by_cases h : 0 ≤ a <;> simp [h, mul_inv_cancel₀ hs_ne]

lemma frameComp_B_orth {a : ℝ} (ha : a ≠ 0) (y : ℝ × ℝ) :
    frameComp (B_orth a) y = (a * normSq2 y)⁻¹ • (y.2, -y.1) := by
  have hs_pos : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr (abs_pos.mpr ha)
  have hs_ne : Real.sqrt |a| ≠ 0 := hs_pos.ne'
  have hsq : Real.sqrt |a| ^ 2 = |a| := Real.sq_sqrt (abs_nonneg a)
  set sgn : ℝ := if 0 ≤ a then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; by_cases h : 0 ≤ a <;> simp [h]
  have hsgn_mul : sgn * |a| = a := by
    dsimp only [sgn]; by_cases h : 0 ≤ a
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have hBy : matApp (B_orth a) y = (Real.sqrt |a| * y.1, sgn * Real.sqrt |a| * y.2) := by
    ext <;> simp [matApp, B_orth, sgn]
  have hnsq : normSq2 (matApp (B_orth a) y) = |a| * normSq2 y := by
    rw [hBy]; unfold normSq2
    calc (Real.sqrt |a| * y.1) ^ 2 + (sgn * Real.sqrt |a| * y.2) ^ 2
        = Real.sqrt |a| ^ 2 * y.1 ^ 2 + sgn ^ 2 * Real.sqrt |a| ^ 2 * y.2 ^ 2 := by ring
      _ = |a| * (y.1 ^ 2 + y.2 ^ 2) := by rw [hsq, hsgn_sq]; ring
  unfold frameComp eucComp
  rw [inv_B_orth ha, hnsq, hBy]
  ext
  · simp only [matApp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero, Prod.smul_fst, smul_eq_mul]
    by_cases hy : normSq2 y = 0
    · simp [hy]
    · have ha_abs : |a| ≠ 0 := (abs_pos.mpr ha).ne'
      have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; by_cases h : 0 ≤ a <;> simp [h]
      have h1 : (Real.sqrt |a|)⁻¹ * (sgn * Real.sqrt |a| * y.2 / (|a| * normSq2 y)) =
          sgn * y.2 / (|a| * normSq2 y) := by field_simp [hs_ne, ha_abs, hy]
      rw [h1, ← hsgn_mul]
      field_simp [hsgn_ne, ha_abs, hy]
      have habs_sgn : |sgn| = 1 := by dsimp only [sgn]; by_cases h : 0 ≤ a <;> simp [h]
      rw [hsgn_sq, one_mul, abs_mul, habs_sgn, one_mul, abs_abs]
  · simp only [matApp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_add, Prod.smul_snd, smul_eq_mul]
    by_cases hy : normSq2 y = 0
    · simp [hy]
    · have ha_abs : |a| ≠ 0 := (abs_pos.mpr ha).ne'
      have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; by_cases h : 0 ≤ a <;> simp [h]
      have h1 : sgn * (Real.sqrt |a|)⁻¹ * (-(Real.sqrt |a| * y.1) / (|a| * normSq2 y)) =
          -(sgn * y.1) / (|a| * normSq2 y) := by field_simp [hs_ne, ha_abs, hy]
      change sgn * (Real.sqrt |a|)⁻¹ * (-(Real.sqrt |a| * y.1) / (|a| * normSq2 y)) =
        (a * normSq2 y)⁻¹ * -y.1
      rw [h1, ← hsgn_mul]
      field_simp [hsgn_ne, ha_abs, hy]
      have habs_sgn : |sgn| = 1 := by dsimp only [sgn]; by_cases h : 0 ≤ a <;> simp [h]
      rw [hsgn_sq, one_mul, abs_mul, habs_sgn, one_mul, abs_abs]

/-- Combined shear profile `CalC = c + G = curveC + curveShearSeries`. -/
def calC {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ}
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det) (t : ℝ) : ℝ :=
  curveC B C t + curveShearSeries B C t

lemma curveC_B_orth_eq_orthShear {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {z_lift : ℝ × ℝ} (hz : radianLiftProj z_lift = X.point.2)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift
      X.E X.Y (B_orth X.label.multiplier).det)
    {t : ℝ} {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : X.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1)
    (hreg_t : IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t) :
    curveC (B_orth X.label.multiplier) C t = orthShear γ X.encode t := by
  let L := X.label
  have hB_det : (B_orth L.multiplier).det = L.multiplier := det_B_orth L.multiplier
  have hB : (B_orth L.multiplier).det ≠ 0 := by rw [hB_det]; exact L.multiplier_ne_zero
  have hbr_B : (B_orth L.multiplier).det * det2 E_t (deriv (C.Γ 0) t) = 1 := by
    convert hbr_t using 1; exact congrArg (· * _) hB_det
  have hc := (curveC_eq_of_regular hB C hbr_B hreg_t).2
  -- Evaluate `stableShiftRaw γ t X.encode` using `mkRegularOrbitData`
  let z₀ := torusCanonLift X.point.2
  have hz₀ : radianLiftProj z₀ = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  let D := mkRegularOrbitData L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  let C₀ := mkCanonicalCurve L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  let C_a : CanonicalStableCurve L.scale L.schedule X.point.1.val z_lift X.E X.Y L.multiplier :=
    { Γ := C.Γ, analytic := C.analytic, base := C.base, vel0 := C.vel0,
      transport := C.transport, decay := C.decay,
      normalization := fun s => by convert C.normalization s using 3; exact hB_det.symm }
  obtain ⟨b, _, hYb, hΓ_eq, hproj_eq⟩ :=
    radianLiftProj_canonicalCurve_eq_scale L.scale_pos L.multiplier_ne_zero hz hreg X.bracket_one C_a
      L.multiplier_ne_zero hz₀ hreg X.bracket_one C₀
  have hb1 : b = 1 := by
    have hY_ne : X.Y ≠ 0 := fun h0 => by have := X.bracket_one; rw [h0] at this; simp [det2] at this
    have h1 : (b - 1) • X.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  have hproj_t : radianLiftProj (D.Γ 0 t) = radianLiftProj (C.Γ 0 t) := by
    change radianLiftProj (C₀.Γ 0 t) = radianLiftProj (C_a.Γ 0 t); rw [hproj_eq t, one_mul]
  have hvel_t : deriv (D.Γ 0) t = deriv (C.Γ 0) t := by
    have hfun : D.Γ 0 = fun s => z₀ + (C_a.Γ 0 s - z_lift) := funext fun s => by
      change C₀.Γ 0 s = _; rw [hΓ_eq s, one_mul]
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (C_a.Γ 0) t := (C_a.analytic 0 t (mem_univ t)).differentiableAt
    have hd1 := (hasDerivAt_const t z₀).add (hdiff.hasDerivAt.sub_const z_lift)
    rw [zero_add] at hd1; exact hd1.deriv
  have hcurv : curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = D.Γ 0 t :=
    curve0Raw_eq_Γ D t
  have hvel : vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = deriv (D.Γ 0) t :=
    vel0Raw_eq_deriv_Γ D t
  have hraw : stableShiftRaw γ t X.encode =
      (L.schedule.isAlternating, L.scale, L.multiplier, X.point.1.val,
        radianLiftProj (C.Γ 0 t), E_t, deriv (C.Γ 0) t) := by
    have hAt : stableShiftRaw γ t X.encode =
        stableShiftRawAt L.schedule L.scale L.multiplier X.point.1 X.point.2 X.Y t := by
      unfold stableShiftRaw LabeledCrossing.encode
      cases X with | mk L' pt E' Y' hbr' =>
      rcases L'.valid_schedule with hs | hs <;> cases L' <;> dsimp only [L] at hs ⊢ <;> subst hs
      · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
      · simp only [SineSchedule.isAlternating, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
    rw [hAt]; unfold stableShiftRawAt; dsimp only
    rw [hcurv, hvel, hproj_t, hvel_t, expandVecLim_eq_of_regular hreg_t hbr_t]
  have hsh : orthShear γ X.encode t =
      (E_t.1 * (deriv (C.Γ 0) t).1 + E_t.2 * (deriv (C.Γ 0) t).2) / normSq2 (deriv (C.Γ 0) t) := by
    unfold orthShear; rw [hraw]
  rw [hc, hsh]
  unfold curveCompSeq
  rw [frameComp_B_orth L.multiplier_ne_zero]
  have hY_ne : deriv (C.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
  have hns_ne : normSq2 (deriv (C.Γ 0) t) ≠ 0 := by
    set v := deriv (C.Γ 0) t
    intro h0; apply hY_ne; unfold normSq2 at h0
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact Prod.ext h1 h2
  have ha := L.multiplier_ne_zero
  have hmul : (B_orth L.multiplier).det * det2 ((L.multiplier * normSq2 (deriv (C.Γ 0) t))⁻¹ •
      ((deriv (C.Γ 0) t).2, -(deriv (C.Γ 0) t).1)) E_t =
      L.multiplier * det2 ((L.multiplier * normSq2 (deriv (C.Γ 0) t))⁻¹ •
      ((deriv (C.Γ 0) t).2, -(deriv (C.Γ 0) t).1)) E_t :=
    congrArg (· * _) hB_det
  rw [hmul]
  unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [ha, hns_ne]
  ring

/-! ### 2. Forward finite differences, MVT convergence, and measurability -/

/-- `j`-th forward finite difference of `f : ℝ → ℝ` at `x` with step `h`. -/
def fwdDiffAt : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, f, _, x => f x
  | j + 1, f, h, x => (fwdDiffAt j f h (x + h) - fwdDiffAt j f h x) / h

lemma measurable_fwdDiffAt {α : Type*} [MeasurableSpace α]
    (j : ℕ) {f : α → ℝ → ℝ} (hf : ∀ x : ℝ, Measurable (fun a => f a x)) (h : ℝ) :
    ∀ x : ℝ, Measurable (fun a => fwdDiffAt j (f a) h x) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    intro x
    exact ((ih (x + h)).sub (ih x)).div_const h

private lemma hasDerivAt_fwdDiffAt (j : ℕ) {f : ℝ → ℝ}
    (hdiff : ∀ x : ℝ, DifferentiableAt ℝ f x) (h : ℝ) (x : ℝ) :
    HasDerivAt (fwdDiffAt j f h) (fwdDiffAt j (deriv f) h x) x := by
  induction j generalizing x with
  | zero => exact (hdiff x).hasDerivAt
  | succ j ih =>
    have h1 : HasDerivAt (fun u => fwdDiffAt j f h (u + h)) (fwdDiffAt j (deriv f) h (x + h)) x := by
      have hc := (ih (x + h)).comp x ((hasDerivAt_id x).add_const h)
      simpa [Function.comp_def] using hc
    exact (h1.sub (ih x)).div_const h

lemma exists_fwdDiffAt_eq_iteratedDeriv (j : ℕ) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∃ ξ ∈ Icc x (x + (j : ℝ) * h), fwdDiffAt j f h x = iteratedDeriv j f ξ := by
  induction j generalizing f x with
  | zero =>
    refine ⟨x, ⟨le_rfl, by simp⟩, ?_⟩
    simp [fwdDiffAt, iteratedDeriv_zero]
  | succ j ih =>
    have hdiff : ∀ u : ℝ, DifferentiableAt ℝ f u := fun u => (hf u (mem_univ u)).differentiableAt
    have hcont : ContinuousOn (fwdDiffAt j f h) (Icc x (x + h)) := fun u _ =>
      (hasDerivAt_fwdDiffAt j hdiff h u).continuousAt.continuousWithinAt
    have hderiv_on : ∀ u ∈ Ioo x (x + h),
        HasDerivAt (fwdDiffAt j f h) (fwdDiffAt j (deriv f) h u) u := fun u _ =>
      hasDerivAt_fwdDiffAt j hdiff h u
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fwdDiffAt j f h)
      (fwdDiffAt j (deriv f) h) (by linarith : x < x + h) hcont hderiv_on
    have hsub : x + h - x = h := by ring
    rw [hsub] at hc_eq
    have hslope : fwdDiffAt (j + 1) f h x = fwdDiffAt j (deriv f) h c := hc_eq.symm
    have hdf : AnalyticOnNhd ℝ (deriv f) univ := fun u _ => (hf u (mem_univ u)).deriv
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := ih hdf c
    refine ⟨ξ, ⟨le_trans hc_mem.1.le hξ_mem.1, ?_⟩, ?_⟩
    · have : c + (j : ℝ) * h ≤ (x + h) + (j : ℝ) * h := by linarith [hc_mem.2]
      calc ξ ≤ c + (j : ℝ) * h := hξ_mem.2
        _ ≤ x + ((j + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    · rw [hslope, hξ_eq, iteratedDeriv_succ']

lemma tendsto_fwdDiffAt_iteratedDeriv (j : ℕ) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) :
    Tendsto (fun n : ℕ => fwdDiffAt j f (1 / ((n : ℝ) + 1)) 0) atTop
      (𝓝 (iteratedDeriv j f 0)) := by
  have hex : ∀ n : ℕ, ∃ ξ ∈ Icc (0 : ℝ) ((j : ℝ) * (1 / ((n : ℝ) + 1))),
      fwdDiffAt j f (1 / ((n : ℝ) + 1)) 0 = iteratedDeriv j f ξ := fun n => by
    have hh : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simpa [zero_add] using exists_fwdDiffAt_eq_iteratedDeriv j hf hh 0
  choose ξ hξ_mem hξ_eq using hex
  have hξ_tend : Tendsto ξ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => (j : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) by
        simpa [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (j : ℝ))
      (fun n => (hξ_mem n).1) (fun n => (hξ_mem n).2)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) f := contDiffOn_univ.mp (hf.contDiffOn uniqueDiffOn_univ)
  have hcont : ContinuousAt (iteratedDeriv j f) 0 :=
    (hcd.continuous_iteratedDeriv j (by simp)).continuousAt
  have hcomp := hcont.tendsto.comp hξ_tend
  exact hcomp.congr fun n => (hξ_eq n).symm

/-! ### 3. Raw Borel evaluators for `curveShearStep`, `curveShearSeries`, and `G_taylorCoeff` -/

private lemma continuous_scheduleLiftIter_2a (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (k : ℕ) :
    Continuous (scheduleLiftIter A d i₀ k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    have hstep : Continuous (scheduleLift A d (i₀ + (k : ℤ))) :=
      (((continuous_const.mul continuous_fst).add
        (continuous_const.mul (Real.continuous_sin.comp continuous_fst))).sub continuous_snd).prodMk
        continuous_fst
    exact hstep.comp ih

private lemma continuous_scheduleLiftDeriv_2a (A : ℝ) (d : SineSchedule) (i₀ : ℤ) :
    Continuous (scheduleLiftDeriv A d i₀) := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  fin_cases r <;> fin_cases c
  · exact continuous_const.add (continuous_const.mul (Real.continuous_cos.comp continuous_fst))
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

private lemma continuous_scheduleLiftDerivIter_2a (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (k : ℕ) :
    Continuous (scheduleLiftDerivIter A d i₀ k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact ((continuous_scheduleLiftDeriv_2a A d (i₀ + k)).comp
      (continuous_scheduleLiftIter_2a A d i₀ k)).mul ih

private lemma measurable_matApp_2a {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {v : α → ℝ × ℝ}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun x => matApp (M x) (v x)) :=
  ((((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)).mul hv.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).mul hv.snd)).prodMk
  ((((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).mul hv.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)).mul hv.snd))

/-- Fixed-sheet raw evaluator for `curveShearStep (B_orth L.multiplier) C i t`. -/
def curveShearStepRawAt {γ : ℝ} (L : RigidityLabel γ) (i : ℕ)
    (i₀ : Fin L.schedule.period) (c : CrossingCode) (t : ℝ) : ℝ :=
  let z₀ : ℝ × ℝ := torusCanonLift c.2.2.2.2.1
  let Y₀ : ℝ × ℝ := c.2.2.2.2.2.2
  let pt0 : ℝ × ℝ := curve0Raw (scheduleKickSeq L.scale L.schedule i₀.val) z₀ Y₀ t
  let vel0 : ℝ × ℝ := vel0Raw (scheduleKickSeq L.scale L.schedule i₀.val) z₀ Y₀ t
  let pti : ℝ × ℝ := scheduleLiftIter L.scale L.schedule i₀.val i pt0
  let veli : ℝ × ℝ := matApp (scheduleLiftDerivIter L.scale L.schedule i₀.val i pt0) vel0
  let veli1 : ℝ × ℝ := matApp (scheduleLiftDerivIter L.scale L.schedule i₀.val (i + 1) pt0) vel0
  L.multiplier * det2 (frameComp (B_orth L.multiplier) veli1)
    (matApp (scheduleLiftDeriv L.scale L.schedule ((i₀.val : ℤ) + (i : ℤ)) pti)
      (frameComp (B_orth L.multiplier) veli))

/-- Raw Borel evaluator for `curveShearStep (B_orth L.multiplier) C i t` on `CrossingCode`. -/
def curveShearStepRaw {γ : ℝ} (L : RigidityLabel γ) (i : ℕ) (c : CrossingCode) (t : ℝ) : ℝ :=
  curveShearStepRawAt L i ⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ c t

private lemma measurable_curveShearStepRawAt {γ : ℝ} (L : RigidityLabel γ) (i : ℕ)
    (i₀ : Fin L.schedule.period) (t : ℝ) :
    Measurable (fun c : CrossingCode => curveShearStepRawAt L i i₀ c t) := by
  have hz_m : Measurable (fun c : CrossingCode => torusCanonLift c.2.2.2.2.1) :=
    measurable_torusCanonLift.comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hY_m : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have harg : Measurable (fun c : CrossingCode => (L.scale, torusCanonLift c.2.2.2.2.1, c.2.2.2.2.2.2, t)) :=
    measurable_const.prodMk (hz_m.prodMk (hY_m.prodMk measurable_const))
  have hpt0 := (measurable_curve0Raw_1d2 L.schedule i₀).comp harg
  have hvel0 := (measurable_vel0Raw_1d2 L.schedule i₀).comp harg
  have hpti := (continuous_scheduleLiftIter_2a L.scale L.schedule i₀.val i).measurable.comp hpt0
  have hveli := measurable_matApp_2a
    ((continuous_scheduleLiftDerivIter_2a L.scale L.schedule i₀.val i).measurable.comp hpt0) hvel0
  have hveli1 := measurable_matApp_2a
    ((continuous_scheduleLiftDerivIter_2a L.scale L.schedule i₀.val (i + 1)).measurable.comp hpt0) hvel0
  have hDi := (measurable_frameComp_fixed (B_orth L.multiplier)).comp hveli
  have hDi1 := (measurable_frameComp_fixed (B_orth L.multiplier)).comp hveli1
  have hpush := measurable_matApp_2a
    ((continuous_scheduleLiftDeriv_2a L.scale L.schedule ((i₀.val : ℤ) + (i : ℤ))).measurable.comp hpti) hDi
  have hres := measurable_const (a := L.multiplier).mul ((hDi1.fst.mul hpush.snd).sub (hDi1.snd.mul hpush.fst))
  convert hres using 1
  funext c; rfl

lemma measurable_curveShearStepRaw {γ : ℝ} (L : RigidityLabel γ) (i : ℕ) (t : ℝ) :
    Measurable (fun c : CrossingCode => curveShearStepRaw L i c t) := by
  have hmod_m : Measurable (fun k : ℕ =>
      (⟨k % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period)) :=
    Measurable.of_discrete
  have hi_m : Measurable (fun c : CrossingCode =>
      (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period)) :=
    hmod_m.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hsum : (fun c : CrossingCode => curveShearStepRaw L i c t) =
      fun c => ∑ i₀ : Fin L.schedule.period,
        if (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period) = i₀
        then curveShearStepRawAt L i i₀ c t else 0 :=
    funext fun c => by rw [Finset.sum_ite_eq]; simp [curveShearStepRaw]
  rw [hsum]
  exact Finset.measurable_sum _ fun i₀ _ =>
    Measurable.ite (measurableSet_eq_fun hi_m measurable_const)
      (measurable_curveShearStepRawAt L i i₀ t) measurable_const

lemma curveShearStepRaw_eq {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (torusCanonLift X.point.2) X.E X.Y (B_orth X.label.multiplier).det)
    (i : ℕ) (t : ℝ) :
    curveShearStepRaw X.label i X.encode t = curveShearStep (B_orth X.label.multiplier) C i t := by
  let L := X.label
  let z₀ := torusCanonLift X.point.2
  have hz₀ : radianLiftProj z₀ = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  let D := mkRegularOrbitData L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  let C₀ := mkCanonicalCurve L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  have hB_det : (B_orth L.multiplier).det = L.multiplier := det_B_orth L.multiplier
  have hB_ne : (B_orth L.multiplier).det ≠ 0 := by rw [hB_det]; exact L.multiplier_ne_zero
  let C₀_B : CanonicalStableCurve L.scale L.schedule X.point.1.val z₀ X.E X.Y (B_orth L.multiplier).det :=
    { Γ := C₀.Γ, analytic := C₀.analytic, base := C₀.base, vel0 := C₀.vel0,
      transport := C₀.transport, decay := C₀.decay,
      normalization := fun s => by convert C₀.normalization s using 3 }
  have hΓ_eq : ∀ (k : ℤ) (s : ℝ), C.Γ k s = C₀.Γ k s :=
    (regularProfiles_proof.1 L.schedule L.scale (B_orth L.multiplier) L.scale_pos hB_ne).1
      X.point z₀ X.E X.Y χ hz₀ hreg (by rw [hB_det]; exact X.bracket_one) |>.2.1 C C₀_B
  have hcurv : curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = C.Γ 0 t := by
    have h1 := curve0Raw_eq_Γ D t
    change curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = C₀.Γ 0 t at h1
    rw [h1, hΓ_eq 0 t]
  have hvel : vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = deriv (C.Γ 0) t := by
    have h1 := vel0Raw_eq_deriv_Γ D t
    change vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = deriv (C₀.Γ 0) t at h1
    rw [h1, show C₀.Γ 0 = C.Γ 0 from funext fun s => (hΓ_eq 0 s).symm]
  have hi_eq : (⟨X.encode.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period) =
      X.point.1 := by ext; exact Nat.mod_eq_of_lt X.point.1.isLt
  have hiter_i := canonicalCurve_deriv_iter C i t
  have hiter_i1 := canonicalCurve_deriv_iter C (i + 1) t
  unfold curveShearStepRaw curveShearStepRawAt curveShearStep curveCompSeq
  rw [hi_eq]
  change L.multiplier * det2
      (frameComp (B_orth L.multiplier)
        (matApp (scheduleLiftDerivIter L.scale L.schedule X.point.1.val (i + 1)
          (curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t))
          (vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t)))
      (matApp (scheduleLiftDeriv L.scale L.schedule ((X.point.1.val : ℤ) + (i : ℤ))
        (scheduleLiftIter L.scale L.schedule X.point.1.val i
          (curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t)))
        (frameComp (B_orth L.multiplier)
          (matApp (scheduleLiftDerivIter L.scale L.schedule X.point.1.val i
            (curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t))
            (vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t)))) = _
  rw [hcurv, hvel, ← hiter_i.1, ← hiter_i.2, ← hiter_i1.2]
  have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
  rw [hcast]
  exact congrArg (· * _) hB_det.symm

private lemma analyticOnNhd_curveShearStep_univ {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z_lift E Y : ℝ × ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A) (hB : B.det ≠ 0)
    {χ : ℝ} (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det) (i : ℕ) :
    AnalyticOnNhd ℝ (curveShearStep B C i) univ := by
  have hrp := (regularProfiles_proof.1 d A B hA hB).1 (i₀, radianLiftProj z_lift) z_lift E Y χ rfl hreg hbr
  obtain ⟨C₀, hC₀_prop, _⟩ := hrp.1
  have huniq : ∀ k t, C.Γ k t = C₀.Γ k t := hrp.2.1 C C₀
  have hY0_ne : ∀ t : ℝ, deriv (C.Γ 0) t ≠ 0 := fun t => by
    rw [show C.Γ 0 = C₀.Γ 0 from funext (huniq 0)]; exact (hC₀_prop t).1
  have hYk_ne : ∀ (k : ℕ) (t : ℝ), deriv (C.Γ (k : ℤ)) t ≠ 0 := fun k t => by
    have hdet : (scheduleLiftDerivIter A d i₀.val k (C.Γ 0 t)).det = 1 := by
      induction k with
      | zero => simp [scheduleLiftDerivIter]
      | succ k ih =>
        rw [scheduleLiftDerivIter, Matrix.det_mul, ih, mul_one]
        simp [scheduleLiftDeriv, Matrix.det_fin_two]
    have hiter := (canonicalCurve_deriv_iter C k t).2
    intro h0
    have hinv : (scheduleLiftDerivIter A d i₀.val k (C.Γ 0 t))⁻¹ *
        scheduleLiftDerivIter A d i₀.val k (C.Γ 0 t) = 1 :=
      Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one)
    apply hY0_ne t
    have h1 := congrArg (matApp (scheduleLiftDerivIter A d i₀.val k (C.Γ 0 t))⁻¹) hiter
    rw [h0, show matApp _ (0 : ℝ × ℝ) = 0 by ext <;> simp [matApp]] at h1
    have h2 : matApp (scheduleLiftDerivIter A d i₀.val k (C.Γ 0 t))⁻¹
        (matApp (scheduleLiftDerivIter A d i₀.val k (C.Γ 0 t)) (deriv (C.Γ 0) t)) =
        deriv (C.Γ 0) t := by
      have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ),
          matApp M (matApp N v) = matApp (M * N) v := fun M N v => by
        ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hmul, hinv]; simp [matApp]
    rw [h2] at h1; exact h1.symm
  have hcomp_an : ∀ (k : ℕ) (t : ℝ),
      AnalyticAt ℝ (fun s => (curveCompSeq B C (k : ℤ) s).1) t ∧
      AnalyticAt ℝ (fun s => (curveCompSeq B C (k : ℤ) s).2) t := fun k t => by
    have hY_an : AnalyticAt ℝ (deriv (C.Γ (k : ℤ))) t := (C.analytic (k : ℤ) t (mem_univ t)).deriv
    have hY1 : AnalyticAt ℝ (fun s => (deriv (C.Γ (k : ℤ)) s).1) t := analyticAt_fst.comp hY_an
    have hY2 : AnalyticAt ℝ (fun s => (deriv (C.Γ (k : ℤ)) s).2) t := analyticAt_snd.comp hY_an
    have hBY1 : AnalyticAt ℝ (fun s => (matApp B (deriv (C.Γ (k : ℤ)) s)).1) t :=
      (analyticAt_const.mul hY1).add (analyticAt_const.mul hY2)
    have hBY2 : AnalyticAt ℝ (fun s => (matApp B (deriv (C.Γ (k : ℤ)) s)).2) t :=
      (analyticAt_const.mul hY1).add (analyticAt_const.mul hY2)
    have hns_an : AnalyticAt ℝ (fun s => normSq2 (matApp B (deriv (C.Γ (k : ℤ)) s))) t :=
      (hBY1.pow 2).add (hBY2.pow 2)
    have hBY_ne : matApp B (deriv (C.Γ (k : ℤ)) t) ≠ 0 := by
      intro h0
      have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)
      apply hYk_ne k t
      have h1 : matApp B⁻¹ (matApp B (deriv (C.Γ (k : ℤ)) t)) = deriv (C.Γ (k : ℤ)) t := by
        have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ),
            matApp M (matApp N v) = matApp (M * N) v := fun M N v => by
          ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        rw [hmul, hinv]; simp [matApp]
      rw [← h1, h0]; ext <;> simp [matApp]
    have hns_ne : normSq2 (matApp B (deriv (C.Γ (k : ℤ)) t)) ≠ 0 := by
      set v := matApp B (deriv (C.Γ (k : ℤ)) t)
      intro h0; apply hBY_ne; unfold normSq2 at h0
      have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      exact Prod.ext h1 h2
    have he1 : AnalyticAt ℝ (fun s => (eucComp (matApp B (deriv (C.Γ (k : ℤ)) s))).1) t :=
      hBY2.div hns_an hns_ne
    have he2 : AnalyticAt ℝ (fun s => (eucComp (matApp B (deriv (C.Γ (k : ℤ)) s))).2) t :=
      hBY1.neg.div hns_an hns_ne
    exact ⟨(analyticAt_const.mul he1).add (analyticAt_const.mul he2),
      (analyticAt_const.mul he1).add (analyticAt_const.mul he2)⟩
  intro t _
  obtain ⟨hDi1, hDi2⟩ := hcomp_an i t
  obtain ⟨hDi1_1, hDi1_2⟩ := hcomp_an (i + 1) t
  have hΓ1_an : AnalyticAt ℝ (fun s => (C.Γ (i : ℤ) s).1) t :=
    analyticAt_fst.comp (C.analytic (i : ℤ) t (mem_univ t))
  have hM00 : AnalyticAt ℝ (fun s => scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) s) 0 0) t := by
    have hEq : (fun s => scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) s) 0 0) =
        fun s => 2 + A * d.entry ((i₀.val : ℤ) + (i : ℤ)).natAbs * Real.cos (C.Γ (i : ℤ) s).1 :=
      funext fun s => by simp [scheduleLiftDeriv]
    rw [hEq]
    exact analyticAt_const.add (analyticAt_const.mul (Real.analyticAt_cos.comp hΓ1_an))
  have hpush1 : AnalyticAt ℝ (fun s =>
      (matApp (scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) s)) (curveCompSeq B C (i : ℤ) s)).1) t := by
    have hEq : (fun s => (matApp (scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) s))
        (curveCompSeq B C (i : ℤ) s)).1) =
        fun s => scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) s) 0 0 * (curveCompSeq B C (i : ℤ) s).1 +
          (-1) * (curveCompSeq B C (i : ℤ) s).2 := funext fun s => by
      simp [matApp, scheduleLiftDeriv]
    rw [hEq]; exact (hM00.mul hDi1).add (analyticAt_const.mul hDi2)
  have hpush2 : AnalyticAt ℝ (fun s =>
      (matApp (scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) s)) (curveCompSeq B C (i : ℤ) s)).2) t := by
    have hEq : (fun s => (matApp (scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) s))
        (curveCompSeq B C (i : ℤ) s)).2) =
        fun s => (curveCompSeq B C (i : ℤ) s).1 := funext fun s => by
      simp [matApp, scheduleLiftDeriv]
    rw [hEq]; exact hDi1
  have hcast : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
  unfold curveShearStep det2
  rw [hcast]
  exact analyticAt_const.mul ((hDi1_1.mul hpush2).sub (hDi1_2.mul hpush1))

/-- Raw Borel evaluator for `curveShearSeries (B_orth L.multiplier) C t` on `CrossingCode`. -/
def curveShearSeriesRaw {γ : ℝ} (L : RigidityLabel γ) (c : CrossingCode) (t : ℝ) : ℝ :=
  limMetric (fun N : ℕ => ∑ i ∈ Finset.range N,
    (curveShearStepRaw L i c t -
      ∑ k ∈ Finset.range 5,
        (limMetric (fun n : ℕ => fwdDiffAt k (curveShearStepRaw L i c) (1 / ((n : ℝ) + 1)) 0) /
          (Nat.factorial k : ℝ)) * t ^ k))

lemma measurable_curveShearSeriesRaw {γ : ℝ} (L : RigidityLabel γ) (t : ℝ) :
    Measurable (fun c : CrossingCode => curveShearSeriesRaw L c t) := by
  refine measurable_limMetric fun N => Finset.measurable_sum _ fun i _ => ?_
  refine (measurable_curveShearStepRaw L i t).sub (Finset.measurable_sum _ fun k _ => ?_)
  have hlim : Measurable (fun c : CrossingCode =>
      limMetric (fun n : ℕ => fwdDiffAt k (curveShearStepRaw L i c) (1 / ((n : ℝ) + 1)) 0)) :=
    measurable_limMetric fun n =>
      measurable_fwdDiffAt k (fun x => measurable_curveShearStepRaw L i x) (1 / ((n : ℝ) + 1)) 0
  exact (hlim.div_const _).mul_const _

lemma curveShearSeriesRaw_eq {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (torusCanonLift X.point.2) X.E X.Y (B_orth X.label.multiplier).det) (t : ℝ) :
    curveShearSeriesRaw X.label X.encode t = curveShearSeries (B_orth X.label.multiplier) C t := by
  let L := X.label
  have hB_det : (B_orth L.multiplier).det = L.multiplier := det_B_orth L.multiplier
  have hB_ne : (B_orth L.multiplier).det ≠ 0 := by rw [hB_det]; exact L.multiplier_ne_zero
  have hz₀ : radianLiftProj (torusCanonLift X.point.2) = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  have hreg' : IsScheduleRegular L.scale L.schedule (X.point.1, radianLiftProj (torusCanonLift X.point.2)) X.E X.Y χ := by
    rw [hz₀]; exact hreg
  have hbr' : (B_orth L.multiplier).det * det2 X.E X.Y = 1 := by rw [hB_det]; exact X.bracket_one
  have hterm : ∀ i : ℕ,
      curveShearStepRaw L i X.encode t -
        ∑ k ∈ Finset.range 5,
          (limMetric (fun n : ℕ => fwdDiffAt k (curveShearStepRaw L i X.encode) (1 / ((n : ℝ) + 1)) 0) /
            (Nat.factorial k : ℝ)) * t ^ k =
      curveShearStep (B_orth L.multiplier) C i t - tay4 (curveShearStep (B_orth L.multiplier) C i) t := fun i => by
    have hfun : curveShearStepRaw L i X.encode = curveShearStep (B_orth L.multiplier) C i :=
      funext (curveShearStepRaw_eq hreg C i)
    have han := analyticOnNhd_curveShearStep_univ L.scale_pos hB_ne hreg' hbr' C i
    rw [hfun]; unfold tay4; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [limMetric_eq_of_tendsto (tendsto_fwdDiffAt_iteratedDeriv k han)]
  have hsum : Summable (fun i : ℕ => curveShearStep (B_orth L.multiplier) C i t -
      tay4 (curveShearStep (B_orth L.multiplier) C i) t) := by
    have hrp := (regularProfiles_proof.1 L.schedule L.scale (B_orth L.multiplier) L.scale_pos hB_ne).1
      X.point (torusCanonLift X.point.2) X.E X.Y χ hz₀ hreg hbr'
    obtain ⟨C₀, hC₀_prop, _⟩ := hrp.1
    have huniq : ∀ k s, C.Γ k s = C₀.Γ k s := hrp.2.1 C C₀
    have hstep_eq : ∀ i, curveShearStep (B_orth L.multiplier) C i = curveShearStep (B_orth L.multiplier) C₀ i :=
      fun i => funext fun s => by
        unfold curveShearStep curveCompSeq
        rw [show C.Γ (i : ℤ) = C₀.Γ (i : ℤ) from funext (huniq (i : ℤ)),
          show C.Γ ((i : ℤ) + 1) = C₀.Γ ((i : ℤ) + 1) from funext (huniq ((i : ℤ) + 1))]
    have hfun_eq : (fun i : ℕ => curveShearStep (B_orth L.multiplier) C i t -
        tay4 (curveShearStep (B_orth L.multiplier) C i) t) =
        fun i : ℕ => curveShearStep (B_orth L.multiplier) C₀ i t -
          tay4 (curveShearStep (B_orth L.multiplier) C₀ i) t :=
      funext fun i => by rw [hstep_eq i]
    rw [hfun_eq]; exact (hC₀_prop t).2
  unfold curveShearSeriesRaw curveShearSeries
  dsimp only [L] at hterm
  simp_rw [hterm]
  exact limMetric_eq_of_tendsto hsum.hasSum.tendsto_sum_nat

/-- Raw Borel evaluator for the `j`-th Taylor coefficient of `curveShearSeries (B_orth L.multiplier) C` at `0`. -/
def G_taylorCoeff {γ : ℝ} (L : RigidityLabel γ) (j : ℕ) (c : CrossingCode) : ℝ :=
  limMetric (fun n : ℕ => fwdDiffAt j (curveShearSeriesRaw L c) (1 / ((n : ℝ) + 1)) 0) /
    (Nat.factorial j : ℝ)

lemma measurable_G_taylorCoeff {γ : ℝ} (L : RigidityLabel γ) (j : ℕ) :
    Measurable (G_taylorCoeff L j) :=
  (measurable_limMetric fun n =>
    measurable_fwdDiffAt j (fun x => measurable_curveShearSeriesRaw L x) (1 / ((n : ℝ) + 1)) 0).div_const _

lemma G_taylorCoeff_eq_iteratedDeriv {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (torusCanonLift X.point.2) X.E X.Y (B_orth X.label.multiplier).det) (j : ℕ) :
    G_taylorCoeff X.label j X.encode =
      iteratedDeriv j (curveShearSeries (B_orth X.label.multiplier) C) 0 / (Nat.factorial j : ℝ) := by
  let L := X.label
  have hB_det : (B_orth L.multiplier).det = L.multiplier := det_B_orth L.multiplier
  have hB_ne : (B_orth L.multiplier).det ≠ 0 := by rw [hB_det]; exact L.multiplier_ne_zero
  have hz₀ : radianLiftProj (torusCanonLift X.point.2) = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  have hbr' : (B_orth L.multiplier).det * det2 X.E X.Y = 1 := by rw [hB_det]; exact X.bracket_one
  have han : AnalyticOnNhd ℝ (curveShearSeries (B_orth L.multiplier) C) univ := by
    have hrp := (regularProfiles_proof.1 L.schedule L.scale (B_orth L.multiplier) L.scale_pos hB_ne).1
      X.point (torusCanonLift X.point.2) X.E X.Y χ hz₀ hreg hbr'
    obtain ⟨C₀, _, hC₀_an⟩ := hrp.1
    have huniq : ∀ k s, C.Γ k s = C₀.Γ k s := hrp.2.1 C C₀
    have hser_eq : curveShearSeries (B_orth L.multiplier) C = curveShearSeries (B_orth L.multiplier) C₀ :=
      funext fun s => by
        unfold curveShearSeries
        congr 1; funext i
        have hstep : curveShearStep (B_orth L.multiplier) C i = curveShearStep (B_orth L.multiplier) C₀ i :=
          funext fun u => by
            unfold curveShearStep curveCompSeq
            rw [show C.Γ (i : ℤ) = C₀.Γ (i : ℤ) from funext (huniq (i : ℤ)),
              show C.Γ ((i : ℤ) + 1) = C₀.Γ ((i : ℤ) + 1) from funext (huniq ((i : ℤ) + 1))]
        rw [hstep]
    rw [hser_eq]; exact hC₀_an
  have hfun : curveShearSeriesRaw L X.encode = curveShearSeries (B_orth L.multiplier) C :=
    funext (curveShearSeriesRaw_eq hreg C)
  unfold G_taylorCoeff
  rw [hfun, limMetric_eq_of_tendsto (tendsto_fwdDiffAt_iteratedDeriv j han)]

end SmallParameterStandardMap.Rigidity.R11
