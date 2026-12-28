module

public import SmallParameterStandardMap.Rigidity.R09.Step3a2b_ShearObsIdent

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3b1a): Analytic Taylor-2 Remainder, Lift Lipschitz & Canonical Curve Shifts
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24

lemma abs_le_of_deriv_le_pow {h : ℝ → ℝ} {r C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hh0 : h 0 = 0)
    (hdiff : ∀ s ∈ Icc (-r) r, DifferentiableAt ℝ h s)
    (hbd : ∀ s ∈ Icc (-r) r, |deriv h s| ≤ C * |s| ^ k) :
    ∀ t ∈ Icc (-r) r, |h t| ≤ C * |t| ^ (k + 1) := fun t ht => by
  have hconv : Convex ℝ (Icc (-|t|) |t|) := convex_Icc _ _
  have hsub : Icc (-|t|) |t| ⊆ Icc (-r) r := fun s hs => by
    have htr : |t| ≤ r := abs_le.mpr ht
    exact ⟨by linarith only [hs.1, htr], by linarith only [hs.2, htr]⟩
  have h1 := hconv.norm_image_sub_le_of_norm_deriv_le (C := C * |t| ^ k)
    (fun s hs => hdiff s (hsub hs))
    (fun s hs => by
      rw [Real.norm_eq_abs]
      refine (hbd s (hsub hs)).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) k)
    (show (0 : ℝ) ∈ Icc (-|t|) |t| by exact ⟨by linarith [abs_nonneg t], abs_nonneg t⟩)
    (show t ∈ Icc (-|t|) |t| by exact abs_le.mp le_rfl)
  rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  exact h1.trans_eq (by rw [pow_succ, mul_assoc])

lemma analyticAt_taylor2_O3 {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      |f t - (f 0 + t * deriv f 0 + t ^ 2 * (iteratedDeriv 2 f 0 / 2))| ≤ C * |t| ^ 3 := by
  let g : ℝ → ℝ := fun t => f t - (f 0 + t * deriv f 0 + t ^ 2 * (iteratedDeriv 2 f 0 / 2))
  have hg_ana : AnalyticAt ℝ g 0 :=
    hf.sub (((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).add
      ((analyticAt_id.pow 2).mul analyticAt_const)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hg_ana.eventually_analyticAt
  set ρ := r / 2
  have hρ_pos : 0 < ρ := by positivity
  have hmem : ∀ s ∈ Icc (-ρ) ρ, AnalyticAt ℝ g s := fun s hs => hr_sub (by
    rw [Real.dist_eq, sub_zero]; exact (abs_le.mpr hs).trans_lt (by dsimp only [ρ]; linarith only [hr_pos]))
  have hg3_cont : ContinuousOn (deriv (deriv (deriv g))) (Icc (-ρ) ρ) := fun s hs =>
    (hmem s hs).deriv.deriv.deriv.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg3_cont
  set C := max 0 M
  have hC_nn : 0 ≤ C := le_max_left _ _
  have hM_bd : ∀ s ∈ Icc (-ρ) ρ, |deriv (deriv (deriv g)) s| ≤ C * |s| ^ 0 := fun s hs => by
    rw [pow_zero, mul_one]; exact (Real.norm_eq_abs _ ▸ hM s hs).trans (le_max_right _ _)
  have hg0 : g 0 = 0 := by simp [g]
  have hdg_eq : ∀ s ∈ Icc (-ρ) ρ, deriv g s = deriv f s - (deriv f 0 + 2 * s * (iteratedDeriv 2 f 0 / 2)) := fun s hs => by
    have hf_d : DifferentiableAt ℝ f s := by
      have ha : AnalyticAt ℝ f s := by
        have h1 : f = fun t => g t + (f 0 + t * deriv f 0 + t ^ 2 * (iteratedDeriv 2 f 0 / 2)) := funext fun t => by simp [g]
        rw [h1]
        exact (hmem s hs).add ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).add
          ((analyticAt_id.pow 2).mul analyticAt_const))
      exact ha.differentiableAt
    have hpoly : HasDerivAt (fun t : ℝ => f 0 + t * deriv f 0 + t ^ 2 * (iteratedDeriv 2 f 0 / 2))
        (deriv f 0 + 2 * s * (iteratedDeriv 2 f 0 / 2)) s := by
      have h1 : HasDerivAt (fun t : ℝ => f 0 + t * deriv f 0) (deriv f 0) s := by
        simpa using ((hasDerivAt_id s).mul_const (deriv f 0)).const_add (f 0)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (iteratedDeriv 2 f 0 / 2)) (2 * s * (iteratedDeriv 2 f 0 / 2)) s := by
        simpa using (hasDerivAt_pow 2 s).mul_const (iteratedDeriv 2 f 0 / 2)
      exact h1.add h2
    exact (hf_d.hasDerivAt.sub hpoly).deriv
  have hdg0 : deriv g 0 = 0 := by
    rw [hdg_eq 0 ⟨by linarith only [hρ_pos], hρ_pos.le⟩]; ring
  have hddg0 : deriv (deriv g) 0 = 0 := by
    have hev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun s => deriv f s - (deriv f 0 + 2 * s * (iteratedDeriv 2 f 0 / 2)) := by
      filter_upwards [Icc_mem_nhds (by linarith only [hρ_pos] : -ρ < 0) hρ_pos] with s hs using hdg_eq s hs
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hf.deriv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => deriv f 0 + 2 * s * (iteratedDeriv 2 f 0 / 2)) (iteratedDeriv 2 f 0) 0 := by
      have ha : HasDerivAt (fun s : ℝ => deriv f 0 + (2 * s) * (iteratedDeriv 2 f 0 / 2))
          (2 * 1 * (iteratedDeriv 2 f 0 / 2)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (iteratedDeriv 2 f 0 / 2)).const_add (deriv f 0)
      convert ha using 1; ring
    have hd := (h1.sub h2).deriv
    rw [sub_self] at hd; exact hd
  have h2 := abs_le_of_deriv_le_pow hC_nn hddg0 (fun s hs => (hmem s hs).deriv.deriv.differentiableAt) hM_bd
  have h1 := abs_le_of_deriv_le_pow hC_nn hdg0 (fun s hs => (hmem s hs).deriv.differentiableAt) h2
  have h0 := abs_le_of_deriv_le_pow hC_nn hg0 (fun s hs => (hmem s hs).differentiableAt) h1
  refine ⟨C, ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith only [hρ_pos] : -ρ < 0) hρ_pos] with t ht using h0 t ht

lemma analyticAt_prod_taylor2_O3 {f : ℝ → ℝ × ℝ} (hf : AnalyticAt ℝ f 0) :
    let v : ℝ × ℝ := (deriv (fun t => (f t).1) 0, deriv (fun t => (f t).2) 0)
    let a : ℝ × ℝ := (iteratedDeriv 2 (fun t => (f t).1) 0 / 2, iteratedDeriv 2 (fun t => (f t).2) 0 / 2)
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), norm2 (f t - (f 0 + t • v + (t ^ 2) • a)) ≤ C * |t| ^ 3 := by
  intro v a
  have hf1 : AnalyticAt ℝ (fun t => (f t).1) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hf
  have hf2 : AnalyticAt ℝ (fun t => (f t).2) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hf
  obtain ⟨C₁, hC1⟩ := analyticAt_taylor2_O3 hf1
  obtain ⟨C₂, hC2⟩ := analyticAt_taylor2_O3 hf2
  refine ⟨max 0 C₁ + max 0 C₂, ?_⟩
  filter_upwards [hC1, hC2] with t ht1 ht2
  have h1 : |(f t - (f 0 + t • v + (t ^ 2) • a)).1| ≤ max 0 C₁ * |t| ^ 3 :=
    (by simpa [v, a] using ht1 : |(f t - (f 0 + t • v + (t ^ 2) • a)).1| ≤ C₁ * |t| ^ 3).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have h2 : |(f t - (f 0 + t • v + (t ^ 2) • a)).2| ≤ max 0 C₂ * |t| ^ 3 :=
    (by simpa [v, a] using ht2 : |(f t - (f 0 + t • v + (t ^ 2) • a)).2| ≤ C₂ * |t| ^ 3).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hnorm_le : ∀ w : ℝ × ℝ, norm2 w ≤ |w.1| + |w.2| := fun w => by
    unfold norm2 normSq2
    conv_rhs => rw [← Real.sqrt_sq (add_nonneg (abs_nonneg w.1) (abs_nonneg w.2))]
    exact Real.sqrt_le_sqrt (by rw [add_sq, sq_abs, sq_abs]; nlinarith [mul_nonneg (abs_nonneg w.1) (abs_nonneg w.2)])
  exact (hnorm_le _).trans (by linarith only [h1, h2])

lemma norm2_scheduleLift_sub_le (A : ℝ) (d : SineSchedule) (i : ℤ) (u v : ℝ × ℝ) :
    norm2 (scheduleLift A d i u - scheduleLift A d i v) ≤ (4 + |A| * scheduleMaxK d) * norm2 (u - v) := by
  have hnorm_le : ∀ w : ℝ × ℝ, norm2 w ≤ |w.1| + |w.2| := fun w => by
    unfold norm2 normSq2
    conv_rhs => rw [← Real.sqrt_sq (add_nonneg (abs_nonneg w.1) (abs_nonneg w.2))]
    exact Real.sqrt_le_sqrt (by rw [add_sq, sq_abs, sq_abs]; nlinarith [mul_nonneg (abs_nonneg w.1) (abs_nonneg w.2)])
  have hc1 : |u.1 - v.1| ≤ norm2 (u - v) := by
    unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by simp; nlinarith [sq_nonneg (u.2 - v.2)])
  have hc2 : |u.2 - v.2| ≤ norm2 (u - v) := by
    unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by simp; nlinarith [sq_nonneg (u.1 - v.1)])
  refine (hnorm_le _).trans ?_
  unfold scheduleLift; simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 : |2 * u.1 + A * d.entry i.natAbs * Real.sin u.1 - u.2 -
      (2 * v.1 + A * d.entry i.natAbs * Real.sin v.1 - v.2)| ≤
      (3 + |A| * scheduleMaxK d) * norm2 (u - v) := by
    have heq : 2 * u.1 + A * d.entry i.natAbs * Real.sin u.1 - u.2 -
        (2 * v.1 + A * d.entry i.natAbs * Real.sin v.1 - v.2) =
        2 * (u.1 - v.1) + A * d.entry i.natAbs * (Real.sin u.1 - Real.sin v.1) - (u.2 - v.2) := by ring
    rw [heq]
    have htri := (abs_sub (2 * (u.1 - v.1) + A * d.entry i.natAbs * (Real.sin u.1 - Real.sin v.1)) (u.2 - v.2)).trans
      (add_le_add (abs_add_le (2 * (u.1 - v.1)) (A * d.entry i.natAbs * (Real.sin u.1 - Real.sin v.1))) le_rfl)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_mul] at htri
    have hsin : |A| * |d.entry i.natAbs| * |Real.sin u.1 - Real.sin v.1| ≤ |A| * scheduleMaxK d * norm2 (u - v) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg A))
        ((Real.abs_sin_sub_sin_le u.1 v.1).trans hc1) (abs_nonneg _) (by have := one_le_scheduleMaxK d; positivity)
    linarith only [htri, hc1, hc2, hsin]
  linarith only [h1, hc1]

lemma norm2_scheduleLiftIter_sub_le (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (u v : ℝ × ℝ) :
    norm2 (scheduleLiftIter A d i₀ n u - scheduleLiftIter A d i₀ n v) ≤
      (4 + |A| * scheduleMaxK d) ^ n * norm2 (u - v) := by
  induction n with
  | zero => simp [scheduleLiftIter]
  | succ n ih =>
    unfold scheduleLiftIter
    refine (norm2_scheduleLift_sub_le A d _ _ _).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by have := one_le_scheduleMaxK d; positivity)

lemma matNorm2_scheduleLiftDerivIter_le (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (u : ℝ × ℝ) :
    matNorm2 (scheduleLiftDerivIter A d i₀ n u) ≤ 2 * (4 + |A| * scheduleMaxK d) ^ n := by
  have h1 : ∀ (i : ℤ) (w : ℝ × ℝ), matNorm2 (scheduleLiftDeriv A d i w) ≤ 4 + |A| * scheduleMaxK d := fun i w => by
    unfold matNorm2 scheduleLiftDeriv
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_neg, abs_one, abs_zero]
    have hcos : |2 + A * d.entry i.natAbs * Real.cos w.1| ≤ 2 + |A| * scheduleMaxK d := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_mul]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d i.natAbs) (abs_nonneg A))
        (Real.abs_cos_le_one w.1) (abs_nonneg _) (by have := one_le_scheduleMaxK d; positivity)
      linarith only [h]
    linarith only [hcos]
  induction n with
  | zero => simp [scheduleLiftDerivIter, matNorm2]; norm_num
  | succ n ih =>
    unfold scheduleLiftDerivIter
    refine (matNorm2_mul_le _ _).trans ((mul_le_mul (h1 _ _) ih (matNorm2_nonneg _)
      (by have := one_le_scheduleMaxK d; positivity)).trans_eq ?_)
    rw [pow_succ']; ring

lemma matNorm2_scheduleLiftDerivIter_sub_le (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) (u v : ℝ × ℝ) :
    matNorm2 (scheduleLiftDerivIter A d i₀ n u - scheduleLiftDerivIter A d i₀ n v) ≤
      2 * (n : ℝ) * (4 + |A| * scheduleMaxK d) ^ (2 * n) * norm2 (u - v) := by
  set L := 4 + |A| * scheduleMaxK d
  have hL1 : 1 ≤ L := by have := one_le_scheduleMaxK d; dsimp only [L]; nlinarith [abs_nonneg A]
  have h1_le : ∀ (i : ℤ) (w : ℝ × ℝ), matNorm2 (scheduleLiftDeriv A d i w) ≤ L := fun i w => by
    unfold matNorm2 scheduleLiftDeriv
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_neg, abs_one, abs_zero]
    have hcos : |2 + A * d.entry i.natAbs * Real.cos w.1| ≤ 2 + |A| * scheduleMaxK d := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_mul]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d i.natAbs) (abs_nonneg A))
        (Real.abs_cos_le_one w.1) (abs_nonneg _) (by have := one_le_scheduleMaxK d; positivity)
      linarith only [h]
    dsimp only [L]; linarith only [hcos]
  have h1_sub : ∀ (i : ℤ) (w₁ w₂ : ℝ × ℝ), matNorm2 (scheduleLiftDeriv A d i w₁ - scheduleLiftDeriv A d i w₂) ≤
      L * norm2 (w₁ - w₂) := fun i w₁ w₂ => by
    unfold matNorm2 scheduleLiftDeriv
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero, add_zero]
    have heq : 2 + A * d.entry i.natAbs * Real.cos w₁.1 - (2 + A * d.entry i.natAbs * Real.cos w₂.1) =
        A * d.entry i.natAbs * (Real.cos w₁.1 - Real.cos w₂.1) := by ring
    rw [heq, abs_mul, abs_mul]
    have hc1 : |w₁.1 - w₂.1| ≤ norm2 (w₁ - w₂) := by
      unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by simp; nlinarith [sq_nonneg (w₁.2 - w₂.2)])
    calc |A| * |d.entry i.natAbs| * |Real.cos w₁.1 - Real.cos w₂.1|
        ≤ |A| * scheduleMaxK d * norm2 (w₁ - w₂) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_entry_le_scheduleMaxK d _) (abs_nonneg A))
            ((Real.abs_cos_sub_cos_le w₁.1 w₂.1).trans hc1) (abs_nonneg _) (by have := one_le_scheduleMaxK d; positivity)
      _ ≤ L * norm2 (w₁ - w₂) := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm2_nonneg' _)
  induction n with
  | zero => simp [scheduleLiftDerivIter, matNorm2]
  | succ n ih =>
    unfold scheduleLiftDerivIter
    set M₁ := scheduleLiftDeriv A d (i₀ + (n : ℤ)) (scheduleLiftIter A d i₀ n u)
    set M₂ := scheduleLiftDeriv A d (i₀ + (n : ℤ)) (scheduleLiftIter A d i₀ n v)
    set P₁ := scheduleLiftDerivIter A d i₀ n u
    set P₂ := scheduleLiftDerivIter A d i₀ n v
    have hsp : M₁ * P₁ - M₂ * P₂ = (M₁ - M₂) * P₁ + M₂ * (P₁ - P₂) := by rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsp]
    have ht1 : matNorm2 ((M₁ - M₂) * P₁) ≤ 2 * L ^ (2 * n + 1) * norm2 (u - v) := by
      have hm := (h1_sub (i₀ + (n : ℤ)) _ _).trans (mul_le_mul_of_nonneg_left (norm2_scheduleLiftIter_sub_le A d i₀ n u v) (by linarith only [hL1]))
      refine (matNorm2_mul_le _ _).trans ((mul_le_mul hm (matNorm2_scheduleLiftDerivIter_le A d i₀ n u)
        (matNorm2_nonneg _) (mul_nonneg (by linarith only [hL1]) (mul_nonneg (pow_nonneg (by linarith only [hL1]) n) (norm2_nonneg' _)))).trans_eq ?_)
      rw [show 2 * n + 1 = n + n + 1 by omega, pow_succ, pow_add]; ring
    have ht2 : matNorm2 (M₂ * (P₁ - P₂)) ≤ 2 * (n : ℝ) * L ^ (2 * n + 1) * norm2 (u - v) := by
      refine (matNorm2_mul_le _ _).trans ((mul_le_mul (h1_le _ _) ih (matNorm2_nonneg _) (by linarith only [hL1])).trans_eq ?_)
      rw [pow_succ]; ring
    have hpow_le : L ^ (2 * n + 1) ≤ L ^ (2 * (n + 1)) := pow_le_pow_right₀ hL1 (by omega)
    refine (matNorm2_add_le _ _).trans ((add_le_add ht1 ht2).trans ?_)
    have hsum : 2 * L ^ (2 * n + 1) * norm2 (u - v) + 2 * (n : ℝ) * L ^ (2 * n + 1) * norm2 (u - v) =
        2 * ((n + 1 : ℕ) : ℝ) * L ^ (2 * n + 1) * norm2 (u - v) := by push_cast; ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (norm2_nonneg' _)

/-! ### 2. Shift of canonical stable curves & accumulated shear cocycle identity -/

lemma scheduleLiftDerivIter_eq_cocycleProdGen {A : ℝ} {d : SineSchedule}
    {p : Fin d.period × RadianTorus} {z_lift : ℝ × ℝ} (hz : radianLiftProj z_lift = p.2) (m : ℕ) :
    scheduleLiftDerivIter A d p.1.val m z_lift = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m := by
  induction m with
  | zero => simp [scheduleLiftDerivIter, cocycleProdGen]
  | succ m ih =>
    unfold scheduleLiftDerivIter
    rw [ih, show cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p (m + 1) =
        scheduleDerivMat A d ((scheduleMap A d)^[m] p) * cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m from rfl]
    congr 1
    have h1 := scheduleMap_iter_lift A d p.1 z_lift m
    have hp_eq : p = (p.1, radianLiftProj z_lift) := Prod.ext rfl hz.symm
    have hproj : ((scheduleMap A d)^[m] p).2 = radianLiftProj (scheduleLiftIter A d p.1.val m z_lift) ∧
        ((scheduleMap A d)^[m] p).1.val = (p.1.val + m) % d.period := by
      rw [hp_eq, h1]; exact ⟨rfl, rfl⟩
    have hcos : Real.cos (scheduleLiftIter A d p.1.val m z_lift).1 = cosRad ((scheduleMap A d)^[m] p).2.1 := by
      rw [hproj.1]; rfl
    have hent : d.entry ((p.1.val : ℤ) + (m : ℤ)).natAbs = d.entry ((scheduleMap A d)^[m] p).1.val := by
      rw [hproj.2]
      cases d with
      | constant => simp [SineSchedule.entry]
      | alternating γ =>
        have : ((p.1.val : ℤ) + (m : ℤ)).natAbs = p.1.val + m := by omega
        rw [this]; simp only [SineSchedule.entry, SineSchedule.period, Nat.mod_mod]
    unfold scheduleLiftDeriv scheduleDerivMat
    rw [hcos, hent]

lemma scheduleLiftIter_add_congr (A : ℝ) (d : SineSchedule) (i₀ i₁ : ℤ) (j m : ℕ) (z : ℝ × ℝ)
    (hent : ∀ k : ℕ, d.entry (i₁ + (k : ℤ)).natAbs = d.entry (i₀ + ((j + k : ℕ) : ℤ)).natAbs) :
    scheduleLiftIter A d i₁ m (scheduleLiftIter A d i₀ j z) = scheduleLiftIter A d i₀ (j + m) z ∧
    scheduleLiftDerivIter A d i₁ m (scheduleLiftIter A d i₀ j z) * scheduleLiftDerivIter A d i₀ j z =
      scheduleLiftDerivIter A d i₀ (j + m) z := by
  induction m with
  | zero => simp [scheduleLiftIter, scheduleLiftDerivIter]
  | succ m ih =>
    have hstep1 : scheduleLiftIter A d i₁ (m + 1) (scheduleLiftIter A d i₀ j z) =
        scheduleLiftIter A d i₀ (j + (m + 1)) z := by
      rw [show j + (m + 1) = (j + m) + 1 by omega,
        show scheduleLiftIter A d i₁ (m + 1) (scheduleLiftIter A d i₀ j z) =
          scheduleLift A d (i₁ + (m : ℤ)) (scheduleLiftIter A d i₁ m (scheduleLiftIter A d i₀ j z)) from rfl,
        show scheduleLiftIter A d i₀ (j + m + 1) z =
          scheduleLift A d (i₀ + ((j + m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (j + m) z) from rfl]
      rw [ih.1]; unfold scheduleLift; rw [hent m]
    refine ⟨hstep1, ?_⟩
    rw [show j + (m + 1) = (j + m) + 1 by omega,
      show scheduleLiftDerivIter A d i₁ (m + 1) (scheduleLiftIter A d i₀ j z) =
        scheduleLiftDeriv A d (i₁ + (m : ℤ)) (scheduleLiftIter A d i₁ m (scheduleLiftIter A d i₀ j z)) *
          scheduleLiftDerivIter A d i₁ m (scheduleLiftIter A d i₀ j z) from rfl,
      show scheduleLiftDerivIter A d i₀ (j + m + 1) z =
        scheduleLiftDeriv A d (i₀ + ((j + m : ℕ) : ℤ)) (scheduleLiftIter A d i₀ (j + m) z) *
          scheduleLiftDerivIter A d i₀ (j + m) z from rfl]
    rw [ih.1, Matrix.mul_assoc, ih.2]
    congr 1; unfold scheduleLiftDeriv; rw [hent m]

lemma canonicalCurve_deriv_iter {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E Y d₀) (k : ℕ) (t : ℝ) :
    C.Γ (k : ℤ) t = scheduleLiftIter A d i₀ k (C.Γ 0 t) ∧
    deriv (C.Γ (k : ℤ)) t = matApp (scheduleLiftDerivIter A d i₀ k (C.Γ 0 t)) (deriv (C.Γ 0) t) := by
  induction k with
  | zero => simp [scheduleLiftIter, scheduleLiftDerivIter, matApp]
  | succ k ih =>
    have hΓ : C.Γ ((k + 1 : ℕ) : ℤ) t = scheduleLiftIter A d i₀ (k + 1) (C.Γ 0 t) := by
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, C.transport, ih.1]; rfl
    refine ⟨hΓ, ?_⟩
    have hfun : C.Γ ((k + 1 : ℕ) : ℤ) = fun s => scheduleLift A d (i₀ + (k : ℤ)) (C.Γ (k : ℤ) s) :=
      funext fun s => by rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, C.transport]
    have hdt := (C.analytic (k : ℤ) t trivial).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun s => (C.Γ (k : ℤ) s).1) (deriv (C.Γ (k : ℤ)) t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdt
    have h2 : HasDerivAt (fun s => (C.Γ (k : ℤ) s).2) (deriv (C.Γ (k : ℤ)) t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdt
    set K := A * d.entry (i₀ + (k : ℤ)).natAbs
    have hfst : HasDerivAt (fun s => 2 * (C.Γ (k : ℤ) s).1 + K * Real.sin (C.Γ (k : ℤ) s).1 - (C.Γ (k : ℤ) s).2)
        ((2 + K * Real.cos (C.Γ (k : ℤ) t).1) * (deriv (C.Γ (k : ℤ)) t).1 - (deriv (C.Γ (k : ℤ)) t).2) t := by
      convert (((h1.const_mul 2).add (h1.sin.const_mul K)).sub h2) using 1; ring
    have hd : deriv (C.Γ ((k + 1 : ℕ) : ℤ)) t =
        matApp (scheduleLiftDeriv A d (i₀ + (k : ℤ)) (C.Γ (k : ℤ) t)) (deriv (C.Γ (k : ℤ)) t) := by
      rw [hfun]; refine (hfst.prodMk h1).deriv.trans (Prod.ext ?_ ?_)
      · simp [scheduleLiftDeriv, matApp, K]; ring
      · simp [scheduleLiftDeriv, matApp]
    rw [hd, ih.1, ih.2, ← matApp_mul_eq']; rfl

lemma canonicalCurve_comp_push_iter {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (C : CanonicalStableCurve A d i₀ z₀ E Y B.det) :
    ∀ (k : ℕ) (t : ℝ), (∀ j ≤ k, deriv (C.Γ (j : ℤ)) t ≠ 0) →
      matApp (scheduleLiftDerivIter A d i₀ k (C.Γ 0 t)) (curveCompSeq B C 0 t) =
        curveCompSeq B C (k : ℤ) t +
          (∑ j ∈ Finset.range k, curveShearStep B C j t) • deriv (C.Γ (k : ℤ)) t := by
  intro k t hne
  induction k with
  | zero => simp [scheduleLiftDerivIter, matApp]
  | succ k ih =>
    have hih := ih (fun j hj => hne j (Nat.le_succ_of_le hj))
    unfold scheduleLiftDerivIter
    rw [matApp_mul_eq', hih, matApp_add, matApp_smul, ← (canonicalCurve_deriv_iter C k t).1]
    set M_k := scheduleLiftDeriv A d (i₀ + (k : ℤ)) (C.Γ (k : ℤ) t)
    set Y_k := deriv (C.Γ (k : ℤ)) t
    set Y_k1 := deriv (C.Γ ((k + 1 : ℕ) : ℤ)) t
    set D_k := curveCompSeq B C (k : ℤ) t
    set D_k1 := curveCompSeq B C ((k + 1 : ℕ) : ℤ) t
    have hMY : matApp M_k Y_k = Y_k1 := by
      have h1 := (canonicalCurve_deriv_iter C (k + 1) t).2
      have h2 := (canonicalCurve_deriv_iter C k t).2
      unfold scheduleLiftDerivIter at h1
      rw [matApp_mul_eq', ← h2, ← (canonicalCurve_deriv_iter C k t).1] at h1; exact h1.symm
    have hstep_D : matApp M_k D_k = D_k1 + curveShearStep B C k t • Y_k1 := by
      have hbr_k : B.det * det2 D_k Y_k = 1 := frameComp_det2_self hB (hne k (Nat.le_succ k))
      have hbr_k1 : B.det * det2 D_k1 Y_k1 = 1 := frameComp_det2_self hB (hne (k + 1) le_rfl)
      have hM_det : M_k.det = 1 := by simp [M_k, scheduleLiftDeriv, Matrix.det_fin_two]
      have hdet_push : det2 (matApp M_k D_k) Y_k1 = det2 D_k Y_k := by
        rw [← hMY, det2_matApp, hM_det, one_mul]
      have hdet_eq : det2 (matApp M_k D_k - D_k1) Y_k1 = 0 := by
        have h1 : det2 (matApp M_k D_k - D_k1) Y_k1 = det2 (matApp M_k D_k) Y_k1 - det2 D_k1 Y_k1 := by
          unfold det2; simp; ring
        rw [h1, hdet_push]
        have hdiff : B.det * (det2 D_k Y_k - det2 D_k1 Y_k1) = 0 := by linarith only [hbr_k, hbr_k1]
        exact (mul_eq_zero.mp hdiff).resolve_left hB
      obtain ⟨u, hu⟩ := exists_smul_of_det2_zero (hne (k + 1) le_rfl) hdet_eq
      have hu_eq : u = curveShearStep B C k t := by
        have h1 : B.det * det2 D_k1 (matApp M_k D_k) = B.det * det2 D_k1 (D_k1 + u • Y_k1) := by
          rw [show matApp M_k D_k = D_k1 + u • Y_k1 by rw [← hu]; abel]
        have h2 : det2 D_k1 (D_k1 + u • Y_k1) = u * det2 D_k1 Y_k1 := by unfold det2; simp; ring
        rw [h2] at h1
        have h3 : B.det * (u * det2 D_k1 Y_k1) = u * (B.det * det2 D_k1 Y_k1) := by ring
        rw [h3, hbr_k1, mul_one] at h1
        exact h1.symm.trans (by unfold curveShearStep; rfl)
      rw [← hu_eq, ← hu]; abel
    rw [hstep_D, hMY, Finset.sum_range_succ, add_smul]
    abel

def canonicalCurve_shift_nat {A : ℝ} {d : SineSchedule}
    {p : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d p.1.val z_lift E Y d₀) (j : ℕ) :
    CanonicalStableCurve A d (((scheduleMap A d)^[j] p).1.val : ℤ)
      (scheduleLiftIter A d p.1.val j z_lift)
      (matApp (scheduleLiftDerivIter A d p.1.val j z_lift) E)
      (matApp (scheduleLiftDerivIter A d p.1.val j z_lift) Y) d₀ where
  Γ i t := C.Γ (i + (j : ℤ)) t
  analytic i := C.analytic (i + (j : ℤ))
  base := by simpa [C.base] using (canonicalCurve_deriv_iter C j 0).1
  vel0 := by simpa [C.base, C.vel0] using (canonicalCurve_deriv_iter C j 0).2
  transport i t := by
    have hent : d.entry ((((scheduleMap A d)^[j] p).1.val : ℤ) + i).natAbs =
        d.entry ((p.1.val : ℤ) + (i + (j : ℤ))).natAbs := by
      have hmod : ((scheduleMap A d)^[j] p).1.val = (p.1.val + j) % d.period := by
        have h1 := scheduleMap_iter_lift A d p.1 (torusCanonLift p.2) j
        have hp_eq : p = (p.1, radianLiftProj (torusCanonLift p.2)) := Prod.ext rfl (radianLiftProj_torusCanonLift p.2).symm
        exact congrArg (fun x : Fin d.period × RadianTorus => x.1.val) ((congrArg (fun x => (scheduleMap A d)^[j] x) hp_eq).trans h1)
      rw [hmod]
      cases d with
      | constant => simp [SineSchedule.entry]
      | alternating γ =>
        simp only [SineSchedule.entry, SineSchedule.period]
        have h2 : (((p.1.val + j) % 2 : ℕ) + i).natAbs % 2 = ((p.1.val : ℤ) + (i + (j : ℤ))).natAbs % 2 := by omega
        simp only [h2]
    rw [show i + 1 + (j : ℤ) = (i + (j : ℤ)) + 1 by ring, C.transport]
    unfold scheduleLift; rw [hent]
  decay t := by
    obtain ⟨c, hc, K, hK⟩ := C.decay t
    have hent : ∀ k : ℕ, d.entry ((((scheduleMap A d)^[j] p).1.val : ℤ) + (k : ℤ)).natAbs =
        d.entry ((p.1.val : ℤ) + ((j + k : ℕ) : ℤ)).natAbs := fun k => by
      have hmod : ((scheduleMap A d)^[j] p).1.val = (p.1.val + j) % d.period := by
        have h1 := scheduleMap_iter_lift A d p.1 (torusCanonLift p.2) j
        have hp_eq : p = (p.1, radianLiftProj (torusCanonLift p.2)) := Prod.ext rfl (radianLiftProj_torusCanonLift p.2).symm
        exact congrArg (fun x : Fin d.period × RadianTorus => x.1.val) ((congrArg (fun x => (scheduleMap A d)^[j] x) hp_eq).trans h1)
      rw [hmod]
      cases d with
      | constant => simp [SineSchedule.entry]
      | alternating γ =>
        simp only [SineSchedule.entry, SineSchedule.period]
        have h2 : (((p.1.val + j) % 2 : ℕ) + (k : ℤ)).natAbs % 2 = ((p.1.val : ℤ) + ((j + k : ℕ) : ℤ)).natAbs % 2 := by omega
        simp only [h2]
    refine ⟨c, hc, K * Real.exp (-c * (j : ℝ)), fun m => ?_⟩
    rw [(scheduleLiftIter_add_congr A d p.1.val _ j m z_lift hent).1]
    have h1 := hK (j + m)
    rw [show ((m : ℤ) + (j : ℤ)) = ((j + m : ℕ) : ℤ) by push_cast; ring]
    refine h1.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  normalization t := by
    have hent : ∀ k : ℕ, d.entry ((((scheduleMap A d)^[j] p).1.val : ℤ) + (k : ℤ)).natAbs =
        d.entry ((p.1.val : ℤ) + ((j + k : ℕ) : ℤ)).natAbs := fun k => by
      have hmod : ((scheduleMap A d)^[j] p).1.val = (p.1.val + j) % d.period := by
        have h1 := scheduleMap_iter_lift A d p.1 (torusCanonLift p.2) j
        have hp_eq : p = (p.1, radianLiftProj (torusCanonLift p.2)) := Prod.ext rfl (radianLiftProj_torusCanonLift p.2).symm
        exact congrArg (fun x : Fin d.period × RadianTorus => x.1.val) ((congrArg (fun x => (scheduleMap A d)^[j] x) hp_eq).trans h1)
      rw [hmod]
      cases d with
      | constant => simp [SineSchedule.entry]
      | alternating γ =>
        simp only [SineSchedule.entry, SineSchedule.period]
        have h2 : (((p.1.val + j) % 2 : ℕ) + (k : ℤ)).natAbs % 2 = ((p.1.val : ℤ) + ((j + k : ℕ) : ℤ)).natAbs % 2 := by omega
        simp only [h2]
    have hsh := (C.normalization t).comp (tendsto_add_atTop_nat j)
    refine hsh.congr fun m => ?_
    dsimp only [Function.comp_apply]
    have hcon := scheduleLiftIter_add_congr A d p.1.val _ j m z_lift hent
    rw [hcon.1, ← matApp_mul_eq', hcon.2, show (m : ℤ) + (j : ℤ) = ((m + j : ℕ) : ℤ) by push_cast; ring, Nat.add_comm j m]

lemma isScheduleRegular_push_nat {A : ℝ} {d : SineSchedule}
    {p : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d p E Y χ) (j : ℕ) :
    IsScheduleRegular A d ((scheduleMap A d)^[j] p)
      (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p j) E)
      (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p j) Y) χ := by
  set M_j := cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p j
  have hMj_det : M_j.det = 1 := by
    have hstep : M_j = cocycleStep A d p 0 (j : ℤ) := by
      dsimp only [M_j]; simp [cocycleStep, orbitAt_zero]
    rw [hstep]; exact cocycleStep_det_one A d p 0 (j : ℤ)
  have hfwd : ∀ (v : ℝ × ℝ) (L : ℝ),
      Tendsto (fun m : ℕ => Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m) v)) / (m : ℝ))
        atTop (𝓝 L) →
      Tendsto (fun m : ℕ => Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) ((scheduleMap A d)^[j] p) m) (matApp M_j v))) / (m : ℝ))
        atTop (𝓝 L) := fun v L hv => by
    have hsh := hv.comp (tendsto_add_atTop_nat j)
    have hrat : Tendsto (fun m : ℕ => ((m + j : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ m : ℕ in atTop, ((m + j : ℕ) : ℝ) / (m : ℝ) = 1 + (j : ℝ) / (m : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hm0]
      have h2 : Tendsto (fun m : ℕ => 1 + (j : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
      exact h2.congr' (by filter_upwards [h1] with m hm using hm.symm)
    have hprod : Tendsto (fun m : ℕ =>
        (Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p (m + j)) v)) / ((m + j : ℕ) : ℝ)) *
        (((m + j : ℕ) : ℝ) / (m : ℝ))) atTop (𝓝 L) := by
      simpa only [mul_one, Function.comp_apply] using hsh.mul hrat
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hadd : cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) ((scheduleMap A d)^[j] p) m * M_j =
        cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p (m + j) := by
      rw [Nat.add_comm, cocycleProdGen_add]
    rw [← matApp_mul_eq', hadd]
    have hmj0 : ((m + j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hmj0]
  have hbwd : ∀ (v : ℝ × ℝ) (L : ℝ),
      Tendsto (fun m : ℕ => Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p m) v)) / (m : ℝ))
        atTop (𝓝 L) →
      Tendsto (fun m : ℕ => Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) ((scheduleMap A d)^[j] p) m) (matApp M_j v))) / (m : ℝ))
        atTop (𝓝 L) := fun v L hv => by
    have hsh := hv.comp (tendsto_sub_atTop_nat j)
    have hrat : Tendsto (fun m : ℕ => ((m - j : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ m : ℕ in atTop, ((m - j : ℕ) : ℝ) / (m : ℝ) = 1 - (j : ℝ) / (m : ℝ) := by
        filter_upwards [eventually_ge_atTop (j + 1)] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub (by omega : j ≤ m)]; field_simp [hm0]
      have h2 : Tendsto (fun m : ℕ => 1 - (j : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
      exact h2.congr' (by filter_upwards [h1] with m hm using hm.symm)
    have hprod : Tendsto (fun m : ℕ =>
        (Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p (m - j)) v)) / ((m - j : ℕ) : ℝ)) *
        (((m - j : ℕ) : ℝ) / (m : ℝ))) atTop (𝓝 L) := by
      simpa only [mul_one, Function.comp_apply] using hsh.mul hrat
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with m hm
    have hbm : cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) ((scheduleMap A d)^[j] p) m * M_j =
        cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p (m - j) := by
      have h1 : cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) ((scheduleMap A d)^[j] p) m =
          cocycleStep A d ((scheduleMap A d)^[j] p) 0 (-(m : ℤ)) := by
        unfold cocycleStep; split_ifs with h
        · omega
        · rw [orbitAt_zero]; congr 1; omega
      have h2 : M_j = cocycleStep A d p 0 (j : ℤ) := by
        dsimp only [M_j]; simp [cocycleStep, orbitAt_zero]
      have h3 : cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p (m - j) =
          cocycleStep A d p 0 (-((m - j : ℕ) : ℤ)) := by
        unfold cocycleStep; split_ifs with h
        · omega
        · rw [orbitAt_zero]; congr 1; omega
      have hsh1 : cocycleStep A d ((scheduleMap A d)^[j] p) 0 (-(m : ℤ)) =
          cocycleStep A d p (j : ℤ) ((j : ℤ) - (m : ℤ)) := by
        rw [← orbitAt_nat, cocycleStep_shift, add_zero]; rfl
      rw [h1, h2, h3, hsh1, cocycleStep_comp]
      congr 1; omega
    rw [← matApp_mul_eq', hbm]
    have hmj0 : ((m - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hmj0]
  exact ⟨hreg.1, by rw [det2_matApp, hMj_det, one_mul]; exact hreg.2.1,
    hfwd E χ hreg.2.2.1, hfwd Y (-χ) hreg.2.2.2.1,
    hbwd E (-χ) hreg.2.2.2.2.1, hbwd Y χ hreg.2.2.2.2.2⟩


end SmallParameterStandardMap.Rigidity.R09
