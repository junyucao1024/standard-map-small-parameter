module

public import SmallParameterStandardMap.Convergence.R27.Step6a_SectionAndCovariance
public import SmallParameterStandardMap.Convergence.R27.Step7b_DiscrepancyAndAlphaOne

@[expose] public section

/-!
# R27 Step 8a2c (`R27` Date-Shift Invariance of `CrossingMatchLaw.analytic_match`)

Proves that the real-analytic physical-determinant-1 matching germ condition `HasAnalyticMatch`
from `CrossingMatchLaw.analytic_match` is invariant under arbitrary independent integer date
shifts `(n₁, n₂) : ℤ × ℤ`:
1. `hasAnalyticMatch_symm`: inversion `L(t)⁻¹` swaps `(X₁, X₂)`.
2. `hasAnalyticMatch_stepFwd_left`: forward shift `Γ'(j, t) = Γ(j + 1, t)` with
   `L'(t) = L(t) * (DF(Γ(0, t)))⁻¹`.
3. `hasAnalyticMatch_stepBwd_left`: backward shift `Γ'(j, t) = Γ(j - 1, t)` with
   `L'(t) = L(t) * DF(Γ(-1, t))`.
4. `hasAnalyticMatch_shiftDate`: `HasAnalyticMatch X₁ X₂ → HasAnalyticMatch (X₁.shiftDate n₁) (X₂.shiftDate n₂)`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6 SmallParameterStandardMap.R27.Step7

/-- Exact pointwise predicate of `CrossingMatchLaw.analytic_match` on a pair of crossings `(X₁, X₂)`. -/
def HasAnalyticMatch {γ : ℝ} (X₁ X₂ : LabeledCrossing γ) : Prop :=
  ∃ (z₁_lift z₂_lift : ℝ × ℝ)
    (C₁ : CanonicalStableCurve X₁.label.scale X₁.label.schedule
      X₁.point.1.val z₁_lift X₁.E X₁.Y X₁.label.multiplier)
    (C₂ : CanonicalStableCurve X₂.label.scale X₂.label.schedule
      X₂.point.1.val z₂_lift X₂.E X₂.Y X₂.label.multiplier)
    (δ : ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
    radianLiftProj z₁_lift = X₁.point.2 ∧
    radianLiftProj z₂_lift = X₂.point.2 ∧
    0 < δ ∧
    (∀ i j : Fin 2, AnalyticAt ℝ (fun t => L t i j) 0) ∧
    (∀ t ∈ Ioo (-δ) δ, X₂.label.multiplier * (L t).det = X₁.label.multiplier) ∧
    matApp (L 0) X₁.E = X₂.E ∧
    matApp (L 0) X₁.Y = X₂.Y ∧
    ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
      ∃ (E₁_t E₂_t : ℝ × ℝ) (χ₁_t χ₂_t : ℝ),
        X₁.label.multiplier * det2 E₁_t (deriv (C₁.Γ 0) t) = 1 ∧
        X₂.label.multiplier * det2 E₂_t (deriv (C₂.Γ 0) t) = 1 ∧
        IsScheduleRegular X₁.label.scale X₁.label.schedule
          (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) E₁_t (deriv (C₁.Γ 0) t) χ₁_t ∧
        IsScheduleRegular X₂.label.scale X₂.label.schedule
          (X₂.point.1, radianLiftProj (C₂.Γ 0 t)) E₂_t (deriv (C₂.Γ 0) t) χ₂_t ∧
        matApp (L t) E₁_t = E₂_t ∧
        matApp (L t) (deriv (C₁.Γ 0) t) = deriv (C₂.Γ 0) t

/-! ## 1. Matrix analyticity and schedule index helpers -/

private lemma analyticAt_matrix_mul {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => A t i j) 0)
    (hB : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => B t i j) 0) :
    ∀ i j : Fin 2, AnalyticAt ℝ (fun t => (A t * B t) i j) 0 := by
  intro i j
  have heq : (fun t => (A t * B t) i j) =
      fun t => A t i 0 * B t 0 j + A t i 1 * B t 1 j := by
    funext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

private lemma mat2_inv_entry_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M⁻¹ = (M.det)⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
  ext i j
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [Ring.inverse_eq_inv']

private lemma analyticAt_matrix_inv {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => A t i j) 0)
    (hdet0 : (A 0).det ≠ 0) :
    ∀ i j : Fin 2, AnalyticAt ℝ (fun t => (A t)⁻¹ i j) 0 := by
  have hdet_ana : AnalyticAt ℝ (fun t => (A t).det) 0 := by
    have heq : (fun t => (A t).det) = fun t => A t 0 0 * A t 1 1 - A t 0 1 * A t 1 0 :=
      funext fun t => Matrix.det_fin_two _
    rw [heq]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hinv_det : AnalyticAt ℝ (fun t => ((A t).det)⁻¹) 0 := hdet_ana.inv hdet0
  intro i j
  have heq : (fun t => (A t)⁻¹ i j) =
      fun t => ((A t).det)⁻¹ * (!![A t 1 1, -A t 0 1; -A t 1 0, A t 0 0] i j) := by
    funext t; rw [mat2_inv_entry_eq]; simp
  rw [heq]
  fin_cases i <;> fin_cases j
  · exact hinv_det.mul (hA 1 1)
  · exact hinv_det.mul (hA 0 1).neg
  · exact hinv_det.mul (hA 1 0).neg
  · exact hinv_det.mul (hA 0 0)

private lemma scheduleLift_index_mod (A : ℝ) (d : SineSchedule) (k₁ k₂ : ℤ)
    (hmod : k₁.natAbs % d.period = k₂.natAbs % d.period) (z : ℝ × ℝ) :
    scheduleLift A d k₁ z = scheduleLift A d k₂ z := by
  unfold scheduleLift
  have hent : d.entry k₁.natAbs = d.entry k₂.natAbs := by
    cases d with
    | constant => rfl
    | alternating γ =>
        simp only [SineSchedule.period] at hmod
        simp only [SineSchedule.entry, hmod]
  rw [hent]

private lemma scheduleLiftDeriv_index_mod (A : ℝ) (d : SineSchedule) (k₁ k₂ : ℤ)
    (hmod : k₁.natAbs % d.period = k₂.natAbs % d.period) (z : ℝ × ℝ) :
    scheduleLiftDeriv A d k₁ z = scheduleLiftDeriv A d k₂ z := by
  unfold scheduleLiftDeriv
  have hent : d.entry k₁.natAbs = d.entry k₂.natAbs := by
    cases d with
    | constant => rfl
    | alternating γ =>
        simp only [SineSchedule.period] at hmod
        simp only [SineSchedule.entry, hmod]
  rw [hent]

private lemma natAbs_mod_period_eq (d : SineSchedule) (a b : ℤ)
    (h : a % (d.period : ℤ) = b % (d.period : ℤ)) :
    a.natAbs % d.period = b.natAbs % d.period := by
  cases d with
  | constant => simp [SineSchedule.period, Nat.mod_one]
  | alternating γ =>
      simp only [SineSchedule.period] at h ⊢
      omega

private lemma det2_matApp_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  simp [det2, matApp, Matrix.det_fin_two]; ring

private lemma deriv_scheduleLift_comp (A : ℝ) (d : SineSchedule) (k : ℤ)
    {g : ℝ → ℝ × ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    deriv (fun s => scheduleLift A d k (g s)) t =
      matApp (scheduleLiftDeriv A d k (g t)) (deriv g t) := by
  have hg1 : HasDerivAt (fun s => (g s).1) (deriv g t).1 t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt)
  have hg2 : HasDerivAt (fun s => (g s).2) (deriv g t).2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt)
  have hsin : HasDerivAt (fun s => Real.sin (g s).1) (Real.cos (g t).1 * (deriv g t).1) t :=
    hg1.sin
  have h1 : HasDerivAt (fun s => (scheduleLift A d k (g s)).1)
      ((2 + A * d.entry k.natAbs * Real.cos (g t).1) * (deriv g t).1 + (-1) * (deriv g t).2) t := by
    have ha := ((hg1.const_mul 2).add (hsin.const_mul (A * d.entry k.natAbs))).sub hg2
    have hfun : (fun s => (scheduleLift A d k (g s)).1) =
        (((fun y => 2 * (g y).1) + fun y => A * d.entry k.natAbs * Real.sin (g y).1) - fun s => (g s).2) := by
      funext s; simp [scheduleLift]
    have hval : (2 + A * d.entry k.natAbs * Real.cos (g t).1) * (deriv g t).1 + (-1) * (deriv g t).2 =
        2 * (deriv g t).1 + A * d.entry k.natAbs * (Real.cos (g t).1 * (deriv g t).1) - (deriv g t).2 := by ring
    rwa [hfun, hval]
  have h2 : HasDerivAt (fun s => (scheduleLift A d k (g s)).2)
      (1 * (deriv g t).1 + 0 * (deriv g t).2) t := by
    have hval : 1 * (deriv g t).1 + 0 * (deriv g t).2 = (deriv g t).1 := by ring
    rw [hval]; exact hg1
  have hpair := h1.prodMk h2
  rw [hpair.deriv]
  simp [scheduleLiftDeriv, matApp]

private lemma scheduleLiftDeriv_det (A : ℝ) (d : SineSchedule) (k : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d k z).det = 1 := by
  simp [scheduleLiftDeriv, Matrix.det_fin_two]

private lemma scheduleLiftDeriv_eq_scheduleDerivMat (A : ℝ) (d : SineSchedule)
    (i : Fin d.period) (z : ℝ × ℝ) :
    scheduleLiftDeriv A d i.val z = scheduleDerivMat A d (i, radianLiftProj z) := by
  simp only [scheduleLiftDeriv, scheduleDerivMat, radianLiftProj, cosRad,
    Real.cos_periodic.lift_coe, Int.natAbs_natCast]

private lemma analyticAt_scheduleLiftDeriv {A : ℝ} {d : SineSchedule} {k : ℤ}
    {f : ℝ → ℝ × ℝ} (hf : AnalyticAt ℝ f 0) :
    ∀ i j : Fin 2, AnalyticAt ℝ (fun t => scheduleLiftDeriv A d k (f t) i j) 0 := by
  have hf1 : AnalyticAt ℝ (fun t => (f t).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (f 0) |>.comp hf
  have hcos : AnalyticAt ℝ (fun t => Real.cos (f t).1) 0 :=
    AnalyticAt.comp (f := fun t => (f t).1) (g := Real.cos) (Real.analyticAt_cos (x := (f 0).1)) hf1
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [scheduleLiftDeriv, Matrix.of_apply]
  · exact analyticAt_const.add (analyticAt_const.mul hcos)
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const

/-! ## 2. Symmetry `HasAnalyticMatch X₁ X₂ → HasAnalyticMatch X₂ X₁` -/

lemma hasAnalyticMatch_symm {γ : ℝ} {X₁ X₂ : LabeledCrossing γ}
    (h : HasAnalyticMatch X₁ X₂) : HasAnalyticMatch X₂ X₁ := by
  rcases h with ⟨z₁, z₂, C₁, C₂, δ, L, hz₁, hz₂, hδ, hL_ana, hL_det, hL0_E, hL0_Y, hae⟩
  have hdet_ne : ∀ t ∈ Ioo (-δ) δ, (L t).det ≠ 0 := fun t ht h0 => by
    have h1 := hL_det t ht; rw [h0, mul_zero] at h1
    exact X₁.label.multiplier_ne_zero h1.symm
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  refine ⟨z₂, z₁, C₂, C₁, δ, fun t => (L t)⁻¹, hz₂, hz₁, hδ,
    analyticAt_matrix_inv hL_ana (hdet_ne 0 h0_mem), ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h1 := hL_det t ht
    have hd := hdet_ne t ht
    have hm₂ := X₂.label.multiplier_ne_zero
    field_simp [hd, hm₂]
    linarith
  · rw [← hL0_E, ← matApp_mul_eq, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet_ne 0 h0_mem)),
      matApp_one_eq]
  · rw [← hL0_Y, ← matApp_mul_eq, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet_ne 0 h0_mem)),
      matApp_one_eq]
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with
      t ⟨E₁, E₂, χ₁, χ₂, hbr₁, hbr₂, hreg₁, hreg₂, hLE, hLY⟩ ht
    have hu : IsUnit (L t).det := isUnit_iff_ne_zero.mpr (hdet_ne t ht)
    refine ⟨E₂, E₁, χ₂, χ₁, hbr₂, hbr₁, hreg₂, hreg₁, ?_, ?_⟩
    · rw [← hLE, ← matApp_mul_eq, Matrix.nonsing_inv_mul _ hu, matApp_one_eq]
    · rw [← hLY, ← matApp_mul_eq, Matrix.nonsing_inv_mul _ hu, matApp_one_eq]

/-! ## 3. Forward and backward one-step transport on the left argument -/

private lemma mod_period_succ (d : SineSchedule) (i : ℕ) (k : ℤ) :
    ((((i + 1) % d.period : ℕ) : ℤ) + k) % (d.period : ℤ) = (((i : ℤ) + 1) + k) % (d.period : ℤ) := by
  rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one, Int.add_emod, Int.emod_emod, ← Int.add_emod]

private lemma scheduleLiftIter_succ_eq (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (z : ℝ × ℝ) :
    ∀ n : ℕ,
      scheduleLiftIter A d ((i₀.val + 1) % d.period : ℕ) n (scheduleLift A d i₀.val z) =
        scheduleLiftIter A d i₀.val (n + 1) z
  | 0 => rfl
  | n + 1 => by
      simp only [scheduleLiftIter, scheduleLiftIter_succ_eq A d i₀ z n]
      refine scheduleLift_index_mod A d _ _ (natAbs_mod_period_eq d _ _ ?_) _
      rw [mod_period_succ]; congr 1; push_cast; ring

private lemma scheduleLiftDerivIter_succ_eq (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (z : ℝ × ℝ) :
    ∀ n : ℕ,
      scheduleLiftDerivIter A d ((i₀.val + 1) % d.period : ℕ) n (scheduleLift A d i₀.val z) *
        scheduleLiftDeriv A d i₀.val z =
        scheduleLiftDerivIter A d i₀.val (n + 1) z
  | 0 => by simp [scheduleLiftDerivIter, scheduleLiftIter]
  | n + 1 => by
      simp only [scheduleLiftDerivIter, Matrix.mul_assoc,
        scheduleLiftDerivIter_succ_eq A d i₀ z n, scheduleLiftIter_succ_eq A d i₀ z n]
      congr 1
      refine scheduleLiftDeriv_index_mod A d _ _ (natAbs_mod_period_eq d _ _ ?_) _
      rw [mod_period_succ]; congr 1; push_cast; ring

/-- One-step forward shift of a `CanonicalStableCurve` at `X` (without changing the lift branch). -/
private noncomputable def curveStepFwd {γ : ℝ} {X : LabeledCrossing γ} {z_lift : ℝ × ℝ}
    (hz : radianLiftProj z_lift = X.point.2)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift
      X.E X.Y X.label.multiplier) :
    CanonicalStableCurve X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
      (C.Γ 1 0) X.stepFwd.E X.stepFwd.Y X.stepFwd.label.multiplier := by
  have hbase1 : C.Γ 1 0 = scheduleLift X.label.scale X.label.schedule X.point.1.val z_lift := by
    simpa [C.base] using C.transport 0 0
  have hM0 : scheduleLiftDeriv X.label.scale X.label.schedule X.point.1.val z_lift =
      scheduleDerivMat X.label.scale X.label.schedule X.point := by
    rw [scheduleLiftDeriv_eq_scheduleDerivMat, hz, Prod.mk.eta]
  refine
    { Γ := fun j t => C.Γ (j + 1) t
      analytic := fun j => C.analytic (j + 1)
      base := rfl
      vel0 := by
        have htr : (fun t => C.Γ (0 + 1) t) = fun t =>
            scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 t) :=
          funext fun t => by simpa using C.transport 0 t
        change deriv (fun t => C.Γ (0 + 1) t) 0 = X.stepFwd.Y
        rw [htr, deriv_scheduleLift_comp _ _ _ (C.analytic 0 0 trivial).differentiableAt,
          C.base, C.vel0, hM0]; rfl
      transport := fun j t => by
        change C.Γ (j + 1 + 1) t =
          scheduleLift X.label.scale X.label.schedule (((X.point.1.val + 1) % X.label.schedule.period : ℕ) + j)
            (C.Γ (j + 1) t)
        rw [C.transport (j + 1) t]
        refine scheduleLift_index_mod _ _ _ _ (natAbs_mod_period_eq _ _ _ ?_) _
        rw [mod_period_succ]; congr 1; ring
      decay := fun t => by
        obtain ⟨c, hc, K, hK⟩ := C.decay t
        refine ⟨c, hc, K * Real.exp (-c), fun n => ?_⟩
        change norm2 (C.Γ ((n : ℤ) + 1) t -
            scheduleLiftIter X.label.scale X.label.schedule ((X.point.1.val + 1) % X.label.schedule.period : ℕ)
              n (C.Γ 1 0)) ≤ _
        rw [hbase1, scheduleLiftIter_succ_eq]
        have h := hK (n + 1)
        calc norm2 (C.Γ ((n : ℤ) + 1) t - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val (n + 1) z_lift)
            ≤ K * Real.exp (-c * ((n + 1 : ℕ) : ℝ)) := by exact_mod_cast h
          _ = K * Real.exp (-c) * Real.exp (-c * (n : ℝ)) := by
              push_cast; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      normalization := fun t => by
        refine ((C.normalization t).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
        change X.label.multiplier * det2 (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule
            X.point.1.val (n + 1) z_lift) X.E)
            (C.Γ ((n + 1 : ℕ) : ℤ) t - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val (n + 1) z_lift) =
          X.label.multiplier * det2 (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule
            ((X.point.1.val + 1) % X.label.schedule.period : ℕ) n (C.Γ 1 0)) X.stepFwd.E)
            (C.Γ ((n : ℤ) + 1) t - scheduleLiftIter X.label.scale X.label.schedule
              ((X.point.1.val + 1) % X.label.schedule.period : ℕ) n (C.Γ 1 0))
        rw [hbase1, scheduleLiftIter_succ_eq, ← scheduleLiftDerivIter_succ_eq, matApp_mul_eq, hM0]
        rfl }

lemma hasAnalyticMatch_stepFwd_left {γ : ℝ} {X₁ X₂ : LabeledCrossing γ}
    (h : HasAnalyticMatch X₁ X₂) : HasAnalyticMatch X₁.stepFwd X₂ := by
  rcases h with ⟨z₁, z₂, C₁, C₂, δ, L, hz₁, hz₂, hδ, hL_ana, hL_det, hL0_E, hL0_Y, hae⟩
  let C₁_f := curveStepFwd hz₁ C₁
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
    scheduleLiftDeriv X₁.label.scale X₁.label.schedule X₁.point.1.val (C₁.Γ 0 t)
  have hM_ana : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => M t i j) 0 :=
    analyticAt_scheduleLiftDeriv (C₁.analytic 0 0 trivial)
  have hM_det : ∀ t : ℝ, (M t).det = 1 := fun t => scheduleLiftDeriv_det _ _ _ _
  have hMinv_ana : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => (M t)⁻¹ i j) 0 :=
    analyticAt_matrix_inv hM_ana (by rw [hM_det]; exact one_ne_zero)
  have hM0_eq : M 0 = scheduleDerivMat X₁.label.scale X₁.label.schedule X₁.point := by
    dsimp [M]; rw [C₁.base, scheduleLiftDeriv_eq_scheduleDerivMat, hz₁, Prod.mk.eta]
  have hrad_fwd : ∀ t : ℝ, (X₁.stepFwd.point.1, radianLiftProj (C₁_f.Γ 0 t)) =
      scheduleMap X₁.label.scale X₁.label.schedule (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) := fun t => by
    have htr : C₁_f.Γ 0 t = scheduleLift X₁.label.scale X₁.label.schedule X₁.point.1.val (C₁.Γ 0 t) := by
      simpa [C₁_f, curveStepFwd] using C₁.transport 0 t
    have h1 := scheduleMap_iterate_lift X₁.label.scale X₁.label.schedule X₁.point.1 (C₁.Γ 0 t) 1
    simp only [Function.iterate_one, scheduleLiftIter, Nat.cast_zero, add_zero] at h1
    rw [htr, h1]; rfl
  have hd_fwd : ∀ t : ℝ, deriv (C₁_f.Γ 0) t = matApp (M t) (deriv (C₁.Γ 0) t) := fun t => by
    have htr : C₁_f.Γ 0 = fun s => scheduleLift X₁.label.scale X₁.label.schedule X₁.point.1.val (C₁.Γ 0 s) :=
      funext fun s => by simpa [C₁_f, curveStepFwd] using C₁.transport 0 s
    rw [htr, deriv_scheduleLift_comp _ _ _ (C₁.analytic 0 t trivial).differentiableAt]
  have hz₁_f : radianLiftProj (C₁.Γ 1 0) = X₁.stepFwd.point.2 := by
    have h1 := congrArg Prod.snd (hrad_fwd 0)
    simpa [C₁_f, curveStepFwd, C₁.base, hz₁, LabeledCrossing.stepFwd] using h1
  let L_f : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => L t * (M t)⁻¹
  refine ⟨C₁.Γ 1 0, z₂, C₁_f, C₂, δ, L_f, hz₁_f, hz₂, hδ,
    analyticAt_matrix_mul hL_ana hMinv_ana, ?_, ?_, ?_, ?_⟩
  · intro t ht
    dsimp [L_f]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, hM_det t, Ring.inverse_one, mul_one]
    exact hL_det t ht
  · dsimp [L_f]
    change matApp (L 0 * (M 0)⁻¹) (matApp (scheduleDerivMat X₁.label.scale X₁.label.schedule X₁.point) X₁.E) = X₂.E
    rw [← hM0_eq, ← matApp_mul_eq, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (by rw [hM_det]; exact isUnit_one), Matrix.mul_one]
    exact hL0_E
  · dsimp [L_f]
    change matApp (L 0 * (M 0)⁻¹) (matApp (scheduleDerivMat X₁.label.scale X₁.label.schedule X₁.point) X₁.Y) = X₂.Y
    rw [← hM0_eq, ← matApp_mul_eq, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (by rw [hM_det]; exact isUnit_one), Matrix.mul_one]
    exact hL0_Y
  · filter_upwards [hae] with t ⟨E₁, E₂, χ₁, χ₂, hbr₁, hbr₂, hreg₁, hreg₂, hLE, hLY⟩
    let E₁_f := matApp (M t) E₁
    have hMt_eq : M t = scheduleDerivMat X₁.label.scale X₁.label.schedule (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) :=
      scheduleLiftDeriv_eq_scheduleDerivMat _ _ _ _
    let W_t : LabeledCrossing γ :=
      { label := X₁.label, point := (X₁.point.1, radianLiftProj (C₁.Γ 0 t)),
        E := E₁, Y := deriv (C₁.Γ 0) t, bracket_one := hbr₁ }
    have hreg_f : IsScheduleRegular X₁.stepFwd.label.scale X₁.stepFwd.label.schedule
        (X₁.stepFwd.point.1, radianLiftProj (C₁_f.Γ 0 t)) E₁_f (deriv (C₁_f.Γ 0) t) χ₁ := by
      have h1 := isScheduleRegular_stepFwd (X := W_t) hreg₁
      rwa [show W_t.stepFwd.point = (X₁.stepFwd.point.1, radianLiftProj (C₁_f.Γ 0 t)) from (hrad_fwd t).symm,
        show W_t.stepFwd.E = E₁_f from by simp [W_t, LabeledCrossing.stepFwd, E₁_f, hMt_eq],
        show W_t.stepFwd.Y = deriv (C₁_f.Γ 0) t from by simp [W_t, LabeledCrossing.stepFwd, hd_fwd t, hMt_eq]] at h1
    have hbr_f : X₁.stepFwd.label.multiplier * det2 E₁_f (deriv (C₁_f.Γ 0) t) = 1 := by
      rw [hd_fwd t]
      change X₁.label.multiplier * det2 (matApp (M t) E₁) (matApp (M t) (deriv (C₁.Γ 0) t)) = 1
      rw [det2_matApp_eq, hM_det t, one_mul]; exact hbr₁
    refine ⟨E₁_f, E₂, χ₁, χ₂, hbr_f, hbr₂, hreg_f, hreg₂, ?_, ?_⟩
    · dsimp [L_f, E₁_f]
      rw [← matApp_mul_eq, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (by rw [hM_det]; exact isUnit_one), Matrix.mul_one]
      exact hLE
    · dsimp [L_f]
      rw [hd_fwd t, ← matApp_mul_eq, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (by rw [hM_det]; exact isUnit_one), Matrix.mul_one]
      exact hLY

/-- One-step backward shift of a `CanonicalStableCurve` at `X`. -/
private lemma exists_curveStepBwd {γ : ℝ} {X : LabeledCrossing γ} {z_lift : ℝ × ℝ}
    (hz : radianLiftProj z_lift = X.point.2)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift
      X.E X.Y X.label.multiplier) :
    ∃ C_b : CanonicalStableCurve X.stepBwd.label.scale X.stepBwd.label.schedule X.stepBwd.point.1.val
        (C.Γ (-1) 0) X.stepBwd.E X.stepBwd.Y X.stepBwd.label.multiplier,
      radianLiftProj (C.Γ (-1) 0) = X.stepBwd.point.2 ∧
      (∀ t, C_b.Γ 0 t = C.Γ (-1) t) ∧
      (∀ t, C.Γ 0 t = scheduleLift X.label.scale X.label.schedule X.stepBwd.point.1.val (C_b.Γ 0 t)) := by
  have hi_bwd : (X.stepBwd.point.1.val + 1) % X.label.schedule.period = X.point.1.val :=
    congrArg (fun W : LabeledCrossing γ => W.point.1.val) (stepFwd_stepBwd X)
  have hi_mod : ((X.stepBwd.point.1.val : ℤ) + 1) % (X.label.schedule.period : ℤ) =
      (X.point.1.val : ℤ) % (X.label.schedule.period : ℤ) := by
    have h1 := mod_period_succ X.label.schedule X.stepBwd.point.1.val 0
    simp only [add_zero, hi_bwd] at h1
    exact h1.symm
  have htr_m1 : ∀ t : ℝ, C.Γ 0 t =
      scheduleLift X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) t) := fun t => by
    have h1 := C.transport (-1) t
    have h0 : (-1 : ℤ) + 1 = 0 := by ring
    rw [h0] at h1
    rw [h1]
    refine scheduleLift_index_mod _ _ _ _ (natAbs_mod_period_eq _ _ _ ?_) _
    have h2 : ((X.point.1.val : ℤ) + -1) % (X.label.schedule.period : ℤ) =
        (((X.stepBwd.point.1.val : ℤ) + 1) + -1) % (X.label.schedule.period : ℤ) := by
      rw [Int.add_emod, ← hi_mod, ← Int.add_emod]
    simpa [add_assoc] using h2
  have hpt_bwd : radianLiftProj (C.Γ (-1) 0) = X.stepBwd.point.2 := by
    have h1 := scheduleMap_iterate_lift X.label.scale X.label.schedule X.stepBwd.point.1 (C.Γ (-1) 0) 1
    simp only [Function.iterate_one, scheduleLiftIter, Nat.cast_zero, add_zero] at h1
    have h2 : scheduleMap X.label.scale X.label.schedule (X.stepBwd.point.1, radianLiftProj (C.Γ (-1) 0)) = X.point := by
      rw [h1, ← htr_m1 0, C.base, hz]
      exact Prod.ext (Fin.ext hi_bwd) rfl
    have h3 := congrArg (scheduleInvMap X.label.scale X.label.schedule) h2
    rw [scheduleInvMap_scheduleMap] at h3
    exact congrArg Prod.snd h3
  have hM0_eq : scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0) =
      scheduleDerivMat X.label.scale X.label.schedule X.stepBwd.point :=
    (scheduleLiftDeriv_eq_scheduleDerivMat X.label.scale X.label.schedule X.stepBwd.point.1 (C.Γ (-1) 0)).trans
      (by rw [hpt_bwd]; rfl)
  have hE_fwd : matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0))
      X.stepBwd.E = X.E := by
    have h1 := congrArg LabeledCrossing.E (stepFwd_stepBwd X)
    change matApp (scheduleDerivMat X.label.scale X.label.schedule X.stepBwd.point) X.stepBwd.E = X.E at h1
    rw [hM0_eq]; exact h1
  have hY_fwd : matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0))
      X.stepBwd.Y = X.Y := by
    have h1 := congrArg LabeledCrossing.Y (stepFwd_stepBwd X)
    change matApp (scheduleDerivMat X.label.scale X.label.schedule X.stepBwd.point) X.stepBwd.Y = X.Y at h1
    rw [hM0_eq]; exact h1
  have hiter_succ : ∀ n : ℕ,
      scheduleLiftIter X.label.scale X.label.schedule X.stepBwd.point.1.val (n + 1) (C.Γ (-1) 0) =
        scheduleLiftIter X.label.scale X.label.schedule X.point.1.val n z_lift := fun n => by
    have h1 := (scheduleLiftIter_succ_eq X.label.scale X.label.schedule X.stepBwd.point.1 (C.Γ (-1) 0) n).symm
    rw [hi_bwd, ← htr_m1 0, C.base] at h1
    exact h1
  have hditer_succ : ∀ n : ℕ,
      scheduleLiftDerivIter X.label.scale X.label.schedule X.stepBwd.point.1.val (n + 1) (C.Γ (-1) 0) =
        scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val n z_lift *
          scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0) := fun n => by
    have h1 := (scheduleLiftDerivIter_succ_eq X.label.scale X.label.schedule X.stepBwd.point.1 (C.Γ (-1) 0) n).symm
    rw [hi_bwd, ← htr_m1 0, C.base] at h1
    exact h1
  refine ⟨
    { Γ := fun j t => C.Γ (j - 1) t
      analytic := fun j => C.analytic (j - 1)
      base := by simp
      vel0 := by
        have htr : C.Γ 0 = fun s =>
            scheduleLift X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) s) :=
          funext htr_m1
        have h1 : matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0))
            (deriv (C.Γ (-1)) 0) = X.Y := by
          calc matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0))
                (deriv (C.Γ (-1)) 0)
              = deriv (C.Γ 0) 0 := by
                rw [htr, deriv_scheduleLift_comp _ _ _ (C.analytic (-1) 0 trivial).differentiableAt]
            _ = X.Y := C.vel0
        have hu : IsUnit (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0)).det := by
          rw [scheduleLiftDeriv_det]; exact isUnit_one
        have h2 := congrArg (matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0))⁻¹)
          (h1.trans hY_fwd.symm)
        have hmul1 : matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0))⁻¹
            (matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0)) (deriv (C.Γ (-1)) 0)) =
            deriv (C.Γ (-1)) 0 := by
          rw [← matApp_mul_eq, Matrix.nonsing_inv_mul _ hu, matApp_one_eq]
        have hmul2 : matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0))⁻¹
            (matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.stepBwd.point.1.val (C.Γ (-1) 0)) X.stepBwd.Y) =
            X.stepBwd.Y := by
          rw [← matApp_mul_eq, Matrix.nonsing_inv_mul _ hu, matApp_one_eq]
        rw [hmul1, hmul2] at h2
        simpa using h2
      transport := fun j t => by
        change C.Γ (j + 1 - 1) t =
          scheduleLift X.label.scale X.label.schedule (X.stepBwd.point.1.val + j) (C.Γ (j - 1) t)
        have heq : j + 1 - 1 = (j - 1) + 1 := by ring
        rw [heq, C.transport (j - 1) t]
        refine scheduleLift_index_mod _ _ _ _ (natAbs_mod_period_eq _ _ _ ?_) _
        have h2 : ((X.point.1.val : ℤ) + (j - 1)) % (X.label.schedule.period : ℤ) =
            (((X.stepBwd.point.1.val : ℤ) + 1) + (j - 1)) % (X.label.schedule.period : ℤ) := by
          rw [Int.add_emod, ← hi_mod, ← Int.add_emod]
        simpa [add_assoc] using h2
      decay := fun t => by
        obtain ⟨c, hc, K, hK⟩ := C.decay t
        let K' := max (norm2 (C.Γ (-1) t - C.Γ (-1) 0)) (K * Real.exp c)
        refine ⟨c, hc, K', fun n => ?_⟩
        cases n with
        | zero =>
            simp only [Nat.cast_zero, zero_sub, scheduleLiftIter, mul_zero, Real.exp_zero, mul_one]
            exact le_max_left _ _
        | succ k =>
            have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
            change norm2 (C.Γ (((k + 1 : ℕ) : ℤ) - 1) t -
                scheduleLiftIter X.label.scale X.label.schedule X.stepBwd.point.1.val (k + 1) (C.Γ (-1) 0)) ≤ _
            rw [hk1, hiter_succ k]
            calc norm2 (C.Γ (k : ℤ) t - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val k z_lift)
                ≤ K * Real.exp (-c * (k : ℝ)) := hK k
              _ = (K * Real.exp c) * Real.exp (-c * ((k + 1 : ℕ) : ℝ)) := by
                  push_cast; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
              _ ≤ K' * Real.exp (-c * ((k + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
      normalization := fun t => by
        refine (tendsto_add_atTop_iff_nat 1).mp ?_
        refine (C.normalization t).congr fun n => ?_
        have hn1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        change X.label.multiplier * det2 (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule
            X.point.1.val n z_lift) X.E)
            (C.Γ (n : ℤ) t - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val n z_lift) =
          X.label.multiplier * det2 (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule
            X.stepBwd.point.1.val (n + 1) (C.Γ (-1) 0)) X.stepBwd.E)
            (C.Γ (((n + 1 : ℕ) : ℤ) - 1) t - scheduleLiftIter X.label.scale X.label.schedule
              X.stepBwd.point.1.val (n + 1) (C.Γ (-1) 0))
        rw [hn1, hiter_succ n, hditer_succ n, matApp_mul_eq, hE_fwd] },
    hpt_bwd, fun _ => by simp, fun t => by simpa using htr_m1 t⟩

lemma hasAnalyticMatch_stepBwd_left {γ : ℝ} {X₁ X₂ : LabeledCrossing γ}
    (h : HasAnalyticMatch X₁ X₂) : HasAnalyticMatch X₁.stepBwd X₂ := by
  rcases h with ⟨z₁, z₂, C₁, C₂, δ, L, hz₁, hz₂, hδ, hL_ana, hL_det, hL0_E, hL0_Y, hae⟩
  have hi_bwd : (X₁.stepBwd.point.1.val + 1) % X₁.label.schedule.period = X₁.point.1.val :=
    congrArg (fun W : LabeledCrossing γ => W.point.1.val) (stepFwd_stepBwd X₁)
  obtain ⟨C₁_b, hz₁_b, _, htr0⟩ := exists_curveStepBwd hz₁ C₁
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
    scheduleLiftDeriv X₁.label.scale X₁.label.schedule X₁.stepBwd.point.1.val (C₁_b.Γ 0 t)
  have hM_ana : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => M t i j) 0 :=
    analyticAt_scheduleLiftDeriv (C₁_b.analytic 0 0 trivial)
  have hM_det : ∀ t : ℝ, (M t).det = 1 := fun t => scheduleLiftDeriv_det _ _ _ _
  have hrad_bwd : ∀ t : ℝ,
      scheduleMap X₁.label.scale X₁.label.schedule (X₁.stepBwd.point.1, radianLiftProj (C₁_b.Γ 0 t)) =
        (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) := fun t => by
    have h1 := scheduleMap_iterate_lift X₁.label.scale X₁.label.schedule X₁.stepBwd.point.1 (C₁_b.Γ 0 t) 1
    simp only [Function.iterate_one, scheduleLiftIter, Nat.cast_zero, add_zero] at h1
    rw [h1, ← htr0 t]
    exact Prod.ext (Fin.ext hi_bwd) rfl
  have hM0_eq : M 0 = scheduleDerivMat X₁.label.scale X₁.label.schedule X₁.stepBwd.point := by
    dsimp [M]; rw [C₁_b.base]
    exact (scheduleLiftDeriv_eq_scheduleDerivMat X₁.label.scale X₁.label.schedule X₁.stepBwd.point.1 (C₁.Γ (-1) 0)).trans
      (by rw [hz₁_b]; rfl)
  have hd_bwd : ∀ t : ℝ, deriv (C₁.Γ 0) t = matApp (M t) (deriv (C₁_b.Γ 0) t) := fun t => by
    have htr : C₁.Γ 0 = fun s =>
        scheduleLift X₁.label.scale X₁.label.schedule X₁.stepBwd.point.1.val (C₁_b.Γ 0 s) :=
      funext htr0
    rw [htr, deriv_scheduleLift_comp _ _ _ (C₁_b.analytic 0 t trivial).differentiableAt]
  let L_b : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => L t * M t
  refine ⟨C₁.Γ (-1) 0, z₂, C₁_b, C₂, δ, L_b, hz₁_b, hz₂, hδ,
    analyticAt_matrix_mul hL_ana hM_ana, ?_, ?_, ?_, ?_⟩
  · intro t ht
    dsimp [L_b]; rw [Matrix.det_mul, hM_det t, mul_one]; exact hL_det t ht
  · dsimp [L_b]
    rw [matApp_mul_eq, hM0_eq]
    have h1 := congrArg LabeledCrossing.E (stepFwd_stepBwd X₁)
    change matApp (L 0) X₁.stepBwd.stepFwd.E = X₂.E
    rw [h1]; exact hL0_E
  · dsimp [L_b]
    rw [matApp_mul_eq, hM0_eq]
    have h1 := congrArg LabeledCrossing.Y (stepFwd_stepBwd X₁)
    change matApp (L 0) X₁.stepBwd.stepFwd.Y = X₂.Y
    rw [h1]; exact hL0_Y
  · filter_upwards [hae] with t ⟨E₁, E₂, χ₁, χ₂, hbr₁, hbr₂, hreg₁, hreg₂, hLE, hLY⟩
    let E₁_b := matApp (M t)⁻¹ E₁
    have hMt_eq : M t = scheduleDerivMat X₁.label.scale X₁.label.schedule
        (X₁.stepBwd.point.1, radianLiftProj (C₁_b.Γ 0 t)) :=
      scheduleLiftDeriv_eq_scheduleDerivMat _ _ _ _
    have hMinv_eq : (M t)⁻¹ = scheduleInvDerivMat X₁.label.scale X₁.label.schedule
        (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) := by
      rw [← hrad_bwd t, scheduleInvDerivMat_scheduleMap, hMt_eq]
    let W_t : LabeledCrossing γ :=
      { label := X₁.label, point := (X₁.point.1, radianLiftProj (C₁.Γ 0 t)),
        E := E₁, Y := deriv (C₁.Γ 0) t, bracket_one := hbr₁ }
    have hpt_W : W_t.stepBwd.point = (X₁.stepBwd.point.1, radianLiftProj (C₁_b.Γ 0 t)) := by
      change scheduleInvMap X₁.label.scale X₁.label.schedule (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) = _
      rw [← hrad_bwd t, scheduleInvMap_scheduleMap]
      rfl
    have hY_W : W_t.stepBwd.Y = deriv (C₁_b.Γ 0) t := by
      change matApp (scheduleInvDerivMat X₁.label.scale X₁.label.schedule
        (X₁.point.1, radianLiftProj (C₁.Γ 0 t))) (deriv (C₁.Γ 0) t) = _
      rw [← hMinv_eq, hd_bwd t, ← matApp_mul_eq,
        Matrix.nonsing_inv_mul _ (by rw [hM_det]; exact isUnit_one), matApp_one_eq]
    have hE_W : W_t.stepBwd.E = E₁_b := by
      change matApp (scheduleInvDerivMat X₁.label.scale X₁.label.schedule
        (X₁.point.1, radianLiftProj (C₁.Γ 0 t))) E₁ = _
      rw [← hMinv_eq]
    have hreg_b : IsScheduleRegular X₁.stepBwd.label.scale X₁.stepBwd.label.schedule
        (X₁.stepBwd.point.1, radianLiftProj (C₁_b.Γ 0 t)) E₁_b (deriv (C₁_b.Γ 0) t) χ₁ := by
      have h1 := isScheduleRegular_stepBwd (X := W_t) hreg₁
      rwa [hpt_W, hE_W, hY_W] at h1
    have hbr_b : X₁.stepBwd.label.multiplier * det2 E₁_b (deriv (C₁_b.Γ 0) t) = 1 := by
      have h1 := W_t.stepBwd.bracket_one
      rwa [hE_W, hY_W] at h1
    refine ⟨E₁_b, E₂, χ₁, χ₂, hbr_b, hbr₂, hreg_b, hreg₂, ?_, ?_⟩
    · dsimp [L_b, E₁_b]
      rw [← matApp_mul_eq, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (by rw [hM_det]; exact isUnit_one), Matrix.mul_one]
      exact hLE
    · dsimp [L_b]
      rw [matApp_mul_eq, ← hd_bwd t]
      exact hLY

/-! ## 4. Full two-sided integer date-shift invariance -/

/-- `HasAnalyticMatch` is invariant under arbitrary independent integer date shifts `(n₁, n₂)`. -/
theorem hasAnalyticMatch_shiftDate {γ : ℝ} {X₁ X₂ : LabeledCrossing γ}
    (h : HasAnalyticMatch X₁ X₂) (n₁ n₂ : ℤ) :
    HasAnalyticMatch (X₁.shiftDate n₁) (X₂.shiftDate n₂) := by
  have hleft : ∀ {A B : LabeledCrossing γ} (n : ℤ),
      HasAnalyticMatch A B → HasAnalyticMatch (A.shiftDate n) B := by
    intro A B n hAB
    refine Int.induction_on n (by simpa [shiftDate_zero] using hAB) ?_ ?_
    · intro k ih; rw [shiftDate_succ]; exact hasAnalyticMatch_stepFwd_left ih
    · intro k ih; rw [shiftDate_pred]; exact hasAnalyticMatch_stepBwd_left ih
  exact hasAnalyticMatch_symm (hleft n₂ (hasAnalyticMatch_symm (hleft n₁ h)))

end SmallParameterStandardMap.R27.Step8
