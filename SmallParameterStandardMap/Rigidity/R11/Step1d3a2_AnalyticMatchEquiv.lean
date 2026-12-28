module

public import SmallParameterStandardMap.Rigidity.R11.Step1d3a1_ShearMatchMeas

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1d3a2): Date-Invariance & Equivalence of `AnalyticMatchCrossing`

Proves:
1. `AnalyticMatchCrossing`: symmetry (`analyticMatchCrossing_symm`) and full integer date-shift
   invariance (`analyticMatchCrossing_shiftDate`).
2. `exists_shiftDate_eq_codeToFund`: every regular `X : LabeledCrossing γ` has `codeToFund γ X.encode = (X.shiftDate n).encode`.
3. Bidirectional equivalence with the Borel-measurable predicate `HasAnalyticShearMatch`:
   `hasAnalyticShearMatch_of_analyticMatchCrossing_fund` and
   `analyticMatchCrossing_of_hasAnalyticShearMatch`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R24

/-! ### 1. `AnalyticMatchCrossing`: symmetry and date-shift invariance -/

/-- The analytic matrix matching predicate from `CrossingMatchLaw.analytic_match`. -/
def AnalyticMatchCrossing {γ : ℝ} (X₁ X₂ : LabeledCrossing γ) : Prop :=
  ∃ (z₁_lift z₂_lift : ℝ × ℝ)
    (C₁ : CanonicalStableCurve X₁.label.scale X₁.label.schedule X₁.point.1.val z₁_lift
      X₁.E X₁.Y X₁.label.multiplier)
    (C₂ : CanonicalStableCurve X₂.label.scale X₂.label.schedule X₂.point.1.val z₂_lift
      X₂.E X₂.Y X₂.label.multiplier)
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

private lemma matApp_mul_1d3 (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matApp (M * N) v = matApp M (matApp N v) := by
  unfold matApp
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma analyticAt_matMul_1d3 {M N : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => M t i j) 0)
    (hN : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => N t i j) 0) :
    ∀ i j : Fin 2, AnalyticAt ℝ (fun t => (M t * N t) i j) 0 := fun i j => by
  have heq : (fun t => (M t * N t) i j) = fun t => M t i 0 * N t 0 j + M t i 1 * N t 1 j := funext fun t => by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  exact ((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j))

private lemma analyticAt_scheduleLiftDeriv_comp {A : ℝ} {d : SineSchedule} {i : ℤ} {g : ℝ → ℝ × ℝ}
    (hg : AnalyticAt ℝ g 0) :
    ∀ r c : Fin 2, AnalyticAt ℝ (fun t => scheduleLiftDeriv A d i (g t) r c) 0 := fun r c => by
  fin_cases r <;> fin_cases c
  · have hg1 : AnalyticAt ℝ (fun t => (g t).1) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (g 0) |>.comp hg
    have hcos : AnalyticAt ℝ (fun t => Real.cos (g t).1) 0 := Real.analyticAt_cos.comp hg1
    change AnalyticAt ℝ (fun t => 2 + A * d.entry i.natAbs * Real.cos (g t).1) 0
    exact analyticAt_const.add (analyticAt_const.mul hcos)
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const

private lemma analyticAt_adjugate_1d3 {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => M t i j) 0) :
    ∀ i j : Fin 2, AnalyticAt ℝ (fun t => (M t).adjugate i j) 0 := fun i j => by
  fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact hM 1 1
  · exact (hM 0 1).neg
  · exact (hM 1 0).neg
  · exact hM 0 0

private lemma scheduleLiftDeriv_det_one (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    (scheduleLiftDeriv A d i z).det = 1 := by
  simp [scheduleLiftDeriv, Matrix.det_fin_two]

private lemma scheduleLift_proj_eq (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (z : ℝ × ℝ) :
    (⟨(i₀.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩,
      radianLiftProj (scheduleLift A d i₀.val z)) =
    scheduleMap A d (i₀, radianLiftProj z) := by
  have h1 := scheduleMap_iter_lift A d i₀ z 1
  simpa [scheduleLiftIter, Function.iterate_one] using h1.symm

lemma analyticMatchCrossing_symm {γ : ℝ} {X₁ X₂ : LabeledCrossing γ}
    (h : AnalyticMatchCrossing X₁ X₂) : AnalyticMatchCrossing X₂ X₁ := by
  obtain ⟨z₁, z₂, C₁, C₂, δ, L, hz₁, hz₂, hδ, hL_an, hL_det, hLE, hLY, hae⟩ := h
  have hdet0_ne : (L 0).det ≠ 0 := by
    have h0 := hL_det 0 ⟨neg_lt_zero.mpr hδ, hδ⟩
    intro hd0; rw [hd0, mul_zero] at h0; exact X₁.label.multiplier_ne_zero h0.symm
  have hdet_an : AnalyticAt ℝ (fun t => (L t).det) 0 := by
    have heq : (fun t => (L t).det) = fun t => L t 0 0 * L t 1 1 - L t 0 1 * L t 1 0 :=
      funext fun t => Matrix.det_fin_two (L t)
    rw [heq]
    exact ((hL_an 0 0).mul (hL_an 1 1)).sub ((hL_an 0 1).mul (hL_an 1 0))
  let Linv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (L t)⁻¹
  have hLinv_eq : ∀ t ∈ Ioo (-δ) δ, Linv t = ((L t).det)⁻¹ • (L t).adjugate := fun t _ => by
    dsimp only [Linv]; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hLinv_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => Linv t i j) 0 := fun i j => by
    have h1 : AnalyticAt ℝ (fun t => ((L t).det)⁻¹ * (L t).adjugate i j) 0 :=
      (hdet_an.inv hdet0_ne).mul (analyticAt_adjugate_1d3 hL_an i j)
    refine h1.congr ?_
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    rw [hLinv_eq t ht]; rfl
  have hL_det_ne : ∀ t ∈ Ioo (-δ) δ, (L t).det ≠ 0 := fun t ht hd0 => by
    have := hL_det t ht; rw [hd0, mul_zero] at this; exact X₁.label.multiplier_ne_zero this.symm
  have hLinv_mul : ∀ t ∈ Ioo (-δ) δ, Linv t * L t = 1 := fun t ht =>
    Matrix.nonsing_inv_mul (L t) (isUnit_iff_ne_zero.mpr (hL_det_ne t ht))
  refine ⟨z₂, z₁, C₂, C₁, δ, Linv, hz₂, hz₁, hδ, hLinv_an, fun t ht => ?_, ?_, ?_, ?_⟩
  · dsimp only [Linv]
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hd := hL_det t ht
    have hd_ne := hL_det_ne t ht
    field_simp [hd_ne]; linarith
  · rw [← hLE, ← matApp_mul_1d3, hLinv_mul 0 ⟨neg_lt_zero.mpr hδ, hδ⟩]; simp [matApp]
  · rw [← hLY, ← matApp_mul_1d3, hLinv_mul 0 ⟨neg_lt_zero.mpr hδ, hδ⟩]; simp [matApp]
  · have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (-δ) δ) measurableSet_Ioo
    filter_upwards [hae, hmem] with t ⟨E₁_t, E₂_t, χ₁_t, χ₂_t, hb₁, hb₂, hr₁, hr₂, hE, hY⟩ ht
    refine ⟨E₂_t, E₁_t, χ₂_t, χ₁_t, hb₂, hb₁, hr₂, hr₁, ?_, ?_⟩
    · rw [← hE, ← matApp_mul_1d3, hLinv_mul t ht]; simp [matApp]
    · rw [← hY, ← matApp_mul_1d3, hLinv_mul t ht]; simp [matApp]

/-- Transport a `CanonicalStableCurve` forward by 1 step directly (avoiding dependent casts). -/
private def canonicalCurve_stepFwd_crossing {γ : ℝ} (X : LabeledCrossing γ) {z_lift : ℝ × ℝ}
    (hz : radianLiftProj z_lift = X.point.2)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift
      X.E X.Y X.label.multiplier) :
    CanonicalStableCurve X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
      (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val 1 z_lift)
      X.stepFwd.E X.stepFwd.Y X.stepFwd.label.multiplier :=
  let C1 := canonicalCurve_shift_nat (p := X.point) C 1
  have hDF0 : scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val 1 z_lift =
      scheduleDerivMat X.label.scale X.label.schedule X.point := by
    simp only [scheduleLiftDerivIter, mul_one, scheduleLiftIter, Int.ofNat_zero, add_zero]
    unfold scheduleLiftDeriv scheduleDerivMat
    rw [← hz]; simp [radianLiftProj, cosRad]
  { Γ := C1.Γ
    analytic := C1.analytic
    base := C1.base
    vel0 := by simpa [LabeledCrossing.stepFwd, hDF0] using C1.vel0
    transport := C1.transport
    decay := C1.decay
    normalization := by simpa [LabeledCrossing.stepFwd, hDF0] using C1.normalization }

private lemma analyticMatchCrossing_stepFwd_left {γ : ℝ} {X₁ X₂ : LabeledCrossing γ}
    (h : AnalyticMatchCrossing X₁ X₂) : AnalyticMatchCrossing X₁.stepFwd X₂ := by
  obtain ⟨z₁, z₂, C₁, C₂, δ, L, hz₁, hz₂, hδ, hL_an, hL_det, hLE, hLY, hae⟩ := h
  let A := X₁.label.scale; let d := X₁.label.schedule; let a := X₁.label.multiplier
  let C₁_fwd := canonicalCurve_stepFwd_crossing X₁ hz₁ C₁
  have hC₁_fwd_Γ : ∀ t : ℝ, C₁_fwd.Γ 0 t = C₁.Γ 1 t := fun _ => by
    simp [C₁_fwd, canonicalCurve_stepFwd_crossing, canonicalCurve_shift_nat]
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => scheduleLiftDeriv A d X₁.point.1.val (C₁.Γ 0 t)
  let Lnew : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => L t * (M t).adjugate
  have hM_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => M t i j) 0 :=
    analyticAt_scheduleLiftDeriv_comp (C₁.analytic 0 0 (mem_univ 0))
  have hLnew_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => Lnew t i j) 0 :=
    analyticAt_matMul_1d3 hL_an (analyticAt_adjugate_1d3 hM_an)
  have hM_det : ∀ t, (M t).det = 1 := fun t => scheduleLiftDeriv_det_one A d X₁.point.1.val (C₁.Γ 0 t)
  have hM_adj_mul : ∀ t, (M t).adjugate * M t = 1 := fun t => by
    rw [Matrix.adjugate_mul, hM_det t, one_smul]
  have hM0 : M 0 = scheduleDerivMat A d X₁.point := by
    dsimp only [M]; rw [C₁.base]; unfold scheduleLiftDeriv scheduleDerivMat
    rw [← hz₁]; simp [radianLiftProj, cosRad]
  have hz₁_fwd : radianLiftProj (scheduleLiftIter A d X₁.point.1.val 1 z₁) = X₁.stepFwd.point.2 := by
    have h1 := scheduleMap_iter_lift A d X₁.point.1 z₁ 1
    rw [hz₁] at h1
    exact congrArg Prod.snd h1.symm
  refine ⟨scheduleLiftIter A d X₁.point.1.val 1 z₁, z₂, C₁_fwd, C₂, δ, Lnew,
    hz₁_fwd, hz₂, hδ, hLnew_an, fun t ht => ?_, ?_, ?_, ?_⟩
  · dsimp only [Lnew]; rw [Matrix.det_mul, Matrix.det_adjugate, hM_det t, one_pow, mul_one]; exact hL_det t ht
  · dsimp only [Lnew, LabeledCrossing.stepFwd]
    rw [← hM0, ← matApp_mul_1d3, Matrix.mul_assoc, hM_adj_mul 0, Matrix.mul_one]; exact hLE
  · dsimp only [Lnew, LabeledCrossing.stepFwd]
    rw [← hM0, ← matApp_mul_1d3, Matrix.mul_assoc, hM_adj_mul 0, Matrix.mul_one]; exact hLY
  · filter_upwards [hae] with t ⟨E₁_t, E₂_t, χ₁_t, χ₂_t, hb₁, hb₂, hr₁, hr₂, hE, hY⟩
    have hderiv_fwd : deriv (C₁_fwd.Γ 0) t = matApp (M t) (deriv (C₁.Γ 0) t) := by
      have hfun : C₁_fwd.Γ 0 = C₁.Γ 1 := funext hC₁_fwd_Γ
      rw [hfun]
      have h1 := (canonicalCurve_deriv_iter C₁ 1 t).2
      simpa [scheduleLiftDerivIter, scheduleLiftIter, M] using h1
    have hpt_t : (X₁.stepFwd.point.1, radianLiftProj (C₁_fwd.Γ 0 t)) =
        scheduleMap A d (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) := by
      rw [hC₁_fwd_Γ t, show C₁.Γ 1 t = scheduleLift A d X₁.point.1.val (C₁.Γ 0 t) by
        simpa using C₁.transport 0 t]
      exact scheduleLift_proj_eq A d X₁.point.1 (C₁.Γ 0 t)
    have hMt_eq : M t = scheduleDerivMat A d (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) := by
      dsimp only [M]; unfold scheduleLiftDeriv scheduleDerivMat; simp [radianLiftProj, cosRad]
    refine ⟨matApp (M t) E₁_t, E₂_t, χ₁_t, χ₂_t, ?_, hb₂, ?_, hr₂, ?_, ?_⟩
    · rw [hderiv_fwd, det2_matApp, hM_det t, one_mul]; exact hb₁
    · rw [hpt_t, hderiv_fwd, hMt_eq]
      exact isScheduleRegular_scheduleMap hr₁
    · dsimp only [Lnew]; rw [← matApp_mul_1d3, Matrix.mul_assoc, hM_adj_mul t, Matrix.mul_one]; exact hE
    · dsimp only [Lnew]; rw [hderiv_fwd, ← matApp_mul_1d3, Matrix.mul_assoc, hM_adj_mul t, Matrix.mul_one]; exact hY

private lemma analyticMatchCrossing_stepBwd_left {γ : ℝ} {X₁ X₂ : LabeledCrossing γ}
    {χ₁ : ℝ} (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
    (h : AnalyticMatchCrossing X₁ X₂) : AnalyticMatchCrossing X₁.stepBwd X₂ := by
  obtain ⟨z₁, z₂, C₁, C₂, δ, L, hz₁, hz₂, hδ, hL_an, hL_det, hLE, hLY, hae⟩ := h
  let A := X₁.label.scale; let d := X₁.label.schedule; let a := X₁.label.multiplier
  let X₁' := X₁.stepBwd
  have hreg₁' : IsScheduleRegular A d X₁'.point X₁'.E X₁'.Y χ₁ := isScheduleRegular_scheduleInvMap hreg₁
  let z₀' := torusCanonLift X₁'.point.2
  have hz₀' : radianLiftProj z₀' = X₁'.point.2 := radianLiftProj_torusCanonLift X₁'.point.2
  let C₁' := mkCanonicalCurve X₁.label.scale_pos X₁.label.multiplier_ne_zero hz₀' hreg₁' X₁'.bracket_one
  have hstep_back : X₁'.stepFwd = X₁ := stepFwd_stepBwd_crossing X₁
  let C₁'_fwd_raw := canonicalCurve_stepFwd_crossing X₁' hz₀' C₁'
  have hpt_eq : X₁'.stepFwd.point = X₁.point := SmallParameterStandardMap.Rigidity.R23.scheduleMap_scheduleInvMap A d X₁.point
  have hpt1_val : X₁'.stepFwd.point.1.val = X₁.point.1.val := congrArg (fun p => p.1.val) hpt_eq
  have hE_eq : X₁'.stepFwd.E = X₁.E := congrArg LabeledCrossing.E hstep_back
  have hY_eq : X₁'.stepFwd.Y = X₁.Y := congrArg LabeledCrossing.Y hstep_back
  let C₁'_fwd : CanonicalStableCurve A d X₁.point.1.val
      (scheduleLiftIter A d X₁'.point.1.val 1 z₀') X₁.E X₁.Y a :=
    { Γ := C₁'_fwd_raw.Γ
      analytic := C₁'_fwd_raw.analytic
      base := C₁'_fwd_raw.base
      vel0 := by rw [← hY_eq]; exact C₁'_fwd_raw.vel0
      transport := fun i t =>
        (C₁'_fwd_raw.transport i t).trans
          (congrArg (fun k : ℕ => scheduleLift A d ((k : ℤ) + i) (C₁'_fwd_raw.Γ i t)) hpt1_val)
      decay := fun t => by
        obtain ⟨c, hc, K, hK⟩ := C₁'_fwd_raw.decay t
        refine ⟨c, hc, K, fun n => ?_⟩
        have hEq : scheduleLiftIter A d (X₁.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀') =
            scheduleLiftIter A d (X₁'.stepFwd.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀') :=
          congrArg (fun k : ℕ => scheduleLiftIter A d (k : ℤ) n _) hpt1_val.symm
        rw [hEq]; exact hK n
      normalization := fun t => (C₁'_fwd_raw.normalization t).congr fun n => by
        have hEq1 : scheduleLiftIter A d (X₁'.stepFwd.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀') =
            scheduleLiftIter A d (X₁.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀') :=
          congrArg (fun k : ℕ => scheduleLiftIter A d (k : ℤ) n _) hpt1_val
        have hEq2 : scheduleLiftDerivIter A d (X₁'.stepFwd.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀') =
            scheduleLiftDerivIter A d (X₁.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀') :=
          congrArg (fun k : ℕ => scheduleLiftDerivIter A d (k : ℤ) n _) hpt1_val
        change a * det2 (matApp (scheduleLiftDerivIter A d (X₁'.stepFwd.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀')) X₁'.stepFwd.E)
            (C₁'_fwd_raw.Γ n t - scheduleLiftIter A d (X₁'.stepFwd.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀')) =
          a * det2 (matApp (scheduleLiftDerivIter A d (X₁.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀')) X₁.E)
            (C₁'_fwd_raw.Γ n t - scheduleLiftIter A d (X₁.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀'))
        rw [hEq1, hEq2]
        exact congrArg (fun E => a * det2 (matApp (scheduleLiftDerivIter A d (X₁.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀')) E)
          (C₁'_fwd_raw.Γ n t - scheduleLiftIter A d (X₁.point.1.val : ℤ) n (scheduleLiftIter A d X₁'.point.1.val 1 z₀'))) hE_eq }
  have hC₁'_fwd_Γ : ∀ t : ℝ, C₁'_fwd.Γ 0 t = C₁'.Γ 1 t := fun _ => by
    simp [C₁'_fwd, C₁'_fwd_raw, canonicalCurve_stepFwd_crossing, canonicalCurve_shift_nat]
  have hz₁_fwd' : radianLiftProj (scheduleLiftIter A d X₁'.point.1.val 1 z₀') = X₁.point.2 := by
    have h1 := scheduleMap_iter_lift A d X₁'.point.1 z₀' 1
    rw [hz₀'] at h1
    have h2 : (scheduleMap A d)^[1] X₁'.point = X₁.point := hpt_eq
    exact (congrArg Prod.snd h1.symm).trans (congrArg Prod.snd h2)
  obtain ⟨b, _, hYb, hΓ_eq, hproj_eq⟩ :=
    radianLiftProj_canonicalCurve_eq_scale X₁.label.scale_pos X₁.label.multiplier_ne_zero
      hz₁ hreg₁ X₁.bracket_one C₁ X₁.label.multiplier_ne_zero hz₁_fwd' hreg₁ X₁.bracket_one C₁'_fwd
  have hb1 : b = 1 := by
    have hY_ne : X₁.Y ≠ 0 := fun h0 => by have := X₁.bracket_one; rw [h0] at this; simp [det2] at this
    have h1 : (b - 1) • X₁.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  have hproj_same : ∀ t, radianLiftProj (C₁'.Γ 1 t) = radianLiftProj (C₁.Γ 0 t) := fun t => by
    rw [← hC₁'_fwd_Γ t, hproj_eq t, one_mul]
  have hderiv_same : ∀ t, deriv (C₁'.Γ 1) t = deriv (C₁.Γ 0) t := fun t => by
    have hfun : C₁'.Γ 1 = fun s => scheduleLiftIter A d X₁'.point.1.val 1 z₀' + (C₁.Γ 0 s - z₁) := funext fun s => by
      rw [← hC₁'_fwd_Γ s, hΓ_eq s, one_mul]
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (C₁.Γ 0) t := (C₁.analytic 0 t (mem_univ t)).differentiableAt
    have hd := (hasDerivAt_const t (scheduleLiftIter A d X₁'.point.1.val 1 z₀')).add (hdiff.hasDerivAt.sub_const z₁)
    rw [zero_add] at hd; exact hd.deriv
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => scheduleLiftDeriv A d X₁'.point.1.val (C₁'.Γ 0 t)
  let Lnew : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => L t * M t
  have hM_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => M t i j) 0 :=
    analyticAt_scheduleLiftDeriv_comp (C₁'.analytic 0 0 (mem_univ 0))
  have hLnew_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => Lnew t i j) 0 :=
    analyticAt_matMul_1d3 hL_an hM_an
  have hM_det : ∀ t, (M t).det = 1 := fun t => scheduleLiftDeriv_det_one A d X₁'.point.1.val (C₁'.Γ 0 t)
  have hM0 : M 0 = scheduleDerivMat A d X₁'.point := by
    dsimp only [M]; rw [C₁'.base]; unfold scheduleLiftDeriv scheduleDerivMat
    rw [← hz₀']; simp [radianLiftProj, cosRad]
  refine ⟨z₀', z₂, C₁', C₂, δ, Lnew, hz₀', hz₂, hδ, hLnew_an, fun t ht => ?_, ?_, ?_, ?_⟩
  · dsimp only [Lnew]; rw [Matrix.det_mul, hM_det t, mul_one]; exact hL_det t ht
  · dsimp only [Lnew]; rw [matApp_mul_1d3, hM0]; change matApp (L 0) X₁'.stepFwd.E = X₂.E; rw [hE_eq]; exact hLE
  · dsimp only [Lnew]; rw [matApp_mul_1d3, hM0]; change matApp (L 0) X₁'.stepFwd.Y = X₂.Y; rw [hY_eq]; exact hLY
  · filter_upwards [hae] with t ⟨E₁_t, E₂_t, χ₁_t, χ₂_t, hb₁, hb₂, hr₁, hr₂, hE, hY⟩
    have hderiv_1 : deriv (C₁.Γ 0) t = matApp (M t) (deriv (C₁'.Γ 0) t) := by
      rw [← hderiv_same t]
      have h1 := (canonicalCurve_deriv_iter C₁' 1 t).2
      change deriv (C₁'.Γ 1) t = matApp (scheduleLiftDerivIter A d X₁'.point.1.val 1 (C₁'.Γ 0 t)) (deriv (C₁'.Γ 0) t) at h1
      simpa [scheduleLiftDerivIter, scheduleLiftIter, M] using h1
    have hpt_fwd_t : (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) =
        scheduleMap A d (X₁'.point.1, radianLiftProj (C₁'.Γ 0 t)) := by
      have h1 := scheduleLift_proj_eq A d X₁'.point.1 (C₁'.Γ 0 t)
      have hi_eq : (⟨(X₁'.point.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period) = X₁.point.1 :=
        congrArg Prod.fst hpt_eq
      have htr0 : C₁'.Γ 1 t = scheduleLift A d X₁'.point.1.val (C₁'.Γ 0 t) := by
        have h0 := C₁'.transport 0 t
        change C₁'.Γ (0 + 1) t = scheduleLift A d (X₁'.point.1.val + 0) (C₁'.Γ 0 t) at h0
        simpa using h0
      rw [← hproj_same t, htr0, ← hi_eq]
      exact h1
    have hpt_inv_t : scheduleInvMap A d (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) =
        (X₁'.point.1, radianLiftProj (C₁'.Γ 0 t)) := by
      rw [hpt_fwd_t]; exact SmallParameterStandardMap.Rigidity.R23.scheduleInvMap_scheduleMap A d _
    have hM_adj_eq : (M t).adjugate = scheduleInvDerivMat A d (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) := by
      let p₁' : Fin d.period × RadianTorus := (X₁'.point.1, radianLiftProj (C₁'.Γ 0 t))
      have hp₁' : scheduleInvMap A d (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) = p₁' := hpt_inv_t
      unfold scheduleInvDerivMat
      rw [hp₁', Matrix.inv_def, scheduleDerivMat_det, Ring.inverse_one, one_smul]
      apply congrArg Matrix.adjugate
      ext r c; fin_cases r <;> fin_cases c <;> simp [M, p₁', scheduleLiftDeriv, scheduleDerivMat, radianLiftProj, cosRad]
    have hM_mul_adj : M t * (M t).adjugate = 1 := by rw [Matrix.mul_adjugate, hM_det t, one_smul]
    have hM_adj_mul : (M t).adjugate * M t = 1 := by rw [Matrix.adjugate_mul, hM_det t, one_smul]
    have hM_adj_det : (M t).adjugate.det = 1 := by rw [Matrix.det_adjugate, hM_det t, one_pow]
    refine ⟨matApp (M t).adjugate E₁_t, E₂_t, χ₁_t, χ₂_t, ?_, hb₂, ?_, hr₂, ?_, ?_⟩
    · have hY_inv : deriv (C₁'.Γ 0) t = matApp (M t).adjugate (deriv (C₁.Γ 0) t) := by
        rw [hderiv_1, ← matApp_mul_1d3, hM_adj_mul]; simp [matApp]
      rw [hY_inv, det2_matApp, hM_adj_det, one_mul]; exact hb₁
    · have hY_inv : deriv (C₁'.Γ 0) t =
          matApp (scheduleInvDerivMat A d (X₁.point.1, radianLiftProj (C₁.Γ 0 t))) (deriv (C₁.Γ 0) t) := by
        rw [← hM_adj_eq, hderiv_1, ← matApp_mul_1d3, hM_adj_mul]; simp [matApp]
      rw [hM_adj_eq, hY_inv, ← hpt_inv_t]
      exact isScheduleRegular_scheduleInvMap hr₁
    · dsimp only [Lnew]; rw [← matApp_mul_1d3, Matrix.mul_assoc, hM_mul_adj, Matrix.mul_one]; exact hE
    · dsimp only [Lnew]; rw [matApp_mul_1d3, ← hderiv_1]; exact hY

lemma isScheduleRegular_shiftDate {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (n : ℤ) :
    IsScheduleRegular (X.shiftDate n).label.scale (X.shiftDate n).label.schedule
      (X.shiftDate n).point (X.shiftDate n).E (X.shiftDate n).Y χ := by
  cases n with
  | ofNat m =>
    induction m with
    | zero => exact hreg
    | succ m ih =>
      have hiter : X.shiftDate (Int.ofNat (m + 1)) = (X.shiftDate (Int.ofNat m)).stepFwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepFwd m X
      rw [hiter]
      exact isScheduleRegular_scheduleMap ih
  | negSucc m =>
    induction m with
    | zero => exact isScheduleRegular_scheduleInvMap hreg
    | succ m ih =>
      have hiter : X.shiftDate (Int.negSucc (m + 1)) = (X.shiftDate (Int.negSucc m)).stepBwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepBwd (m + 1) X
      rw [hiter]
      exact isScheduleRegular_scheduleInvMap ih

lemma analyticMatchCrossing_shiftDate {γ : ℝ} {X₁ X₂ : LabeledCrossing γ} {χ₁ χ₂ : ℝ}
    (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
    (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂)
    (h : AnalyticMatchCrossing X₁ X₂) (n₁ n₂ : ℤ) :
    AnalyticMatchCrossing (X₁.shiftDate n₁) (X₂.shiftDate n₂) := by
  have hleft : ∀ (Y₁ Y₂ : LabeledCrossing γ) (χ : ℝ),
      IsScheduleRegular Y₁.label.scale Y₁.label.schedule Y₁.point Y₁.E Y₁.Y χ →
      AnalyticMatchCrossing Y₁ Y₂ → ∀ n : ℤ, AnalyticMatchCrossing (Y₁.shiftDate n) Y₂ := fun Y₁ Y₂ χ hr hm n => by
    cases n with
    | ofNat m =>
      induction m with
      | zero => exact hm
      | succ m ih =>
        have hiter : Y₁.shiftDate (Int.ofNat (m + 1)) = (Y₁.shiftDate (Int.ofNat m)).stepFwd :=
          Function.iterate_succ_apply' LabeledCrossing.stepFwd m Y₁
        rw [hiter]
        exact analyticMatchCrossing_stepFwd_left ih
    | negSucc m =>
      induction m with
      | zero => exact analyticMatchCrossing_stepBwd_left hr hm
      | succ m ih =>
        have hr_m := isScheduleRegular_shiftDate hr (Int.negSucc m)
        have hiter : Y₁.shiftDate (Int.negSucc (m + 1)) = (Y₁.shiftDate (Int.negSucc m)).stepBwd :=
          Function.iterate_succ_apply' LabeledCrossing.stepBwd (m + 1) Y₁
        rw [hiter]
        exact analyticMatchCrossing_stepBwd_left hr_m ih
  have h1 := hleft X₁ X₂ χ₁ hreg₁ h n₁
  exact analyticMatchCrossing_symm (hleft X₂ (X₁.shiftDate n₁) χ₂ hreg₂ (analyticMatchCrossing_symm h1) n₂)

/-! ### 2. Equivalence between `AnalyticMatchCrossing` and `HasAnalyticShearMatch` -/

private def orthComp (a : ℝ) (Y : ℝ × ℝ) : ℝ × ℝ :=
  (a * normSq2 Y)⁻¹ • (Y.2, -Y.1)

private lemma normSq2_ne_zero_of_ne_zero {Y : ℝ × ℝ} (hY : Y ≠ 0) : normSq2 Y ≠ 0 := by
  intro h0; apply hY; ext
  · have : Y.1 ^ 2 ≤ 0 := by unfold normSq2 at h0; nlinarith [sq_nonneg Y.2]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg Y.1))
  · have : Y.2 ^ 2 ≤ 0 := by unfold normSq2 at h0; nlinarith [sq_nonneg Y.1]
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg Y.2))

private lemma orthComp_bracket {a : ℝ} (ha : a ≠ 0) {Y : ℝ × ℝ} (hY : Y ≠ 0) :
    a * det2 (orthComp a Y) Y = 1 := by
  have hns : normSq2 Y ≠ 0 := normSq2_ne_zero_of_ne_zero hY
  unfold normSq2 at hns
  unfold orthComp det2 normSq2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [ha, hns]; ring

private lemma vec_eq_orthComp_add_shear {a : ℝ} (ha : a ≠ 0) {E Y : ℝ × ℝ} (hbr : a * det2 E Y = 1) :
    E = orthComp a Y + ((E.1 * Y.1 + E.2 * Y.2) / normSq2 Y) • Y := by
  have hY : Y ≠ 0 := fun h0 => by rw [h0] at hbr; simp [det2] at hbr
  have hns : normSq2 Y ≠ 0 := normSq2_ne_zero_of_ne_zero hY
  unfold normSq2 at hns
  unfold det2 at hbr
  apply Prod.ext
  · unfold orthComp normSq2
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [ha, hns]
    linear_combination Y.2 * hbr
  · unfold orthComp normSq2
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [ha, hns]
    linear_combination -Y.1 * hbr

private lemma orthShear_eq_of_regular {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {z_lift : ℝ × ℝ} (hz : radianLiftProj z_lift = X.point.2)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift
      X.E X.Y X.label.multiplier)
    {t : ℝ} {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : X.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1)
    (hreg_t : IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t) :
    orthShear γ X.encode t =
      (E_t.1 * (deriv (C.Γ 0) t).1 + E_t.2 * (deriv (C.Γ 0) t).2) / normSq2 (deriv (C.Γ 0) t) := by
  let L := X.label
  let z₀ := torusCanonLift X.point.2
  have hz₀ : radianLiftProj z₀ = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  let D := mkRegularOrbitData L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  let C₀ := mkCanonicalCurve L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  obtain ⟨b, _, hYb, hΓ_eq, hproj_eq⟩ :=
    radianLiftProj_canonicalCurve_eq_scale L.scale_pos L.multiplier_ne_zero hz hreg X.bracket_one C
      L.multiplier_ne_zero hz₀ hreg X.bracket_one C₀
  have hb1 : b = 1 := by
    have hY_ne : X.Y ≠ 0 := fun h0 => by have := X.bracket_one; rw [h0] at this; simp [det2] at this
    have h1 : (b - 1) • X.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  have hproj_t : radianLiftProj (D.Γ 0 t) = radianLiftProj (C.Γ 0 t) := by
    have h := hproj_eq t; rw [one_mul] at h; exact h
  have hvel_t : deriv (D.Γ 0) t = deriv (C.Γ 0) t := by
    have hfun : D.Γ 0 = fun s => z₀ + (C.Γ 0 s - z_lift) := funext fun s => by
      have h := hΓ_eq s; rw [one_mul] at h; exact h
    rw [hfun]
    have hd := (hasDerivAt_const t z₀).add ((C.analytic 0 t (mem_univ t)).differentiableAt.hasDerivAt.sub_const z_lift)
    rw [zero_add] at hd; exact hd.deriv
  have hAt : stableShiftRawAt L.schedule L.scale L.multiplier X.point.1 X.point.2 X.Y t =
      (L.schedule.isAlternating, L.scale, L.multiplier, X.point.1.val,
        radianLiftProj (C.Γ 0 t), E_t, deriv (C.Γ 0) t) := by
    have hE_lim : expandVecLim L.scale L.schedule L.multiplier (X.point.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t) =
        E_t := expandVecLim_eq_of_regular hreg_t hbr_t
    have hcurv : curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = D.Γ 0 t :=
      curve0Raw_eq_Γ D t
    have hvel : vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = deriv (D.Γ 0) t :=
      vel0Raw_eq_deriv_Γ D t
    unfold stableShiftRawAt; dsimp only
    rw [hcurv, hvel, hproj_t, hvel_t, hE_lim]
  have hraw : stableShiftRaw γ t X.encode =
      (L.schedule.isAlternating, L.scale, L.multiplier, X.point.1.val,
        radianLiftProj (C.Γ 0 t), E_t, deriv (C.Γ 0) t) := by
    rw [← hAt]
    unfold stableShiftRaw LabeledCrossing.encode
    cases X with | mk L' pt E' Y' hbr' =>
    rcases L'.valid_schedule with hs | hs <;> cases L' <;> dsimp only [L] at hs ⊢ <;> subst hs
    · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
    · simp only [SineSchedule.isAlternating, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
  unfold orthShear; rw [hraw]

lemma exists_shiftDate_eq_codeToFund {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    ∃ n : ℤ, codeToFund γ X.encode = (X.shiftDate n).encode := by
  have hreg_set : (crossingToCoord X).1.1 ∈ scheduleRegSet X.label.scale X.label.schedule :=
    ⟨X.E, X.Y, χ, hreg⟩
  have henc : coordToCode X.label (crossingToCoord X) = X.encode := by
    obtain ⟨hY, hE⟩ := coordY_coordE_of_crossingToCoord X hreg
    unfold coordToCode LabeledCrossing.encode
    change (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier,
      X.point.1.val, X.point.2, coordE _ _ _ (crossingToCoord X), coordY _ _ (crossingToCoord X)) = _
    rw [hE, hY]
  refine ⟨fundDomDate X.label (crossingToCoord X), ?_⟩
  rw [← henc, codeToFund_coordToCode X.label hreg_set]
  unfold toFundDom
  rw [← codeShift_coordToCode X.label hreg_set, henc, codeShift_encode]

private lemma analyticAt_orthComp_comp {a : ℝ} (ha : a ≠ 0) {g : ℝ → ℝ × ℝ}
    (hg : AnalyticAt ℝ g 0) (hg0 : g 0 ≠ 0) :
    AnalyticAt ℝ (fun t => (orthComp a (g t)).1) 0 ∧
    AnalyticAt ℝ (fun t => (orthComp a (g t)).2) 0 := by
  have hg1 : AnalyticAt ℝ (fun t => (g t).1) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (g 0) |>.comp hg
  have hg2 : AnalyticAt ℝ (fun t => (g t).2) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (g 0) |>.comp hg
  have hns_an : AnalyticAt ℝ (fun t => a * normSq2 (g t)) 0 := by
    have heq : (fun t => a * normSq2 (g t)) = fun t => a * ((g t).1 ^ 2 + (g t).2 ^ 2) := rfl
    rw [heq]
    exact analyticAt_const.mul ((hg1.pow 2).add (hg2.pow 2))
  have hns0 : a * normSq2 (g 0) ≠ 0 := mul_ne_zero ha (normSq2_ne_zero_of_ne_zero hg0)
  exact ⟨(hns_an.inv hns0).mul hg2, (hns_an.inv hns0).mul hg1.neg⟩

theorem hasAnalyticShearMatch_of_analyticMatchCrossing_fund {γ : ℝ} {X₁ X₂ : LabeledCrossing γ}
    {χ₁ χ₂ : ℝ}
    (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
    (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂)
    (h : AnalyticMatchCrossing X₁ X₂) :
    HasAnalyticShearMatch γ (codeToFund γ X₁.encode, codeToFund γ X₂.encode) := by
  obtain ⟨n₁, hn₁⟩ := exists_shiftDate_eq_codeToFund X₁ hreg₁
  obtain ⟨n₂, hn₂⟩ := exists_shiftDate_eq_codeToFund X₂ hreg₂
  rw [hn₁, hn₂]
  set Y₁ := X₁.shiftDate n₁
  set Y₂ := X₂.shiftDate n₂
  have hr₁ : IsScheduleRegular Y₁.label.scale Y₁.label.schedule Y₁.point Y₁.E Y₁.Y χ₁ :=
    isScheduleRegular_shiftDate hreg₁ n₁
  have hr₂ : IsScheduleRegular Y₂.label.scale Y₂.label.schedule Y₂.point Y₂.E Y₂.Y χ₂ :=
    isScheduleRegular_shiftDate hreg₂ n₂
  have hm := analyticMatchCrossing_shiftDate hreg₁ hreg₂ h n₁ n₂
  obtain ⟨z₁, z₂, C₁, C₂, δ, L, hz₁, hz₂, hδ, hL_an, hL_det, hLE, hLY, hae⟩ := hm
  let a₁ := Y₁.label.multiplier; let a₂ := Y₂.label.multiplier
  have ha₁ : a₁ ≠ 0 := Y₁.label.multiplier_ne_zero
  have ha₂ : a₂ ≠ 0 := Y₂.label.multiplier_ne_zero
  let D₁ : ℝ → ℝ × ℝ := fun t => orthComp a₁ (deriv (C₁.Γ 0) t)
  let D₂ : ℝ → ℝ × ℝ := fun t => orthComp a₂ (deriv (C₂.Γ 0) t)
  let β : ℝ → ℝ := fun t => a₂ * det2 (D₂ t) (matApp (L t) (D₁ t))
  have hY₁_an : AnalyticAt ℝ (deriv (C₁.Γ 0)) 0 := (C₁.analytic 0 0 (mem_univ 0)).deriv
  have hY₂_an : AnalyticAt ℝ (deriv (C₂.Γ 0)) 0 := (C₂.analytic 0 0 (mem_univ 0)).deriv
  have hY₁_0 : deriv (C₁.Γ 0) 0 ≠ 0 := by
    rw [C₁.vel0]; intro h0; have := Y₁.bracket_one; rw [h0] at this; simp [det2] at this
  have hY₂_0 : deriv (C₂.Γ 0) 0 ≠ 0 := by
    rw [C₂.vel0]; intro h0; have := Y₂.bracket_one; rw [h0] at this; simp [det2] at this
  obtain ⟨hD₁1, hD₁2⟩ := analyticAt_orthComp_comp ha₁ hY₁_an hY₁_0
  obtain ⟨hD₂1, hD₂2⟩ := analyticAt_orthComp_comp ha₂ hY₂_an hY₂_0
  have hLD₁1 : AnalyticAt ℝ (fun t => (matApp (L t) (D₁ t)).1) 0 :=
    ((hL_an 0 0).mul hD₁1).add ((hL_an 0 1).mul hD₁2)
  have hLD₁2 : AnalyticAt ℝ (fun t => (matApp (L t) (D₁ t)).2) 0 :=
    ((hL_an 1 0).mul hD₁1).add ((hL_an 1 1).mul hD₁2)
  have hβ_an : AnalyticAt ℝ β 0 :=
    analyticAt_const.mul ((hD₂1.mul hLD₁2).sub (hD₂2.mul hLD₁1))
  have halg : ∀ (t : ℝ) (E₁ E₂ : ℝ × ℝ),
      a₁ * det2 E₁ (deriv (C₁.Γ 0) t) = 1 →
      a₂ * det2 E₂ (deriv (C₂.Γ 0) t) = 1 →
      matApp (L t) E₁ = E₂ →
      matApp (L t) (deriv (C₁.Γ 0) t) = deriv (C₂.Γ 0) t →
      (E₂.1 * (deriv (C₂.Γ 0) t).1 + E₂.2 * (deriv (C₂.Γ 0) t).2) / normSq2 (deriv (C₂.Γ 0) t) -
      (E₁.1 * (deriv (C₁.Γ 0) t).1 + E₁.2 * (deriv (C₁.Γ 0) t).2) / normSq2 (deriv (C₁.Γ 0) t) = β t := by
    intro t E₁ E₂ hb₁ hb₂ hEqE hEqY
    have hY₂_ne : deriv (C₂.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hb₂; simp [det2] at hb₂
    set c₁ := (E₁.1 * (deriv (C₁.Γ 0) t).1 + E₁.2 * (deriv (C₁.Γ 0) t).2) / normSq2 (deriv (C₁.Γ 0) t)
    set c₂ := (E₂.1 * (deriv (C₂.Γ 0) t).1 + E₂.2 * (deriv (C₂.Γ 0) t).2) / normSq2 (deriv (C₂.Γ 0) t)
    have hE₁_dec := vec_eq_orthComp_add_shear ha₁ hb₁
    have hE₂_dec := vec_eq_orthComp_add_shear ha₂ hb₂
    have hD₂_br := orthComp_bracket ha₂ hY₂_ne
    have hE₂_calc : E₂ = matApp (L t) (D₁ t) + c₁ • deriv (C₂.Γ 0) t := by
      rw [← hEqE, hE₁_dec]
      have hlin : matApp (L t) (D₁ t + c₁ • deriv (C₁.Γ 0) t) =
          matApp (L t) (D₁ t) + c₁ • matApp (L t) (deriv (C₁.Γ 0) t) := by
        ext <;> simp [matApp] <;> ring
      rw [hlin, hEqY]
    have h1 : a₂ * det2 (D₂ t) E₂ = c₂ := by
      rw [hE₂_dec]
      have hdet_add : det2 (D₂ t) (D₂ t + c₂ • deriv (C₂.Γ 0) t) = c₂ * det2 (D₂ t) (deriv (C₂.Γ 0) t) := by
        unfold det2; simp; ring
      rw [hdet_add, show a₂ * (c₂ * det2 (D₂ t) (deriv (C₂.Γ 0) t)) = c₂ * (a₂ * det2 (D₂ t) (deriv (C₂.Γ 0) t)) by ring,
        hD₂_br, mul_one]
    have h2 : a₂ * det2 (D₂ t) E₂ = β t + c₁ := by
      rw [hE₂_calc]
      have hdet_add : det2 (D₂ t) (matApp (L t) (D₁ t) + c₁ • deriv (C₂.Γ 0) t) =
          det2 (D₂ t) (matApp (L t) (D₁ t)) + c₁ * det2 (D₂ t) (deriv (C₂.Γ 0) t) := by
        unfold det2; simp; ring
      rw [hdet_add, mul_add]
      dsimp only [β]
      rw [show a₂ * (c₁ * det2 (D₂ t) (deriv (C₂.Γ 0) t)) = c₁ * (a₂ * det2 (D₂ t) (deriv (C₂.Γ 0) t)) by ring,
        hD₂_br, mul_one]
    linarith
  refine hasAnalyticShearMatch_of_ae_eq_analyticAt hδ hβ_an ?_ ?_
  · unfold orthShearDiff
    have hsh1 := orthShear_eq_of_regular Y₁ hr₁ hz₁ C₁ (t := 0) (by rw [C₁.vel0]; exact Y₁.bracket_one)
      (by rw [C₁.base, hz₁, C₁.vel0]; exact hr₁)
    have hsh2 := orthShear_eq_of_regular Y₂ hr₂ hz₂ C₂ (t := 0) (by rw [C₂.vel0]; exact Y₂.bracket_one)
      (by rw [C₂.base, hz₂, C₂.vel0]; exact hr₂)
    rw [hsh1, hsh2]
    exact halg 0 Y₁.E Y₂.E (by rw [C₁.vel0]; exact Y₁.bracket_one) (by rw [C₂.vel0]; exact Y₂.bracket_one)
      hLE (by rw [C₁.vel0, C₂.vel0]; exact hLY)
  · filter_upwards [hae] with t ⟨E₁_t, E₂_t, χ₁_t, χ₂_t, hb₁, hb₂, hr₁_t, hr₂_t, hE, hY⟩
    unfold orthShearDiff
    rw [orthShear_eq_of_regular Y₁ hr₁ hz₁ C₁ hb₁ hr₁_t,
      orthShear_eq_of_regular Y₂ hr₂ hz₂ C₂ hb₂ hr₂_t]
    exact halg t E₁_t E₂_t hb₁ hb₂ hE hY

theorem analyticMatchCrossing_of_hasAnalyticShearMatch {γ : ℝ} {X₁ X₂ : LabeledCrossing γ}
    {χ₁ χ₂ : ℝ}
    (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
    (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂)
    (hsh : HasAnalyticShearMatch γ (X₁.encode, X₂.encode))
    (hreg_curve : ∀ᵐ t ∂(volume : Measure ℝ),
      let C₁ := mkCanonicalCurve X₁.label.scale_pos X₁.label.multiplier_ne_zero (radianLiftProj_torusCanonLift X₁.point.2) hreg₁ X₁.bracket_one
      let C₂ := mkCanonicalCurve X₂.label.scale_pos X₂.label.multiplier_ne_zero (radianLiftProj_torusCanonLift X₂.point.2) hreg₂ X₂.bracket_one
      ∃ (E₁_t E₂_t : ℝ × ℝ) (χ₁_t χ₂_t : ℝ),
        X₁.label.multiplier * det2 E₁_t (deriv (C₁.Γ 0) t) = 1 ∧
        X₂.label.multiplier * det2 E₂_t (deriv (C₂.Γ 0) t) = 1 ∧
        IsScheduleRegular X₁.label.scale X₁.label.schedule (X₁.point.1, radianLiftProj (C₁.Γ 0 t)) E₁_t (deriv (C₁.Γ 0) t) χ₁_t ∧
        IsScheduleRegular X₂.label.scale X₂.label.schedule (X₂.point.1, radianLiftProj (C₂.Γ 0 t)) E₂_t (deriv (C₂.Γ 0) t) χ₂_t) :
    AnalyticMatchCrossing X₁ X₂ := by
  obtain ⟨β, δ₀, hδ₀, hβ_an, hβ0, hβ_ae⟩ := analyticAt_of_hasAnalyticShearMatch hsh
  set a₁ := X₁.label.multiplier; set a₂ := X₂.label.multiplier
  have ha₁ : a₁ ≠ 0 := X₁.label.multiplier_ne_zero
  have ha₂ : a₂ ≠ 0 := X₂.label.multiplier_ne_zero
  set z₀₁ := torusCanonLift X₁.point.2
  set z₀₂ := torusCanonLift X₂.point.2
  have hz₀₁ : radianLiftProj z₀₁ = X₁.point.2 := radianLiftProj_torusCanonLift X₁.point.2
  have hz₀₂ : radianLiftProj z₀₂ = X₂.point.2 := radianLiftProj_torusCanonLift X₂.point.2
  let C₁ := mkCanonicalCurve X₁.label.scale_pos ha₁ hz₀₁ hreg₁ X₁.bracket_one
  let C₂ := mkCanonicalCurve X₂.label.scale_pos ha₂ hz₀₂ hreg₂ X₂.bracket_one
  have hY₁_an : AnalyticAt ℝ (deriv (C₁.Γ 0)) 0 := (C₁.analytic 0 0 (mem_univ 0)).deriv
  have hY₂_an : AnalyticAt ℝ (deriv (C₂.Γ 0)) 0 := (C₂.analytic 0 0 (mem_univ 0)).deriv
  have hY₁_0 : deriv (C₁.Γ 0) 0 ≠ 0 := by
    rw [C₁.vel0]; intro h0; have := X₁.bracket_one; rw [h0] at this; simp [det2] at this
  have hY₂_0 : deriv (C₂.Γ 0) 0 ≠ 0 := by
    rw [C₂.vel0]; intro h0; have := X₂.bracket_one; rw [h0] at this; simp [det2] at this
  have hne₁_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (C₁.Γ 0) t ≠ 0 := hY₁_an.continuousAt.eventually_ne hY₁_0
  have hne₂_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (C₂.Γ 0) t ≠ 0 := hY₂_an.continuousAt.eventually_ne hY₂_0
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp (hne₁_ev.and hne₂_ev)
  set δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  let D₁ : ℝ → ℝ × ℝ := fun t => orthComp a₁ (deriv (C₁.Γ 0) t)
  let D₂ : ℝ → ℝ × ℝ := fun t => orthComp a₂ (deriv (C₂.Γ 0) t)
  let matCols : (ℝ × ℝ) → (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun u v => !![u.1, v.1; u.2, v.2]
  let L : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
    a₁ • (matCols (D₂ t + β t • deriv (C₂.Γ 0) t) (deriv (C₂.Γ 0) t) * (matCols (D₁ t) (deriv (C₁.Γ 0) t)).adjugate)
  obtain ⟨hD₁1, hD₁2⟩ := analyticAt_orthComp_comp ha₁ hY₁_an hY₁_0
  obtain ⟨hD₂1, hD₂2⟩ := analyticAt_orthComp_comp ha₂ hY₂_an hY₂_0
  have hY₁1 : AnalyticAt ℝ (fun t => (deriv (C₁.Γ 0) t).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hY₁_an
  have hY₁2 : AnalyticAt ℝ (fun t => (deriv (C₁.Γ 0) t).2) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hY₁_an
  have hY₂1 : AnalyticAt ℝ (fun t => (deriv (C₂.Γ 0) t).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hY₂_an
  have hY₂2 : AnalyticAt ℝ (fun t => (deriv (C₂.Γ 0) t).2) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hY₂_an
  have hM2_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => matCols (D₂ t + β t • deriv (C₂.Γ 0) t) (deriv (C₂.Γ 0) t) i j) 0 :=
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp only [matCols, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      · exact hD₂1.add (hβ_an.mul hY₂1)
      · exact hY₂1
      · exact hD₂2.add (hβ_an.mul hY₂2)
      · exact hY₂2
  have hM1_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => matCols (D₁ t) (deriv (C₁.Γ 0) t) i j) 0 :=
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp only [matCols, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      · exact hD₁1
      · exact hY₁1
      · exact hD₁2
      · exact hY₁2
  have hL_an : ∀ i j : Fin 2, AnalyticAt ℝ (fun t => L t i j) 0 := fun i j =>
    analyticAt_const.mul (analyticAt_matMul_1d3 hM2_an (analyticAt_adjugate_1d3 hM1_an) i j)
  have hL_act : ∀ t ∈ Ioo (-δ) δ,
      a₂ * (L t).det = a₁ ∧
      matApp (L t) (D₁ t) = D₂ t + β t • deriv (C₂.Γ 0) t ∧
      matApp (L t) (deriv (C₁.Γ 0) t) = deriv (C₂.Γ 0) t := fun t ht => by
    have hdist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le (abs_lt.mpr ht) (min_le_right _ _)
    obtain ⟨hY₁_ne, hY₂_ne⟩ := hball hdist
    have hbr₁ : a₁ * det2 (D₁ t) (deriv (C₁.Γ 0) t) = 1 := orthComp_bracket ha₁ hY₁_ne
    have hbr₂ : a₂ * det2 (D₂ t) (deriv (C₂.Γ 0) t) = 1 := orthComp_bracket ha₂ hY₂_ne
    have hdet1 : (matCols (D₁ t) (deriv (C₁.Γ 0) t)).det = det2 (D₁ t) (deriv (C₁.Γ 0) t) := by
      simp [matCols, Matrix.det_fin_two, det2]; ring
    have hdet2 : (matCols (D₂ t + β t • deriv (C₂.Γ 0) t) (deriv (C₂.Γ 0) t)).det = det2 (D₂ t) (deriv (C₂.Γ 0) t) := by
      simp [matCols, Matrix.det_fin_two, det2]; ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [L]
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_adjugate, hdet1, hdet2]
      calc a₂ * (a₁ ^ 2 * (det2 (D₂ t) (deriv (C₂.Γ 0) t) * det2 (D₁ t) (deriv (C₁.Γ 0) t) ^ 1))
          = (a₂ * det2 (D₂ t) (deriv (C₂.Γ 0) t)) * (a₁ * det2 (D₁ t) (deriv (C₁.Γ 0) t)) * a₁ := by ring
        _ = a₁ := by rw [hbr₂, hbr₁]; ring
    · have h1 : matApp (a₁ • (matCols (D₁ t) (deriv (C₁.Γ 0) t)).adjugate) (D₁ t) = (1, 0) := by
        unfold det2 at hbr₁
        apply Prod.ext <;>
          (simp [matApp, matCols, Matrix.adjugate_fin_two]; first | linear_combination hbr₁ | ring)
      have h2 : matApp (matCols (D₂ t + β t • deriv (C₂.Γ 0) t) (deriv (C₂.Γ 0) t)) (1, 0) =
          D₂ t + β t • deriv (C₂.Γ 0) t := by ext <;> simp [matApp, matCols]
      have hL_eq : L t = matCols (D₂ t + β t • deriv (C₂.Γ 0) t) (deriv (C₂.Γ 0) t) *
          (a₁ • (matCols (D₁ t) (deriv (C₁.Γ 0) t)).adjugate) := by
        dsimp only [L]; rw [Matrix.mul_smul]
      rw [hL_eq, matApp_mul_1d3, h1, h2]
    · have h1 : matApp (a₁ • (matCols (D₁ t) (deriv (C₁.Γ 0) t)).adjugate) (deriv (C₁.Γ 0) t) = (0, 1) := by
        unfold det2 at hbr₁
        apply Prod.ext <;>
          (simp [matApp, matCols, Matrix.adjugate_fin_two]; first | linear_combination hbr₁ | ring)
      have h2 : matApp (matCols (D₂ t + β t • deriv (C₂.Γ 0) t) (deriv (C₂.Γ 0) t)) (0, 1) =
          deriv (C₂.Γ 0) t := by ext <;> simp [matApp, matCols]
      have hL_eq : L t = matCols (D₂ t + β t • deriv (C₂.Γ 0) t) (deriv (C₂.Γ 0) t) *
          (a₁ • (matCols (D₁ t) (deriv (C₁.Γ 0) t)).adjugate) := by
        dsimp only [L]; rw [Matrix.mul_smul]
      rw [hL_eq, matApp_mul_1d3, h1, h2]
  have hE_from_act : ∀ (t : ℝ) (E₁ E₂ : ℝ × ℝ), t ∈ Ioo (-δ) δ →
      a₁ * det2 E₁ (deriv (C₁.Γ 0) t) = 1 → a₂ * det2 E₂ (deriv (C₂.Γ 0) t) = 1 →
      (E₂.1 * (deriv (C₂.Γ 0) t).1 + E₂.2 * (deriv (C₂.Γ 0) t).2) / normSq2 (deriv (C₂.Γ 0) t) -
      (E₁.1 * (deriv (C₁.Γ 0) t).1 + E₁.2 * (deriv (C₁.Γ 0) t).2) / normSq2 (deriv (C₁.Γ 0) t) = β t →
      matApp (L t) E₁ = E₂ := fun t E₁ E₂ ht hb₁ hb₂ hdiff => by
    obtain ⟨_, hLD, hLY⟩ := hL_act t ht
    set c₁ := (E₁.1 * (deriv (C₁.Γ 0) t).1 + E₁.2 * (deriv (C₁.Γ 0) t).2) / normSq2 (deriv (C₁.Γ 0) t)
    set c₂ := (E₂.1 * (deriv (C₂.Γ 0) t).1 + E₂.2 * (deriv (C₂.Γ 0) t).2) / normSq2 (deriv (C₂.Γ 0) t)
    rw [vec_eq_orthComp_add_shear ha₁ hb₁, vec_eq_orthComp_add_shear ha₂ hb₂]
    have hlin : matApp (L t) (D₁ t + c₁ • deriv (C₁.Γ 0) t) =
        matApp (L t) (D₁ t) + c₁ • matApp (L t) (deriv (C₁.Γ 0) t) := by
      ext <;> simp [matApp] <;> ring
    change matApp (L t) (D₁ t + c₁ • deriv (C₁.Γ 0) t) = D₂ t + c₂ • deriv (C₂.Γ 0) t
    rw [hlin, hLD, hLY, add_assoc, ← add_smul, show β t + c₁ = c₂ by linarith]
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  refine ⟨z₀₁, z₀₂, C₁, C₂, δ, L, hz₀₁, hz₀₂, hδ, hL_an, fun t ht => (hL_act t ht).1, ?_, ?_, ?_⟩
  · have hsh1 := orthShear_eq_of_regular X₁ hreg₁ hz₀₁ C₁ (t := 0) (by rw [C₁.vel0]; exact X₁.bracket_one)
      (by rw [C₁.base, hz₀₁, C₁.vel0]; exact hreg₁)
    have hsh2 := orthShear_eq_of_regular X₂ hreg₂ hz₀₂ C₂ (t := 0) (by rw [C₂.vel0]; exact X₂.bracket_one)
      (by rw [C₂.base, hz₀₂, C₂.vel0]; exact hreg₂)
    exact hE_from_act 0 X₁.E X₂.E h0_mem (by rw [C₁.vel0]; exact X₁.bracket_one)
      (by rw [C₂.vel0]; exact X₂.bracket_one) (by rw [← hsh2, ← hsh1]; exact hβ0)
  · have h := (hL_act 0 h0_mem).2.2; rwa [C₁.vel0, C₂.vel0] at h
  · have hβ_sub : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)), orthShearDiff γ (X₁.encode, X₂.encode) t = β t :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)) hβ_ae
    have hreg_sub := ae_restrict_of_ae (s := Ioo (-δ) δ) hreg_curve
    have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (-δ) δ) measurableSet_Ioo
    filter_upwards [hβ_sub, hreg_sub, hmem] with t ht_β ⟨E₁_t, E₂_t, χ₁_t, χ₂_t, hb₁, hb₂, hr₁_t, hr₂_t⟩ ht
    refine ⟨E₁_t, E₂_t, χ₁_t, χ₂_t, hb₁, hb₂, hr₁_t, hr₂_t, ?_, (hL_act t ht).2.2⟩
    have hsh1 := orthShear_eq_of_regular X₁ hreg₁ hz₀₁ C₁ hb₁ hr₁_t
    have hsh2 := orthShear_eq_of_regular X₂ hreg₂ hz₀₂ C₂ hb₂ hr₂_t
    exact hE_from_act t E₁_t E₂_t ht hb₁ hb₂ (by rw [← hsh2, ← hsh1]; exact ht_β)

end SmallParameterStandardMap.Rigidity.R11
