module

public import SmallParameterStandardMap.Rigidity.R11.Step2a1_CalCAndRawCoeff

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2a2a): Transformation Laws for `calC` (Scaling, Lift Congruence & Date Shift)

Proves the deterministic transformation laws of `calC = curveC + curveShearSeries`:
1. `tay4_scale`, `curveShearStep_scale`, `curveShearSeries_scale`, `calC_scale`: scaling
   `t ↦ b * t` rescales `calC` by `b⁻²`.
2. `calC_congr_lift`: changing the base lift `z_lift` by `2π ℤ²` leaves `curveC`, `curveShearSeries`,
   and `calC` invariant.
3. `mkCurveB`, `analyticOnNhd_curveShearSeries_mkCurveB`, `regular_along_mkCurveB_of_isRegCode`.
4. `curveShearSeries_stepFwd` and `calC_shiftDate_poly4`: any integer date shift `X.shiftDate n`
   changes `calC` by a polynomial of degree `≤ 4`.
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

/-! ### 1. Scaling and lattice-shift invariance of `curveShearSeries` and `calC` -/

lemma iteratedDeriv_comp_const_mul (k : ℕ) {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (c b : ℝ) :
    ∀ t : ℝ, iteratedDeriv k (fun s => c * f (b * s)) t =
      c * b ^ k * iteratedDeriv k f (b * t) := by
  induction k generalizing f c with
  | zero => intro t; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro t
    have hdf : AnalyticOnNhd ℝ (deriv f) univ := fun u _ => (hf u (mem_univ u)).deriv
    have hderiv_eq : deriv (fun s => c * f (b * s)) = fun s => (c * b) * deriv f (b * s) := funext fun s => by
      have hd := ((hf (b * s) (mem_univ _)).differentiableAt.hasDerivAt.comp s
        (by simpa using (hasDerivAt_id s).const_mul b : HasDerivAt (fun u => b * u) b s)).const_mul c
      simpa [mul_assoc, mul_left_comm, mul_comm] using hd.deriv
    rw [iteratedDeriv_succ', hderiv_eq, ih hdf (c * b), iteratedDeriv_succ']
    ring

lemma tay4_scale {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {b : ℝ} (t : ℝ) :
    tay4 (fun s => b⁻¹ ^ 2 * f (b * s)) t = b⁻¹ ^ 2 * tay4 f (b * t) := by
  unfold tay4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_comp_const_mul k hf (b⁻¹ ^ 2) b 0, mul_zero, mul_pow]
  ring

lemma curveShearStep_scale {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y E' Y' : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ}
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det)
    (C' : CanonicalStableCurve A d i₀.val z_lift E' Y' B.det)
    {b : ℝ} (hb : b ≠ 0) (hΓ : ∀ (i : ℤ) (t : ℝ), C'.Γ i t = C.Γ i (b * t))
    (i : ℕ) (t : ℝ) :
    curveShearStep B C' i t = b⁻¹ ^ 2 * curveShearStep B C i (b * t) := by
  have hY : ∀ (k : ℤ), deriv (C'.Γ k) t = b • deriv (C.Γ k) (b * t) := fun k => by
    have hfun : C'.Γ k = fun s => C.Γ k (b * s) := funext (hΓ k)
    rw [hfun]
    have hd := (C.analytic k (b * t) (mem_univ _)).differentiableAt.hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul b : HasDerivAt (fun s => b * s) b t)
    exact hd.deriv
  have hD : ∀ (k : ℤ), curveCompSeq B C' k t = b⁻¹ • curveCompSeq B C k (b * t) := fun k => by
    unfold curveCompSeq; rw [hY k, frameComp_smul B hb]
  unfold curveShearStep
  rw [hΓ (i : ℤ) t, hD ((i : ℤ) + 1), hD (i : ℤ), matApp_smul]
  unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma analyticOnNhd_curveShearStep_2a2 {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z_lift E Y : ℝ × ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A) (hB : B.det ≠ 0) {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det) (i : ℕ) :
    AnalyticOnNhd ℝ (curveShearStep B C i) univ := by
  have hrp := (regularProfiles_proof.1 d A B hA hB).1 (i₀, radianLiftProj z_lift) z_lift E Y χ rfl hreg hbr
  obtain ⟨C₀, hC₀_prop, _⟩ := hrp.1
  have huniq : ∀ k s, C.Γ k s = C₀.Γ k s := hrp.2.1 C C₀
  have hY0_ne : ∀ s : ℝ, deriv (C.Γ 0) s ≠ 0 := fun s => by
    rw [show C.Γ 0 = C₀.Γ 0 from funext (huniq 0)]; exact (hC₀_prop s).1
  have hYk_ne : ∀ (k : ℕ) (s : ℝ), deriv (C.Γ (k : ℤ)) s ≠ 0 := fun k s => by
    have hdet : (scheduleLiftDerivIter A d i₀.val k (C.Γ 0 s)).det = 1 := by
      induction k with
      | zero => simp [scheduleLiftDerivIter]
      | succ k ih =>
        rw [scheduleLiftDerivIter, Matrix.det_mul, ih, mul_one]
        simp [scheduleLiftDeriv, Matrix.det_fin_two]
    have hiter := (canonicalCurve_deriv_iter C k s).2
    intro h0
    have hinv := Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one)
    apply hY0_ne s
    have h1 := congrArg (matApp (scheduleLiftDerivIter A d i₀.val k (C.Γ 0 s))⁻¹) hiter
    rw [h0, show matApp _ (0 : ℝ × ℝ) = 0 by ext <;> simp [matApp]] at h1
    have h2 : matApp (scheduleLiftDerivIter A d i₀.val k (C.Γ 0 s))⁻¹
        (matApp (scheduleLiftDerivIter A d i₀.val k (C.Γ 0 s)) (deriv (C.Γ 0) s)) = deriv (C.Γ 0) s := by
      have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), matApp M (matApp N v) = matApp (M * N) v :=
        fun M N v => by ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hmul, hinv]; simp [matApp]
    rw [h2] at h1; exact h1.symm
  have hcomp_an : ∀ (k : ℕ) (s : ℝ),
      AnalyticAt ℝ (fun u => (curveCompSeq B C (k : ℤ) u).1) s ∧
      AnalyticAt ℝ (fun u => (curveCompSeq B C (k : ℤ) u).2) s := fun k s => by
    have hY_an := (C.analytic (k : ℤ) s (mem_univ s)).deriv
    have hY1 := analyticAt_fst.comp hY_an
    have hY2 := analyticAt_snd.comp hY_an
    have hBY1 : AnalyticAt ℝ (fun u => (matApp B (deriv (C.Γ (k : ℤ)) u)).1) s :=
      (analyticAt_const.mul hY1).add (analyticAt_const.mul hY2)
    have hBY2 : AnalyticAt ℝ (fun u => (matApp B (deriv (C.Γ (k : ℤ)) u)).2) s :=
      (analyticAt_const.mul hY1).add (analyticAt_const.mul hY2)
    have hns_an : AnalyticAt ℝ (fun u => normSq2 (matApp B (deriv (C.Γ (k : ℤ)) u))) s :=
      (hBY1.pow 2).add (hBY2.pow 2)
    have hBY_ne : matApp B (deriv (C.Γ (k : ℤ)) s) ≠ 0 := fun h0 => by
      have hinv := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)
      apply hYk_ne k s
      have h1 : matApp B⁻¹ (matApp B (deriv (C.Γ (k : ℤ)) s)) = deriv (C.Γ (k : ℤ)) s := by
        have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), matApp M (matApp N v) = matApp (M * N) v :=
          fun M N v => by ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        rw [hmul, hinv]; simp [matApp]
      rw [← h1, h0]; ext <;> simp [matApp]
    have hns_ne : normSq2 (matApp B (deriv (C.Γ (k : ℤ)) s)) ≠ 0 := by
      set v := matApp B (deriv (C.Γ (k : ℤ)) s)
      intro h0; apply hBY_ne; unfold normSq2 at h0
      have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      exact Prod.ext hv1 hv2
    have he1 := hBY2.div hns_an hns_ne
    have he2 := hBY1.neg.div hns_an hns_ne
    exact ⟨(analyticAt_const.mul he1).add (analyticAt_const.mul he2),
      (analyticAt_const.mul he1).add (analyticAt_const.mul he2)⟩
  intro s _
  obtain ⟨hDi1, hDi2⟩ := hcomp_an i s
  obtain ⟨hDi1_1, hDi1_2⟩ := hcomp_an (i + 1) s
  have hΓ1_an := analyticAt_fst.comp (C.analytic (i : ℤ) s (mem_univ s))
  have hM00 : AnalyticAt ℝ (fun u => scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) u) 0 0) s := by
    have hEq : (fun u => scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) u) 0 0) =
        fun u => 2 + A * d.entry ((i₀.val : ℤ) + (i : ℤ)).natAbs * Real.cos (C.Γ (i : ℤ) u).1 :=
      funext fun u => by simp [scheduleLiftDeriv]
    rw [hEq]; exact analyticAt_const.add (analyticAt_const.mul (Real.analyticAt_cos.comp hΓ1_an))
  have hpush1 : AnalyticAt ℝ (fun u => (matApp (scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) u))
      (curveCompSeq B C (i : ℤ) u)).1) s := by
    have hEq : (fun u => (matApp (scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) u))
        (curveCompSeq B C (i : ℤ) u)).1) =
        fun u => scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) u) 0 0 * (curveCompSeq B C (i : ℤ) u).1 +
          (-1) * (curveCompSeq B C (i : ℤ) u).2 := funext fun u => by simp [matApp, scheduleLiftDeriv]
    rw [hEq]; exact (hM00.mul hDi1).add (analyticAt_const.mul hDi2)
  have hpush2 : AnalyticAt ℝ (fun u => (matApp (scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) u))
      (curveCompSeq B C (i : ℤ) u)).2) s := by
    have hEq : (fun u => (matApp (scheduleLiftDeriv A d (i₀.val + (i : ℤ)) (C.Γ (i : ℤ) u))
        (curveCompSeq B C (i : ℤ) u)).2) = fun u => (curveCompSeq B C (i : ℤ) u).1 :=
      funext fun u => by simp [matApp, scheduleLiftDeriv]
    rw [hEq]; exact hDi1
  have hcast : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
  unfold curveShearStep det2; rw [hcast]
  exact analyticAt_const.mul ((hDi1_1.mul hpush2).sub (hDi1_2.mul hpush1))

lemma curveShearSeries_scale {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y E' Y' : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A) (hB : B.det ≠ 0) {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det)
    (C' : CanonicalStableCurve A d i₀.val z_lift E' Y' B.det)
    {b : ℝ} (hb : b ≠ 0) (hΓ : ∀ (i : ℤ) (t : ℝ), C'.Γ i t = C.Γ i (b * t)) (t : ℝ) :
    curveShearSeries B C' t = b⁻¹ ^ 2 * curveShearSeries B C (b * t) := by
  have hstep : ∀ i : ℕ, curveShearStep B C' i = fun s => b⁻¹ ^ 2 * curveShearStep B C i (b * s) :=
    fun i => funext (curveShearStep_scale C C' hb hΓ i)
  unfold curveShearSeries
  rw [← tsum_mul_left]
  congr 1; funext i
  rw [hstep i, tay4_scale (analyticOnNhd_curveShearStep_2a2 hA hB hreg hbr C i) t]; ring

lemma calC_scale {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y E' Y' : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A) (hB : B.det ≠ 0) {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det)
    (C' : CanonicalStableCurve A d i₀.val z_lift E' Y' B.det)
    {b : ℝ} (hb : b ≠ 0) (hΓ : ∀ (i : ℤ) (t : ℝ), C'.Γ i t = C.Γ i (b * t)) (t : ℝ) :
    calC B C' t = b⁻¹ ^ 2 * calC B C (b * t) := by
  unfold calC
  rw [curveC_scale C C' hb (fun s => by rw [hΓ 0 s]) (hΓ 0) t,
    curveShearSeries_scale hA hB hreg hbr C C' hb hΓ t]
  ring

private lemma scheduleLift_lattice_congr (A : ℝ) (d : SineSchedule) (i₀ : ℤ) {z₁ z₂ : ℝ × ℝ}
    (h : radianLiftProj z₁ = radianLiftProj z₂) :
    radianLiftProj (scheduleLift A d i₀ z₁) = radianLiftProj (scheduleLift A d i₀ z₂) ∧
    scheduleLiftDeriv A d i₀ z₁ = scheduleLiftDeriv A d i₀ z₂ := by
  have h1 : (radianLiftProj z₁).1 = (radianLiftProj z₂).1 := congrArg Prod.fst h
  have h2 : (radianLiftProj z₁).2 = (radianLiftProj z₂).2 := congrArg Prod.snd h
  have hsin : Real.sin z₁.1 = Real.sin z₂.1 := by
    change sineRad (radianLiftProj z₁).1 = sineRad (radianLiftProj z₂).1; rw [h1]
  have hcos : Real.cos z₁.1 = Real.cos z₂.1 := by
    change cosRad (radianLiftProj z₁).1 = cosRad (radianLiftProj z₂).1; rw [h1]
  refine ⟨Prod.ext ?_ h1, ?_⟩
  · have hq : ∀ x y : ℝ, (QuotientAddGroup.mk x : RadianCircle) = QuotientAddGroup.mk y →
        (QuotientAddGroup.mk (2 * x) : RadianCircle) = QuotientAddGroup.mk (2 * y) := fun x y hxy => by
      have hadd : (QuotientAddGroup.mk (x + x) : RadianCircle) = QuotientAddGroup.mk (y + y) := by
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hxy]
      simpa [two_mul] using hadd
    unfold scheduleLift radianLiftProj; dsimp only
    change (QuotientAddGroup.mk z₁.2 : RadianCircle) = QuotientAddGroup.mk z₂.2 at h2
    rw [hsin, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
      hq z₁.1 z₂.1 h1, h2]
  · unfold scheduleLiftDeriv; rw [hcos]

lemma calC_congr_lift {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z₁ z₂ E Y : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A) (hB : B.det ≠ 0) {χ : ℝ}
    (hz : radianLiftProj z₁ = radianLiftProj z₂)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₁) E Y χ)
    (hbr : B.det * det2 E Y = 1)
    (C₁ : CanonicalStableCurve A d i₀.val z₁ E Y B.det)
    (C₂ : CanonicalStableCurve A d i₀.val z₂ E Y B.det) (t : ℝ) :
    curveC B C₂ t = curveC B C₁ t ∧ curveShearSeries B C₂ t = curveShearSeries B C₁ t ∧
    calC B C₂ t = calC B C₁ t := by
  obtain ⟨b, _, hYb, hΓ0, hproj0⟩ :=
    radianLiftProj_canonicalCurve_eq_scale hA hB rfl hreg hbr C₁ hB hz.symm hreg hbr C₂
  have hb1 : b = 1 := by
    have hY_ne : Y ≠ 0 := fun h0 => by rw [h0] at hbr; simp [det2] at hbr
    have h1 : (b - 1) • Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  have hproj_k : ∀ (k : ℕ) (s : ℝ), radianLiftProj (C₂.Γ (k : ℤ) s) = radianLiftProj (C₁.Γ (k : ℤ) s) := by
    intro k s
    induction k with
    | zero => simpa [one_mul] using hproj0 s
    | succ k ih =>
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      rw [hcast, C₁.transport (k : ℤ) s, C₂.transport (k : ℤ) s]
      exact (scheduleLift_lattice_congr A d (i₀.val + (k : ℤ)) ih).1
  have hderiv0 : ∀ s : ℝ, deriv (C₂.Γ 0) s = deriv (C₁.Γ 0) s := fun s => by
    have hfun : C₂.Γ 0 = fun u => z₂ + (C₁.Γ 0 u - z₁) := funext fun u => by simpa [one_mul] using hΓ0 u
    rw [hfun]
    have hdiff := (C₁.analytic 0 s (mem_univ s)).differentiableAt
    have hd := (hasDerivAt_const s z₂).add (hdiff.hasDerivAt.sub_const z₁)
    rw [zero_add] at hd; exact hd.deriv
  have hderiv_k : ∀ (k : ℕ) (s : ℝ), deriv (C₂.Γ (k : ℤ)) s = deriv (C₁.Γ (k : ℤ)) s := by
    intro k s
    induction k with
    | zero => exact hderiv0 s
    | succ k ih =>
      have h1 := (canonicalCurve_deriv_iter C₁ (k + 1) s).2
      have h2 := (canonicalCurve_deriv_iter C₂ (k + 1) s).2
      have h1' := (canonicalCurve_deriv_iter C₁ k s).2
      have h2' := (canonicalCurve_deriv_iter C₂ k s).2
      unfold scheduleLiftDerivIter at h1 h2
      have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), matApp (M * N) v = matApp M (matApp N v) :=
        fun M N v => by ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hmul, ← h1', ← (canonicalCurve_deriv_iter C₁ k s).1] at h1
      rw [hmul, ← h2', ← (canonicalCurve_deriv_iter C₂ k s).1] at h2
      rw [h1, h2, ih, (scheduleLift_lattice_congr A d (i₀.val + (k : ℤ)) (hproj_k k s)).2]
  have hc_eq : curveC B C₂ t = curveC B C₁ t := by
    have hproj0' : radianLiftProj (C₂.Γ 0 t) = radianLiftProj (C₁.Γ 0 t) := hproj_k 0 t
    unfold curveC curveCompSeq; rw [hproj0', hderiv0 t]
  have hG_eq : curveShearSeries B C₂ t = curveShearSeries B C₁ t := by
    have hstep : ∀ i : ℕ, curveShearStep B C₂ i = curveShearStep B C₁ i := fun i => funext fun s => by
      have hcast : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
      unfold curveShearStep curveCompSeq
      rw [hcast, hderiv_k (i + 1) s, hderiv_k i s,
        (scheduleLift_lattice_congr A d (i₀.val + (i : ℤ)) (hproj_k i s)).2]
    unfold curveShearSeries; congr 1; funext i; rw [hstep i]
  exact ⟨hc_eq, hG_eq, by unfold calC; rw [hc_eq, hG_eq]⟩

/-! ### 2. Canonical `B_orth`-curve constructor, analyticity, and `IsRegCode` recovery -/

/-- Canonical stable curve of a regular `X : LabeledCrossing γ` at `torusCanonLift X.point.2`
with determinant parameter `(B_orth X.label.multiplier).det`. -/
def mkCurveB {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (torusCanonLift X.point.2) X.E X.Y (B_orth X.label.multiplier).det :=
  let C₀ := mkCanonicalCurve X.label.scale_pos X.label.multiplier_ne_zero
    (radianLiftProj_torusCanonLift X.point.2) hreg X.bracket_one
  { Γ := C₀.Γ, analytic := C₀.analytic, base := C₀.base, vel0 := C₀.vel0,
    transport := C₀.transport, decay := C₀.decay,
    normalization := fun s => by convert C₀.normalization s using 3; exact det_B_orth _ }

private lemma mkCurveB_Γ0_eq_of_eq {γ : ℝ} {X₁ X₂ : LabeledCrossing γ} {χ : ℝ}
    (h : X₁ = X₂)
    (hr₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ)
    (hr₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ) (s : ℝ) :
    (mkCurveB X₁ hr₁).Γ 0 s = (mkCurveB X₂ hr₂).Γ 0 s := by subst h; rfl

private lemma calC_mkCurveB_eq_of_eq {γ : ℝ} {X₁ X₂ : LabeledCrossing γ} {χ : ℝ}
    (h : X₁ = X₂)
    (hr₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ)
    (hr₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ) (t : ℝ) :
    calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hr₁) t =
      calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hr₂) t := by subst h; rfl

lemma analyticOnNhd_curveShearSeries_mkCurveB {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    AnalyticOnNhd ℝ (curveShearSeries (B_orth X.label.multiplier) (mkCurveB X hreg)) univ := by
  have hB_ne : (B_orth X.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X.label.multiplier_ne_zero
  have hrp := (regularProfiles_proof.1 X.label.schedule X.label.scale (B_orth X.label.multiplier)
    X.label.scale_pos hB_ne).1 X.point (torusCanonLift X.point.2) X.E X.Y χ
    (radianLiftProj_torusCanonLift _) hreg (by rw [det_B_orth]; exact X.bracket_one)
  obtain ⟨C₀, _, han⟩ := hrp.1
  have huniq := hrp.2.1 (mkCurveB X hreg) C₀
  have hEq : curveShearSeries (B_orth X.label.multiplier) (mkCurveB X hreg) =
      curveShearSeries (B_orth X.label.multiplier) C₀ := funext fun s => by
    unfold curveShearSeries; congr 1; funext i
    have hs : curveShearStep (B_orth X.label.multiplier) (mkCurveB X hreg) i =
        curveShearStep (B_orth X.label.multiplier) C₀ i := funext fun u => by
      unfold curveShearStep curveCompSeq
      rw [show (mkCurveB X hreg).Γ (i : ℤ) = C₀.Γ (i : ℤ) from funext (huniq _),
        show (mkCurveB X hreg).Γ ((i : ℤ) + 1) = C₀.Γ ((i : ℤ) + 1) from funext (huniq _)]
    rw [hs]
  rw [hEq]; exact han

lemma regular_along_mkCurveB_of_isRegCode {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) {t : ℝ}
    (hraw : IsRegCode γ (stableShiftRaw γ t X.encode)) :
    ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
      X.label.multiplier * det2 E_t (deriv ((mkCurveB X hreg).Γ 0) t) = 1 ∧
      IsScheduleRegular X.label.scale X.label.schedule
        (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 t)) E_t (deriv ((mkCurveB X hreg).Γ 0) t) χ_t := by
  let L := X.label; let z₀ := torusCanonLift X.point.2
  have hz₀ := radianLiftProj_torusCanonLift X.point.2
  let D := mkRegularOrbitData L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  have hraw_eq : stableShiftRaw γ t X.encode =
      (L.schedule.isAlternating, L.scale, L.multiplier, X.point.1.val,
        radianLiftProj ((mkCurveB X hreg).Γ 0 t),
        expandVecLim L.scale L.schedule L.multiplier (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 t))
          (deriv ((mkCurveB X hreg).Γ 0) t),
        deriv ((mkCurveB X hreg).Γ 0) t) := by
    have hAt : stableShiftRaw γ t X.encode =
        stableShiftRawAt L.schedule L.scale L.multiplier X.point.1 X.point.2 X.Y t := by
      unfold stableShiftRaw LabeledCrossing.encode
      cases X with | mk L' pt E' Y' hbr' =>
      rcases L'.valid_schedule with hs | hs <;> cases L' <;> dsimp only [L] at hs ⊢ <;> subst hs
      · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
      · simp only [SineSchedule.isAlternating, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
    rw [hAt]; unfold stableShiftRawAt; dsimp only
    have hcurv : curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = D.Γ 0 t := curve0Raw_eq_Γ D t
    have hvel : vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) z₀ X.Y t = deriv (D.Γ 0) t := vel0Raw_eq_deriv_Γ D t
    rw [hcurv, hvel]; rfl
  have hlbl : labelCodeOf (stableShiftRaw γ t X.encode) = (L.schedule.isAlternating, L.scale, L.multiplier) := by
    rw [hraw_eq]; rfl
  obtain ⟨_, _, henc, χ_t, hreg_t⟩ := regular_of_isRegCode_label hlbl hraw
  have hbr_t : L.multiplier * det2 (stableShiftRaw γ t X.encode).2.2.2.2.2.1 (stableShiftRaw γ t X.encode).2.2.2.2.2.2 = 1 := by
    unfold IsRegCode at hraw
    have hb : (stableShiftRaw γ t X.encode).1 = L.schedule.isAlternating := congrArg Prod.fst hlbl
    have ha : (stableShiftRaw γ t X.encode).2.2.1 = L.multiplier := congrArg (fun x => x.2.2) hlbl
    rcases L.valid_schedule with hs | hs
    · have hb' : (stableShiftRaw γ t X.encode).1 = false := by rw [hb, hs]; rfl
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at hraw; rw [← ha]; exact hraw.2.2.1
    · have hb' : (stableShiftRaw γ t X.encode).1 = true := by rw [hb, hs]; rfl
      simp only [hb', ↓reduceIte] at hraw; rw [← ha]; exact hraw.2.2.1
  rw [hraw_eq] at hbr_t hreg_t henc
  let E_t := expandVecLim L.scale L.schedule L.multiplier (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 t))
    (deriv ((mkCurveB X hreg).Γ 0) t)
  have hEq_pt : (codeToCoord L (L.schedule.isAlternating, L.scale, L.multiplier, X.point.1.val,
      radianLiftProj ((mkCurveB X hreg).Γ 0 t), E_t, deriv ((mkCurveB X hreg).Γ 0) t)).1.1 =
      (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 t)) := by
    dsimp only [codeToCoord]; congr 1; ext; exact Nat.mod_eq_of_lt X.point.1.isLt
  have hEq_E : coordE L.scale L.schedule L.multiplier (codeToCoord L (L.schedule.isAlternating, L.scale, L.multiplier,
      X.point.1.val, radianLiftProj ((mkCurveB X hreg).Γ 0 t), E_t, deriv ((mkCurveB X hreg).Γ 0) t)) = E_t := by
    unfold coordToCode at henc
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc).2).2).2).2).2).1
  have hEq_Y : coordY L.scale L.schedule (codeToCoord L (L.schedule.isAlternating, L.scale, L.multiplier,
      X.point.1.val, radianLiftProj ((mkCurveB X hreg).Γ 0 t), E_t, deriv ((mkCurveB X hreg).Γ 0) t)) =
      deriv ((mkCurveB X hreg).Γ 0) t := by
    unfold coordToCode at henc
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc).2).2).2).2).2).2
  rw [hEq_pt, hEq_E, hEq_Y] at hreg_t
  exact ⟨E_t, χ_t, hbr_t, hreg_t⟩

/-! ### 3. Date-shift transformation of `calC` modulo degree-`≤ 4` polynomials -/

private lemma scheduleEntry_mod_shift (d : SineSchedule) (i₀ : Fin d.period) (k : ℕ) :
    d.entry ((((i₀.val + 1) % d.period : ℕ) : ℤ) + (k : ℤ)).natAbs =
      d.entry ((i₀.val : ℤ) + ((k : ℤ) + 1)).natAbs := by
  cases d with
  | constant => simp [SineSchedule.entry]
  | alternating γ =>
    simp only [SineSchedule.entry, SineSchedule.period]
    have h : ((((i₀.val + 1) % 2 : ℕ) : ℤ) + (k : ℤ)).natAbs % 2 =
        ((i₀.val : ℤ) + ((k : ℤ) + 1)).natAbs % 2 := by omega
    simp only [h]

lemma curveShearSeries_stepFwd {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y E₁ Y₁ : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hA : 0 < A) (hB : B.det ≠ 0) {χ : ℝ}
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det)
    {i₁ : Fin d.period} (hi₁ : i₁ = ⟨(i₀.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩)
    {z₁_lift : ℝ × ℝ}
    (C₁ : CanonicalStableCurve A d i₁.val z₁_lift E₁ Y₁ B.det)
    (hC1 : ∀ (k : ℤ) (t : ℝ), C₁.Γ k t = C.Γ (k + 1) t) (t : ℝ) :
    curveShearSeries B C₁ t =
      curveShearSeries B C t - (curveShearStep B C 0 t - tay4 (curveShearStep B C 0) t) := by
  have hstep : ∀ i : ℕ, curveShearStep B C₁ i = curveShearStep B C (i + 1) := fun i => funext fun s => by
    unfold curveShearStep curveCompSeq
    have hfun1 : C₁.Γ ((i : ℤ) + 1) = C.Γ (((i + 1 : ℕ) : ℤ) + 1) := funext fun u => by
      rw [hC1]; push_cast; rfl
    have hfun0 : C₁.Γ (i : ℤ) = C.Γ ((i + 1 : ℕ) : ℤ) := funext fun u => by
      rw [hC1]; push_cast; rfl
    rw [hfun1, hfun0]
    have hD : scheduleLiftDeriv A d ((i₁.val : ℤ) + (i : ℤ)) (C.Γ ((i + 1 : ℕ) : ℤ) s) =
        scheduleLiftDeriv A d ((i₀.val : ℤ) + ((i + 1 : ℕ) : ℤ)) (C.Γ ((i + 1 : ℕ) : ℤ) s) := by
      unfold scheduleLiftDeriv
      have hent : d.entry ((i₁.val : ℤ) + (i : ℤ)).natAbs = d.entry ((i₀.val : ℤ) + ((i + 1 : ℕ) : ℤ)).natAbs := by
        rw [hi₁]; simpa [Nat.cast_add, add_assoc] using scheduleEntry_mod_shift d i₀ i
      rw [hent]
    rw [hD]
  have hsum : Summable (fun i : ℕ => curveShearStep B C i t - tay4 (curveShearStep B C i) t) := by
    have hrp := (regularProfiles_proof.1 d A B hA hB).1 (i₀, radianLiftProj z_lift) z_lift E Y χ rfl hreg hbr
    obtain ⟨C₀, hC₀_prop, _⟩ := hrp.1
    have huniq : ∀ k s, C.Γ k s = C₀.Γ k s := hrp.2.1 C C₀
    have heq : (fun i : ℕ => curveShearStep B C i t - tay4 (curveShearStep B C i) t) =
        fun i : ℕ => curveShearStep B C₀ i t - tay4 (curveShearStep B C₀ i) t := funext fun i => by
      have hs : curveShearStep B C i = curveShearStep B C₀ i := funext fun u => by
        unfold curveShearStep curveCompSeq
        rw [show C.Γ (i : ℤ) = C₀.Γ (i : ℤ) from funext (huniq (i : ℤ)),
          show C.Γ ((i : ℤ) + 1) = C₀.Γ ((i : ℤ) + 1) from funext (huniq ((i : ℤ) + 1))]
      rw [hs]
    rw [heq]; exact (hC₀_prop t).2
  unfold curveShearSeries
  have hshift : (∑' i : ℕ, (curveShearStep B C₁ i t - tay4 (curveShearStep B C₁ i) t)) =
      ∑' i : ℕ, (curveShearStep B C (i + 1) t - tay4 (curveShearStep B C (i + 1)) t) := by
    congr 1; funext i; rw [hstep i]
  rw [hshift, hsum.tsum_eq_zero_add]
  ring

private lemma calC_stepFwd_poly4 {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
      ∀ (t : ℝ) (E_t : ℝ × ℝ) (χ_t : ℝ),
        let C := mkCurveB X hreg
        let C_fwd := mkCurveB X.stepFwd (isScheduleRegular_scheduleMap hreg)
        X.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1 →
        IsScheduleRegular X.label.scale X.label.schedule
          (X.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
        calC (B_orth X.stepFwd.label.multiplier) C_fwd t = calC (B_orth X.label.multiplier) C t + P.eval t ∧
        ∃ E'_t : ℝ × ℝ,
          X.stepFwd.label.multiplier * det2 E'_t (deriv (C_fwd.Γ 0) t) = 1 ∧
          IsScheduleRegular X.stepFwd.label.scale X.stepFwd.label.schedule
            (X.stepFwd.point.1, radianLiftProj (C_fwd.Γ 0 t)) E'_t (deriv (C_fwd.Γ 0) t) χ_t := by
  let L := X.label; let B := B_orth L.multiplier
  have hB_det : B.det = L.multiplier := det_B_orth L.multiplier
  have hB_ne : B.det ≠ 0 := by rw [hB_det]; exact L.multiplier_ne_zero
  let C := mkCurveB X hreg
  let C_fwd := mkCurveB X.stepFwd (isScheduleRegular_scheduleMap hreg)
  let C1_raw := canonicalCurve_shift_nat (p := X.point) C 1
  have hz₀ : radianLiftProj (torusCanonLift X.point.2) = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  have hDF0 : scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val 1 (torusCanonLift X.point.2) =
      scheduleDerivMat X.label.scale X.label.schedule X.point := by
    simp only [scheduleLiftDerivIter, mul_one, scheduleLiftIter, Int.ofNat_zero, add_zero]
    unfold scheduleLiftDeriv scheduleDerivMat
    have hcos : cosRad X.point.2.1 = Real.cos (torusCanonLift X.point.2).1 := by
      conv_lhs => rw [← hz₀]
      rfl
    simp [hcos]
  let C1 : CanonicalStableCurve L.scale L.schedule X.stepFwd.point.1.val
      (scheduleLiftIter L.scale L.schedule X.point.1.val 1 (torusCanonLift X.point.2))
      X.stepFwd.E X.stepFwd.Y B.det :=
    { Γ := C1_raw.Γ, analytic := C1_raw.analytic, base := C1_raw.base,
      vel0 := by simpa [LabeledCrossing.stepFwd, hDF0] using C1_raw.vel0,
      transport := C1_raw.transport, decay := C1_raw.decay,
      normalization := by simpa [LabeledCrossing.stepFwd, hDF0] using C1_raw.normalization }
  have hz1_pt : radianLiftProj (scheduleLiftIter L.scale L.schedule X.point.1.val 1 (torusCanonLift X.point.2)) =
      X.stepFwd.point.2 := by
    have h1 := scheduleMap_iter_lift L.scale L.schedule X.point.1 (torusCanonLift X.point.2) 1
    rw [hz₀] at h1; exact congrArg Prod.snd h1.symm
  have hz1 : radianLiftProj (scheduleLiftIter L.scale L.schedule X.point.1.val 1 (torusCanonLift X.point.2)) =
      radianLiftProj (torusCanonLift X.stepFwd.point.2) :=
    hz1_pt.trans (radianLiftProj_torusCanonLift _).symm
  obtain ⟨b, _, hYb, hΓ0, hproj0⟩ := radianLiftProj_canonicalCurve_eq_scale L.scale_pos hB_ne hz1_pt
    (isScheduleRegular_scheduleMap hreg) (by rw [hB_det]; exact X.stepFwd.bracket_one) C1
    hB_ne (radianLiftProj_torusCanonLift X.stepFwd.point.2)
    (isScheduleRegular_scheduleMap hreg) (by rw [hB_det]; exact X.stepFwd.bracket_one) C_fwd
  have hb1 : b = 1 := by
    have hY_ne : X.stepFwd.Y ≠ 0 := fun h0 => by have := X.stepFwd.bracket_one; rw [h0] at this; simp [det2] at this
    change X.stepFwd.Y = b • X.stepFwd.Y at hYb
    have h1 : (b - 1) • X.stepFwd.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  let P : Polynomial ℝ :=
    ∑ k ∈ Finset.range 5, Polynomial.C (iteratedDeriv k (curveShearStep B C 0) 0 / (Nat.factorial k : ℝ)) *
      Polynomial.X ^ k
  have hP_deg : P.natDegree ≤ 4 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
      le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by rw [Finset.mem_range] at hk; omega)
  have hP_eval : ∀ t : ℝ, P.eval t = tay4 (curveShearStep B C 0) t := fun t => by
    simp [P, tay4, Polynomial.eval_finsetSum]
  refine ⟨P, hP_deg, fun t E_t χ_t hbr_t hreg_t => ?_⟩
  have hreg_fwd' : IsScheduleRegular L.scale L.schedule
      (X.stepFwd.point.1, radianLiftProj (scheduleLiftIter L.scale L.schedule X.point.1.val 1 (torusCanonLift X.point.2)))
      X.stepFwd.E X.stepFwd.Y χ := by
    rw [hz1_pt]; exact isScheduleRegular_scheduleMap hreg
  have hcongr := (calC_congr_lift L.scale_pos hB_ne hz1 hreg_fwd' (by rw [hB_det]; exact X.stepFwd.bracket_one) C1 C_fwd t).2.2
  have hc1 := curveC_shift_one hB_ne C (z₁ := X.stepFwd.point) rfl C1 (fun _ => rfl)
    (by convert hbr_t using 1; exact congrArg (· * _) hB_det) hreg_t
  have hG1 := curveShearSeries_stepFwd L.scale_pos hB_ne (by rw [hz₀]; exact hreg)
    (by rw [hB_det]; exact X.bracket_one) C (i₁ := X.stepFwd.point.1) rfl C1 (fun _ _ => rfl) t
  have hcal : calC (B_orth X.stepFwd.label.multiplier) C_fwd t = calC (B_orth X.label.multiplier) C t + P.eval t :=
    hcongr.trans (by unfold calC; rw [hc1, hG1, hP_eval t]; ring)
  have hproj_eq : radianLiftProj (C_fwd.Γ 0 t) = radianLiftProj (C.Γ 1 t) := by
    simpa [C1, C1_raw, canonicalCurve_shift_nat] using hproj0 t
  have hderiv_eq : deriv (C_fwd.Γ 0) t = deriv (C.Γ 1) t := by
    have hfun : C_fwd.Γ 0 = fun s => torusCanonLift X.stepFwd.point.2 +
        (C.Γ 1 s - scheduleLiftIter L.scale L.schedule X.point.1.val 1 (torusCanonLift X.point.2)) :=
      funext fun s => by simpa [C1, C1_raw, canonicalCurve_shift_nat] using hΓ0 s
    rw [hfun]
    have hdiff := (C.analytic 1 t (mem_univ t)).differentiableAt
    have hd := (hasDerivAt_const t (torusCanonLift X.stepFwd.point.2)).add
      (hdiff.hasDerivAt.sub_const (scheduleLiftIter L.scale L.schedule X.point.1.val 1 (torusCanonLift X.point.2)))
    rw [zero_add] at hd; exact hd.deriv
  have hM_eq : scheduleLiftDeriv X.label.scale X.label.schedule X.point.1.val (C.Γ 0 t) =
      scheduleDerivMat X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t)) := by
    unfold scheduleLiftDeriv scheduleDerivMat; simp [radianLiftProj, cosRad]
  have hY1 : deriv (C.Γ 1) t = matApp (scheduleDerivMat X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t))) (deriv (C.Γ 0) t) := by
    have h := (canonicalCurve_deriv_iter C 1 t).2
    simpa [scheduleLiftDerivIter, scheduleLiftIter, hM_eq] using h
  have hpt1 : (X.stepFwd.point.1, radianLiftProj (C.Γ 1 t)) = scheduleMap X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t)) := by
    have htr : C.Γ 1 t = scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 t) := by simpa using C.transport 0 t
    have h1 := scheduleMap_iter_lift X.label.scale X.label.schedule X.point.1 (C.Γ 0 t) 1
    rw [htr]
    change ((⟨(X.point.1.val + 1) % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩ : Fin X.label.schedule.period),
      radianLiftProj (scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 t))) = _
    simpa [scheduleLiftIter] using h1.symm
  refine ⟨hcal, matApp (scheduleDerivMat X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t))) E_t, ?_, ?_⟩
  · rw [hderiv_eq, hY1, det2_matApp, scheduleDerivMat_det, one_mul]; exact hbr_t
  · rw [hproj_eq, hpt1, hderiv_eq, hY1]; exact isScheduleRegular_scheduleMap hreg_t

private lemma calC_stepBwd_poly4 {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
      ∀ (t : ℝ) (E_t : ℝ × ℝ) (χ_t : ℝ),
        let C := mkCurveB X hreg
        let C_bwd := mkCurveB X.stepBwd (isScheduleRegular_scheduleInvMap hreg)
        X.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1 →
        IsScheduleRegular X.label.scale X.label.schedule
          (X.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
        calC (B_orth X.stepBwd.label.multiplier) C_bwd t = calC (B_orth X.label.multiplier) C t + P.eval t ∧
        ∃ E'_t : ℝ × ℝ,
          X.stepBwd.label.multiplier * det2 E'_t (deriv (C_bwd.Γ 0) t) = 1 ∧
          IsScheduleRegular X.stepBwd.label.scale X.stepBwd.label.schedule
            (X.stepBwd.point.1, radianLiftProj (C_bwd.Γ 0 t)) E'_t (deriv (C_bwd.Γ 0) t) χ_t := by
  let Y' := X.stepBwd
  have hback : Y'.stepFwd = X := stepFwd_stepBwd_crossing X
  have hr' : IsScheduleRegular Y'.label.scale Y'.label.schedule Y'.point Y'.E Y'.Y χ := isScheduleRegular_scheduleInvMap hreg
  obtain ⟨P, hP_deg, hP⟩ := calC_stepFwd_poly4 Y' hr'
  refine ⟨-P, by rwa [Polynomial.natDegree_neg], fun t E_t χ_t hbr_t hreg_t => ?_⟩
  let C' := mkCurveB Y' hr'
  let C := mkCurveB X hreg
  let Cf := mkCurveB Y'.stepFwd (isScheduleRegular_scheduleMap hr')
  let C1_raw := canonicalCurve_shift_nat (p := Y'.point) C' 1
  have hz₀' : radianLiftProj (torusCanonLift Y'.point.2) = Y'.point.2 := radianLiftProj_torusCanonLift Y'.point.2
  have hDF0 : scheduleLiftDerivIter Y'.label.scale Y'.label.schedule Y'.point.1.val 1 (torusCanonLift Y'.point.2) =
      scheduleDerivMat Y'.label.scale Y'.label.schedule Y'.point := by
    simp only [scheduleLiftDerivIter, mul_one, scheduleLiftIter, Int.ofNat_zero, add_zero]
    unfold scheduleLiftDeriv scheduleDerivMat
    have hcos : cosRad Y'.point.2.1 = Real.cos (torusCanonLift Y'.point.2).1 := by
      conv_lhs => rw [← hz₀']
      rfl
    simp [hcos]
  let C1 : CanonicalStableCurve Y'.stepFwd.label.scale Y'.stepFwd.label.schedule Y'.stepFwd.point.1.val
      (scheduleLiftIter Y'.label.scale Y'.label.schedule Y'.point.1.val 1 (torusCanonLift Y'.point.2))
      Y'.stepFwd.E Y'.stepFwd.Y (B_orth Y'.label.multiplier).det :=
    { Γ := C1_raw.Γ, analytic := C1_raw.analytic, base := C1_raw.base,
      vel0 := by simpa [LabeledCrossing.stepFwd, hDF0] using C1_raw.vel0,
      transport := C1_raw.transport, decay := C1_raw.decay,
      normalization := by simpa [LabeledCrossing.stepFwd, hDF0] using C1_raw.normalization }
  have hz1 : radianLiftProj (scheduleLiftIter Y'.label.scale Y'.label.schedule Y'.point.1.val 1 (torusCanonLift Y'.point.2)) =
      Y'.stepFwd.point.2 := by
    have h1 := scheduleMap_iter_lift Y'.label.scale Y'.label.schedule Y'.point.1 (torusCanonLift Y'.point.2) 1
    rw [hz₀'] at h1; exact congrArg Prod.snd h1.symm
  have hB_det : (B_orth X.label.multiplier).det = X.label.multiplier := det_B_orth X.label.multiplier
  have hB_ne : (B_orth X.label.multiplier).det ≠ 0 := by rw [hB_det]; exact X.label.multiplier_ne_zero
  obtain ⟨b, _, hYb, hΓ0, hproj0⟩ := radianLiftProj_canonicalCurve_eq_scale Y'.label.scale_pos hB_ne hz1
    (isScheduleRegular_scheduleMap hr') (by rw [hB_det]; exact Y'.stepFwd.bracket_one) C1
    hB_ne (radianLiftProj_torusCanonLift Y'.stepFwd.point.2)
    (isScheduleRegular_scheduleMap hr') (by rw [hB_det]; exact Y'.stepFwd.bracket_one) Cf
  have hb1 : b = 1 := by
    have hY_ne : Y'.stepFwd.Y ≠ 0 := fun h0 => by have := Y'.stepFwd.bracket_one; rw [h0] at this; simp [det2] at this
    change Y'.stepFwd.Y = b • Y'.stepFwd.Y at hYb
    have h1 : (b - 1) • Y'.stepFwd.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  have hCf_eq_C : ∀ s : ℝ, Cf.Γ 0 s = C.Γ 0 s := fun s => mkCurveB_Γ0_eq_of_eq hback _ _ s
  have hproj_eq : radianLiftProj (C'.Γ 1 t) = radianLiftProj (C.Γ 0 t) := by
    rw [← hCf_eq_C t]; simpa [C1, C1_raw, canonicalCurve_shift_nat] using (hproj0 t).symm
  have hderiv_eq : deriv (C'.Γ 1) t = deriv (C.Γ 0) t := by
    rw [show C.Γ 0 = Cf.Γ 0 from funext fun s => (hCf_eq_C s).symm]
    have hfun : Cf.Γ 0 = fun s => torusCanonLift Y'.stepFwd.point.2 +
        (C'.Γ 1 s - scheduleLiftIter Y'.label.scale Y'.label.schedule Y'.point.1.val 1 (torusCanonLift Y'.point.2)) :=
      funext fun s => by simpa [C1, C1_raw, canonicalCurve_shift_nat] using hΓ0 s
    rw [hfun]
    have hdiff := (C'.analytic 1 t (mem_univ t)).differentiableAt
    have hd := (hasDerivAt_const t (torusCanonLift Y'.stepFwd.point.2)).add
      (hdiff.hasDerivAt.sub_const (scheduleLiftIter Y'.label.scale Y'.label.schedule Y'.point.1.val 1 (torusCanonLift Y'.point.2)))
    rw [zero_add] at hd; exact hd.deriv.symm
  have hpt_inv : (Y'.point.1, radianLiftProj (C'.Γ 0 t)) =
      scheduleInvMap X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t)) := by
    have htr : C'.Γ 1 t = scheduleLift Y'.label.scale Y'.label.schedule Y'.point.1.val (C'.Γ 0 t) := by simpa using C'.transport 0 t
    have h1 := scheduleMap_iter_lift X.label.scale X.label.schedule Y'.point.1 (C'.Γ 0 t) 1
    have hfwd : scheduleMap X.label.scale X.label.schedule (Y'.point.1, radianLiftProj (C'.Γ 0 t)) =
        (X.point.1, radianLiftProj (C.Γ 0 t)) := by
      have hi : (⟨(Y'.point.1.val + 1) % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩ : Fin X.label.schedule.period) =
          X.point.1 := Fin.ext (congrArg (fun Z : LabeledCrossing γ => Z.point.1.val) hback)
      have h1' : scheduleMap X.label.scale X.label.schedule (Y'.point.1, radianLiftProj (C'.Γ 0 t)) =
          ((⟨(Y'.point.1.val + 1) % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩ : Fin X.label.schedule.period),
            radianLiftProj (scheduleLift X.label.scale X.label.schedule Y'.point.1.val (C'.Γ 0 t))) := by
        simpa [scheduleLiftIter] using h1
      rw [h1', hi]; change (X.point.1, radianLiftProj (scheduleLift Y'.label.scale Y'.label.schedule Y'.point.1.val (C'.Γ 0 t))) = _
      rw [← htr, hproj_eq]
    rw [← hfwd]; exact (SmallParameterStandardMap.Rigidity.R23.scheduleInvMap_scheduleMap _ _ _).symm
  have hY_inv : deriv (C'.Γ 0) t =
      matApp (scheduleInvDerivMat X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t))) (deriv (C.Γ 0) t) := by
    have h1 := (canonicalCurve_deriv_iter C' 1 t).2
    change deriv (C'.Γ 1) t = _ at h1
    have hM : scheduleLiftDerivIter Y'.label.scale Y'.label.schedule Y'.point.1.val 1 (C'.Γ 0 t) =
        scheduleDerivMat X.label.scale X.label.schedule (scheduleInvMap X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t))) := by
      simp only [scheduleLiftDerivIter, mul_one, scheduleLiftIter, Int.ofNat_zero, add_zero]
      rw [← hpt_inv]; unfold scheduleLiftDeriv scheduleDerivMat; simp [radianLiftProj, cosRad]; exact Or.inl rfl
    rw [hderiv_eq, hM] at h1
    have hinv_mul : scheduleInvDerivMat X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t)) *
        scheduleDerivMat X.label.scale X.label.schedule (scheduleInvMap X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t))) = 1 := by
      unfold scheduleInvDerivMat
      exact Matrix.nonsing_inv_mul _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
    rw [h1]
    have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), matApp M (matApp N v) = matApp (M * N) v :=
      fun M N v => by ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hmul, hinv_mul]; simp [matApp]
  let E'_t := matApp (scheduleInvDerivMat X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t))) E_t
  have hdet_inv : (scheduleInvDerivMat X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t))).det = 1 := by
    unfold scheduleInvDerivMat; rw [Matrix.det_nonsing_inv, scheduleDerivMat_det, Ring.inverse_one]
  have hbr'_t : Y'.label.multiplier * det2 E'_t (deriv (C'.Γ 0) t) = 1 := by
    rw [hY_inv, det2_matApp, hdet_inv, one_mul]; exact hbr_t
  have hreg'_t : IsScheduleRegular Y'.label.scale Y'.label.schedule (Y'.point.1, radianLiftProj (C'.Γ 0 t)) E'_t (deriv (C'.Γ 0) t) χ_t := by
    rw [hpt_inv, hY_inv]; exact isScheduleRegular_scheduleInvMap hreg_t
  have hcal_eq := (hP t E'_t χ_t hbr'_t hreg'_t).1
  have hcal_Cf : calC (B_orth Y'.stepFwd.label.multiplier) Cf t = calC (B_orth X.label.multiplier) C t :=
    calC_mkCurveB_eq_of_eq hback _ _ t
  change calC (B_orth Y'.stepFwd.label.multiplier) Cf t = calC (B_orth Y'.label.multiplier) C' t + P.eval t at hcal_eq
  rw [hcal_Cf] at hcal_eq
  exact ⟨by rw [Polynomial.eval_neg]; linarith [hcal_eq], E'_t, hbr'_t, hreg'_t⟩

lemma calC_shiftDate_poly4 {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (n : ℤ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
      ∀ (t : ℝ) (E_t : ℝ × ℝ) (χ_t : ℝ),
        let C := mkCurveB X hreg
        let C_n := mkCurveB (X.shiftDate n) (isScheduleRegular_shiftDate hreg n)
        X.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1 →
        IsScheduleRegular X.label.scale X.label.schedule
          (X.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
        calC (B_orth (X.shiftDate n).label.multiplier) C_n t =
          calC (B_orth X.label.multiplier) C t + P.eval t := by
  cases n with
  | ofNat k =>
    suffices ∀ k : ℕ, ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
        ∀ (t : ℝ) (E_t : ℝ × ℝ) (χ_t : ℝ),
          X.label.multiplier * det2 E_t (deriv ((mkCurveB X hreg).Γ 0) t) = 1 →
          IsScheduleRegular X.label.scale X.label.schedule
            (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 t)) E_t (deriv ((mkCurveB X hreg).Γ 0) t) χ_t →
          calC (B_orth (X.shiftDate (Int.ofNat k)).label.multiplier) (mkCurveB (X.shiftDate (Int.ofNat k)) (isScheduleRegular_shiftDate hreg _)) t =
            calC (B_orth X.label.multiplier) (mkCurveB X hreg) t + P.eval t ∧
          ∃ E'_t : ℝ × ℝ,
            (X.shiftDate (Int.ofNat k)).label.multiplier *
              det2 E'_t (deriv ((mkCurveB (X.shiftDate (Int.ofNat k)) (isScheduleRegular_shiftDate hreg _)).Γ 0) t) = 1 ∧
            IsScheduleRegular (X.shiftDate (Int.ofNat k)).label.scale (X.shiftDate (Int.ofNat k)).label.schedule
              ((X.shiftDate (Int.ofNat k)).point.1,
                radianLiftProj ((mkCurveB (X.shiftDate (Int.ofNat k)) (isScheduleRegular_shiftDate hreg _)).Γ 0 t))
              E'_t (deriv ((mkCurveB (X.shiftDate (Int.ofNat k)) (isScheduleRegular_shiftDate hreg _)).Γ 0) t) χ_t by
      obtain ⟨P, hdeg, hP⟩ := this k
      exact ⟨P, hdeg, fun t E_t χ_t hbr_t hreg_t => (hP t E_t χ_t hbr_t hreg_t).1⟩
    intro k
    induction k with
    | zero => exact ⟨0, by simp, fun t E_t χ_t hbr_t hreg_t => ⟨by change calC _ (mkCurveB X hreg) t = _; simp, E_t, hbr_t, hreg_t⟩⟩
    | succ k ih =>
      obtain ⟨P, hP_deg, hP⟩ := ih
      have hiter : X.shiftDate (Int.ofNat (k + 1)) = (X.shiftDate (Int.ofNat k)).stepFwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepFwd k X
      obtain ⟨Q, hQ_deg, hQ⟩ := calC_stepFwd_poly4 (X.shiftDate (Int.ofNat k)) (isScheduleRegular_shiftDate hreg (Int.ofNat k))
      refine ⟨P + Q, le_trans (Polynomial.natDegree_add_le P Q) (max_le hP_deg hQ_deg), fun t E_t χ_t hbr_t hreg_t => ?_⟩
      obtain ⟨hcal_k, Ek, hbr_k, hreg_k⟩ := hP t E_t χ_t hbr_t hreg_t
      obtain ⟨hcal_s, Es, hbr_s, hreg_s⟩ := hQ t Ek χ_t hbr_k hreg_k
      have hcast_cal : calC (B_orth (X.shiftDate (Int.ofNat (k + 1))).label.multiplier)
          (mkCurveB (X.shiftDate (Int.ofNat (k + 1))) (isScheduleRegular_shiftDate hreg (Int.ofNat (k + 1)))) t =
          calC (B_orth (X.shiftDate (Int.ofNat k)).stepFwd.label.multiplier)
            (mkCurveB (X.shiftDate (Int.ofNat k)).stepFwd (isScheduleRegular_scheduleMap (isScheduleRegular_shiftDate hreg (Int.ofNat k)))) t :=
        calC_mkCurveB_eq_of_eq hiter _ _ t
      refine ⟨by rw [hcast_cal, hcal_s, hcal_k, Polynomial.eval_add]; ring, ?_⟩
      have htrans : ∀ (Z₁ Z₂ : LabeledCrossing γ) (hZ : Z₁ = Z₂)
          (hr₁ : IsScheduleRegular Z₁.label.scale Z₁.label.schedule Z₁.point Z₁.E Z₁.Y χ)
          (hr₂ : IsScheduleRegular Z₂.label.scale Z₂.label.schedule Z₂.point Z₂.E Z₂.Y χ),
          (∃ E', Z₂.label.multiplier * det2 E' (deriv ((mkCurveB Z₂ hr₂).Γ 0) t) = 1 ∧
            IsScheduleRegular Z₂.label.scale Z₂.label.schedule (Z₂.point.1, radianLiftProj ((mkCurveB Z₂ hr₂).Γ 0 t)) E' (deriv ((mkCurveB Z₂ hr₂).Γ 0) t) χ_t) →
          (∃ E', Z₁.label.multiplier * det2 E' (deriv ((mkCurveB Z₁ hr₁).Γ 0) t) = 1 ∧
            IsScheduleRegular Z₁.label.scale Z₁.label.schedule (Z₁.point.1, radianLiftProj ((mkCurveB Z₁ hr₁).Γ 0 t)) E' (deriv ((mkCurveB Z₁ hr₁).Γ 0) t) χ_t) := by
        intro Z₁ Z₂ hZ; subst hZ; intro _ _ h; exact h
      exact htrans _ _ hiter _ _ ⟨Es, hbr_s, hreg_s⟩
  | negSucc k =>
    suffices ∀ k : ℕ, ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
        ∀ (t : ℝ) (E_t : ℝ × ℝ) (χ_t : ℝ),
          X.label.multiplier * det2 E_t (deriv ((mkCurveB X hreg).Γ 0) t) = 1 →
          IsScheduleRegular X.label.scale X.label.schedule
            (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 t)) E_t (deriv ((mkCurveB X hreg).Γ 0) t) χ_t →
          calC (B_orth (X.shiftDate (Int.negSucc k)).label.multiplier) (mkCurveB (X.shiftDate (Int.negSucc k)) (isScheduleRegular_shiftDate hreg _)) t =
            calC (B_orth X.label.multiplier) (mkCurveB X hreg) t + P.eval t ∧
          ∃ E'_t : ℝ × ℝ,
            (X.shiftDate (Int.negSucc k)).label.multiplier *
              det2 E'_t (deriv ((mkCurveB (X.shiftDate (Int.negSucc k)) (isScheduleRegular_shiftDate hreg _)).Γ 0) t) = 1 ∧
            IsScheduleRegular (X.shiftDate (Int.negSucc k)).label.scale (X.shiftDate (Int.negSucc k)).label.schedule
              ((X.shiftDate (Int.negSucc k)).point.1,
                radianLiftProj ((mkCurveB (X.shiftDate (Int.negSucc k)) (isScheduleRegular_shiftDate hreg _)).Γ 0 t))
              E'_t (deriv ((mkCurveB (X.shiftDate (Int.negSucc k)) (isScheduleRegular_shiftDate hreg _)).Γ 0) t) χ_t by
      obtain ⟨P, hdeg, hP⟩ := this k
      exact ⟨P, hdeg, fun t E_t χ_t hbr_t hreg_t => (hP t E_t χ_t hbr_t hreg_t).1⟩
    intro k
    induction k with
    | zero => exact calC_stepBwd_poly4 X hreg
    | succ k ih =>
      obtain ⟨P, hP_deg, hP⟩ := ih
      have hiter : X.shiftDate (Int.negSucc (k + 1)) = (X.shiftDate (Int.negSucc k)).stepBwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepBwd (k + 1) X
      obtain ⟨Q, hQ_deg, hQ⟩ := calC_stepBwd_poly4 (X.shiftDate (Int.negSucc k)) (isScheduleRegular_shiftDate hreg (Int.negSucc k))
      refine ⟨P + Q, le_trans (Polynomial.natDegree_add_le P Q) (max_le hP_deg hQ_deg), fun t E_t χ_t hbr_t hreg_t => ?_⟩
      obtain ⟨hcal_k, Ek, hbr_k, hreg_k⟩ := hP t E_t χ_t hbr_t hreg_t
      obtain ⟨hcal_s, Es, hbr_s, hreg_s⟩ := hQ t Ek χ_t hbr_k hreg_k
      have hcast_cal : calC (B_orth (X.shiftDate (Int.negSucc (k + 1))).label.multiplier)
          (mkCurveB (X.shiftDate (Int.negSucc (k + 1))) (isScheduleRegular_shiftDate hreg (Int.negSucc (k + 1)))) t =
          calC (B_orth (X.shiftDate (Int.negSucc k)).stepBwd.label.multiplier)
            (mkCurveB (X.shiftDate (Int.negSucc k)).stepBwd (isScheduleRegular_scheduleInvMap (isScheduleRegular_shiftDate hreg (Int.negSucc k)))) t :=
        calC_mkCurveB_eq_of_eq hiter _ _ t
      refine ⟨by rw [hcast_cal, hcal_s, hcal_k, Polynomial.eval_add]; ring, ?_⟩
      have htrans : ∀ (Z₁ Z₂ : LabeledCrossing γ) (hZ : Z₁ = Z₂)
          (hr₁ : IsScheduleRegular Z₁.label.scale Z₁.label.schedule Z₁.point Z₁.E Z₁.Y χ)
          (hr₂ : IsScheduleRegular Z₂.label.scale Z₂.label.schedule Z₂.point Z₂.E Z₂.Y χ),
          (∃ E', Z₂.label.multiplier * det2 E' (deriv ((mkCurveB Z₂ hr₂).Γ 0) t) = 1 ∧
            IsScheduleRegular Z₂.label.scale Z₂.label.schedule (Z₂.point.1, radianLiftProj ((mkCurveB Z₂ hr₂).Γ 0 t)) E' (deriv ((mkCurveB Z₂ hr₂).Γ 0) t) χ_t) →
          (∃ E', Z₁.label.multiplier * det2 E' (deriv ((mkCurveB Z₁ hr₁).Γ 0) t) = 1 ∧
            IsScheduleRegular Z₁.label.scale Z₁.label.schedule (Z₁.point.1, radianLiftProj ((mkCurveB Z₁ hr₁).Γ 0 t)) E' (deriv ((mkCurveB Z₁ hr₁).Γ 0) t) χ_t) := by
        intro Z₁ Z₂ hZ; subst hZ; intro _ _ h; exact h
      exact htrans _ _ hiter _ _ ⟨Es, hbr_s, hreg_s⟩

end SmallParameterStandardMap.Rigidity.R11
