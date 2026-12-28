module

public import SmallParameterStandardMap.Convergence.R27.Step6a1_SectionAndRecenter
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# R27 Step 6a (`R26` Covariance `(C)`): Affine & Date-Shift Profile Covariance

Proves `R26` affine profile covariance `(C)` (`R26` eq. `(C)`, Proof L82):
1. `frameComp_smul`: degree-`-1` homogeneity of `frameComp B`.
2. `exists_poly_deg_le_four_of_tendsto`: pointwise limits of degree-`≤ 4` polynomials have degree `≤ 4`.
3. `shiftOneFwdMod` & `exists_shiftOneFwd_curve`: one-step forward date shift of
   `CanonicalStableCurve` lifted to `canonicalRadianLift W.stepFwd.point.2`.
4. `profile_stepFwd_covariant`, `profile_stepBwd_covariant`, & `profile_shiftDate_covariant`:
   integer date shifts change `borelProfile` by a polynomial of degree `≤ 4` at every regular
   argument.
5. `profile_affine_covariant`: recentering by `a`, scaling by `b > 0`, and shifting date by `m : ℤ`
   transforms `borelProfile` as `b⁻² * borelProfile(a + b x) + P(x)` with `P.natDegree ≤ 4`.
-/

namespace SmallParameterStandardMap.R27.Step6

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset Polynomial
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-- Homogeneity of degree `-1` of `frameComp B`: `frameComp B (b • y) = b⁻¹ • frameComp B y`
for all `b ≠ 0` (`R26` Proof L82). -/
lemma frameComp_smul (B : Matrix (Fin 2) (Fin 2) ℝ) {b : ℝ} (hb : b ≠ 0) (y : ℝ × ℝ) :
    frameComp B (b • y) = b⁻¹ • frameComp B y := by
  have hmat : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ),
      matApp M (c • v) = c • matApp M v := fun M c v => by ext <;> simp [matApp] <;> ring
  have heuc : eucComp (b • matApp B y) = b⁻¹ • eucComp (matApp B y) := by
    unfold eucComp normSq2
    ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      (rw [show (b * (matApp B y).1) ^ 2 + (b * (matApp B y).2) ^ 2 =
        b ^ 2 * ((matApp B y).1 ^ 2 + (matApp B y).2 ^ 2) by ring]; field_simp)
  unfold frameComp
  rw [hmat B b y, heuc, hmat B⁻¹ b⁻¹]

/-- Pointwise limit of polynomials of degree `≤ 4` is a polynomial of degree `≤ 4`. -/
lemma exists_poly_deg_le_four_of_tendsto {P_n : ℕ → Polynomial ℝ} {g : ℝ → ℝ}
    (hdeg : ∀ n, (P_n n).natDegree ≤ 4)
    (htend : ∀ x : ℝ, Tendsto (fun n => (P_n n).eval x) atTop (𝓝 (g x))) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧ ∀ x : ℝ, g x = P.eval x := by
  let nodes : Fin 5 → ℝ := fun k => (k.val : ℝ)
  have hinj : Set.InjOn nodes (Finset.univ : Finset (Fin 5)) := fun a _ b _ h => by
    dsimp only [nodes] at h; ext; exact_mod_cast h
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ nodes (fun k => g (nodes k))
  have hP_deg : P.natDegree ≤ 4 := by
    have hlt := Lagrange.degree_interpolate_lt (r := fun k => g (nodes k)) hinj
    by_cases hP0 : P = 0
    · simp [hP0]
    · rw [Polynomial.degree_eq_natDegree hP0] at hlt
      have hcard : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
      rw [hcard] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  refine ⟨P, hP_deg, fun x => ?_⟩
  have hPn_eq : ∀ n, (P_n n).eval x =
      ∑ k : Fin 5, (P_n n).eval (nodes k) * (Lagrange.basis Finset.univ nodes k).eval x := fun n => by
    have hlt : (P_n n).degree < (Finset.univ : Finset (Fin 5)).card := by
      have hcard : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
      rw [hcard]
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (hdeg n))).trans_lt
        (WithBot.coe_lt_coe.mpr (by omega))
    have heq := Lagrange.eq_interpolate (f := P_n n) hinj hlt
    conv_lhs => rw [heq]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ => by simp [Polynomial.eval_mul, Polynomial.eval_C]
  have hP_eval : P.eval x =
      ∑ k : Fin 5, g (nodes k) * (Lagrange.basis Finset.univ nodes k).eval x := by
    simp [P, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have htend_rhs : Tendsto (fun n => (P_n n).eval x) atTop (𝓝 (P.eval x)) := by
    simp_rw [hPn_eq, hP_eval]
    exact tendsto_finsetSum Finset.univ fun k _ => (htend (nodes k)).mul_const _
  exact tendsto_nhds_unique (htend x) htend_rhs

private def matAppCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma matAppCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matAppCLM M v = matApp M v := by
  ext <;> simp [matAppCLM, matApp]

private lemma hasFDerivAt_scheduleLift (A : ℝ) (d : SineSchedule) (k : ℤ) (w : ℝ × ℝ) :
    HasFDerivAt (scheduleLift A d k) (matAppCLM (scheduleLiftDeriv A d k w)) w := by
  have hf1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w := hasFDerivAt_fst
  have hf2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) w := hasFDerivAt_snd
  have hsin : HasFDerivAt (fun z : ℝ × ℝ => Real.sin z.1)
      (Real.cos w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    (Real.hasDerivAt_sin w.1).comp_hasFDerivAt w hf1
  have hmul : HasFDerivAt (fun z : ℝ × ℝ => A * d.entry k.natAbs * Real.sin z.1)
      ((A * d.entry k.natAbs * Real.cos w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) w := by
    simpa [mul_smul] using hsin.const_mul (A * d.entry k.natAbs)
  convert (((hf1.const_mul 2).add hmul).sub hf2).prodMk hf1 using 1
  · ext ⟨x, y⟩ <;> simp [scheduleLift]
  · refine ContinuousLinearMap.ext fun ⟨x, y⟩ => Prod.ext ?_ ?_
    · simp [matAppCLM, scheduleLiftDeriv]; ring
    · simp [matAppCLM, scheduleLiftDeriv]

private lemma schedule_entry_mod_eq (d : SineSchedule) (i₀ : Fin d.period) (j : ℤ) :
    d.entry ((((i₀.val + 1) % d.period : ℕ) : ℤ) + j).natAbs =
      d.entry ((i₀.val : ℤ) + (j + 1)).natAbs := by
  cases d with
  | constant => rfl
  | alternating γ =>
      have hpar : ((((i₀.val + 1) % 2 : ℕ) : ℤ) + j).natAbs % 2 =
          ((i₀.val : ℤ) + (j + 1)).natAbs % 2 := by omega
      simp only [SineSchedule.entry, SineSchedule.period, hpar]

private lemma scheduleLift_mod_eq (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (j : ℤ) (w : ℝ × ℝ) :
    scheduleLift A d ((((i₀.val + 1) % d.period : ℕ) : ℤ) + j) w =
      scheduleLift A d ((i₀.val : ℤ) + (j + 1)) w := by
  simp only [scheduleLift, schedule_entry_mod_eq]

private lemma scheduleLiftDeriv_mod_eq (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (j : ℤ) (w : ℝ × ℝ) :
    scheduleLiftDeriv A d ((((i₀.val + 1) % d.period : ℕ) : ℤ) + j) w =
      scheduleLiftDeriv A d ((i₀.val : ℤ) + (j + 1)) w := by
  simp only [scheduleLiftDeriv, schedule_entry_mod_eq]

private lemma scheduleLiftIter_succ_mod (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z₀ : ℝ × ℝ) : ∀ n : ℕ,
    scheduleLiftIter A d i₀.val (n + 1) z₀ =
      scheduleLiftIter A d (((i₀.val + 1) % d.period : ℕ) : ℤ) n (scheduleLift A d i₀.val z₀)
  | 0 => by simp [scheduleLiftIter]
  | k + 1 => by
      change scheduleLift A d ((i₀.val : ℤ) + ((k + 1 : ℕ) : ℤ))
          (scheduleLiftIter A d i₀.val (k + 1) z₀) =
        scheduleLift A d ((((i₀.val + 1) % d.period : ℕ) : ℤ) + (k : ℤ))
          (scheduleLiftIter A d (((i₀.val + 1) % d.period : ℕ) : ℤ) k (scheduleLift A d i₀.val z₀))
      rw [scheduleLiftIter_succ_mod A d i₀ z₀ k]
      simp only [Nat.cast_add, Nat.cast_one, ← scheduleLift_mod_eq]

private lemma scheduleLiftDerivIter_succ_mod (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z₀ : ℝ × ℝ) : ∀ n : ℕ,
    scheduleLiftDerivIter A d i₀.val (n + 1) z₀ =
      scheduleLiftDerivIter A d (((i₀.val + 1) % d.period : ℕ) : ℤ) n (scheduleLift A d i₀.val z₀) *
        scheduleLiftDeriv A d i₀.val z₀
  | 0 => by simp [scheduleLiftDerivIter, scheduleLiftIter]
  | k + 1 => by
      change scheduleLiftDeriv A d ((i₀.val : ℤ) + ((k + 1 : ℕ) : ℤ))
          (scheduleLiftIter A d i₀.val (k + 1) z₀) *
        scheduleLiftDerivIter A d i₀.val (k + 1) z₀ =
        (scheduleLiftDeriv A d ((((i₀.val + 1) % d.period : ℕ) : ℤ) + (k : ℤ))
          (scheduleLiftIter A d (((i₀.val + 1) % d.period : ℕ) : ℤ) k (scheduleLift A d i₀.val z₀)) *
        scheduleLiftDerivIter A d (((i₀.val + 1) % d.period : ℕ) : ℤ) k (scheduleLift A d i₀.val z₀)) *
          scheduleLiftDeriv A d i₀.val z₀
      rw [Matrix.mul_assoc, ← scheduleLiftDerivIter_succ_mod A d i₀ z₀ k,
        scheduleLiftIter_succ_mod A d i₀ z₀ k]
      simp only [Nat.cast_add, Nat.cast_one, ← scheduleLiftDeriv_mod_eq]

/-- One-step forward date-shifted canonical curve indexed at cyclic phase `(i₀.val + 1) % d.period`. -/
noncomputable def shiftOneFwdMod {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ E Y E' Y' : ℝ × ℝ} {d₀ : ℝ} (C : CanonicalStableCurve A d i₀.val z₀ E Y d₀)
    (hE : matApp (scheduleLiftDeriv A d i₀.val z₀) E = E')
    (hY : matApp (scheduleLiftDeriv A d i₀.val z₀) Y = Y') :
    CanonicalStableCurve A d (((i₀.val + 1) % d.period : ℕ) : ℤ) (scheduleLift A d i₀.val z₀)
      E' Y' d₀ where
  Γ i t := C.Γ (i + 1) t
  analytic i := C.analytic (i + 1)
  base := by
    have htr0 := C.transport 0 0; rw [add_zero] at htr0; rw [htr0, C.base]
  vel0 := by
    have htr : (fun t => C.Γ (0 + 1) t) = scheduleLift A d i₀.val ∘ C.Γ 0 :=
      funext fun t => by simpa [Function.comp] using C.transport 0 t
    have hΓ0 : HasDerivAt (C.Γ 0) Y 0 := by
      have h := (C.analytic 0 0 trivial).differentiableAt.hasDerivAt
      rwa [C.vel0] at h
    have hcomp := (hasFDerivAt_scheduleLift A d i₀.val (C.Γ 0 (0 : ℝ))).comp_hasDerivAt (0 : ℝ) hΓ0
    rw [C.base] at hcomp
    rw [htr, hcomp.deriv, matAppCLM_apply, hY]
  transport i t := by rw [scheduleLift_mod_eq]; exact C.transport (i + 1) t
  decay t := by
    obtain ⟨c, hc, K, hK⟩ := C.decay t
    refine ⟨c, hc, K * Real.exp (-c), fun n => ?_⟩
    have h := hK (n + 1); rw [scheduleLiftIter_succ_mod] at h
    calc norm2 (C.Γ ((n : ℤ) + 1) t - scheduleLiftIter A d _ n (scheduleLift A d i₀.val z₀))
        ≤ K * Real.exp (-c * ((n + 1 : ℕ) : ℝ)) := by exact_mod_cast h
      _ = K * Real.exp (-c) * Real.exp (-c * (n : ℝ)) := by
          push_cast; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  normalization t := by
    refine ((C.normalization t).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, scheduleLiftIter_succ_mod,
      scheduleLiftDerivIter_succ_mod, matApp_mul_eq, hE]

private lemma cos_canonicalRadianLift_fst (z : RadianTorus) :
    Real.cos (canonicalRadianLift z).1 = cosRad z.1 := by
  have h1 : ((canonicalRadianLift z).1 : RadianCircle) = z.1 :=
    congrArg Prod.fst (radianLiftProj_canonicalRadianLift z)
  rw [← h1]; exact (Real.cos_periodic.lift_coe _).symm

/-- One-step forward shift of a `CanonicalStableCurve` at `W` to `canonicalRadianLift W.stepFwd.point.2`,
preserving derivatives, shear steps, and exact torus transport. -/
private lemma exists_shiftOneFwd_curve {γ : ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ} {W : LabeledCrossing γ}
    (C_W : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val
      (canonicalRadianLift W.point.2) W.E W.Y B.det) :
    ∃ C_f : CanonicalStableCurve W.stepFwd.label.scale W.stepFwd.label.schedule
        W.stepFwd.point.1.val (canonicalRadianLift W.stepFwd.point.2)
        W.stepFwd.E W.stepFwd.Y B.det,
      (∀ i s, deriv (C_f.Γ i) s = deriv (C_W.Γ (i + 1)) s) ∧
      (∀ s, (W.stepFwd.point.1, radianLiftProj (C_f.Γ 0 s)) =
        scheduleMap W.label.scale W.label.schedule (W.point.1, radianLiftProj (C_W.Γ 0 s))) ∧
      (∀ s, deriv (C_f.Γ 0) s =
        matApp (scheduleDerivMat W.label.scale W.label.schedule
          (W.point.1, radianLiftProj (C_W.Γ 0 s))) (deriv (C_W.Γ 0) s)) ∧
      (∀ i : ℕ, curveShearStep B C_f i = curveShearStep B C_W (i + 1)) := by
  have hstep_deriv : scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val
      (canonicalRadianLift W.point.2) = scheduleDerivMat W.label.scale W.label.schedule W.point := by
    simp only [scheduleLiftDeriv, scheduleDerivMat, cos_canonicalRadianLift_fst, Int.natAbs_natCast]
  have hproj_fwd : radianLiftProj (canonicalRadianLift W.stepFwd.point.2) =
      radianLiftProj (scheduleLift W.label.scale W.label.schedule W.point.1.val
        (canonicalRadianLift W.point.2)) := by
    rw [radianLiftProj_canonicalRadianLift]
    have h := scheduleMap_iterate_lift W.label.scale W.label.schedule W.point.1
      (canonicalRadianLift W.point.2) 1
    simp only [Function.iterate_one, scheduleLiftIter, Nat.cast_zero, add_zero,
      radianLiftProj_canonicalRadianLift] at h
    exact congrArg Prod.snd h
  have hE_raw : matApp (scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val
      (canonicalRadianLift W.point.2)) W.E = W.stepFwd.E := by rw [hstep_deriv]; rfl
  have hY_raw : matApp (scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val
      (canonicalRadianLift W.point.2)) W.Y = W.stepFwd.Y := by rw [hstep_deriv]; rfl
  have hi1_eq : (⟨(W.point.1.val + 1) % W.label.schedule.period,
      Nat.mod_lt _ W.label.schedule.period_pos⟩ : Fin W.label.schedule.period) = W.stepFwd.point.1 := rfl
  let C_raw : CanonicalStableCurve W.stepFwd.label.scale W.stepFwd.label.schedule
      W.stepFwd.point.1.val (scheduleLift W.label.scale W.label.schedule W.point.1.val
        (canonicalRadianLift W.point.2)) W.stepFwd.E W.stepFwd.Y B.det :=
    shiftOneFwdMod C_W hE_raw hY_raw
  obtain ⟨C_f, _, _, hCf_shift, hCf_deriv, hCf_proj⟩ :=
    canonicalStableCurve_shift_period (i₀ := W.stepFwd.point.1) hproj_fwd C_raw
  refine ⟨C_f, fun i s => hCf_deriv i s, fun s => ?_, fun s => ?_, fun i => ?_⟩
  · have h2 : C_raw.Γ 0 s = scheduleLift W.label.scale W.label.schedule W.point.1.val (C_W.Γ 0 s) := by
      simpa [C_raw, shiftOneFwdMod] using C_W.transport 0 s
    have h3 := scheduleMap_iterate_lift W.label.scale W.label.schedule W.point.1 (C_W.Γ 0 s) 1
    simp only [Function.iterate_one, scheduleLiftIter, Nat.cast_zero, add_zero] at h3
    rw [h3, hCf_proj 0 s, h2]; rfl
  · have htr : C_W.Γ 1 = scheduleLift W.label.scale W.label.schedule W.point.1.val ∘ C_W.Γ 0 :=
      funext fun t => by simpa [Function.comp] using C_W.transport 0 t
    have hcomp := ((hasFDerivAt_scheduleLift W.label.scale W.label.schedule W.point.1.val (C_W.Γ 0 s)).comp_hasDerivAt
      s ((C_W.analytic 0 s trivial).differentiableAt.hasDerivAt)).deriv
    have hmat_eq : scheduleDerivMat W.label.scale W.label.schedule (W.point.1, radianLiftProj (C_W.Γ 0 s)) =
        scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val (C_W.Γ 0 s) := by
      simp only [scheduleDerivMat, scheduleLiftDeriv, radianLiftProj, cosRad,
        Real.cos_periodic.lift_coe, Int.natAbs_natCast]
    rw [hCf_deriv 0 s, hmat_eq]; change deriv (C_W.Γ 1) s = _
    rw [htr, hcomp, matAppCLM_apply]
  · funext s; unfold curveShearStep curveCompSeq
    have hd1 : deriv (C_f.Γ ((i : ℤ) + 1)) s = deriv (C_W.Γ (((i + 1 : ℕ) : ℤ) + 1)) s := by
      rw [hCf_deriv ((i : ℤ) + 1) s]; change deriv (C_W.Γ ((i : ℤ) + 1 + 1)) s = _
      congr 2
    have hd0 : deriv (C_f.Γ (i : ℤ)) s = deriv (C_W.Γ ((i + 1 : ℕ) : ℤ)) s := by
      rw [hCf_deriv (i : ℤ) s]; change deriv (C_W.Γ ((i : ℤ) + 1)) s = _
      congr 2
    rw [hd1, hd0]
    have hcos : Real.cos (C_f.Γ (i : ℤ) s).1 = Real.cos (C_W.Γ ((i + 1 : ℕ) : ℤ) s).1 := by
      rw [hCf_shift (i : ℤ) s]
      have h1 : (C_W.Γ ((i : ℤ) + 1) s).1 = (C_W.Γ ((i + 1 : ℕ) : ℤ) s).1 := by push_cast; rfl
      change Real.cos ((C_W.Γ ((i : ℤ) + 1) s).1 + _) = _
      rw [h1]; exact (Real.cos_periodic.int_mul _) _
    have hentry : W.label.schedule.entry ((W.stepFwd.point.1.val : ℤ) + (i : ℤ)).natAbs =
        W.label.schedule.entry ((W.point.1.val : ℤ) + ((i + 1 : ℕ) : ℤ)).natAbs := by
      change W.label.schedule.entry ((((W.point.1.val + 1) % W.label.schedule.period : ℕ) : ℤ) + (i : ℤ)).natAbs = _
      rw [schedule_entry_mod_eq]; push_cast; rfl
    have hmat : scheduleLiftDeriv W.stepFwd.label.scale W.stepFwd.label.schedule
        ((W.stepFwd.point.1.val : ℤ) + (i : ℤ)) (C_f.Γ (i : ℤ) s) =
        scheduleLiftDeriv W.label.scale W.label.schedule
        ((W.point.1.val : ℤ) + ((i + 1 : ℕ) : ℤ)) (C_W.Γ ((i + 1 : ℕ) : ℤ) s) := by
      change scheduleLiftDeriv W.label.scale W.label.schedule
          ((W.stepFwd.point.1.val : ℤ) + (i : ℤ)) (C_f.Γ (i : ℤ) s) = _
      unfold scheduleLiftDeriv; rw [hcos, hentry]
    rw [hmat]

/-- Polynomial `∑_{k<5} (u^(k)(0) / k!) X^k` matching `tay4 u`. -/
noncomputable def tay4Poly (u : ℝ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range 5, Polynomial.C (iteratedDeriv k u 0 / (Nat.factorial k : ℝ)) * Polynomial.X ^ k

lemma tay4Poly_eval (u : ℝ → ℝ) (x : ℝ) : (tay4Poly u).eval x = tay4 u x := by
  simp [tay4Poly, tay4, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

lemma tay4Poly_natDegree_le (u : ℝ → ℝ) : (tay4Poly u).natDegree ≤ 4 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]; refine ⟨Nat.zero_le 4, fun k hk => ?_⟩
  have h1 : (Polynomial.C (iteratedDeriv k u 0 / (Nat.factorial k : ℝ)) * Polynomial.X ^ k).natDegree ≤ k :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  exact h1.trans (by have := Finset.mem_range.mp hk; omega)

/-- One-step forward date shift changes `borelProfile` by a degree-`≤ 4` polynomial at every
regular argument (`R26` Proof L82). -/
lemma profile_stepFwd_covariant {γ : ℝ} (hR23 : RegularProfilesProp)
    {B : Matrix (Fin 2) (Fin 2) ℝ} {W : LabeledCrossing γ} {χ_W : ℝ}
    (hBW : B.det = W.label.multiplier)
    (hregW : IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ_W) :
    ∃ P₁ : Polynomial ℝ, P₁.natDegree ≤ 4 ∧
      ∀ (x : ℝ) (C_W : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val
          (canonicalRadianLift W.point.2) W.E W.Y B.det)
        (E_x : ℝ × ℝ) (χ_x : ℝ),
        B.det * det2 E_x (deriv (C_W.Γ 0) x) = 1 →
        IsScheduleRegular W.label.scale W.label.schedule
          (W.point.1, radianLiftProj (C_W.Γ 0 x)) E_x (deriv (C_W.Γ 0) x) χ_x →
        borelProfile B W.stepFwd.label.scale W.stepFwd.label.schedule
          W.stepFwd.point.1 (canonicalRadianLift W.stepFwd.point.2) W.stepFwd.Y x =
        borelProfile B W.label.scale W.label.schedule W.point.1
          (canonicalRadianLift W.point.2) W.Y x + P₁.eval x := by
  have hBne : B.det ≠ 0 := by rw [hBW]; exact W.label.multiplier_ne_zero
  obtain ⟨⟨C_W0, hCW0_sum, _⟩, hCW_uniq, _, _⟩ :=
    (hR23.1 W.label.schedule W.label.scale B W.label.scale_pos hBne).1
      W.point (canonicalRadianLift W.point.2) W.E W.Y χ_W
      (radianLiftProj_canonicalRadianLift W.point.2) hregW (by rw [hBW]; exact W.bracket_one)
  refine ⟨tay4Poly (curveShearStep B C_W0 0), tay4Poly_natDegree_le _, fun x C_W E_x χ_x hbr_x hreg_x => ?_⟩
  have hCW_eq : ∀ i, C_W.Γ i = C_W0.Γ i := fun i => funext (hCW_uniq C_W C_W0 i)
  have hU0_eq : curveShearStep B C_W 0 = curveShearStep B C_W0 0 := by
    funext s; unfold curveShearStep curveCompSeq
    simp only [Nat.cast_zero, zero_add, hCW_eq 1, hCW_eq 0]
  have hsum_W : Summable (fun i : ℕ => curveShearStep B C_W i x - tay4 (curveShearStep B C_W i) x) := by
    have hstep : ∀ i : ℕ, curveShearStep B C_W i = curveShearStep B C_W0 i := fun i => by
      funext s; unfold curveShearStep curveCompSeq; rw [hCW_eq ((i : ℤ) + 1), hCW_eq (i : ℤ)]
    simpa [hstep] using (hCW0_sum x).2
  obtain ⟨C_fwd, hCfwd_d, hCfwd_pt, hCfwd_Y, hstep_fwd⟩ := exists_shiftOneFwd_curve C_W
  have hreg_fwd : IsScheduleRegular W.stepFwd.label.scale W.stepFwd.label.schedule
      W.stepFwd.point W.stepFwd.E W.stepFwd.Y χ_W := isScheduleRegular_stepFwd hregW
  have hS_W := borelShearSeries_eq_of_regular hR23 W.label.scale_pos hBne
    (by rw [hBW]; exact W.bracket_one) (by simpa using hregW) C_W
  have hS_fwd := borelShearSeries_eq_of_regular hR23 W.stepFwd.label.scale_pos hBne
    (by rw [hBW]; exact W.stepFwd.bracket_one) (by simpa using hreg_fwd) C_fwd
  have hΓ_W := (borelGamma_eq_of_regular hR23 W.label.scale_pos hBne
    (by rw [hBW]; exact W.bracket_one) (by simpa using hregW)).2 C_W 0 x
  have hΓ_fwd := (borelGamma_eq_of_regular hR23 W.stepFwd.label.scale_pos hBne
    (by rw [hBW]; exact W.stepFwd.bracket_one) (by simpa using hreg_fwd)).2 C_fwd 0 x
  let W_x : LabeledCrossing γ :=
    { label := W.label, point := (W.point.1, radianLiftProj (C_W.Γ 0 x)),
      E := E_x, Y := deriv (C_W.Γ 0) x, bracket_one := by rw [← hBW]; exact hbr_x }
  have hreg_x_fwd : IsScheduleRegular W.label.scale W.label.schedule
      W_x.stepFwd.point W_x.stepFwd.E W_x.stepFwd.Y χ_x := isScheduleRegular_stepFwd hreg_x
  have hWx_pt : W_x.stepFwd.point = (W.stepFwd.point.1, radianLiftProj (C_fwd.Γ 0 x)) := (hCfwd_pt x).symm
  have hWx_Y : W_x.stepFwd.Y = deriv (C_fwd.Γ 0) x := (hCfwd_Y x).symm
  have hc_W : borelCurveCoeffC B W.label.scale W.label.schedule W.point.1 (canonicalRadianLift W.point.2) W.Y x =
      B.det * det2 (curveCompSeq B C_W 0 x) E_x := by
    unfold borelCurveCoeffC; rw [hΓ_W, hS_W.1 0 x]
    exact (borelExpandingE_eq_of_regular hBne hreg_x hbr_x).2.1
  have hc_fwd : borelCurveCoeffC B W.stepFwd.label.scale W.stepFwd.label.schedule W.stepFwd.point.1
      (canonicalRadianLift W.stepFwd.point.2) W.stepFwd.Y x =
      B.det * det2 (curveCompSeq B C_W 0 x) E_x + curveShearStep B C_W 0 x := by
    unfold borelCurveCoeffC; rw [hΓ_fwd, hS_fwd.1 0 x, ← hWx_pt, ← hWx_Y]
    change borelCoeffC B W.label.scale W.label.schedule W_x.stepFwd.point W_x.stepFwd.Y = _
    rw [(borelExpandingE_eq_of_regular hBne hreg_x_fwd (by rw [hBW]; exact W_x.stepFwd.bracket_one)).2.1]
    have hE_decomp : E_x = curveCompSeq B C_W 0 x +
        (B.det * det2 (curveCompSeq B C_W 0 x) E_x) • deriv (C_W.Γ 0) x := by
      have h1 := borelExpandingE_eq_of_regular hBne hreg_x hbr_x
      have h2 := h1.2.2
      unfold borelExpandingE at h2
      rw [h1.2.1] at h2
      exact h2.symm
    have hD1_eq : frameComp B W_x.stepFwd.Y = curveCompSeq B C_W 1 x := by
      rw [hWx_Y]; unfold curveCompSeq; rw [hCfwd_d 0 x]; rfl
    have hmat_eq : scheduleDerivMat W.label.scale W.label.schedule W_x.point =
        scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val (C_W.Γ 0 x) := by
      simp only [scheduleDerivMat, scheduleLiftDeriv, W_x, radianLiftProj, cosRad,
        Real.cos_periodic.lift_coe, Int.natAbs_natCast]
    have hD1_Y1 : B.det * det2 (curveCompSeq B C_W 1 x) (deriv (C_W.Γ 1) x) = 1 := by
      have hY1_ne : deriv (C_W.Γ 1) x ≠ 0 := by
        intro h0; have hbr1 := W_x.stepFwd.bracket_one
        have hY1_eq : W_x.stepFwd.Y = deriv (C_W.Γ 1) x := by rw [hWx_Y, hCfwd_d 0 x]; rfl
        rw [hY1_eq, h0] at hbr1; simp [det2] at hbr1
      have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBne
      have hBy : matApp B (deriv (C_W.Γ 1) x) ≠ 0 := by
        intro h0; apply hY1_ne
        have hm := congrArg (matApp B⁻¹) h0
        rw [← matApp_mul_eq, Matrix.nonsing_inv_mul B hu, matApp_one_eq] at hm
        exact Prod.ext (by simpa [matApp] using congrArg Prod.fst hm)
          (by simpa [matApp] using congrArg Prod.snd hm)
      have hdet_mat : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ),
          det2 (matApp M u) (matApp M v) = M.det * det2 u v := fun M u v => by
        rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
      unfold curveCompSeq frameComp
      rw [← hdet_mat B, ← matApp_mul_eq, Matrix.mul_nonsing_inv B hu, matApp_one_eq]
      let w := matApp B (deriv (C_W.Γ 1) x)
      have hsq_pos : w.1 ^ 2 + w.2 ^ 2 ≠ 0 := by
        intro h0; apply hBy
        have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
        have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
        exact Prod.ext h1 h2
      change (w.2 / (w.1 ^ 2 + w.2 ^ 2)) * w.2 - (-w.1 / (w.1 ^ 2 + w.2 ^ 2)) * w.1 = 1
      field_simp; ring
    have hMY0 : matApp (scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val (C_W.Γ 0 x))
        (deriv (C_W.Γ 0) x) = deriv (C_W.Γ 1) x := by
      rw [← hmat_eq]; change W_x.stepFwd.Y = _; rw [hWx_Y, hCfwd_d 0 x]; rfl
    rw [hD1_eq]; change B.det * det2 (curveCompSeq B C_W 1 x)
      (matApp (scheduleDerivMat W.label.scale W.label.schedule W_x.point) E_x) = _
    conv_lhs => rw [hmat_eq, hE_decomp]
    have hlin : matApp (scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val (C_W.Γ 0 x))
        (curveCompSeq B C_W 0 x + (B.det * det2 (curveCompSeq B C_W 0 x) E_x) • deriv (C_W.Γ 0) x) =
        matApp (scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val (C_W.Γ 0 x))
          (curveCompSeq B C_W 0 x) +
        (B.det * det2 (curveCompSeq B C_W 0 x) E_x) • deriv (C_W.Γ 1) x := by
      rw [← hMY0]; ext <;> simp [matApp] <;> ring
    rw [hlin]
    have hdet_add : det2 (curveCompSeq B C_W 1 x)
        (matApp (scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val (C_W.Γ 0 x))
          (curveCompSeq B C_W 0 x) +
        (B.det * det2 (curveCompSeq B C_W 0 x) E_x) • deriv (C_W.Γ 1) x) =
        det2 (curveCompSeq B C_W 1 x)
          (matApp (scheduleLiftDeriv W.label.scale W.label.schedule W.point.1.val (C_W.Γ 0 x))
            (curveCompSeq B C_W 0 x)) +
        (B.det * det2 (curveCompSeq B C_W 0 x) E_x) *
          det2 (curveCompSeq B C_W 1 x) (deriv (C_W.Γ 1) x) := by
      unfold det2; dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hdet_add, mul_add, ← mul_assoc, mul_comm B.det (B.det * det2 (curveCompSeq B C_W 0 x) E_x),
      mul_assoc, hD1_Y1, mul_one]
    unfold curveShearStep; simp only [Nat.cast_zero, zero_add, add_zero]; ring
  have hG_fwd : curveShearSeries B C_fwd x =
      curveShearSeries B C_W x - (curveShearStep B C_W 0 x - tay4 (curveShearStep B C_W 0) x) := by
    unfold curveShearSeries; simp_rw [hstep_fwd]; have hts := hsum_W.tsum_eq_zero_add; linarith
  unfold borelProfile
  rw [hc_fwd, hc_W, hS_fwd.2.2 x, hS_W.2.2 x, hG_fwd, tay4Poly_eval, ← hU0_eq]; ring

/-- One-step backward date shift changes `borelProfile` by a degree-`≤ 4` polynomial at every
regular argument, deduced from `profile_stepFwd_covariant` applied to `W.stepBwd`. -/
lemma profile_stepBwd_covariant {γ : ℝ} (hR23 : RegularProfilesProp)
    {B : Matrix (Fin 2) (Fin 2) ℝ} {W : LabeledCrossing γ} {χ_W : ℝ}
    (hBW : B.det = W.label.multiplier)
    (hregW : IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ_W) :
    ∃ P₁ : Polynomial ℝ, P₁.natDegree ≤ 4 ∧
      ∀ (x : ℝ) (C_W : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val
          (canonicalRadianLift W.point.2) W.E W.Y B.det)
        (E_x : ℝ × ℝ) (χ_x : ℝ),
        B.det * det2 E_x (deriv (C_W.Γ 0) x) = 1 →
        IsScheduleRegular W.label.scale W.label.schedule
          (W.point.1, radianLiftProj (C_W.Γ 0 x)) E_x (deriv (C_W.Γ 0) x) χ_x →
        borelProfile B W.stepBwd.label.scale W.stepBwd.label.schedule
          W.stepBwd.point.1 (canonicalRadianLift W.stepBwd.point.2) W.stepBwd.Y x =
        borelProfile B W.label.scale W.label.schedule W.point.1
          (canonicalRadianLift W.point.2) W.Y x + P₁.eval x := by
  have hBne : B.det ≠ 0 := by rw [hBW]; exact W.label.multiplier_ne_zero
  have hregB : IsScheduleRegular W.stepBwd.label.scale W.stepBwd.label.schedule
      W.stepBwd.point W.stepBwd.E W.stepBwd.Y χ_W := isScheduleRegular_stepBwd hregW
  obtain ⟨P₁, hP₁_deg, hP₁⟩ := profile_stepFwd_covariant hR23 (W := W.stepBwd) hBW hregB
  obtain ⟨⟨C_b, _, _⟩, _, _, _⟩ :=
    (hR23.1 W.stepBwd.label.schedule W.stepBwd.label.scale B W.stepBwd.label.scale_pos hBne).1
      W.stepBwd.point (canonicalRadianLift W.stepBwd.point.2) W.stepBwd.E W.stepBwd.Y χ_W
      (radianLiftProj_canonicalRadianLift W.stepBwd.point.2) hregB (by rw [hBW]; exact W.stepBwd.bracket_one)
  obtain ⟨C_bf, _, hCbf_pt, hCbf_Y, _⟩ := exists_shiftOneFwd_curve C_b
  obtain ⟨_, hCW_uniq, _, _⟩ :=
    (hR23.1 W.label.schedule W.label.scale B W.label.scale_pos hBne).1
      W.point (canonicalRadianLift W.point.2) W.E W.Y χ_W
      (radianLiftProj_canonicalRadianLift W.point.2) hregW (by rw [hBW]; exact W.bracket_one)
  refine ⟨-P₁, by simpa using hP₁_deg, fun x C_W E_x χ_x hbr_x hreg_x => ?_⟩
  have hbf_eq : W.stepBwd.stepFwd = W := stepFwd_stepBwd W
  -- Transport `C_bf` along `hbf_eq` to compare with `C_W` by uniqueness
  have hCbf_eq : ∀ s, C_bf.Γ 0 s = C_W.Γ 0 s := by
    have htr : ∀ (U : LabeledCrossing γ) (hU : U = W)
        (C_U : CanonicalStableCurve U.label.scale U.label.schedule U.point.1.val
          (canonicalRadianLift U.point.2) U.E U.Y B.det), ∀ s, C_U.Γ 0 s = C_W.Γ 0 s := by
      intro U hU C_U s; subst hU; exact hCW_uniq C_U C_W 0 s
    exact htr W.stepBwd.stepFwd hbf_eq C_bf
  have hCbf_d0 : deriv (C_bf.Γ 0) x = deriv (C_W.Γ 0) x :=
    congrArg (fun f => deriv f x) (funext hCbf_eq)
  let W_x : LabeledCrossing γ :=
    { label := W.label, point := (W.point.1, radianLiftProj (C_W.Γ 0 x)),
      E := E_x, Y := deriv (C_W.Γ 0) x, bracket_one := by rw [← hBW]; exact hbr_x }
  have hpt_b : W_x.stepBwd.point = (W.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x)) := by
    have hpt0 : (W.stepBwd.stepFwd.point.1, radianLiftProj (C_bf.Γ 0 x)) =
        scheduleMap W.label.scale W.label.schedule (W.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x)) := hCbf_pt x
    have h1 := congrArg (scheduleInvMap W.label.scale W.label.schedule) hpt0
    rw [scheduleInvMap_scheduleMap] at h1
    change scheduleInvMap W.label.scale W.label.schedule (W.point.1, radianLiftProj (C_W.Γ 0 x)) = _
    have hpt1 : (W.stepBwd.stepFwd.point.1, radianLiftProj (C_bf.Γ 0 x)) =
        (W.point.1, radianLiftProj (C_W.Γ 0 x)) :=
      Prod.ext (Fin.ext (congrArg (fun V : LabeledCrossing γ => V.point.1.val) hbf_eq))
        (congrArg radianLiftProj (hCbf_eq x))
    rw [← hpt1]; exact h1
  have hY_b : W_x.stepBwd.Y = deriv (C_b.Γ 0) x := by
    have hpt0 : (W.stepBwd.stepFwd.point.1, radianLiftProj (C_bf.Γ 0 x)) =
        scheduleMap W.label.scale W.label.schedule (W.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x)) := hCbf_pt x
    have hY0 : deriv (C_bf.Γ 0) x = matApp (scheduleDerivMat W.label.scale W.label.schedule
        (W.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x))) (deriv (C_b.Γ 0) x) := hCbf_Y x
    have hu : IsUnit (scheduleDerivMat W.label.scale W.label.schedule
        (W.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x))).det := by
      rw [scheduleDerivMat_det]; exact isUnit_one
    have h1 : matApp (scheduleInvDerivMat W.label.scale W.label.schedule
        (scheduleMap W.label.scale W.label.schedule (W.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x))))
        (deriv (C_bf.Γ 0) x) = deriv (C_b.Γ 0) x := by
      rw [hY0, ← matApp_mul_eq, scheduleInvDerivMat_scheduleMap, Matrix.nonsing_inv_mul _ hu,
        matApp_one_eq]
    have hpt1 : (W.stepBwd.stepFwd.point.1, radianLiftProj (C_bf.Γ 0 x)) =
        (W.point.1, radianLiftProj (C_W.Γ 0 x)) :=
      Prod.ext (Fin.ext (congrArg (fun V : LabeledCrossing γ => V.point.1.val) hbf_eq))
        (congrArg radianLiftProj (hCbf_eq x))
    rw [← hpt0, hpt1, hCbf_d0] at h1
    exact h1
  have hbr_b : B.det * det2 W_x.stepBwd.E (deriv (C_b.Γ 0) x) = 1 := by
    have hbr : W.label.multiplier * det2 W_x.stepBwd.E W_x.stepBwd.Y = 1 := W_x.stepBwd.bracket_one
    rw [← hBW] at hbr
    rwa [← hY_b]
  have hres := hP₁ x C_b W_x.stepBwd.E χ_x hbr_b
    (by rw [← hpt_b, ← hY_b]; exact isScheduleRegular_stepBwd hreg_x)
  rw [hbf_eq] at hres
  rw [Polynomial.eval_neg]; linarith

/-- Integer date shifts change `borelProfile` by a degree-`≤ 4` polynomial (`R26` Proof L82). -/
lemma profile_shiftDate_covariant {γ : ℝ} (hR23 : RegularProfilesProp)
    {B : Matrix (Fin 2) (Fin 2) ℝ} :
    ∀ (m : ℤ) (W : LabeledCrossing γ) (χ_W : ℝ),
      B.det = W.label.multiplier →
      IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ_W →
      ∃ P_m : Polynomial ℝ, P_m.natDegree ≤ 4 ∧
        ∀ (x : ℝ) (C_W : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val
            (canonicalRadianLift W.point.2) W.E W.Y B.det)
          (E_x : ℝ × ℝ) (χ_x : ℝ),
          B.det * det2 E_x (deriv (C_W.Γ 0) x) = 1 →
          IsScheduleRegular W.label.scale W.label.schedule
            (W.point.1, radianLiftProj (C_W.Γ 0 x)) E_x (deriv (C_W.Γ 0) x) χ_x →
          borelProfile B (W.shiftDate m).label.scale (W.shiftDate m).label.schedule
            (W.shiftDate m).point.1 (canonicalRadianLift (W.shiftDate m).point.2)
            (W.shiftDate m).Y x =
          borelProfile B W.label.scale W.label.schedule W.point.1
            (canonicalRadianLift W.point.2) W.Y x + P_m.eval x := by
  have hstep_bwd_curve : ∀ {U : LabeledCrossing γ} {χ_U : ℝ}
      (hBU : B.det = U.label.multiplier)
      (hregU : IsScheduleRegular U.label.scale U.label.schedule U.point U.E U.Y χ_U)
      {x : ℝ} (C_U : CanonicalStableCurve U.label.scale U.label.schedule U.point.1.val
        (canonicalRadianLift U.point.2) U.E U.Y B.det)
      {E_x : ℝ × ℝ} {χ_x : ℝ} (hbr_x : B.det * det2 E_x (deriv (C_U.Γ 0) x) = 1)
      (hreg_x : IsScheduleRegular U.label.scale U.label.schedule
        (U.point.1, radianLiftProj (C_U.Γ 0 x)) E_x (deriv (C_U.Γ 0) x) χ_x),
      ∃ (C_b : CanonicalStableCurve U.stepBwd.label.scale U.stepBwd.label.schedule
          U.stepBwd.point.1.val (canonicalRadianLift U.stepBwd.point.2) U.stepBwd.E U.stepBwd.Y B.det)
        (E_b : ℝ × ℝ),
        B.det * det2 E_b (deriv (C_b.Γ 0) x) = 1 ∧
        IsScheduleRegular U.stepBwd.label.scale U.stepBwd.label.schedule
          (U.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x)) E_b (deriv (C_b.Γ 0) x) χ_x := by
    intro U χ_U hBU hregU x C_U E_x χ_x hbr_x hreg_x
    have hBne : B.det ≠ 0 := by rw [hBU]; exact U.label.multiplier_ne_zero
    have hregB := isScheduleRegular_stepBwd hregU
    obtain ⟨⟨C_b, _, _⟩, _, _, _⟩ :=
      (hR23.1 U.stepBwd.label.schedule U.stepBwd.label.scale B U.stepBwd.label.scale_pos hBne).1
        U.stepBwd.point (canonicalRadianLift U.stepBwd.point.2) U.stepBwd.E U.stepBwd.Y χ_U
        (radianLiftProj_canonicalRadianLift U.stepBwd.point.2) hregB (by rw [hBU]; exact U.stepBwd.bracket_one)
    obtain ⟨C_bf, _, hCbf_pt, hCbf_Y, _⟩ := exists_shiftOneFwd_curve C_b
    obtain ⟨_, hCU_uniq, _, _⟩ :=
      (hR23.1 U.label.schedule U.label.scale B U.label.scale_pos hBne).1
        U.point (canonicalRadianLift U.point.2) U.E U.Y χ_U
        (radianLiftProj_canonicalRadianLift U.point.2) hregU (by rw [hBU]; exact U.bracket_one)
    have hbf_eq := stepFwd_stepBwd U
    have hCbf_eq : ∀ s, C_bf.Γ 0 s = C_U.Γ 0 s := by
      have htr : ∀ (V : LabeledCrossing γ) (hV : V = U)
          (C_V : CanonicalStableCurve V.label.scale V.label.schedule V.point.1.val
            (canonicalRadianLift V.point.2) V.E V.Y B.det), ∀ s, C_V.Γ 0 s = C_U.Γ 0 s := by
        intro V hV C_V s; subst hV; exact hCU_uniq C_V C_U 0 s
      exact htr U.stepBwd.stepFwd hbf_eq C_bf
    let U_x : LabeledCrossing γ :=
      { label := U.label, point := (U.point.1, radianLiftProj (C_U.Γ 0 x)),
        E := E_x, Y := deriv (C_U.Γ 0) x, bracket_one := by rw [← hBU]; exact hbr_x }
    have hpt1 : (U.stepBwd.stepFwd.point.1, radianLiftProj (C_bf.Γ 0 x)) =
        (U.point.1, radianLiftProj (C_U.Γ 0 x)) :=
      Prod.ext (Fin.ext (congrArg (fun V : LabeledCrossing γ => V.point.1.val) hbf_eq))
        (congrArg radianLiftProj (hCbf_eq x))
    have hpt_b : U_x.stepBwd.point = (U.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x)) := by
      have hpt0 : (U.stepBwd.stepFwd.point.1, radianLiftProj (C_bf.Γ 0 x)) =
          scheduleMap U.label.scale U.label.schedule (U.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x)) := hCbf_pt x
      have h1 := congrArg (scheduleInvMap U.label.scale U.label.schedule) hpt0
      rw [scheduleInvMap_scheduleMap] at h1
      change scheduleInvMap U.label.scale U.label.schedule (U.point.1, radianLiftProj (C_U.Γ 0 x)) = _
      rw [← hpt1]; exact h1
    have hY_b : U_x.stepBwd.Y = deriv (C_b.Γ 0) x := by
      have hpt0 : (U.stepBwd.stepFwd.point.1, radianLiftProj (C_bf.Γ 0 x)) =
          scheduleMap U.label.scale U.label.schedule (U.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x)) := hCbf_pt x
      have hY0 : deriv (C_bf.Γ 0) x = matApp (scheduleDerivMat U.label.scale U.label.schedule
          (U.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x))) (deriv (C_b.Γ 0) x) := hCbf_Y x
      have hu : IsUnit (scheduleDerivMat U.label.scale U.label.schedule
          (U.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x))).det := by
        rw [scheduleDerivMat_det]; exact isUnit_one
      have h1 : matApp (scheduleInvDerivMat U.label.scale U.label.schedule
          (scheduleMap U.label.scale U.label.schedule (U.stepBwd.point.1, radianLiftProj (C_b.Γ 0 x))))
          (deriv (C_bf.Γ 0) x) = deriv (C_b.Γ 0) x := by
        rw [hY0, ← matApp_mul_eq, scheduleInvDerivMat_scheduleMap, Matrix.nonsing_inv_mul _ hu,
          matApp_one_eq]
      have hCbf_d0 : deriv (C_bf.Γ 0) x = deriv (C_U.Γ 0) x :=
        congrArg (fun f => deriv f x) (funext hCbf_eq)
      rw [← hpt0, hpt1, hCbf_d0] at h1
      exact h1
    refine ⟨C_b, U_x.stepBwd.E, ?_, by rw [← hpt_b, ← hY_b]; exact isScheduleRegular_stepBwd hreg_x⟩
    have hbr : U.label.multiplier * det2 U_x.stepBwd.E U_x.stepBwd.Y = 1 := U_x.stepBwd.bracket_one
    rw [← hBU] at hbr
    rwa [← hY_b]
  intro m; cases m with
  | ofNat k =>
      induction k with
      | zero => intro W _ _ _; exact ⟨0, by simp, fun _ _ _ _ _ _ => by simp [shiftDate_zero]⟩
      | succ k ih =>
          intro W χ_W hBW hregW
          obtain ⟨P₁, hP₁_deg, hP₁⟩ := profile_stepFwd_covariant hR23 hBW hregW
          obtain ⟨P_k, hPk_deg, hPk⟩ := ih W.stepFwd χ_W hBW (isScheduleRegular_stepFwd hregW)
          refine ⟨P₁ + P_k, (Polynomial.natDegree_add_le _ _).trans (max_le hP₁_deg hPk_deg),
            fun x C_W E_x χ_x hbr_x hreg_x => ?_⟩
          obtain ⟨C_f, _, hCf_pt, hCf_Y, _⟩ := exists_shiftOneFwd_curve C_W
          let W_x : LabeledCrossing γ :=
            { label := W.label, point := (W.point.1, radianLiftProj (C_W.Γ 0 x)),
              E := E_x, Y := deriv (C_W.Γ 0) x, bracket_one := by rw [← hBW]; exact hbr_x }
          have hsh : W.shiftDate (Int.ofNat (k + 1)) = W.stepFwd.shiftDate (Int.ofNat k) := by
            change W.shiftDate ((k + 1 : ℕ) : ℤ) = W.stepFwd.shiftDate (k : ℤ)
            rw [show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by push_cast; ring, ← shiftDate_add]; rfl
          have hbr_f : B.det * det2 W_x.stepFwd.E (deriv (C_f.Γ 0) x) = 1 := by
            have hbr : W.label.multiplier * det2 W_x.stepFwd.E W_x.stepFwd.Y = 1 := W_x.stepFwd.bracket_one
            rw [← hBW] at hbr
            rwa [hCf_Y x]
          rw [hsh, hPk x C_f W_x.stepFwd.E χ_x hbr_f
            (by rw [hCf_pt x, hCf_Y x]; exact isScheduleRegular_stepFwd hreg_x),
            hP₁ x C_W E_x χ_x hbr_x hreg_x, Polynomial.eval_add]; ring
  | negSucc k =>
      induction k with
      | zero => exact fun W χ_W hBW hregW => profile_stepBwd_covariant hR23 hBW hregW
      | succ k ih =>
          intro W χ_W hBW hregW
          obtain ⟨P₁, hP₁_deg, hP₁⟩ := profile_stepBwd_covariant hR23 hBW hregW
          obtain ⟨P_k, hPk_deg, hPk⟩ := ih W.stepBwd χ_W hBW (isScheduleRegular_stepBwd hregW)
          refine ⟨P₁ + P_k, (Polynomial.natDegree_add_le _ _).trans (max_le hP₁_deg hPk_deg),
            fun x C_W E_x χ_x hbr_x hreg_x => ?_⟩
          obtain ⟨C_b, E_b, hbr_b, hreg_b⟩ := hstep_bwd_curve hBW hregW C_W hbr_x hreg_x
          have hsh : W.shiftDate (Int.negSucc (k + 1)) = W.stepBwd.shiftDate (Int.negSucc k) := by
            rw [show Int.negSucc (k + 1) = -1 + Int.negSucc k by omega, ← shiftDate_add]; rfl
          rw [hsh, hPk x C_b E_b χ_x hbr_b hreg_b, hP₁ x C_W E_x χ_x hbr_x hreg_x,
            Polynomial.eval_add]; ring

/-- **Main Affine Profile Covariance Theorem `(C)` (`R26` eq. `(C)`, Proof L82)**:
Recentering `X` by `a`, scaling by `b > 0`, and shifting date by `m : ℤ` transforms `borelProfile`
as `b⁻² * borelProfile B X (a + b * x) + P.eval x` with `P.natDegree ≤ 4` at every regular `x`. -/
theorem profile_affine_covariant {γ : ℝ} (hR23 : RegularProfilesProp)
    {B : Matrix (Fin 2) (Fin 2) ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hBdet : B.det = X.label.multiplier)
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (canonicalRadianLift X.point.2) X.E X.Y B.det)
    {a b : ℝ} (hb : 0 < b)
    {E_a : ℝ × ℝ} {χ_a : ℝ}
    (hbr_a : B.det * det2 E_a (deriv (C.Γ 0) a) = 1)
    (hreg_a : IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 a)) E_a (deriv (C.Γ 0) a) χ_a)
    (m : ℤ) :
    let W_ab : LabeledCrossing γ :=
      ({ label := X.label
         point := (X.point.1, radianLiftProj (C.Γ 0 a))
         E := b⁻¹ • E_a
         Y := b • deriv (C.Γ 0) a
         bracket_one := by
           have h1 : det2 (b⁻¹ • E_a) (b • deriv (C.Γ 0) a) = det2 E_a (deriv (C.Γ 0) a) := by
             unfold det2; change (b⁻¹ * E_a.1) * (b * (deriv (C.Γ 0) a).2) -
               (b⁻¹ * E_a.2) * (b * (deriv (C.Γ 0) a).1) = _
             calc _ = (b⁻¹ * b) * (E_a.1 * (deriv (C.Γ 0) a).2 - E_a.2 * (deriv (C.Γ 0) a).1) := by ring
               _ = _ := by rw [inv_mul_cancel₀ hb.ne', one_mul]
           rw [h1, ← hBdet]; exact hbr_a } : LabeledCrossing γ).shiftDate m
    ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
      ∀ x : ℝ, ∀ (E_x : ℝ × ℝ) (χ_x : ℝ),
        B.det * det2 E_x (deriv (C.Γ 0) (a + b * x)) = 1 →
        IsScheduleRegular X.label.scale X.label.schedule
          (X.point.1, radianLiftProj (C.Γ 0 (a + b * x))) E_x (deriv (C.Γ 0) (a + b * x)) χ_x →
        borelProfile B W_ab.label.scale W_ab.label.schedule W_ab.point.1
          (canonicalRadianLift W_ab.point.2) W_ab.Y x =
        (b ^ 2)⁻¹ * borelProfile B X.label.scale X.label.schedule X.point.1
          (canonicalRadianLift X.point.2) X.Y (a + b * x) + P.eval x := by
  dsimp only
  have hBne : B.det ≠ 0 := by rw [hBdet]; exact X.label.multiplier_ne_zero
  obtain ⟨⟨C₀, hC₀_sum, _⟩, hC_uniq, _, hrecenter⟩ :=
    (hR23.1 X.label.schedule X.label.scale B X.label.scale_pos hBne).1
      X.point (canonicalRadianLift X.point.2) X.E X.Y χ
      (radianLiftProj_canonicalRadianLift X.point.2) hreg (by rw [hBdet]; exact X.bracket_one)
  obtain ⟨C_a, hCa_eq⟩ := hrecenter C a E_a χ_a hreg_a hbr_a
  obtain ⟨_, _, hscale_a, _⟩ :=
    (hR23.1 X.label.schedule X.label.scale B X.label.scale_pos hBne).1
      (X.point.1, radianLiftProj (C.Γ 0 a)) (C.Γ 0 a) E_a (deriv (C.Γ 0) a) χ_a rfl hreg_a hbr_a
  obtain ⟨C_ab_raw, hCab_eq⟩ := hscale_a C_a b hb.ne'
  have hCab_full : ∀ (i : ℤ) (x : ℝ), C_ab_raw.Γ i x = C.Γ i (a + b * x) := fun i x => by
    rw [hCab_eq i x, hCa_eq i (b * x)]
  have hCab_deriv : ∀ (i : ℤ) (x : ℝ), deriv (C_ab_raw.Γ i) x = b • deriv (C.Γ i) (a + b * x) := by
    intro i x
    have hfun : C_ab_raw.Γ i = fun s => C.Γ i (a + b * s) := funext (hCab_full i)
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => a + b * s) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).const_add a
    have hcomp := ((C.analytic i (a + b * x) trivial).differentiableAt.hasDerivAt).scomp x hlin
    exact hcomp.deriv
  have hD_ab : ∀ (i : ℤ) (x : ℝ), curveCompSeq B C_ab_raw i x = b⁻¹ • curveCompSeq B C i (a + b * x) :=
    fun i x => by unfold curveCompSeq; rw [hCab_deriv i x, frameComp_smul B hb.ne']
  have hU_ab : ∀ (i : ℕ) (x : ℝ), curveShearStep B C_ab_raw i x = (b ^ 2)⁻¹ * curveShearStep B C i (a + b * x) := by
    intro i x; unfold curveShearStep
    rw [hD_ab ((i : ℤ) + 1) x, hD_ab (i : ℤ) x, hCab_full (i : ℤ) x]
    have hms : matApp (scheduleLiftDeriv X.label.scale X.label.schedule
        ((X.point.1.val : ℤ) + (i : ℤ)) (C.Γ (i : ℤ) (a + b * x)))
        (b⁻¹ • curveCompSeq B C (i : ℤ) (a + b * x)) =
      b⁻¹ • matApp (scheduleLiftDeriv X.label.scale X.label.schedule
        ((X.point.1.val : ℤ) + (i : ℤ)) (C.Γ (i : ℤ) (a + b * x)))
        (curveCompSeq B C (i : ℤ) (a + b * x)) := by ext <;> simp [matApp] <;> ring
    rw [hms]; unfold det2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hdet_scale : ∀ u v : ℝ × ℝ, det2 (b⁻¹ • u) (b • v) = det2 u v := fun u v => by
    unfold det2; change (b⁻¹ * u.1) * (b * v.2) - (b⁻¹ * u.2) * (b * v.1) = _
    calc _ = (b⁻¹ * b) * (u.1 * v.2 - u.2 * v.1) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hb.ne', one_mul]
  have hbr_ab : B.det * det2 (b⁻¹ • E_a) (b • deriv (C.Γ 0) a) = 1 := by rw [hdet_scale]; exact hbr_a
  let W₀_ab : LabeledCrossing γ :=
    { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 a)),
      E := b⁻¹ • E_a, Y := b • deriv (C.Γ 0) a, bracket_one := by rw [← hBdet]; exact hbr_ab }
  have hreg_ab : IsScheduleRegular W₀_ab.label.scale W₀_ab.label.schedule
      W₀_ab.point W₀_ab.E W₀_ab.Y χ_a := by
    let W₀ : LabeledCrossing γ :=
      { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 a)),
        E := E_a, Y := deriv (C.Γ 0) a, bracket_one := by rw [← hBdet]; exact hbr_a }
    simpa [W₀, W₀_ab, LabeledCrossing.heightShift, Real.exp_neg, Real.exp_log hb] using
      isScheduleRegular_heightShift (X := W₀) hreg_a (Real.log b)
  obtain ⟨C_ab, _, _, hCab_shift, hCab_d, hCab_p⟩ :=
    canonicalStableCurve_shift_period (i₀ := X.point.1)
      (radianLiftProj_canonicalRadianLift (radianLiftProj (C.Γ 0 a))) C_ab_raw
  have hU_ab_eq : ∀ i : ℕ, curveShearStep B C_ab i = curveShearStep B C_ab_raw i := fun i => by
    funext s; unfold curveShearStep curveCompSeq
    rw [hCab_d ((i : ℤ) + 1) s, hCab_d (i : ℤ) s]
    have hcos : Real.cos (C_ab.Γ (i : ℤ) s).1 = Real.cos (C_ab_raw.Γ (i : ℤ) s).1 := by
      rw [hCab_shift (i : ℤ) s]; exact (Real.cos_periodic.int_mul _) _
    simp only [scheduleLiftDeriv, hcos]
  obtain ⟨⟨C_ab₀, hCab₀_sum, _⟩, hCab_uniq, _, _⟩ :=
    (hR23.1 X.label.schedule X.label.scale B X.label.scale_pos hBne).1
      W₀_ab.point (canonicalRadianLift W₀_ab.point.2) W₀_ab.E W₀_ab.Y χ_a
      (radianLiftProj_canonicalRadianLift W₀_ab.point.2) hreg_ab hbr_ab
  have hsum_ab : ∀ x : ℝ, Summable (fun i : ℕ => curveShearStep B C_ab_raw i x - tay4 (curveShearStep B C_ab_raw i) x) := by
    intro x
    have heq : ∀ i : ℤ, C_ab.Γ i = C_ab₀.Γ i := fun i => funext (hCab_uniq C_ab C_ab₀ i)
    have hstep : ∀ i : ℕ, curveShearStep B C_ab_raw i = curveShearStep B C_ab₀ i := fun i => by
      rw [← hU_ab_eq i]; funext s; unfold curveShearStep curveCompSeq; rw [heq ((i : ℤ) + 1), heq (i : ℤ)]
    simpa [hstep] using (hCab₀_sum x).2
  have hsum_C : ∀ x : ℝ, Summable (fun i : ℕ => curveShearStep B C i x - tay4 (curveShearStep B C i) x) := by
    intro x
    have heq : ∀ i : ℤ, C.Γ i = C₀.Γ i := fun i => funext (hC_uniq C C₀ i)
    have hstep : ∀ i : ℕ, curveShearStep B C i = curveShearStep B C₀ i := fun i => by
      funext s; unfold curveShearStep curveCompSeq; rw [heq ((i : ℤ) + 1), heq (i : ℤ)]
    simpa [hstep] using (hC₀_sum x).2
  let P_n : ℕ → Polynomial ℝ := fun N =>
    ∑ i ∈ Finset.range N,
      (Polynomial.C ((b ^ 2)⁻¹) * (tay4Poly (curveShearStep B C i)).comp (Polynomial.C a + Polynomial.C b * Polynomial.X) -
        tay4Poly (curveShearStep B C_ab_raw i))
  have hPn_deg : ∀ N, (P_n N).natDegree ≤ 4 := fun N => by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le 4, fun i _ => ?_⟩
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (tay4Poly_natDegree_le _))
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have hlin_deg : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact Polynomial.natDegree_comp_le.trans (by have := tay4Poly_natDegree_le (curveShearStep B C i); nlinarith)
  have hPn_tend : ∀ x : ℝ, Tendsto (fun N => (P_n N).eval x) atTop
      (𝓝 (curveShearSeries B C_ab_raw x - (b ^ 2)⁻¹ * curveShearSeries B C (a + b * x))) := fun x => by
    have heq : ∀ N, (P_n N).eval x =
        (∑ i ∈ Finset.range N, (curveShearStep B C_ab_raw i x - tay4 (curveShearStep B C_ab_raw i) x)) -
        (b ^ 2)⁻¹ * (∑ i ∈ Finset.range N, (curveShearStep B C i (a + b * x) -
          tay4 (curveShearStep B C i) (a + b * x))) := fun N => by
      simp only [P_n, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        tay4Poly_eval, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hU_ab i x]; ring
    simp_rw [heq]
    exact (hsum_ab x).hasSum.tendsto_sum_nat.sub
      (((hsum_C (a + b * x)).hasSum.tendsto_sum_nat).const_mul (b ^ 2)⁻¹)
  obtain ⟨P_ab, hPab_deg, hPab_eq⟩ := exists_poly_deg_le_four_of_tendsto hPn_deg hPn_tend
  obtain ⟨P_m, hPm_deg, hPm⟩ := profile_shiftDate_covariant hR23 m W₀_ab χ_a hBdet hreg_ab
  refine ⟨P_ab + P_m, (Polynomial.natDegree_add_le _ _).trans (max_le hPab_deg hPm_deg),
    fun x E_x χ_x hbr_x hreg_x => ?_⟩
  have hbr_x_ab : B.det * det2 (b⁻¹ • E_x) (deriv (C_ab.Γ 0) x) = 1 := by
    rw [hCab_d 0 x, hCab_deriv 0 x, hdet_scale]; exact hbr_x
  have hreg_x_ab : IsScheduleRegular W₀_ab.label.scale W₀_ab.label.schedule
      (W₀_ab.point.1, radianLiftProj (C_ab.Γ 0 x)) (b⁻¹ • E_x) (deriv (C_ab.Γ 0) x) χ_x := by
    rw [hCab_p 0 x, hCab_full 0 x, hCab_d 0 x, hCab_deriv 0 x]
    let W_x : LabeledCrossing γ :=
      { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 (a + b * x))),
        E := E_x, Y := deriv (C.Γ 0) (a + b * x), bracket_one := by rw [← hBdet]; exact hbr_x }
    simpa [W_x, W₀_ab, LabeledCrossing.heightShift, Real.exp_neg, Real.exp_log hb] using
      isScheduleRegular_heightShift (X := W_x) hreg_x (Real.log b)
  rw [hPm x C_ab (b⁻¹ • E_x) χ_x hbr_x_ab hreg_x_ab]
  have hS_X := borelShearSeries_eq_of_regular hR23 X.label.scale_pos hBne
    (by rw [hBdet]; exact X.bracket_one) (by simpa using hreg) C
  have hS_ab := borelShearSeries_eq_of_regular hR23 W₀_ab.label.scale_pos hBne
    hbr_ab (by simpa using hreg_ab) C_ab
  have hΓ_X := (borelGamma_eq_of_regular hR23 X.label.scale_pos hBne
    (by rw [hBdet]; exact X.bracket_one) (by simpa using hreg)).2 C 0 (a + b * x)
  have hΓ_ab := (borelGamma_eq_of_regular hR23 W₀_ab.label.scale_pos hBne
    hbr_ab (by simpa using hreg_ab)).2 C_ab 0 x
  have hc_X : borelCurveCoeffC B X.label.scale X.label.schedule X.point.1 (canonicalRadianLift X.point.2)
      X.Y (a + b * x) = B.det * det2 (curveCompSeq B C 0 (a + b * x)) E_x := by
    unfold borelCurveCoeffC; rw [hΓ_X, hS_X.1 0 (a + b * x)]
    exact (borelExpandingE_eq_of_regular hBne hreg_x hbr_x).2.1
  have hc_ab : borelCurveCoeffC B W₀_ab.label.scale W₀_ab.label.schedule W₀_ab.point.1
      (canonicalRadianLift W₀_ab.point.2) W₀_ab.Y x =
      (b ^ 2)⁻¹ * (B.det * det2 (curveCompSeq B C 0 (a + b * x)) E_x) := by
    unfold borelCurveCoeffC; rw [hΓ_ab, hS_ab.1 0 x]
    rw [(borelExpandingE_eq_of_regular hBne hreg_x_ab hbr_x_ab).2.1, hCab_d 0 x, hCab_deriv 0 x,
      frameComp_smul B hb.ne']
    unfold curveCompSeq det2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hG_ab_eq : curveShearSeries B C_ab x = curveShearSeries B C_ab_raw x := by
    unfold curveShearSeries; simp_rw [hU_ab_eq]
  unfold borelProfile
  rw [hc_ab, hc_X, hS_ab.2.2 x, hS_X.2.2 (a + b * x), hG_ab_eq, Polynomial.eval_add]
  have hP := hPab_eq x; linarith

end SmallParameterStandardMap.R27.Step6
