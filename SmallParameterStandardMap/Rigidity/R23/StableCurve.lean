module

public import SmallParameterStandardMap.Defs
public import SmallParameterStandardMap.KAM.Strip
public import SmallParameterStandardMap.Rigidity.CanonicalCurve
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Rat.Denumerable

@[expose] public section

/-!
# Track 5 (`R23`, `e80a1618e318dc09`): Regular Analytic Profiles and Signed Secants

This module (`R23/Core`) establishes Parts 1–3 of `RegularProfilesProp`; Part 4 and the
assembled `regularProfiles_proof` live in `R23/Part4*.lean` and the aggregator `R23.lean`:
1. **Part 1 (`CanonicalStableCurve`)**: existence, nonvanishing real velocity, uniqueness,
   speed scaling, and regular-argument recentering of canonical stable curves;
2. **Part 2 (`curveShearSeries` & Lipschitz jet charts)**: normal convergence and global
   real-analyticity of the degree-4-corrected shear series `G`, plus countable Borel
   jet charts on `[-R, R]` with Lipschitz dependence of `(Γ_0, D_0, G)` on `(A, z_lift, Γ'(0), Γ''(0))`;
3. **Part 3 (`scheduleSignedSecant` & past cutoff `m_cut`)**: absolute convergence and linearity
   of `W_x(V, a)`, Lipschitz dependence of `(e_x, c_x)` on `{m_cut ≤ M}`, and signed secant
   convergence `det2 e_x (e_seq n) / ρ_seq n → W_x(V, a)`;
4. **Part 4 (Full-set transfer)**: transfer of null-set avoidance, invariant-set membership,
   and regularity to Lebesgue-a.e. canonical argument at `scheduleArea`-a.e. regular center.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Topology Matrix

namespace SmallParameterStandardMap.Rigidity.R23

open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-! ### 1. Matrix inverses, radian projection identities, and schedule orbit lifts -/

/-- Explicit `2 × 2` inverse formula `B.det⁻¹ • !![B 1 1, -B 0 1; -B 1 0, B 0 0]`. -/
noncomputable def matInv2 (B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  B.det⁻¹ • !![B 1 1, -B 0 1; -B 1 0, B 0 0]

lemma mul_matInv2 {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    B * matInv2 B = 1 := by
  have hB' : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matInv2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · have hEq : B 0 0 * ((B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ * B 1 1) +
        -(B 0 1 * ((B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ * B 1 0)) =
        (B 0 0 * B 1 1 - B 0 1 * B 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ := by ring
    rw [hEq, mul_inv_cancel₀ hB']
  · ring
  · ring
  · have hEq : -(B 1 0 * ((B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ * B 0 1)) +
        B 1 1 * ((B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ * B 0 0) =
        (B 0 0 * B 1 1 - B 0 1 * B 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ := by ring
    rw [hEq, mul_inv_cancel₀ hB']

lemma matInv2_mul {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    matInv2 B * B = 1 := by
  have hB' : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matInv2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · have hEq : (B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ * B 1 1 * B 0 0 +
        -((B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ * B 0 1 * B 1 0) =
        (B 0 0 * B 1 1 - B 0 1 * B 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ := by ring
    rw [hEq, mul_inv_cancel₀ hB']
  · ring
  · ring
  · have hEq : -((B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ * B 1 0 * B 0 1) +
        (B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ * B 0 0 * B 1 1 =
        (B 0 0 * B 1 1 - B 0 1 * B 1 0) * (B 0 0 * B 1 1 - B 0 1 * B 1 0)⁻¹ := by ring
    rw [hEq, mul_inv_cancel₀ hB']

lemma inv_eq_matInv2 {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    B⁻¹ = matInv2 B :=
  Matrix.inv_eq_right_inv (mul_matInv2 hB)

lemma mul_inv_of_det_ne_zero {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    B * B⁻¹ = 1 := by
  rw [inv_eq_matInv2 hB, mul_matInv2 hB]

lemma inv_mul_of_det_ne_zero {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    B⁻¹ * B = 1 := by
  rw [inv_eq_matInv2 hB, matInv2_mul hB]

lemma det_inv_of_det_ne_zero {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    B⁻¹.det = B.det⁻¹ := by
  have h := congrArg Matrix.det (mul_inv_of_det_ne_zero hB)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact eq_inv_of_mul_eq_one_right h

@[simp] lemma det2R_eq_det2 : det2R = det2 := rfl
@[simp] lemma eucNorm2_eq_norm2 : eucNorm2 = norm2 := rfl
@[simp] lemma matAppR_eq_matApp : matAppR = matApp := rfl

lemma matApp_one (v : ℝ × ℝ) : matApp 1 v = v := matAppR_one v

lemma matApp_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matApp (M * N) v = matApp M (matApp N v) := matAppR_mul M N v

lemma det2_matApp (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := det2R_matAppR M u v

lemma sq_norm2 (u : ℝ × ℝ) : (norm2 u) ^ 2 = normSq2 u :=
  Real.sq_sqrt (by dsimp [normSq2]; positivity)

lemma matApp_inv_matApp {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) (v : ℝ × ℝ) :
    matApp B⁻¹ (matApp B v) = v := by
  rw [← matApp_mul, inv_mul_of_det_ne_zero hB, matApp_one]

lemma matApp_matApp_inv {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) (v : ℝ × ℝ) :
    matApp B (matApp B⁻¹ v) = v := by
  rw [← matApp_mul, mul_inv_of_det_ne_zero hB, matApp_one]

lemma norm2_zero_iff (u : ℝ × ℝ) : norm2 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hsq : u.1 ^ 2 + u.2 ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp h
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact Prod.ext h1 h2
  · rintro rfl
    simp [norm2, normSq2]

lemma normSq2_pos_of_ne_zero {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < normSq2 u := by
  by_contra h
  have h0 : normSq2 u = 0 := le_antisymm (not_lt.mp h) (by dsimp [normSq2]; positivity)
  apply hu
  dsimp [normSq2] at h0
  have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  exact Prod.ext h1 h2

lemma norm2_pos_of_ne_zero {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < norm2 u :=
  Real.sqrt_pos.mpr (normSq2_pos_of_ne_zero hu)

lemma norm2_smul (c : ℝ) (u : ℝ × ℝ) : norm2 (c • u) = |c| * norm2 u := by
  have hsq : normSq2 (c • u) = c ^ 2 * normSq2 u := by
    simp [normSq2]; ring
  rw [norm2, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← norm2]

lemma norm2_neg (u : ℝ × ℝ) : norm2 (-u) = norm2 u := by
  simpa using norm2_smul (-1) u

lemma norm2_add_le (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have hnonneg : 0 ≤ norm2 u + norm2 v :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  have hcs : u.1 * v.1 + u.2 * v.2 ≤ norm2 u * norm2 v := by
    have h1 : 0 ≤ (norm2 u * norm2 v) ^ 2 - (u.1 * v.1 + u.2 * v.2) ^ 2 := by
      rw [mul_pow, sq_norm2, sq_norm2]
      dsimp [normSq2]
      nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    have h2 : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by linarith
    exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsq1 : (norm2 u) ^ 2 = normSq2 u := sq_norm2 u
  have hsq2 : (norm2 v) ^ 2 = normSq2 v := sq_norm2 v
  dsimp [normSq2] at hsq1 hsq2 ⊢
  nlinarith

lemma norm2_sub_le (u v : ℝ × ℝ) : norm2 (u - v) ≤ norm2 u + norm2 v := by
  simpa [sub_eq_add_neg, norm2_neg] using norm2_add_le u (-v)

lemma det2_eucComp_self {y : ℝ × ℝ} (hy : y ≠ 0) :
    det2 (eucComp y) y = 1 := by
  have hpos : normSq2 y ≠ 0 := (normSq2_pos_of_ne_zero hy).ne'
  simp [det2, eucComp, normSq2] at hpos ⊢
  field_simp [hpos]
  ring

lemma frameComp_det2_self {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {y : ℝ × ℝ} (hy : y ≠ 0) :
    B.det * det2 (frameComp B y) y = 1 := by
  have hBy : matApp B y ≠ 0 := by
    intro h0
    apply hy
    rw [← matApp_inv_matApp hB y, h0]
    simp [matApp]
  have hdet : det2 (frameComp B y) y = B⁻¹.det * det2 (eucComp (matApp B y)) (matApp B y) := by
    calc det2 (matApp B⁻¹ (eucComp (matApp B y))) y
        = det2 (matApp B⁻¹ (eucComp (matApp B y))) (matApp B⁻¹ (matApp B y)) := by
          rw [matApp_inv_matApp hB y]
      _ = B⁻¹.det * det2 (eucComp (matApp B y)) (matApp B y) :=
          det2R_matAppR B⁻¹ _ _
  rw [hdet, det_inv_of_det_ne_zero hB, det2_eucComp_self hBy, mul_one, mul_inv_cancel₀ hB]

lemma sineRad_coe (x : ℝ) : sineRad (x : RadianCircle) = Real.sin x :=
  Real.sin_periodic.lift_coe x

lemma cosRad_coe (x : ℝ) : cosRad (x : RadianCircle) = Real.cos x :=
  Real.cos_periodic.lift_coe x

/-- Parity/periodicity of `SineSchedule.entry` with `Int.natAbs`: since `d.period ∈ {1, 2}`,
`d.entry m.natAbs` depends only on `m % d.period`. -/
lemma entry_natAbs_emod (d : SineSchedule) (m : ℤ) :
    d.entry m.natAbs = d.entry (m % (d.period : ℤ)).toNat := by
  cases d with
  | constant => simp [SineSchedule.entry]
  | alternating γ =>
    simp only [SineSchedule.entry, SineSchedule.period]
    have hpar : (m.natAbs % 2 = 0) ↔ ((m % 2).toNat % 2 = 0) := by
      omega
    by_cases h : m.natAbs % 2 = 0
    · simp [h, hpar.mp h]
    · simp [h, mt hpar.mpr h]

lemma entry_natAbs_add_period (d : SineSchedule) (m : ℤ) :
    d.entry (m + (d.period : ℤ)).natAbs = d.entry m.natAbs := by
  rw [entry_natAbs_emod, entry_natAbs_emod (d := d) (m := m)]
  congr 2
  cases d <;> simp [SineSchedule.period]

lemma entry_bound (d : SineSchedule) :
    ∃ d_max : ℝ, 1 ≤ d_max ∧ ∀ m : ℕ, |d.entry m| ≤ d_max := by
  refine ⟨max 1 (|d.entry 0| + |d.entry 1|), le_max_left _ _, fun m => ?_⟩
  cases d with
  | constant =>
    simp [SineSchedule.entry]
  | alternating γ =>
    by_cases h : m % 2 = 0
    · simp [SineSchedule.entry, h]
    · refine le_trans ?_ (le_max_right _ _)
      simp [SineSchedule.entry, h]

/-- Kick sequence `K_seq j = A * d.entry (i₀ + j).natAbs` associated to `(A, d, i₀)`. -/
noncomputable def scheduleKickSeq (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (j : ℤ) : ℝ :=
  A * d.entry (i₀ + j).natAbs

lemma sineStepR_eq_scheduleLift (A : ℝ) (d : SineSchedule) (i₀ j : ℤ) (z : ℝ × ℝ) :
    sineStepR (scheduleKickSeq A d i₀) j z = scheduleLift A d (i₀ + j) z := rfl

lemma sineStepInvR_eq_scheduleLiftInv (A : ℝ) (d : SineSchedule) (i₀ j : ℤ) (w : ℝ × ℝ) :
    sineStepInvR (scheduleKickSeq A d i₀) j w = scheduleLiftInv A d (i₀ + j) w := rfl

lemma sineDerivMat_eq_scheduleLiftDeriv (A : ℝ) (d : SineSchedule) (i₀ j : ℤ) (z : ℝ × ℝ) :
    sineDerivMat (scheduleKickSeq A d i₀) j z = scheduleLiftDeriv A d (i₀ + j) z := rfl

lemma sineOrbit_eq_scheduleLiftIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (n : ℕ) :
    sineOrbit (scheduleKickSeq A d i₀) z₀ n = scheduleLiftIter A d i₀ n z₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sineOrbit, scheduleLiftIter, ih, sineStepR_eq_scheduleLift]

lemma sineDerivProd_eq_scheduleLiftDerivIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ)
    (z₀ : ℝ × ℝ) (n : ℕ) :
    sineDerivProd (scheduleKickSeq A d i₀) z₀ n = scheduleLiftDerivIter A d i₀ n z₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sineDerivProd, scheduleLiftDerivIter, ih,
      sineOrbit_eq_scheduleLiftIter, sineDerivMat_eq_scheduleLiftDeriv]

lemma scheduleLiftInv_left_inv (A : ℝ) (d : SineSchedule) (j : ℤ) (z : ℝ × ℝ) :
    scheduleLiftInv A d j (scheduleLift A d j z) = z := by
  have h := sineStepInvR_step (fun _ => A * d.entry j.natAbs) 0 z
  dsimp [sineStepInvR, sineStepR] at h
  exact h

lemma scheduleLift_right_inv (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) :
    scheduleLift A d j (scheduleLiftInv A d j w) = w := by
  have h := sineStepR_inv (fun _ => A * d.entry j.natAbs) 0 w
  dsimp [sineStepInvR, sineStepR] at h
  exact h

lemma scheduleTwoSidedOrb_zero (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) :
    scheduleTwoSidedOrb A d i₀ z₀ 0 = z₀ := rfl

lemma scheduleTwoSidedOrb_step (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ : ℝ × ℝ) (j : ℤ) :
    scheduleTwoSidedOrb A d i₀ z₀ (j + 1) =
      scheduleLift A d (i₀ + j) (scheduleTwoSidedOrb A d i₀ z₀ j) := by
  cases j with
  | ofNat n =>
    change scheduleLiftIter A d i₀ (n + 1) z₀ =
      scheduleLift A d (i₀ + (n : ℤ)) (scheduleLiftIter A d i₀ n z₀)
    rfl
  | negSucc k =>
    cases k with
    | zero =>
      change z₀ = scheduleLift A d (i₀ + (-1 : ℤ)) (scheduleLiftPast A d i₀ 1 z₀)
      have hidx : i₀ + (-1 : ℤ) = i₀ - ((0 + 1 : ℕ) : ℤ) := by omega
      rw [hidx]
      exact (scheduleLift_right_inv A d _ z₀).symm
    | succ k =>
      have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
      rw [h1]
      change scheduleLiftPast A d i₀ (k + 1) z₀ =
        scheduleLift A d (i₀ + Int.negSucc (k + 1)) (scheduleLiftPast A d i₀ (k + 2) z₀)
      have hidx : i₀ + Int.negSucc (k + 1) = i₀ - ((k + 2 : ℕ) : ℤ) := by omega
      rw [hidx]
      exact (scheduleLift_right_inv A d _ (scheduleLiftPast A d i₀ (k + 1) z₀)).symm

lemma radianCircle_coe_add (x y : ℝ) :
    ((x + y : ℝ) : RadianCircle) = (x : RadianCircle) + (y : RadianCircle) :=
  QuotientAddGroup.mk_add _ x y

lemma radianCircle_coe_sub (x y : ℝ) :
    ((x - y : ℝ) : RadianCircle) = (x : RadianCircle) - (y : RadianCircle) :=
  QuotientAddGroup.mk_sub _ x y

/-- Projection of `scheduleLift` onto `Fin d.period × RadianTorus`. -/
lemma scheduleMap_lift (A : ℝ) (d : SineSchedule) (i : Fin d.period) (z : ℝ × ℝ) :
    scheduleMap A d (i, radianLiftProj z) =
      (⟨(i.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩,
        radianLiftProj (scheduleLift A d i.val z)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp only [scheduleMap, radianLiftProj, scheduleLift, sineRad_coe]
      have h2 : (2 * z.1 + A * d.entry (i.val : ℤ).natAbs * Real.sin z.1 - z.2 : ℝ) =
          (z.1 + z.1) - z.2 + (A * d.entry i.val * Real.sin z.1) := by
        simp [Int.natAbs_natCast]; ring
      rw [h2, radianCircle_coe_add, radianCircle_coe_sub, radianCircle_coe_add]
    · rfl

/-- Iterated forward projection of `scheduleLiftIter` onto `Fin d.period × RadianTorus`. -/
lemma scheduleMap_iter_lift (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z₀ : ℝ × ℝ) (n : ℕ) :
    (scheduleMap A d)^[n] (i₀, radianLiftProj z₀) =
      (⟨(i₀.val + n) % d.period, Nat.mod_lt _ d.period_pos⟩,
        radianLiftProj (scheduleLiftIter A d i₀.val n z₀)) := by
  induction n with
  | zero =>
    apply Prod.ext
    · ext; simp [Nat.mod_eq_of_lt i₀.isLt]
    · rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, scheduleMap_lift]
    apply Prod.ext
    · ext; cases d <;> simp [SineSchedule.period] <;> omega
    · apply congrArg radianLiftProj
      simp only [scheduleLift, scheduleLiftIter]
      have hent : d.entry (((i₀.val + n) % d.period : ℕ) : ℤ).natAbs =
          d.entry ((i₀.val : ℤ) + (n : ℤ)).natAbs := by
        rw [entry_natAbs_emod, entry_natAbs_emod (d := d) (m := (i₀.val : ℤ) + (n : ℤ))]
        congr 2
        cases d <;> simp [SineSchedule.period]
      rw [hent]

lemma scheduleDerivMat_lift (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z₀ : ℝ × ℝ) (n : ℕ) :
    scheduleDerivMat A d ((scheduleMap A d)^[n] (i₀, radianLiftProj z₀)) =
      scheduleLiftDeriv A d ((i₀.val : ℤ) + (n : ℤ)) (scheduleLiftIter A d i₀.val n z₀) := by
  rw [scheduleMap_iter_lift]
  simp only [scheduleDerivMat, radianLiftProj, cosRad_coe, scheduleLiftDeriv]
  have hent : d.entry ((i₀.val + n) % d.period) =
      d.entry ((i₀.val : ℤ) + (n : ℤ)).natAbs := by
    have h1 : d.entry ((i₀.val + n) % d.period) =
        d.entry (((i₀.val + n) % d.period : ℕ) : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
    rw [h1, entry_natAbs_emod, entry_natAbs_emod (d := d) (m := (i₀.val : ℤ) + (n : ℤ))]
    congr 2
    cases d <;> simp [SineSchedule.period]
  rw [hent]

lemma cocycleProdGen_eq_scheduleLiftDerivIter (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (z_lift : ℝ × ℝ) (hz : radianLiftProj z_lift = z.2)
    (n : ℕ) :
    cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n =
      scheduleLiftDerivIter A d z.1.val n z_lift := by
  have hzeq : z = (z.1, radianLiftProj z_lift) := Prod.ext rfl hz.symm
  rw [hzeq]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [cocycleProdGen, scheduleLiftDerivIter, ih, scheduleDerivMat_lift]

/-- Two-sided inverse relation between `scheduleMap` and `scheduleInvMap`. -/
lemma scheduleInvMap_left_inv (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleInvMap A d (scheduleMap A d x) = x := by
  rcases x with ⟨i, q, p⟩
  have hb : 0 < d.period := d.period_pos
  have hi : i.val < d.period := i.isLt
  have hidx : (((i.val + 1) % d.period + d.period - 1) % d.period) = i.val := by
    cases d <;> simp [SineSchedule.period] at hi ⊢ <;> omega
  apply Prod.ext
  · ext
    simp only [scheduleInvMap, scheduleRev, scheduleMap]
    rw [hidx]
    cases d <;> simp [SineSchedule.period] at hi ⊢ <;> omega
  · apply Prod.ext
    · simp [scheduleInvMap, scheduleRev, scheduleMap]
    · simp only [scheduleInvMap, scheduleRev, scheduleMap, hidx]
      abel

lemma scheduleMap_right_inv (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) :
    scheduleMap A d (scheduleInvMap A d w) = w := by
  rcases w with ⟨i, q, p⟩
  have hi : i.val < d.period := i.isLt
  have hidx : (((i.val + d.period - 1) % d.period + 1) % d.period) = i.val := by
    cases d <;> simp [SineSchedule.period] at hi ⊢ <;> omega
  apply Prod.ext
  · ext
    simp only [scheduleMap, scheduleInvMap, scheduleRev]
    cases d <;> simp [SineSchedule.period] at hi ⊢ <;> omega
  · apply Prod.ext
    · simp only [scheduleMap, scheduleInvMap, scheduleRev]
      have hent : d.entry (((i.val + d.period - 1) % d.period + 1) % d.period + d.period - 1
          |> (· % d.period)) = d.entry ((i.val + d.period - 1) % d.period) := by
        rw [hidx]
      -- Simplify sheet index in `scheduleInvMap`
      have hprev : ((((i.val + d.period - 1) % d.period + 1) % d.period + d.period - 1) % d.period) =
          (i.val + d.period - 1) % d.period := by
        rw [hidx]
      rw [hprev]
      abel
    · simp [scheduleMap, scheduleInvMap, scheduleRev]

/-- Backward projection of `scheduleLiftPast` onto `Fin d.period × RadianTorus`. -/
lemma scheduleInvMap_iter_lift (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (z₀ : ℝ × ℝ) (k : ℕ) :
    (scheduleInvMap A d)^[k] (i₀, radianLiftProj z₀) =
      (⟨(((i₀.val : ℤ) - (k : ℤ)) % (d.period : ℤ)).toNat, by
          cases d
          · simp [SineSchedule.period]
          · simp [SineSchedule.period]; omega⟩,
        radianLiftProj (scheduleLiftPast A d i₀.val k z₀)) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    apply Prod.ext
    · ext
      have hi : i₀.val < d.period := i₀.isLt
      cases d <;> simp [SineSchedule.period] at hi ⊢ <;> omega
    · rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    set idx_k : Fin d.period :=
      ⟨(((i₀.val : ℤ) - (k : ℤ)) % (d.period : ℤ)).toNat, by
        cases d
        · simp [SineSchedule.period]
        · simp [SineSchedule.period]; omega⟩
    set idx_k1 : Fin d.period :=
      ⟨(((i₀.val : ℤ) - ((k + 1 : ℕ) : ℤ)) % (d.period : ℤ)).toNat, by
        cases d
        · simp [SineSchedule.period]
        · simp [SineSchedule.period]; omega⟩
    rw [← scheduleInvMap_left_inv A d (idx_k1, radianLiftProj (scheduleLiftPast A d i₀.val (k + 1) z₀))]
    apply congrArg (scheduleInvMap A d)
    rw [scheduleMap_lift]
    apply Prod.ext
    · ext
      have hi : i₀.val < d.period := i₀.isLt
      dsimp [idx_k, idx_k1]
      cases d
      · simp [SineSchedule.period] at hi ⊢
      · simp [SineSchedule.period] at hi ⊢; omega
    · apply congrArg radianLiftProj
      have hent : d.entry idx_k1.val =
          d.entry ((i₀.val : ℤ) - ((k + 1 : ℕ) : ℤ)).natAbs := by
        rw [entry_natAbs_emod (d := d) (m := (i₀.val : ℤ) - ((k + 1 : ℕ) : ℤ))]
      have hlift_eq : scheduleLift A d idx_k1.val (scheduleLiftPast A d i₀.val (k + 1) z₀) =
          scheduleLift A d ((i₀.val : ℤ) - ((k + 1 : ℕ) : ℤ))
            (scheduleLiftPast A d i₀.val (k + 1) z₀) := by
        simp [scheduleLift, hent]
      rw [hlift_eq]
      exact (scheduleLift_right_inv A d _ _).symm

/-- Backward cocycle action agrees with `scheduleVecPast`. -/
lemma cocycleProdGen_inv_eq_scheduleVecPast (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (z_lift v₀ : ℝ × ℝ)
    (hz : radianLiftProj z_lift = z.2) (k : ℕ) :
    matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z k) v₀ =
      scheduleVecPast A d z.1.val z_lift v₀ k := by
  have hzeq : z = (z.1, radianLiftProj z_lift) := Prod.ext rfl hz.symm
  rw [hzeq]
  induction k with
  | zero => simp [cocycleProdGen, scheduleVecPast, matApp]
  | succ k ih =>
    simp only [cocycleProdGen, scheduleVecPast]
    rw [matApp_mul, ih]
    congr 1
    rw [scheduleInvDerivMat, ← Function.iterate_succ_apply' (scheduleInvMap A d) k,
      scheduleInvMap_iter_lift]
    congr 1
    have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
    simp only [scheduleDerivMat, radianLiftProj, cosRad_coe, scheduleLiftDeriv,
      scheduleTwoSidedOrb, hneg]
    have hent : d.entry ((((z.1.val : ℤ) - ((k + 1 : ℕ) : ℤ)) % (d.period : ℤ)).toNat) =
        d.entry ((z.1.val : ℤ) + Int.negSucc k).natAbs := by
      have hidx : (z.1.val : ℤ) + Int.negSucc k = (z.1.val : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
      rw [hidx, entry_natAbs_emod]
    rw [hent]

/-! ### 2. `CanonicalStableCurve`: existence, nonvanishing velocity, uniqueness, scaling, recentering -/

/-- Construct `RegularOrbitData` from `IsScheduleRegular` and `d₀ * det2 E Y = 1`. -/
noncomputable def mkRegularOrbitData {A : ℝ} {d : SineSchedule}
    (hA : 0 < A) {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1) :
    RegularOrbitData :=
  let d_max := max 1 (|d.entry 0| + |d.entry 1|)
  { K_seq := scheduleKickSeq A d z.1.val
    K_max := A * d_max
    K_max_nonneg := mul_nonneg hA.le (le_trans zero_le_one (le_max_left _ _))
    K_bound := fun j => by
      simp only [scheduleKickSeq, abs_mul, abs_of_pos hA]
      apply mul_le_mul_of_nonneg_left _ hA.le
      cases d with
      | constant => simp [d_max, SineSchedule.entry]
      | alternating γ =>
        by_cases h : (z.1.val + (j : ℤ)).natAbs % 2 = 0
        · simp [d_max, SineSchedule.entry, h]
        · refine le_trans ?_ (le_max_right _ _)
          simp [SineSchedule.entry, h]
    z₀ := z_lift
    E := E
    Y := Y
    χ := χ
    χ_pos := hreg.1
    d₀ := d₀
    d₀_ne := hd₀
    bracket_one := hbr
    rate_E := by
      simpa [sineDerivProd_eq_scheduleLiftDerivIter,
        ← cocycleProdGen_eq_scheduleLiftDerivIter A d z z_lift hz] using hreg.2.2.1
    rate_Y := by
      simpa [sineDerivProd_eq_scheduleLiftDerivIter,
        ← cocycleProdGen_eq_scheduleLiftDerivIter A d z z_lift hz] using hreg.2.2.2.1 }

/-- Canonical stable curve built from `RegularOrbitData`. -/
noncomputable def mkCanonicalCurve {A : ℝ} {d : SineSchedule}
    (hA : 0 < A) {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1) :
    CanonicalStableCurve A d z.1.val z_lift E Y d₀ :=
  let D := mkRegularOrbitData hA hd₀ hz hreg hbr
  { Γ := D.Γ
    analytic := D.analytic_Γ
    base := D.Γ_zero_zero
    vel0 := D.deriv_Γ_zero
    transport := fun i t => by
      simpa [D, mkRegularOrbitData, sineStepR_eq_scheduleLift] using D.Γ_transport i t
    decay := fun t => by
      obtain ⟨c, hc, C, hC⟩ := D.Γ_decay t
      refine ⟨c, hc, C, fun n => ?_⟩
      simpa [D, mkRegularOrbitData, sineOrbit_eq_scheduleLiftIter] using hC n
    normalization := fun t => by
      simpa [D, mkRegularOrbitData, RegularOrbitData.E_seq,
        sineOrbit_eq_scheduleLiftIter, sineDerivProd_eq_scheduleLiftDerivIter] using
        D.Γ_normalization t }

/-- Flexible frame bound at ANY slack `0 < ε'`: `norm2 E_n ≤ K * exp ((χ + ε') n)` and
`norm2 Y_n ≤ K * exp ((-χ + ε') n)`. -/
lemma exists_frameConst_eps (D : RegularOrbitData) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ K : ℝ, 1 ≤ K ∧
      (∀ n : ℕ, norm2 (D.E_seq n) ≤ K * Real.exp ((D.χ + ε') * n)) ∧
      (∀ n : ℕ, norm2 (D.Y_seq n) ≤ K * Real.exp ((-D.χ + ε') * n)) := by
  have hE_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (eucNorm2 (D.E_seq n)) / (n : ℝ) < D.χ + ε' :=
    D.rate_E.eventually (gt_mem_nhds (by linarith))
  have hY_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (eucNorm2 (D.Y_seq n)) / (n : ℝ) < -D.χ + ε' :=
    D.rate_Y.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hE_ev hY_ev
  obtain ⟨N₁, hN₁⟩ := hE_ev
  obtain ⟨N₂, hN₂⟩ := hY_ev
  set N := max (max N₁ N₂) 1
  let term : ℕ → ℝ := fun m =>
    norm2 (D.E_seq m) * Real.exp (-((D.χ + ε') * m)) +
    norm2 (D.Y_seq m) * Real.exp (-((-D.χ + ε') * m))
  have htn : ∀ m, 0 ≤ term m := fun m => by
    dsimp [term]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
  set K := 1 + ∑ m ∈ Finset.range N, term m
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ∑ m ∈ Finset.range N, term m := Finset.sum_nonneg fun m _ => htn m
    dsimp [K]; linarith
  refine ⟨K, hK1, fun n => ?_, fun n => ?_⟩
  · by_cases hn : n < N
    · have hs : term n ≤ K := by
        have := Finset.single_le_sum (fun m _ => htn m) (Finset.mem_range.mpr hn)
        dsimp [K]; linarith
      have h1 : norm2 (D.E_seq n) * Real.exp (-((D.χ + ε') * n)) ≤ K := by
        have : 0 ≤ norm2 (D.Y_seq n) * Real.exp (-((-D.χ + ε') * n)) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
        dsimp [term] at hs; linarith
      calc norm2 (D.E_seq n)
          = (norm2 (D.E_seq n) * Real.exp (-((D.χ + ε') * n))) * Real.exp ((D.χ + ε') * n) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ K * Real.exp ((D.χ + ε') * n) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    · have hnN : N ≤ n := not_lt.mp hn
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnN)
      have hpos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hnN))
      have hlt := (div_lt_iff₀ hpos).mp (hN₁ n hn1)
      have hexp : norm2 (D.E_seq n) ≤ Real.exp ((D.χ + ε') * n) := by
        rw [← eucNorm2_eq_norm2, ← Real.exp_log (D.E_seq_norm_pos n)]
        exact Real.exp_le_exp.mpr hlt.le
      calc norm2 (D.E_seq n) ≤ 1 * Real.exp ((D.χ + ε') * n) := by simpa using hexp
        _ ≤ K * Real.exp ((D.χ + ε') * n) :=
            mul_le_mul_of_nonneg_right hK1 (Real.exp_nonneg _)
  · by_cases hn : n < N
    · have hs : term n ≤ K := by
        have := Finset.single_le_sum (fun m _ => htn m) (Finset.mem_range.mpr hn)
        dsimp [K]; linarith
      have h1 : norm2 (D.Y_seq n) * Real.exp (-((-D.χ + ε') * n)) ≤ K := by
        have : 0 ≤ norm2 (D.E_seq n) * Real.exp (-((D.χ + ε') * n)) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
        dsimp [term] at hs; linarith
      calc norm2 (D.Y_seq n)
          = (norm2 (D.Y_seq n) * Real.exp (-((-D.χ + ε') * n))) * Real.exp ((-D.χ + ε') * n) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ K * Real.exp ((-D.χ + ε') * n) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    · have hnN : N ≤ n := not_lt.mp hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnN)
      have hpos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hnN))
      have hlt := (div_lt_iff₀ hpos).mp (hN₂ n hn2)
      have hexp : norm2 (D.Y_seq n) ≤ Real.exp ((-D.χ + ε') * n) := by
        rw [← eucNorm2_eq_norm2, ← Real.exp_log (D.Y_seq_norm_pos n)]
        exact Real.exp_le_exp.mpr hlt.le
      calc norm2 (D.Y_seq n) ≤ 1 * Real.exp ((-D.χ + ε') * n) := by simpa using hexp
        _ ≤ K * Real.exp ((-D.χ + ε') * n) :=
            mul_le_mul_of_nonneg_right hK1 (Real.exp_nonneg _)

/-- Cramer resolution of any vector `v : ℝ × ℝ` in the basis `(D.E_seq n, D.Y_seq n)`. -/
lemma cramer_decomp (D : RegularOrbitData) (n : ℕ) (v : ℝ × ℝ) :
    v = (D.d₀ * det2 v (D.Y_seq n)) • D.E_seq n +
        (D.d₀ * det2 (D.E_seq n) v) • D.Y_seq n := by
  have hbr : D.d₀ * det2 (D.E_seq n) (D.Y_seq n) = 1 := by
    rw [← det2R_eq_det2, D.det_EY_eq n]
    exact mul_inv_cancel₀ D.d₀_ne
  apply Prod.ext
  · have : D.d₀ * det2 v (D.Y_seq n) * (D.E_seq n).1 +
        D.d₀ * det2 (D.E_seq n) v * (D.Y_seq n).1 =
        v.1 * (D.d₀ * det2 (D.E_seq n) (D.Y_seq n)) := by
      simp [det2]; ring
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [this, hbr, mul_one]
  · have : D.d₀ * det2 v (D.Y_seq n) * (D.E_seq n).2 +
        D.d₀ * det2 (D.E_seq n) v * (D.Y_seq n).2 =
        v.2 * (D.d₀ * det2 (D.E_seq n) (D.Y_seq n)) := by
      simp [det2]; ring
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [this, hbr, mul_one]

/-- Real nonlinear step remainder `f_n(z_n + w) - f_n(z_n) - Df_n(z_n) w`. -/
noncomputable def sineNonlinR (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) (n : ℕ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (K_seq n * (Real.sin ((sineOrbit K_seq z₀ n).1 + w.1) -
    Real.sin (sineOrbit K_seq z₀ n).1 -
    Real.cos (sineOrbit K_seq z₀ n).1 * w.1), 0)

lemma toC2_sineNonlinR (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) (n : ℕ) (w : ℝ × ℝ) :
    toC2 (sineNonlinR K_seq z₀ n w) = sineNonlin K_seq z₀ n (toC2 w) := by
  apply Prod.ext
  · simp [toC2, sineNonlinR, sineNonlin, sinRem]
  · simp [toC2, sineNonlinR, sineNonlin]

lemma sineStepR_centered (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) (n : ℕ) (w : ℝ × ℝ) :
    sineStepR K_seq n (sineOrbit K_seq z₀ n + w) =
      sineOrbit K_seq z₀ (n + 1) +
        matApp (sineDerivMat K_seq n (sineOrbit K_seq z₀ n)) w +
        sineNonlinR K_seq z₀ n w := by
  apply Prod.ext
  · simp [sineStepR, sineOrbit, matApp, sineDerivMat, sineNonlinR]; ring
  · simp [sineStepR, sineOrbit, matApp, sineDerivMat, sineNonlinR]

lemma norm2_sineNonlinR_le {K_seq : ℤ → ℝ} {K_max : ℝ}
    (hK : ∀ j : ℕ, |K_seq j| ≤ K_max) (hK0 : 0 ≤ K_max)
    (z₀ : ℝ × ℝ) (n : ℕ) (w : ℝ × ℝ) :
    norm2 (sineNonlinR K_seq z₀ n w) ≤ K_max * (norm2 w) ^ 2 := by
  -- Use elementary real mean-value bound `|sin(q + x) - sin q - cos q * x| ≤ x²` for all `x : ℝ`!
  have hsin_rem : ∀ q x : ℝ, |Real.sin (q + x) - Real.sin q - Real.cos q * x| ≤ x ^ 2 := by
    intro q x
    let g : ℝ → ℝ := fun s => Real.sin (q + s) - Real.sin q - Real.cos q * s
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ s : ℝ, HasDerivAt g ((Real.cos (q + s) - Real.cos q)) s := by
      intro s
      have h1 : HasDerivAt (fun u => Real.sin (q + u)) (Real.cos (q + s)) s := by
        have hc := (Real.hasDerivAt_sin (q + s)).comp s ((hasDerivAt_id s).const_add q)
        rw [mul_one] at hc
        exact hc
      have h2 : HasDerivAt (fun u => Real.cos q * u) (Real.cos q) s := by
        have hc := (hasDerivAt_id s).const_mul (Real.cos q)
        rw [mul_one] at hc
        exact hc
      exact (h1.sub_const (Real.sin q)).sub h2
    have hcos_lip : ∀ s : ℝ, |Real.cos (q + s) - Real.cos q| ≤ |s| := by
      intro s
      have := Real.lipschitzWith_cos.dist_le_mul (q + s) q
      simpa [Real.dist_eq] using this
    -- Apply mean value inequality on `[min 0 x, max 0 x]` with derivative bound `|x|`
    have hmv : ‖g x - g 0‖ ≤ |x| * ‖x - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (hderiv s).hasDerivWithinAt) (fun s hs => ?_) (convex_uIcc 0 x)
        Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs]
      refine (hcos_lip s).trans ?_
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
    simpa [g, hg0, Real.norm_eq_abs, sq] using hmv
  have hw1 : w.1 ^ 2 ≤ (norm2 w) ^ 2 := by
    rw [sq_norm2]
    dsimp [normSq2]; linarith [sq_nonneg w.2]
  have hnorm_fst : norm2 (sineNonlinR K_seq z₀ n w) =
      |K_seq n| * |Real.sin ((sineOrbit K_seq z₀ n).1 + w.1) -
        Real.sin (sineOrbit K_seq z₀ n).1 -
        Real.cos (sineOrbit K_seq z₀ n).1 * w.1| := by
    simp [norm2, normSq2, sineNonlinR, Real.sqrt_sq_eq_abs, abs_mul]
  rw [hnorm_fst]
  calc |K_seq n| * _ ≤ K_max * w.1 ^ 2 :=
        mul_le_mul (hK n) (hsin_rem _ _) (abs_nonneg _) hK0
    _ ≤ K_max * (norm2 w) ^ 2 := mul_le_mul_of_nonneg_left hw1 hK0

/-- Rate bootstrap for uniqueness: any forward displacement sequence `w_n` satisfying
`w_{n+1} = M_n w_n + N_n(w_n)`, `w_n = O(e^{-r n})` (`r > 0`), and `d₀ * det2 E_n w_n → t`
automatically satisfies `w_n = O(e^{-min ((3/2) r) D.mu * n})`. -/
lemma uniqueness_rate_step (D : RegularOrbitData) {w : ℕ → ℝ × ℝ} {t r : ℝ}
    (hr : 0 < r)
    (hstep : ∀ n : ℕ, w (n + 1) =
      matApp (sineDerivMat D.K_seq n (sineOrbit D.K_seq D.z₀ n)) (w n) +
        sineNonlinR D.K_seq D.z₀ n (w n))
    (hnorm : Tendsto (fun n : ℕ => D.d₀ * det2 (D.E_seq n) (w n)) atTop (𝓝 t))
    (hdec : ∃ C : ℝ, ∀ n : ℕ, norm2 (w n) ≤ C * Real.exp (-r * (n : ℝ))) :
    ∃ C' : ℝ, ∀ n : ℕ, norm2 (w n) ≤ C' * Real.exp (-min ((3 / 2) * r) D.mu * (n : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := hdec
  set C₁ := max C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw_le : ∀ n : ℕ, norm2 (w n) ≤ C₁ * Real.exp (-r * (n : ℝ)) := fun n =>
    (hC₀ n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  set ε' := min (r / 4) D.eps
  have hε'_pos : 0 < ε' := lt_min (by linarith) D.eps_pos
  obtain ⟨K, hK1, hE_le, hY_le⟩ := exists_frameConst_eps D hε'_pos
  let α : ℕ → ℝ := fun n => D.d₀ * det2 (w n) (D.Y_seq n)
  let β : ℕ → ℝ := fun n => D.d₀ * det2 (D.E_seq n) (w n)
  -- Step equation for `α`: `α (n + 1) - α n = d₀ * det2 (N_n(w_n)) (Y_seq (n + 1))`
  have hα_diff : ∀ n : ℕ,
      α (n + 1) - α n = D.d₀ * det2 (sineNonlinR D.K_seq D.z₀ n (w n)) (D.Y_seq (n + 1)) := by
    intro n
    have hYn1 : D.Y_seq (n + 1) =
        matApp (sineDerivMat D.K_seq n (sineOrbit D.K_seq D.z₀ n)) (D.Y_seq n) := by
      simp [RegularOrbitData.Y_seq, sineDerivProd, matApp_mul]
    have hdetM : (sineDerivMat D.K_seq n (sineOrbit D.K_seq D.z₀ n)).det = 1 :=
      det_sineDerivMat D.K_seq n _
    have hlin : det2 (matApp (sineDerivMat D.K_seq n (sineOrbit D.K_seq D.z₀ n)) (w n))
        (D.Y_seq (n + 1)) = det2 (w n) (D.Y_seq n) := by
      rw [hYn1, det2_matApp, hdetM, one_mul]
    have hadd : det2 (w (n + 1)) (D.Y_seq (n + 1)) =
        det2 (matApp (sineDerivMat D.K_seq n (sineOrbit D.K_seq D.z₀ n)) (w n)) (D.Y_seq (n + 1)) +
        det2 (sineNonlinR D.K_seq D.z₀ n (w n)) (D.Y_seq (n + 1)) := by
      rw [hstep n]; simp [det2]; ring
    dsimp [α]; rw [hadd, hlin]; ring
  -- `α n → 0` as `n → ∞`
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    have hbd : ∀ n : ℕ, |α n| ≤ (2 * |D.d₀| * C₁ * K) * Real.exp (-r * (n : ℝ)) := by
      intro n
      have hYn_le1 : norm2 (D.Y_seq n) ≤ K := by
        have hexp1 : Real.exp ((-D.χ + ε') * (n : ℝ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have h1 : ε' ≤ D.eps := min_le_right _ _
          have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          dsimp [RegularOrbitData.eps] at h1
          nlinarith [D.χ_pos]
        exact (hY_le n).trans (mul_le_of_le_one_right (by linarith) hexp1)
      dsimp [α]
      rw [abs_mul]
      calc |D.d₀| * |det2 (w n) (D.Y_seq n)|
          ≤ |D.d₀| * (2 * norm2 (w n) * norm2 (D.Y_seq n)) :=
            mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
        _ ≤ |D.d₀| * (2 * (C₁ * Real.exp (-r * (n : ℝ))) * K) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hw_le n) (by norm_num)) hYn_le1
              (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have hlim : Tendsto (fun n : ℕ => (2 * |D.d₀| * C₁ * K) * Real.exp (-r * (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_nat hr).const_mul (2 * |D.d₀| * C₁ * K)
    exact squeeze_zero_norm hbd hlim
  -- Bound `|α (n + 1) - α n| ≤ A_const * exp (-(2 r + χ - ε') * n)`
  set q := 2 * r + D.χ - ε'
  have hq_pos : 0 < q := by
    have : ε' ≤ D.eps := min_le_right _ _
    dsimp [q, RegularOrbitData.eps] at this ⊢
    linarith [D.χ_pos]
  set A_const := 2 * |D.d₀| * D.K_max * C₁ ^ 2 * K * Real.exp (-D.χ + ε')
  have hdiff_bd : ∀ k : ℕ, |α (k + 1) - α k| ≤ A_const * Real.exp (-q * (k : ℝ)) := by
    intro k
    rw [hα_diff k, abs_mul]
    have hnl : norm2 (sineNonlinR D.K_seq D.z₀ k (w k)) ≤
        D.K_max * C₁ ^ 2 * Real.exp (-(2 * r) * (k : ℝ)) := by
      calc norm2 (sineNonlinR D.K_seq D.z₀ k (w k))
          ≤ D.K_max * (norm2 (w k)) ^ 2 :=
            norm2_sineNonlinR_le D.K_bound D.K_max_nonneg D.z₀ k (w k)
        _ ≤ D.K_max * (C₁ * Real.exp (-r * (k : ℝ))) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ D.K_max_nonneg
            rw [sq, sq]; exact mul_self_le_mul_self (Real.sqrt_nonneg _) (hw_le k)
        _ = D.K_max * C₁ ^ 2 * (Real.exp (-r * (k : ℝ)) * Real.exp (-r * (k : ℝ))) := by ring
        _ = D.K_max * C₁ ^ 2 * Real.exp (-(2 * r) * (k : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hYk1 : norm2 (D.Y_seq (k + 1)) ≤
        K * Real.exp (-D.χ + ε') * Real.exp ((-D.χ + ε') * (k : ℝ)) := by
      refine (hY_le (k + 1)).trans (le_of_eq ?_)
      push_cast
      rw [show (-D.χ + ε') * ((k : ℝ) + 1) = (-D.χ + ε') + (-D.χ + ε') * (k : ℝ) by ring,
        Real.exp_add]
      ring
    calc |D.d₀| * |det2 (sineNonlinR D.K_seq D.z₀ k (w k)) (D.Y_seq (k + 1))|
        ≤ |D.d₀| * (2 * norm2 (sineNonlinR D.K_seq D.z₀ k (w k)) * norm2 (D.Y_seq (k + 1))) :=
          mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
      _ ≤ |D.d₀| * (2 * (D.K_max * C₁ ^ 2 * Real.exp (-(2 * r) * (k : ℝ))) *
            (K * Real.exp (-D.χ + ε') * Real.exp ((-D.χ + ε') * (k : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have h1_nn : 0 ≤ 2 * (D.K_max * C₁ ^ 2 * Real.exp (-(2 * r) * (k : ℝ))) := by
            have := D.K_max_nonneg; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hnl (by norm_num)) hYk1
            (Real.sqrt_nonneg _) h1_nn
      _ = A_const * (Real.exp (-(2 * r) * (k : ℝ)) * Real.exp ((-D.χ + ε') * (k : ℝ))) := by
          dsimp [A_const]; ring
      _ = A_const * Real.exp (-q * (k : ℝ)) := by
          rw [← Real.exp_add]; dsimp [q]; congr 2; ring
  -- Telescope `|α n|` to `∞`
  have hq_ratio_lt : Real.exp (-q) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hα_bd : ∀ n : ℕ, |α n| ≤ (A_const * (1 - Real.exp (-q))⁻¹) * Real.exp (-q * (n : ℝ)) := by
    intro n
    have hshift : Tendsto (fun M : ℕ => |α n - α (n + M)|) atTop (𝓝 |α n|) := by
      have h1 : Tendsto (fun M : ℕ => α (M + n)) atTop (𝓝 0) :=
        hα_zero.comp (tendsto_add_atTop_nat n)
      simp only [Nat.add_comm _ n] at h1
      simpa using (tendsto_const_nhds.sub h1).abs
    refine le_of_tendsto hshift (Eventually.of_forall fun M => ?_)
    have htel : ∀ m : ℕ, |α n - α (n + m)| ≤
        A_const * Real.exp (-q * (n : ℝ)) * ∑ j ∈ Finset.range m, (Real.exp (-q)) ^ j := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have htri : |α n - α (n + m + 1)| ≤ |α n - α (n + m)| + |α (n + m + 1) - α (n + m)| := by
          calc |α n - α (n + m + 1)| = |(α n - α (n + m)) - (α (n + m + 1) - α (n + m))| := by
                ring_nf
            _ ≤ _ := abs_sub _ _
        have hstep_m : |α (n + m + 1) - α (n + m)| ≤
            A_const * Real.exp (-q * (n : ℝ)) * (Real.exp (-q)) ^ m := by
          refine (hdiff_bd (n + m)).trans (le_of_eq ?_)
          have hexp_eq : Real.exp (-q * ((n + m : ℕ) : ℝ)) =
              Real.exp (-q * (n : ℝ)) * (Real.exp (-q)) ^ m := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            push_cast
            congr 1; ring
          rw [hexp_eq]
          dsimp [A_const]; ring
        calc |α n - α (n + (m + 1))|
            = |α n - α (n + m + 1)| := by ring_nf
          _ ≤ |α n - α (n + m)| + |α (n + m + 1) - α (n + m)| := htri
          _ ≤ A_const * Real.exp (-q * (n : ℝ)) * ∑ j ∈ Finset.range m, (Real.exp (-q)) ^ j +
              A_const * Real.exp (-q * (n : ℝ)) * (Real.exp (-q)) ^ m := add_le_add ihm hstep_m
          _ = A_const * Real.exp (-q * (n : ℝ)) * ∑ j ∈ Finset.range (m + 1), (Real.exp (-q)) ^ j := by
              rw [Finset.sum_range_succ]; ring
    have hA0 : 0 ≤ A_const * Real.exp (-q * (n : ℝ)) := by
      have := D.K_max_nonneg; dsimp [A_const]; positivity
    have hgeom : ∑ j ∈ Finset.range M, (Real.exp (-q)) ^ j ≤ (1 - Real.exp (-q))⁻¹ := by
      rw [← tsum_geometric_of_lt_one (Real.exp_nonneg _) hq_ratio_lt]
      exact Summable.sum_le_tsum (Finset.range M) (fun _ _ => pow_nonneg (Real.exp_nonneg _) _)
        (summable_geometric_of_lt_one (Real.exp_nonneg _) hq_ratio_lt)
    calc |α n - α (n + M)|
        ≤ A_const * Real.exp (-q * (n : ℝ)) * (1 - Real.exp (-q))⁻¹ :=
          (htel M).trans (mul_le_mul_of_nonneg_left hgeom hA0)
      _ = _ := by ring
  -- Bound `|β n|` uniformly since `β n → t`
  obtain ⟨N_β, hN_β⟩ := Filter.eventually_atTop.mp
    (hnorm.eventually (Metric.ball_mem_nhds t zero_lt_one))
  let B_β : ℝ := (|t| + 1) + ∑ j ∈ Finset.range N_β, |β j|
  have hβ_bd : ∀ n : ℕ, |β n| ≤ B_β := by
    intro n
    by_cases hn : n < N_β
    · have hs := Finset.single_le_sum (fun j _ => abs_nonneg (β j)) (Finset.mem_range.mpr hn)
      have : 0 ≤ |t| + 1 := by positivity
      dsimp [B_β]; linarith
    · have hd := hN_β n (not_lt.mp hn)
      rw [Real.dist_eq] at hd
      have h1 : |β n| < |t| + 1 := by
        have := abs_sub_abs_le_abs_sub (β n) t
        dsimp [β] at hd ⊢; linarith
      have h2 : 0 ≤ ∑ j ∈ Finset.range N_β, |β j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp [B_β]; linarith
  -- Combine `w n = α n • E_n + β n • Y_n`
  set r' := min ((3 / 2) * r) D.mu
  refine ⟨(A_const * (1 - Real.exp (-q))⁻¹) * K + B_β * K, fun n => ?_⟩
  have hdec_w := cramer_decomp D n (w n)
  rw [hdec_w]
  refine (norm2_add_le _ _).trans ?_
  rw [norm2_smul, norm2_smul]
  have h1 : |α n| * norm2 (D.E_seq n) ≤
      ((A_const * (1 - Real.exp (-q))⁻¹) * K) * Real.exp (-r' * (n : ℝ)) := by
    have hA_nn : 0 ≤ A_const * (1 - Real.exp (-q))⁻¹ := by
      have := D.K_max_nonneg
      have : 0 < 1 - Real.exp (-q) := sub_pos.mpr hq_ratio_lt
      dsimp [A_const]; positivity
    have hexp1 : Real.exp ((-q + (D.χ + ε')) * (n : ℝ)) ≤ Real.exp (-r' * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hε1 : ε' ≤ r / 4 := min_le_left _ _
      have hr'1 : r' ≤ (3 / 2) * r := min_le_left _ _
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp [q]
      nlinarith
    calc |α n| * norm2 (D.E_seq n)
        ≤ ((A_const * (1 - Real.exp (-q))⁻¹) * Real.exp (-q * (n : ℝ))) *
            (K * Real.exp ((D.χ + ε') * (n : ℝ))) :=
          mul_le_mul (hα_bd n) (hE_le n) (Real.sqrt_nonneg _) (mul_nonneg hA_nn (Real.exp_nonneg _))
      _ = ((A_const * (1 - Real.exp (-q))⁻¹) * K) *
            (Real.exp (-q * (n : ℝ)) * Real.exp ((D.χ + ε') * (n : ℝ))) := by ring
      _ = ((A_const * (1 - Real.exp (-q))⁻¹) * K) * Real.exp ((-q + (D.χ + ε')) * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have h2 : |β n| * norm2 (D.Y_seq n) ≤ (B_β * K) * Real.exp (-r' * (n : ℝ)) := by
    have hB0 : 0 ≤ B_β := le_trans (abs_nonneg _) (hβ_bd 0)
    have hexp2 : Real.exp ((-D.χ + ε') * (n : ℝ)) ≤ Real.exp (-r' * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hε2 : ε' ≤ D.eps := min_le_right _ _
      have hr'2 : r' ≤ D.mu := min_le_right _ _
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp [RegularOrbitData.eps, RegularOrbitData.mu] at hε2 hr'2
      nlinarith [D.χ_pos]
    calc |β n| * norm2 (D.Y_seq n)
        ≤ B_β * (K * Real.exp ((-D.χ + ε') * (n : ℝ))) :=
          mul_le_mul (hβ_bd n) (hY_le n) (Real.sqrt_nonneg _) hB0
      _ = (B_β * K) * Real.exp ((-D.χ + ε') * (n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hB0 (by linarith))
  linarith

/-- Iterating `uniqueness_rate_step` upgrades any positive decay rate `r > 0` to `D.mu = 0.98 χ`. -/
lemma uniqueness_rate_mu (D : RegularOrbitData) {w : ℕ → ℝ × ℝ} {t r : ℝ}
    (hr : 0 < r)
    (hstep : ∀ n : ℕ, w (n + 1) =
      matApp (sineDerivMat D.K_seq n (sineOrbit D.K_seq D.z₀ n)) (w n) +
        sineNonlinR D.K_seq D.z₀ n (w n))
    (hnorm : Tendsto (fun n : ℕ => D.d₀ * det2 (D.E_seq n) (w n)) atTop (𝓝 t))
    (hdec : ∃ C : ℝ, ∀ n : ℕ, norm2 (w n) ≤ C * Real.exp (-r * (n : ℝ))) :
    ∃ C' : ℝ, ∀ n : ℕ, norm2 (w n) ≤ C' * Real.exp (-D.mu * (n : ℝ)) := by
  have hiter : ∀ m : ℕ, ∃ C_m : ℝ, ∀ n : ℕ,
      norm2 (w n) ≤ C_m * Real.exp (-min ((3 / 2 : ℝ) ^ m * r) D.mu * (n : ℝ)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨C₀, hC₀⟩ := hdec
      refine ⟨max C₀ 0, fun n => (hC₀ n).trans ?_⟩
      have hnonneg : 0 ≤ max C₀ 0 := le_max_right _ _
      have hexp : Real.exp (-r * (n : ℝ)) ≤ Real.exp (-min (1 * r) D.mu * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hle : min (1 * r) D.mu ≤ r := by simp
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      simp only [pow_zero]
      calc C₀ * Real.exp (-r * (n : ℝ))
          ≤ max C₀ 0 * Real.exp (-r * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
        _ ≤ max C₀ 0 * Real.exp (-min (1 * r) D.mu * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp hnonneg
    | succ m ihm =>
      set r_m := min ((3 / 2 : ℝ) ^ m * r) D.mu
      have hrm_pos : 0 < r_m := lt_min (mul_pos (by positivity) hr) D.mu_pos
      obtain ⟨C', hC'⟩ := uniqueness_rate_step D hrm_pos hstep hnorm ihm
      have hEq : min ((3 / 2) * r_m) D.mu = min ((3 / 2 : ℝ) ^ (m + 1) * r) D.mu := by
        dsimp [r_m]
        apply le_antisymm
        · refine le_min ?_ (min_le_right _ _)
          have h1 : (3 / 2) * min ((3 / 2 : ℝ) ^ m * r) D.mu ≤ (3 / 2) * ((3 / 2 : ℝ) ^ m * r) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
          refine (min_le_left _ _).trans (h1.trans (le_of_eq ?_))
          rw [pow_succ']; ring
        · refine le_min ?_ (min_le_right _ _)
          have h1 : min ((3 / 2 : ℝ) ^ (m + 1) * r) D.mu ≤ (3 / 2 : ℝ) ^ (m + 1) * r :=
            min_le_left _ _
          have h2 : min ((3 / 2 : ℝ) ^ (m + 1) * r) D.mu ≤ (3 / 2) * D.mu :=
            (min_le_right _ _).trans (by linarith [D.mu_pos])
          rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          refine le_min ?_ h2
          refine h1.trans (le_of_eq ?_)
          rw [pow_succ']; ring
      rw [← hEq]
      exact ⟨C', hC'⟩
  -- Pick `m` large enough that `(3 / 2) ^ m * r ≥ D.mu`
  have hgrow : Tendsto (fun m : ℕ => (3 / 2 : ℝ) ^ m * r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const hr
  obtain ⟨m, hm⟩ := (hgrow.eventually_ge_atTop D.mu).exists
  obtain ⟨C_m, hC_m⟩ := hiter m
  have hmin_eq : min ((3 / 2 : ℝ) ^ m * r) D.mu = D.mu := min_eq_right hm
  rw [hmin_eq] at hC_m
  exact ⟨C_m, hC_m⟩

/-- Exact tail fixed-point formula for any `CanonicalStableCurve` displacement `w_n`. -/
lemma canonicalCurve_fixed_point {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y d₀) (t : ℝ) :
    let D := mkRegularOrbitData hA hd₀ hz hreg hbr
    let w : ℕ → ℝ × ℝ := fun n => C.Γ n t - sineOrbit D.K_seq D.z₀ n
    (∃ C_w : ℝ, 1 ≤ C_w ∧ ∀ n : ℕ, norm2 (w n) ≤ C_w * Real.exp (-D.mu * (n : ℝ))) ∧
    ∀ n : ℕ,
      Summable (fun m : ℕ =>
        matAppC (D.T_back (n + m + 1) n)
          (sineNonlin D.K_seq D.z₀ (n + m) (toC2 (w (n + m))))) ∧
      toC2 (w n) = (t : ℂ) • toC2 (D.Y_seq n) -
        ∑' m : ℕ, matAppC (D.T_back (n + m + 1) n)
          (sineNonlin D.K_seq D.z₀ (n + m) (toC2 (w (n + m)))) := by
  intro D w
  have hstep : ∀ n : ℕ, w (n + 1) =
      matApp (sineDerivMat D.K_seq n (sineOrbit D.K_seq D.z₀ n)) (w n) +
        sineNonlinR D.K_seq D.z₀ n (w n) := by
    intro n
    have htr : C.Γ ((n + 1 : ℕ) : ℤ) t = sineStepR D.K_seq n (C.Γ n t) := by
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      rw [this, C.transport]
      rfl
    have hsplit : C.Γ n t = sineOrbit D.K_seq D.z₀ n + w n := by dsimp [w]; abel
    change C.Γ ((n + 1 : ℕ) : ℤ) t - sineOrbit D.K_seq D.z₀ (n + 1) = _
    rw [htr, hsplit, sineStepR_centered]
    dsimp [w]
    abel
  have hnorm : Tendsto (fun n : ℕ => D.d₀ * det2 (D.E_seq n) (w n)) atTop (𝓝 t) := by
    simpa [D, w, mkRegularOrbitData, RegularOrbitData.E_seq,
      sineOrbit_eq_scheduleLiftIter, sineDerivProd_eq_scheduleLiftDerivIter] using
      C.normalization t
  obtain ⟨r, hr, C_d, hC_d⟩ := C.decay t
  have hdec : ∃ C₀ : ℝ, ∀ n : ℕ, norm2 (w n) ≤ C₀ * Real.exp (-r * (n : ℝ)) := by
    refine ⟨C_d, fun n => ?_⟩
    simpa [D, w, mkRegularOrbitData, sineOrbit_eq_scheduleLiftIter] using hC_d n
  obtain ⟨C', hC'⟩ := uniqueness_rate_mu D hr hstep hnorm hdec
  set C_w := max C' 1
  have hCw1 : 1 ≤ C_w := le_max_right _ _
  have hw_bd : ∀ n : ℕ, norm2 (w n) ≤ C_w * Real.exp (-D.mu * (n : ℝ)) := fun n =>
    (hC' n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  refine ⟨⟨C_w, hCw1, hw_bd⟩, fun n => ?_⟩
  let g : ℕ → ℂ × ℂ := fun m =>
    matAppC (D.T_back (n + m + 1) n)
      (sineNonlin D.K_seq D.z₀ (n + m) (toC2 (w (n + m))))
  let C_n := C_w ^ 2 * (D.transConst * D.K_max * Real.exp ((101 / 100) * D.χ) *
    Real.exp (-(96 / 100) * D.χ * (n : ℝ)) * Real.exp (-D.mu * (n : ℝ)))
  have hg_bd : ∀ m : ℕ, ‖g m‖ ≤ C_n * D.geomRatio ^ m := by
    intro m
    have hnl : ‖sineNonlin D.K_seq D.z₀ (n + m) (toC2 (w (n + m)))‖ ≤
        D.K_max * (C_w * Real.exp (-D.mu * ((n + m : ℕ) : ℝ))) ^ 2 := by
      rw [← toC2_sineNonlinR]
      calc ‖toC2 (sineNonlinR D.K_seq D.z₀ (n + m) (w (n + m)))‖
          ≤ norm2 (sineNonlinR D.K_seq D.z₀ (n + m) (w (n + m))) :=
            norm_toC2_le_eucNorm2 _
        _ ≤ D.K_max * (norm2 (w (n + m))) ^ 2 :=
            norm2_sineNonlinR_le D.K_bound D.K_max_nonneg D.z₀ (n + m) _
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ D.K_max_nonneg
            rw [sq, sq]; exact mul_self_le_mul_self (Real.sqrt_nonneg _) (hw_bd (n + m))
    calc ‖g m‖
        ≤ D.transConst *
            Real.exp (D.χ * (((n + m + 1 : ℕ) : ℝ) - (n : ℝ)) +
              D.eps * (((n + m + 1 : ℕ) : ℝ) + (n : ℝ))) *
            (D.K_max * (C_w * Real.exp (-D.mu * ((n + m : ℕ) : ℝ))) ^ 2) :=
          (D.norm_T_back_le (Nat.le_add_right n (m + 1)) _).trans
            (mul_le_mul_of_nonneg_left hnl (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
      _ = C_n * D.geomRatio ^ m := by
          have := D.exp_tail_factor n m
          dsimp [C_n]
          linear_combination (C_w ^ 2 * D.transConst * D.K_max) * this
  have hg_sum : Summable g :=
    Summable.of_norm_bounded (D.summable_geomRatio.mul_left C_n) hg_bd
  refine ⟨hg_sum, ?_⟩
  -- Telescope `T_back (n + k) n (toC2 (w (n + k)))` as `k → ∞`!
  let u : ℕ → ℂ × ℂ := fun k => matAppC (D.T_back (n + k) n) (toC2 (w (n + k)))
  have hu0 : u 0 = toC2 (w n) := by simp [u, D.T_back_self, matAppC_one]
  have hT_mul : ∀ l : ℕ,
      D.T_back (l + 1) n * sineDerivMat D.K_seq l (sineOrbit D.K_seq D.z₀ l) = D.T_back l n := by
    intro l
    set M_l := sineDerivMat D.K_seq l (sineOrbit D.K_seq D.z₀ l)
    set P_l := sineDerivProd D.K_seq D.z₀ l
    have hdM : M_l 0 0 * M_l 1 1 - M_l 0 1 * M_l 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using det_sineDerivMat D.K_seq l (sineOrbit D.K_seq D.z₀ l)
    have hsl2 : sl2Inv (M_l * P_l) * M_l = sl2Inv P_l := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (P_l 1 1) * hdM
      · linear_combination -(P_l 0 1) * hdM
      · linear_combination -(P_l 1 0) * hdM
      · linear_combination (P_l 0 0) * hdM
    rw [RegularOrbitData.T_back, RegularOrbitData.T_back, sineDerivProd, Matrix.mul_assoc, hsl2]
  have hu_step : ∀ k : ℕ, u (k + 1) - u k = g k := by
    intro k
    have hw_C : toC2 (w (n + k + 1)) =
        matAppC (sineDerivMat D.K_seq ((n + k : ℕ) : ℤ) (sineOrbit D.K_seq D.z₀ (n + k)))
          (toC2 (w (n + k))) +
        sineNonlin D.K_seq D.z₀ (n + k) (toC2 (w (n + k))) := by
      rw [hstep (n + k), toC2_add, matAppC_toC2, toC2_sineNonlinR]
      rfl
    have hidx1 : n + (k + 1) = n + k + 1 := by omega
    dsimp [u]
    rw [hidx1, hw_C, matAppC_add, ← matAppC_mul, hT_mul (n + k)]
    dsimp [g]
    abel
  -- Express `u k` via Cramer decomposition at `n + k` transported back to `n`
  have hu_lim : Tendsto u atTop (𝓝 ((t : ℂ) • toC2 (D.Y_seq n))) := by
    have hu_eq : ∀ k : ℕ, u k =
        ((D.d₀ * det2 (w (n + k)) (D.Y_seq (n + k)) : ℝ) : ℂ) • toC2 (D.E_seq n) +
        ((D.d₀ * det2 (D.E_seq (n + k)) (w (n + k)) : ℝ) : ℂ) • toC2 (D.Y_seq n) := by
      intro k
      have hc := cramer_decomp D (n + k) (w (n + k))
      have hTE : D.T_back (n + k) n * sineDerivProd D.K_seq D.z₀ (n + k) =
          sineDerivProd D.K_seq D.z₀ n := by
        rw [RegularOrbitData.T_back, Matrix.mul_assoc,
          sl2Inv_mul (det_sineDerivProd D.K_seq D.z₀ (n + k)), Matrix.mul_one]
      have hE_back : matAppC (D.T_back (n + k) n) (toC2 (D.E_seq (n + k))) =
          toC2 (D.E_seq n) := by
        rw [matAppC_toC2]
        congr 1
        dsimp [RegularOrbitData.E_seq]
        rw [← matApp_mul, hTE]
      have hY_back : matAppC (D.T_back (n + k) n) (toC2 (D.Y_seq (n + k))) =
          toC2 (D.Y_seq n) := by
        rw [matAppC_toC2]
        congr 1
        dsimp [RegularOrbitData.Y_seq]
        rw [← matApp_mul, hTE]
      dsimp [u]
      conv_lhs => rw [hc]
      rw [toC2_add, toC2_smul, toC2_smul, matAppC_add, matAppC_smul, matAppC_smul,
        hE_back, hY_back]
      rfl
    have hα_lim : Tendsto (fun k : ℕ => D.d₀ * det2 (w (n + k)) (D.Y_seq (n + k)))
        atTop (𝓝 0) := by
      have hbd : ∀ m : ℕ, |D.d₀ * det2 (w m) (D.Y_seq m)| ≤
          (2 * |D.d₀| * C_w * D.K₀) * Real.exp (-D.mu * (m : ℝ)) := by
        intro m
        have hY1 : norm2 (D.Y_seq m) ≤ D.K₀ := by
          have hexp1 : Real.exp ((-D.χ + D.eps) * (m : ℝ)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            dsimp [RegularOrbitData.eps]; nlinarith [D.χ_pos]
          exact (D.Y_seq_le m).trans (mul_le_of_le_one_right (le_trans zero_le_one D.one_le_K₀) hexp1)
        rw [abs_mul]
        calc |D.d₀| * |det2 (w m) (D.Y_seq m)|
            ≤ |D.d₀| * (2 * norm2 (w m) * norm2 (D.Y_seq m)) :=
              mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
          _ ≤ |D.d₀| * (2 * (C_w * Real.exp (-D.mu * (m : ℝ))) * D.K₀) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hw_bd m) (by norm_num)) hY1
                (Real.sqrt_nonneg _) (by positivity)
          _ = _ := by ring
      have h0 : Tendsto (fun m : ℕ => D.d₀ * det2 (w m) (D.Y_seq m)) atTop (𝓝 0) :=
        squeeze_zero_norm hbd (by
          simpa using (tendsto_exp_neg_mul_nat D.mu_pos).const_mul (2 * |D.d₀| * C_w * D.K₀))
      have hcomp : Tendsto (fun k : ℕ => D.d₀ * det2 (w (k + n)) (D.Y_seq (k + n))) atTop (𝓝 0) :=
        h0.comp (tendsto_add_atTop_nat n)
      simpa [Nat.add_comm] using hcomp
    have hβ_lim : Tendsto (fun k : ℕ => D.d₀ * det2 (D.E_seq (n + k)) (w (n + k)))
        atTop (𝓝 t) := by
      have hcomp : Tendsto (fun k : ℕ => D.d₀ * det2 (D.E_seq (k + n)) (w (k + n))) atTop (𝓝 t) :=
        hnorm.comp (tendsto_add_atTop_nat n)
      simpa [Nat.add_comm] using hcomp
    have h1 : Tendsto (fun k : ℕ =>
        ((D.d₀ * det2 (w (n + k)) (D.Y_seq (n + k)) : ℝ) : ℂ) • toC2 (D.E_seq n))
        atTop (𝓝 ((0 : ℂ) • toC2 (D.E_seq n))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hα_lim).smul_const _
    have h2 : Tendsto (fun k : ℕ =>
        ((D.d₀ * det2 (D.E_seq (n + k)) (w (n + k)) : ℝ) : ℂ) • toC2 (D.Y_seq n))
        atTop (𝓝 ((t : ℂ) • toC2 (D.Y_seq n))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hβ_lim).smul_const _
    have h12 := h1.add h2
    rw [zero_smul, zero_add] at h12
    exact h12.congr fun k => (hu_eq k).symm
  -- Combine `u K = u 0 + ∑_{j < K} g j` with `u K → t • Y_n` and `∑_{j < K} g j → ∑' m, g m`
  have htel : ∀ K : ℕ, u K = toC2 (w n) + ∑ j ∈ Finset.range K, g j := by
    intro K
    induction K with
    | zero => simp [hu0]
    | succ K ihK =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ihK]
      have := hu_step K
      calc u (K + 1) = u K + (u (K + 1) - u K) := by abel
        _ = u K + g K := by rw [this]
  have hrhs_lim : Tendsto (fun K : ℕ => toC2 (w n) + ∑ j ∈ Finset.range K, g j)
      atTop (𝓝 (toC2 (w n) + ∑' m : ℕ, g m)) :=
    tendsto_const_nhds.add hg_sum.hasSum.tendsto_sum_nat
  simp_rw [← htel] at hrhs_lim
  have hEq := tendsto_nhds_unique hu_lim hrhs_lim
  calc toC2 (w n) = (toC2 (w n) + ∑' m : ℕ, g m) - ∑' m : ℕ, g m := by abel
    _ = (t : ℂ) • toC2 (D.Y_seq n) - ∑' m : ℕ, g m := by rw [hEq]

/-- Uniqueness of `CanonicalStableCurve` (`R23` Part 1). -/
theorem canonicalCurve_unique {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C₁ C₂ : CanonicalStableCurve A d z.1.val z_lift E Y d₀)
    (i : ℤ) (t : ℝ) :
    C₁.Γ i t = C₂.Γ i t := by
  let D := mkRegularOrbitData hA hd₀ hz hreg hbr
  let w₁ : ℕ → ℝ × ℝ := fun n => C₁.Γ n t - sineOrbit D.K_seq D.z₀ n
  let w₂ : ℕ → ℝ × ℝ := fun n => C₂.Γ n t - sineOrbit D.K_seq D.z₀ n
  obtain ⟨⟨Cw₁, hCw₁1, hbd₁⟩, hfp₁⟩ := canonicalCurve_fixed_point hA hd₀ hz hreg hbr C₁ t
  obtain ⟨⟨Cw₂, hCw₂1, hbd₂⟩, hfp₂⟩ := canonicalCurve_fixed_point hA hd₀ hz hreg hbr C₂ t
  set Cw := max Cw₁ Cw₂
  have hCw_pos : 0 < Cw := lt_of_lt_of_le zero_lt_one (le_trans hCw₁1 (le_max_left _ _))
  -- Choose late cutoff `N₀` so both `‖toC2 (w_k n)‖ ≤ 1` and contraction factor `< 1/2` for `n ≥ N₀`
  have hlim1 : Tendsto (fun n : ℕ => Cw * Real.exp (-D.mu * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat D.mu_pos).const_mul Cw
  have hlim2 : Tendsto (fun n : ℕ =>
      (Cw * D.opConst) * Real.exp (-(96 / 100) * D.χ * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (96 / 100) * D.χ) (by linarith [D.χ_pos])).const_mul
      (Cw * D.opConst)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hlim1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hlim2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set N₀ := max N₁ N₂
  -- Weighted difference `δ n = ‖toC2 (w₁ n) - toC2 (w₂ n)‖ * exp (D.mu * n)` is bounded by `2 * Cw`
  let δ : ℕ → ℝ := fun n => ‖toC2 (w₁ n) - toC2 (w₂ n)‖ * Real.exp (D.mu * (n : ℝ))
  have hδ_le_init : ∀ n : ℕ, δ n ≤ 2 * Cw := by
    intro n
    have h1 : ‖toC2 (w₁ n)‖ ≤ Cw * Real.exp (-D.mu * (n : ℝ)) :=
      (norm_toC2_le_eucNorm2 _).trans ((hbd₁ n).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
    have h2 : ‖toC2 (w₂ n)‖ ≤ Cw * Real.exp (-D.mu * (n : ℝ)) :=
      (norm_toC2_le_eucNorm2 _).trans ((hbd₂ n).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
    dsimp [δ]
    calc ‖toC2 (w₁ n) - toC2 (w₂ n)‖ * Real.exp (D.mu * (n : ℝ))
        ≤ (‖toC2 (w₁ n)‖ + ‖toC2 (w₂ n)‖) * Real.exp (D.mu * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_nonneg _)
      _ ≤ (2 * Cw * Real.exp (-D.mu * (n : ℝ))) * Real.exp (D.mu * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = 2 * Cw := by
          rw [mul_assoc, ← Real.exp_add, show -D.mu * (n : ℝ) + D.mu * (n : ℝ) = 0 by ring,
            Real.exp_zero, mul_one]
  -- By induction on `k`, `δ n ≤ (1 / 2) ^ k * (2 * Cw)` for all `n ≥ N₀`!
  have hδ_contract : ∀ k : ℕ, ∀ n ≥ N₀, δ n ≤ (1 / 2 : ℝ) ^ k * (2 * Cw) := by
    intro k
    induction k with
    | zero => intro n _; simpa using hδ_le_init n
    | succ k ih =>
      intro n hn
      set B_k := (1 / 2 : ℝ) ^ k * (2 * Cw)
      let f1 : ℕ → ℂ × ℂ := fun m =>
        matAppC (D.T_back (n + m + 1) n)
          (sineNonlin D.K_seq D.z₀ (n + m) (toC2 (w₁ (n + m))))
      let f2 : ℕ → ℂ × ℂ := fun m =>
        matAppC (D.T_back (n + m + 1) n)
          (sineNonlin D.K_seq D.z₀ (n + m) (toC2 (w₂ (n + m))))
      have hdiff : toC2 (w₁ n) - toC2 (w₂ n) = -(∑' m : ℕ, (f1 m - f2 m)) := by
        have hts : (∑' m, (f1 m - f2 m)) = (∑' m, f1 m) - (∑' m, f2 m) :=
          ((hfp₁ n).1.hasSum.sub (hfp₂ n).1.hasSum).tsum_eq
        rw [(hfp₁ n).2, (hfp₂ n).2, hts]
        abel
      let C_unif := Cw * B_k * (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
        Real.exp (-(96 / 100) * D.χ * (n : ℝ)) * Real.exp (-D.mu * (n : ℝ)))
      have hterm : ∀ m : ℕ, ‖f1 m - f2 m‖ ≤ C_unif * D.geomRatio ^ m := by
        intro m
        have hnm : N₀ ≤ n + m := le_trans hn (Nat.le_add_right n m)
        have h1_nm : ‖toC2 (w₁ (n + m))‖ ≤ Cw * Real.exp (-D.mu * ((n + m : ℕ) : ℝ)) :=
          (norm_toC2_le_eucNorm2 _).trans ((hbd₁ (n + m)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
        have h2_nm : ‖toC2 (w₂ (n + m))‖ ≤ Cw * Real.exp (-D.mu * ((n + m : ℕ) : ℝ)) :=
          (norm_toC2_le_eucNorm2 _).trans ((hbd₂ (n + m)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
        have hu1 : ‖toC2 (w₁ (n + m))‖ ≤ 1 :=
          h1_nm.trans (hN₁ (n + m) (le_trans (le_max_left _ _) hnm)).le
        have hu2 : ‖toC2 (w₂ (n + m))‖ ≤ 1 :=
          h2_nm.trans (hN₁ (n + m) (le_trans (le_max_left _ _) hnm)).le
        have hih_nm : ‖toC2 (w₁ (n + m)) - toC2 (w₂ (n + m))‖ ≤
            B_k * Real.exp (-D.mu * ((n + m : ℕ) : ℝ)) := by
          have h0 := ih (n + m) hnm
          dsimp [δ] at h0
          calc ‖toC2 (w₁ (n + m)) - toC2 (w₂ (n + m))‖
              = (‖toC2 (w₁ (n + m)) - toC2 (w₂ (n + m))‖ *
                  Real.exp (D.mu * ((n + m : ℕ) : ℝ))) *
                Real.exp (-D.mu * ((n + m : ℕ) : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add,
                  show D.mu * ((n + m : ℕ) : ℝ) + -D.mu * ((n + m : ℕ) : ℝ) = 0 by ring,
                  Real.exp_zero, mul_one]
            _ ≤ B_k * Real.exp (-D.mu * ((n + m : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right h0 (Real.exp_nonneg _)
        have hnl_d := norm_sineNonlin_sub_le D.K_bound D.K_max_nonneg D.z₀ (n + m) hu1 hu2
        have hnl2 : ‖sineNonlin D.K_seq D.z₀ (n + m) (toC2 (w₁ (n + m))) -
              sineNonlin D.K_seq D.z₀ (n + m) (toC2 (w₂ (n + m)))‖ ≤
            D.nonlinConst * Cw * B_k *
              (Real.exp (-D.mu * ((n + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((n + m : ℕ) : ℝ))) := by
          calc _ ≤ D.nonlinConst * max ‖toC2 (w₁ (n + m))‖ ‖toC2 (w₂ (n + m))‖ *
                  ‖toC2 (w₁ (n + m)) - toC2 (w₂ (n + m))‖ := hnl_d
            _ ≤ D.nonlinConst * (Cw * Real.exp (-D.mu * ((n + m : ℕ) : ℝ))) *
                  (B_k * Real.exp (-D.mu * ((n + m : ℕ) : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (max_le h1_nm h2_nm) D.nonlinConst_nonneg)
                  hih_nm (norm_nonneg _)
                  (mul_nonneg D.nonlinConst_nonneg (mul_nonneg hCw_pos.le (Real.exp_nonneg _)))
            _ = _ := by ring
        change ‖matAppC _ _ - matAppC _ _‖ ≤ _
        rw [← matAppC_sub]
        calc _ ≤ D.transConst *
                Real.exp (D.χ * (((n + m + 1 : ℕ) : ℝ) - (n : ℝ)) +
                  D.eps * (((n + m + 1 : ℕ) : ℝ) + (n : ℝ))) *
                (D.nonlinConst * Cw * B_k *
                  (Real.exp (-D.mu * ((n + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((n + m : ℕ) : ℝ)))) :=
              (D.norm_T_back_le (Nat.le_add_right n (m + 1)) _).trans
                (mul_le_mul_of_nonneg_left hnl2 (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
          _ = C_unif * D.geomRatio ^ m := by
              have := D.exp_tail_factor n m
              dsimp [C_unif]
              linear_combination (Cw * B_k * D.transConst * D.nonlinConst) * this
      have htsum_bd : ‖toC2 (w₁ n) - toC2 (w₂ n)‖ ≤
          (1 / 2) * B_k * Real.exp (-D.mu * (n : ℝ)) := by
        rw [hdiff, norm_neg]
        have hsmall : Cw * D.opConst * Real.exp (-(96 / 100) * D.χ * (n : ℝ)) ≤ 1 / 2 :=
          (hN₂ n (le_trans (le_max_right _ _) hn)).le
        have hBk0 : 0 ≤ B_k := by dsimp [B_k]; positivity
        calc ‖∑' m : ℕ, (f1 m - f2 m)‖
            ≤ ∑' m : ℕ, C_unif * D.geomRatio ^ m :=
              tsum_of_norm_bounded (D.summable_geomRatio.mul_left C_unif).hasSum hterm
          _ = C_unif * (1 - D.geomRatio)⁻¹ := by rw [tsum_mul_left, D.tsum_geomRatio]
          _ = (Cw * D.opConst * Real.exp (-(96 / 100) * D.χ * (n : ℝ))) *
                (B_k * Real.exp (-D.mu * (n : ℝ))) := by dsimp [C_unif, RegularOrbitData.opConst]; ring
          _ ≤ (1 / 2) * (B_k * Real.exp (-D.mu * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hsmall (mul_nonneg hBk0 (Real.exp_nonneg _))
          _ = _ := by ring
      dsimp [δ]
      calc ‖toC2 (w₁ n) - toC2 (w₂ n)‖ * Real.exp (D.mu * (n : ℝ))
          ≤ ((1 / 2) * B_k * Real.exp (-D.mu * (n : ℝ))) * Real.exp (D.mu * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right htsum_bd (Real.exp_nonneg _)
        _ = (1 / 2) * B_k := by
            rw [mul_assoc, ← Real.exp_add, show -D.mu * (n : ℝ) + D.mu * (n : ℝ) = 0 by ring,
              Real.exp_zero, mul_one]
        _ = (1 / 2 : ℝ) ^ (k + 1) * (2 * Cw) := by dsimp [B_k]; rw [pow_succ]; ring
  -- Hence `δ N₀ = 0`, so `C₁.Γ N₀ t = C₂.Γ N₀ t`!
  have heq_N₀ : C₁.Γ (N₀ : ℤ) t = C₂.Γ (N₀ : ℤ) t := by
    have hδ0 : δ N₀ ≤ 0 := by
      have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * (2 * Cw)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (2 * Cw)
      exact ge_of_tendsto hlim (Eventually.of_forall fun k => hδ_contract k N₀ (le_refl N₀))
    have h0 : ‖toC2 (w₁ N₀) - toC2 (w₂ N₀)‖ = 0 := by
      have hpos : 0 < Real.exp (D.mu * (N₀ : ℝ)) := Real.exp_pos _
      have hnn : 0 ≤ ‖toC2 (w₁ N₀) - toC2 (w₂ N₀)‖ := norm_nonneg _
      dsimp [δ] at hδ0
      nlinarith
    have hC_eq : toC2 (w₁ N₀) = toC2 (w₂ N₀) := sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hw_eq : w₁ N₀ = w₂ N₀ := by
      have := congrArg re2 hC_eq
      simpa [re2_toC2] using this
    calc C₁.Γ (N₀ : ℤ) t = w₁ N₀ + sineOrbit D.K_seq D.z₀ N₀ := by dsimp [w₁]; abel
      _ = w₂ N₀ + sineOrbit D.K_seq D.z₀ N₀ := by rw [hw_eq]
      _ = C₂.Γ (N₀ : ℤ) t := by dsimp [w₂]; abel
  -- Propagate forward and backward from `N₀ : ℤ` to any `i : ℤ`
  by_cases hi : (N₀ : ℤ) ≤ i
  · have hfwd : ∀ k : ℕ, C₁.Γ ((N₀ : ℤ) + (k : ℤ)) t = C₂.Γ ((N₀ : ℤ) + (k : ℤ)) t := by
      intro k
      induction k with
      | zero => simpa using heq_N₀
      | succ k ih =>
        have hidx : (N₀ : ℤ) + ((k + 1 : ℕ) : ℤ) = ((N₀ : ℤ) + (k : ℤ)) + 1 := by
          push_cast; ring
        rw [hidx, C₁.transport, C₂.transport, ih]
    have hEq : (N₀ : ℤ) + ((i - (N₀ : ℤ)).toNat : ℤ) = i := by omega
    rw [← hEq]
    exact hfwd (i - (N₀ : ℤ)).toNat
  · have hbwd : ∀ k : ℕ, C₁.Γ ((N₀ : ℤ) - (k : ℤ)) t = C₂.Γ ((N₀ : ℤ) - (k : ℤ)) t := by
      intro k
      induction k with
      | zero => simpa using heq_N₀
      | succ k ih =>
        have hidx : ((N₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) + 1 = (N₀ : ℤ) - (k : ℤ) := by
          push_cast; ring
        have htr1 := C₁.transport ((N₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) t
        have htr2 := C₂.transport ((N₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) t
        rw [hidx] at htr1 htr2
        have hstep_eq : scheduleLift A d ((z.1.val : ℤ) + ((N₀ : ℤ) - ((k + 1 : ℕ) : ℤ)))
            (C₁.Γ ((N₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) t) =
          scheduleLift A d ((z.1.val : ℤ) + ((N₀ : ℤ) - ((k + 1 : ℕ) : ℤ)))
            (C₂.Γ ((N₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) t) := by
          rw [← htr1, ← htr2, ih]
        have := congrArg (scheduleLiftInv A d ((z.1.val : ℤ) + ((N₀ : ℤ) - ((k + 1 : ℕ) : ℤ))))
          hstep_eq
        simpa [scheduleLiftInv_left_inv] using this
    have hEq : (N₀ : ℤ) - (((N₀ : ℤ) - i).toNat : ℤ) = i := by omega
    rw [← hEq]
    exact hbwd ((N₀ : ℤ) - i).toNat

/-- Speed scaling of a `CanonicalStableCurve` (`R23` Part 1). -/
lemma canonicalCurve_scale {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E Y d₀) {b : ℝ} (hb : b ≠ 0) :
    ∃ C_b : CanonicalStableCurve A d i₀ z₀ (b⁻¹ • E) (b • Y) d₀,
      ∀ (i : ℤ) (t : ℝ), C_b.Γ i t = C.Γ i (b * t) := by
  refine ⟨{
    Γ := fun i t => C.Γ i (b * t)
    analytic := fun i =>
      (C.analytic i).comp (analyticOnNhd_const.mul analyticOnNhd_id) (mapsTo_univ _ _)
    base := by simp [C.base]
    vel0 := by
      have hd1 : HasDerivAt (C.Γ 0) Y (b * 0) := by
        simpa [C.vel0] using ((C.analytic 0 0 trivial).differentiableAt).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => b * t) b 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
      exact (hd1.scomp 0 hd2).deriv
    transport := fun i t => C.transport i (b * t)
    decay := fun t => C.decay (b * t)
    normalization := fun t => by
      have hlin : ∀ n : ℕ,
          d₀ * det2 (matApp (scheduleLiftDerivIter A d i₀ n z₀) (b⁻¹ • E))
            (C.Γ n (b * t) - scheduleLiftIter A d i₀ n z₀) =
          b⁻¹ * (d₀ * det2 (matApp (scheduleLiftDerivIter A d i₀ n z₀) E)
            (C.Γ n (b * t) - scheduleLiftIter A d i₀ n z₀)) := by
        intro n
        simp [matApp, det2]
        ring
      simp_rw [hlin]
      have hlim := (C.normalization (b * t)).const_mul b⁻¹
      rwa [inv_mul_cancel_left₀ hb] at hlim
  }, fun _ _ => rfl⟩

/-- Recentering of a `CanonicalStableCurve` at a regular argument `t₀` (`R23` Part 1). -/
lemma canonicalCurve_recenter {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y d₀)
    (t₀ : ℝ) (E₀ : ℝ × ℝ) (χ₀ : ℝ)
    (hreg₀ : IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t₀)) E₀ (deriv (C.Γ 0) t₀) χ₀)
    (hbr₀ : d₀ * det2 E₀ (deriv (C.Γ 0) t₀) = 1) :
    ∃ C_t₀ : CanonicalStableCurve A d z.1.val (C.Γ 0 t₀) E₀ (deriv (C.Γ 0) t₀) d₀,
      ∀ (i : ℤ) (t : ℝ), C_t₀.Γ i t = C.Γ i (t₀ + t) := by
  let D := mkRegularOrbitData hA hd₀ hz hreg hbr
  have hC_eq : ∀ i t, C.Γ i t = D.Γ i t :=
    canonicalCurve_unique hA hd₀ hz hreg hbr C (mkCanonicalCurve hA hd₀ hz hreg hbr)
  have hC0_eq : C.Γ 0 = D.Γ 0 := funext (hC_eq 0)
  have hiter_t₀ : ∀ n : ℕ, scheduleLiftIter A d z.1.val n (C.Γ 0 t₀) = C.Γ n t₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [scheduleLiftIter, ih]
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      rw [this, C.transport]
  refine ⟨{
    Γ := fun i t => C.Γ i (t₀ + t)
    analytic := fun i =>
      (C.analytic i).comp (analyticOnNhd_const.add analyticOnNhd_id) (mapsTo_univ _ _)
    base := by simp
    vel0 := by
      have hd1 : HasDerivAt (C.Γ 0) (deriv (C.Γ 0) t₀) (t₀ + 0) := by
        simpa using ((C.analytic 0 t₀ trivial).differentiableAt).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => t₀ + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add t₀
      have hc := hd1.scomp 0 hd2
      rw [one_smul] at hc
      exact hc.deriv
    transport := fun i t => C.transport i (t₀ + t)
    decay := fun t => by
      obtain ⟨c₁, hc₁, C₁, hC₁⟩ := C.decay (t₀ + t)
      obtain ⟨c₂, hc₂, C₂, hC₂⟩ := C.decay t₀
      set c := min c₁ c₂
      have hc : 0 < c := lt_min hc₁ hc₂
      refine ⟨c, hc, max C₁ 0 + max C₂ 0, fun n => ?_⟩
      rw [hiter_t₀ n]
      have hsub : C.Γ n (t₀ + t) - C.Γ n t₀ =
          (C.Γ n (t₀ + t) - scheduleLiftIter A d z.1.val n z_lift) -
          (C.Γ n t₀ - scheduleLiftIter A d z.1.val n z_lift) := by abel
      rw [hsub]
      refine (norm2_sub_le _ _).trans ?_
      have he₁ : Real.exp (-c₁ * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by have := min_le_left c₁ c₂; have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
      have he₂ : Real.exp (-c₂ * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by have := min_le_right c₁ c₂; have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
      have hb₁ : norm2 (C.Γ n (t₀ + t) - scheduleLiftIter A d z.1.val n z_lift) ≤
          max C₁ 0 * Real.exp (-c * (n : ℝ)) :=
        (hC₁ n).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)).trans
          (mul_le_mul_of_nonneg_left he₁ (le_max_right _ _)))
      have hb₂ : norm2 (C.Γ n t₀ - scheduleLiftIter A d z.1.val n z_lift) ≤
          max C₂ 0 * Real.exp (-c * (n : ℝ)) :=
        (hC₂ n).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)).trans
          (mul_le_mul_of_nonneg_left he₂ (le_max_right _ _)))
      linarith
    normalization := fun t => by
      -- First show `deriv (D.Γ n) t₀ = matApp (M'_n) (deriv (D.Γ 0) t₀)` and deduce `χ₀ = χ`!
      let D₀ := mkRegularOrbitData hA hd₀ (rfl : radianLiftProj (C.Γ 0 t₀) = _) hreg₀ hbr₀
      have hderiv_trans : ∀ n : ℕ,
          deriv (D.Γ (n : ℤ)) t₀ = D₀.Y_seq n := by
        intro n
        induction n with
        | zero =>
          simp [D₀, mkRegularOrbitData, RegularOrbitData.Y_seq, sineDerivProd, matApp_one, hC0_eq]
        | succ n ih =>
          have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
          -- Differentiate `D.Γ (n + 1) s = sineStepR D.K_seq n (D.Γ n s)` at `s = t₀`
          have hd_n : HasDerivAt (D.Γ_C (n : ℤ)) (deriv (D.Γ_C (n : ℤ)) (t₀ : ℂ)) (t₀ : ℂ) :=
            (D.differentiable_Γ_C (n : ℤ) (t₀ : ℂ)).hasDerivAt
          have hd_step := hasDerivAt_comp_sineStepC D.K_seq (n : ℤ) hd_n
          have hfun : D.Γ_C ((n + 1 : ℕ) : ℤ) = fun w =>
              sineStepC D.K_seq (n : ℤ) (D.Γ_C (n : ℤ) w) := by
            funext w; rw [hcast, D.Γ_C_step]
          have hderC : deriv (D.Γ_C ((n + 1 : ℕ) : ℤ)) (t₀ : ℂ) =
              sineDerivAppC D.K_seq (n : ℤ) (D.Γ_C (n : ℤ) (t₀ : ℂ))
                (deriv (D.Γ_C (n : ℤ)) (t₀ : ℂ)) := by
            rw [hfun, hd_step.deriv]
          have hpt : D.Γ_C (n : ℤ) (t₀ : ℂ) = toC2 (sineOrbit D₀.K_seq D₀.z₀ n) := by
            rw [← D.toC2_Γ (n : ℤ) t₀]
            congr 1
            dsimp [D₀, mkRegularOrbitData]
            rw [sineOrbit_eq_scheduleLiftIter, hiter_t₀ n, hC_eq]
          have hv : deriv (D.Γ_C (n : ℤ)) (t₀ : ℂ) = toC2 (D₀.Y_seq n) := by
            rw [← D.toC2_deriv_Γ (n : ℤ) t₀, ih]
          have happ : sineDerivAppC D.K_seq (n : ℤ) (toC2 (sineOrbit D₀.K_seq D₀.z₀ n))
              (toC2 (D₀.Y_seq n)) =
              toC2 (matApp (sineDerivMat D₀.K_seq n (sineOrbit D₀.K_seq D₀.z₀ n)) (D₀.Y_seq n)) := by
            apply Prod.ext
            · simp [sineDerivAppC, toC2, matApp, sineDerivMat, D, D₀, mkRegularOrbitData,
                Complex.ofReal_cos]; ring
            · simp [sineDerivAppC, toC2, matApp, sineDerivMat]
          rw [hpt, hv, happ] at hderC
          have := congrArg re2 hderC
          rw [← D.deriv_Γ_eq_re2 ((n + 1 : ℕ) : ℤ) t₀, re2_toC2] at this
          rw [this]
          simp [RegularOrbitData.Y_seq, sineDerivProd, matApp_mul]
      -- Deduce `χ₀ = D.χ` by comparing `D₀.rate_Y` with `D.norm_deriv_Γ_C_sub_Y_le`
      have hχ_eq : χ₀ = D.χ := by
        set R₀ := |t₀| + 2
        have hR₀2 : 2 ≤ R₀ := by dsimp [R₀]; linarith [abs_nonneg t₀]
        have ht₀_b : (t₀ : ℂ) ∈ ball (0 : ℂ) (R₀ - 1) := by
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp [R₀]; linarith
        -- Eventually `1/2 * norm2 (D.Y_seq n) ≤ norm2 (D₀.Y_seq n) ≤ 2 * norm2 (D.Y_seq n)`
        have hlim_ratio : Tendsto (fun n : ℕ =>
            (2 * D.opConst * D.K₀) * Real.exp (-(93 / 100) * D.χ * (n : ℝ))) atTop (𝓝 0) := by
          simpa using (tendsto_exp_neg_mul_nat (c := (93 / 100) * D.χ)
            (by linarith [D.χ_pos])).const_mul (2 * D.opConst * D.K₀)
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
          (hlim_ratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
        have hrate_eq : Tendsto (fun n : ℕ =>
            Real.log (eucNorm2 (D₀.Y_seq n)) / (n : ℝ)) atTop (𝓝 (-D.χ)) := by
          have hdiff_zero : Tendsto (fun n : ℕ =>
              (Real.log (eucNorm2 (D₀.Y_seq n)) - Real.log (eucNorm2 (D.Y_seq n))) / (n : ℝ))
              atTop (𝓝 0) := by
            have hbd_ev : ∀ᶠ n : ℕ in atTop,
                |(Real.log (eucNorm2 (D₀.Y_seq n)) - Real.log (eucNorm2 (D.Y_seq n))) / (n : ℝ)| ≤
                  Real.log 2 / (n : ℝ) := by
              rw [Filter.eventually_atTop]
              refine ⟨max (max N₁ (D.radAnchor ⌈R₀⌉₊)) 1, fun n hn => ?_⟩
              have hn_anc : D.radAnchor ⌈R₀⌉₊ ≤ n :=
                le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
              have hn1 : N₁ ≤ n :=
                le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
              have herrC := D.norm_deriv_Γ_C_sub_Y_le hR₀2 hn_anc ht₀_b
              rw [← D.toC2_deriv_Γ (n : ℤ) t₀, hderiv_trans n, ← toC2_sub] at herrC
              have herrR : norm2 (D₀.Y_seq n - D.Y_seq n) ≤
                  (1 / 2) * norm2 (D.Y_seq n) := by
                have h1 : norm2 (D₀.Y_seq n - D.Y_seq n) ≤
                    2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) :=
                  (eucNorm2_le_two_mul_norm_toC2 _).trans
                    ((mul_le_mul_of_nonneg_left herrC (by norm_num)).trans (by ring_nf; exact le_rfl))
                have h2 : 2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) =
                    ((2 * D.opConst * D.K₀) * Real.exp (-(93 / 100) * D.χ * (n : ℝ))) *
                    (D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ))) := by
                  have hK0 : D.K₀ ≠ 0 := (lt_of_lt_of_le zero_lt_one D.one_le_K₀).ne'
                  rw [show ((2 * D.opConst * D.K₀) * Real.exp (-(93 / 100) * D.χ * (n : ℝ))) *
                    (D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ))) =
                    2 * D.opConst * (D.K₀ * D.K₀⁻¹) *
                      (Real.exp (-(93 / 100) * D.χ * (n : ℝ)) *
                        Real.exp ((-D.χ - D.eps) * (n : ℝ))) by ring,
                    mul_inv_cancel₀ hK0, mul_one, ← Real.exp_add]
                  dsimp [RegularOrbitData.eps]; congr 2; ring
                refine h1.trans ?_
                rw [h2]
                exact mul_le_mul ((hN₁ n hn1).le) (D.Y_seq_ge n)
                  (mul_nonneg (inv_nonneg.mpr (le_trans zero_le_one D.one_le_K₀)) (Real.exp_nonneg _))
                  (by norm_num)
              have hYn_pos : 0 < norm2 (D.Y_seq n) := D.Y_seq_norm_pos n
              have hlo : (1 / 2) * norm2 (D.Y_seq n) ≤ norm2 (D₀.Y_seq n) := by
                have := norm2_sub_le (D.Y_seq n) (D₀.Y_seq n)
                have hsym : norm2 (D.Y_seq n - D₀.Y_seq n) = norm2 (D₀.Y_seq n - D.Y_seq n) := by
                  rw [← neg_sub, norm2_neg]
                have htri : norm2 (D.Y_seq n) ≤ norm2 (D.Y_seq n - D₀.Y_seq n) + norm2 (D₀.Y_seq n) := by
                  simpa using norm2_add_le (D.Y_seq n - D₀.Y_seq n) (D₀.Y_seq n)
                linarith
              have hhi : norm2 (D₀.Y_seq n) ≤ 2 * norm2 (D.Y_seq n) := by
                have htri : norm2 (D₀.Y_seq n) ≤ norm2 (D₀.Y_seq n - D.Y_seq n) + norm2 (D.Y_seq n) := by
                  simpa using norm2_add_le (D₀.Y_seq n - D.Y_seq n) (D.Y_seq n)
                linarith
              have hD₀Y_pos : 0 < norm2 (D₀.Y_seq n) := lt_of_lt_of_le (by positivity) hlo
              have hlog_lo : Real.log (norm2 (D.Y_seq n)) - Real.log 2 ≤
                  Real.log (norm2 (D₀.Y_seq n)) := by
                have hlo' : (2 : ℝ)⁻¹ * norm2 (D.Y_seq n) ≤ norm2 (D₀.Y_seq n) := by linarith
                have := Real.log_le_log (by positivity) hlo'
                rw [Real.log_mul (by norm_num) hYn_pos.ne', Real.log_inv] at this
                linarith
              have hlog_hi : Real.log (norm2 (D₀.Y_seq n)) ≤
                  Real.log (norm2 (D.Y_seq n)) + Real.log 2 := by
                have := Real.log_le_log hD₀Y_pos hhi
                rw [Real.log_mul (by norm_num) hYn_pos.ne'] at this
                linarith
              rw [abs_div, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
              apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
              rw [eucNorm2_eq_norm2, abs_le]
              exact ⟨by linarith, by linarith⟩
            have h0 : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
            exact squeeze_zero_norm' hbd_ev h0
          have hsum : Tendsto (fun n : ℕ =>
              Real.log (eucNorm2 (D.Y_seq n)) / (n : ℝ) +
                (Real.log (eucNorm2 (D₀.Y_seq n)) - Real.log (eucNorm2 (D.Y_seq n))) / (n : ℝ))
              atTop (𝓝 (-D.χ + 0)) := D.rate_Y.add hdiff_zero
          rw [add_zero] at hsum
          refine hsum.congr fun n => ?_
          ring
        exact neg_injective (tendsto_nhds_unique D₀.rate_Y hrate_eq)
      -- Now use 2-step Cauchy on `f_n(w) = D.Γ_C n w - z_n - w • Y_n` around `t₀`!
      set R := |t₀| + |t| + 4
      set m := ⌈R⌉₊
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hcut_m : D.cutoff ((m : ℝ) + 2) hm1 ≤ D.radAnchor m :=
        D.cutoff_le_radAnchor m
      let err : ℕ → ℝ := fun n =>
        d₀ * det2 (matApp (scheduleLiftDerivIter A d z.1.val n (C.Γ 0 t₀)) E₀)
          (C.Γ n (t₀ + t) - scheduleLiftIter A d z.1.val n (C.Γ 0 t₀)) - t
      suffices herr : Tendsto err atTop (𝓝 0) by
        simpa [err] using herr.add_const t
      -- Notice `D₀.E_seq n = matApp (scheduleLiftDerivIter A d z.1.val n (C.Γ 0 t₀)) E₀`
      have hE₀_bd : ∃ K_E : ℝ, 1 ≤ K_E ∧
          ∀ n : ℕ, norm2 (D₀.E_seq n) ≤ K_E * Real.exp ((D.χ + D.eps) * (n : ℝ)) := by
        obtain ⟨K_E, hK1, hE, _⟩ := exists_frameConst_eps D₀ D.eps_pos
        have hD₀χ : D₀.χ = D.χ := hχ_eq
        rw [hD₀χ] at hE
        exact ⟨K_E, hK1, hE⟩
      obtain ⟨K_E, hKE1, hE₀_le⟩ := hE₀_bd
      have herr_bd : ∀ᶠ n : ℕ in atTop,
          |err n| ≤ (8 * |d₀| * K_E * D.opConst * (|t| ^ 2 + 1)) *
            Real.exp (-(93 / 100) * D.χ * (n : ℝ)) := by
        rw [Filter.eventually_atTop]
        refine ⟨D.radAnchor m, fun n hn => ?_⟩
        -- On `ball 0 (m + 2)`, `f_n(w) = D.Γ_C n w - toC2 z_n - w • toC2 Y_n` has `‖f_n(w)‖ ≤ opConst * e^{-1.94 χ n}`
        let f_n : ℂ → ℂ × ℂ := fun w =>
          D.Γ_C (n : ℤ) w - (toC2 (sineOrbit D.K_seq D.z₀ n) + w • toC2 (D.Y_seq n))
        have hfn_diff : Differentiable ℂ f_n :=
          (D.differentiable_Γ_C (n : ℤ)).sub
            ((differentiable_const _).add (differentiable_id.smul_const _))
        have hfn_bd : ∀ w ∈ ball (0 : ℂ) ((m : ℝ) + 2),
            ‖f_n w‖ ≤ D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
          intro w hw
          have hΓw : D.Γ_C (n : ℤ) w =
              toC2 (sineOrbit D.K_seq D.z₀ n) + D.Z_lim n w := by
            rw [D.Γ_C_eq_anchorCurve m (n : ℤ) hw]
            exact D.anchorCurve_nat_ge hm1 hcut_m hn hw
          have hfw : f_n w = D.Z_lim n w - w • toC2 (D.Y_seq n) := by
            dsimp [f_n]; rw [hΓw]; abel
          rw [hfw]
          exact D.norm_Z_lim_sub_linear_le hm1 (le_trans hcut_m hn) hw
        -- First derivative of `f_n` is bounded by `opConst * e^{-1.94 χ n}` on `ball 0 (m + 1)`
        have hdf1_bd : ∀ z₁ ∈ ball (0 : ℂ) ((m : ℝ) + 1),
            ‖deriv f_n z₁‖ ≤ D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
          intro z₁ hz₁
          have hcb1 : closedBall z₁ 1 ⊆ ball (0 : ℂ) ((m : ℝ) + 2) := by
            intro w hw
            rw [mem_ball, dist_zero_right] at hz₁ ⊢
            rw [mem_closedBall, dist_eq_norm] at hw
            calc ‖w‖ = ‖(w - z₁) + z₁‖ := by abel_nf
              _ ≤ ‖w - z₁‖ + ‖z₁‖ := norm_add_le _ _
              _ < 1 + ((m : ℝ) + 1) := add_lt_add_of_le_of_lt hw hz₁
              _ = (m : ℝ) + 2 := by ring
          simpa [div_one] using SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall
            hfn_diff.differentiableOn one_pos (subset_univ _) (fun w hw => hfn_bd w (hcb1 hw))
        -- Second derivative `deriv (deriv f_n)` is bounded by `opConst * e^{-1.94 χ n}` on `ball 0 m`
        have hdf_entire : Differentiable ℂ (deriv f_n) :=
          differentiableOn_univ.mp (hfn_diff.differentiableOn.deriv isOpen_univ)
        have hdf2_bd : ∀ z₂ ∈ ball (0 : ℂ) (m : ℝ),
            ‖deriv (deriv f_n) z₂‖ ≤ D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
          intro z₂ hz₂
          have hcb2 : closedBall z₂ 1 ⊆ ball (0 : ℂ) ((m : ℝ) + 1) := by
            intro w hw
            rw [mem_ball, dist_zero_right] at hz₂ ⊢
            rw [mem_closedBall, dist_eq_norm] at hw
            calc ‖w‖ = ‖(w - z₂) + z₂‖ := by abel_nf
              _ ≤ ‖w - z₂‖ + ‖z₂‖ := norm_add_le _ _
              _ < 1 + (m : ℝ) := add_lt_add_of_le_of_lt hw hz₂
              _ = (m : ℝ) + 1 := by ring
          simpa [div_one] using SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall
            hdf_entire.differentiableOn one_pos (subset_univ _) (fun w hw => hdf1_bd w (hcb2 hw))
        -- Real segment Taylor remainder for `g(s) = f_n(t₀ + s) - f_n(t₀) - s • deriv f_n t₀` on `[0, t]`
        let g : ℝ → ℂ × ℂ := fun s =>
          f_n ((t₀ + s : ℝ) : ℂ) - f_n (t₀ : ℂ) - (s : ℂ) • deriv f_n (t₀ : ℂ)
        have hg0 : g 0 = 0 := by simp [g]
        have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
            HasDerivAt g (deriv f_n ((t₀ + s : ℝ) : ℂ) - deriv f_n (t₀ : ℂ)) s ∧
            ‖deriv f_n ((t₀ + s : ℝ) : ℂ) - deriv f_n (t₀ : ℂ)‖ ≤
              (|t| * D.opConst) * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
          intro s hs
          have hda1 : HasDerivAt f_n (deriv f_n ((t₀ + s : ℝ) : ℂ)) ((t₀ + s : ℝ) : ℂ) :=
            (hfn_diff _).hasDerivAt
          have hda1R : HasDerivAt (fun u : ℝ => f_n ((t₀ + u : ℝ) : ℂ))
              (deriv f_n ((t₀ + s : ℝ) : ℂ)) s := by
            rw [hasDerivAt_iff_isLittleO_nhds_zero] at hda1 ⊢
            rw [Asymptotics.isLittleO_iff] at hda1 ⊢
            intro ε hε
            have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
              Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
            filter_upwards [hlim.eventually (hda1 hε)] with h hh
            have hpt_eq : ((t₀ + (s + h) : ℝ) : ℂ) = ((t₀ + s : ℝ) : ℂ) + (h : ℂ) := by
              push_cast; ring
            rw [hpt_eq]
            simpa [Complex.coe_smul] using hh
          have hda2R : HasDerivAt (fun u : ℝ => (u : ℂ) • deriv f_n (t₀ : ℂ))
              (deriv f_n (t₀ : ℂ)) s := by
            rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
            intro ε hε
            refine Eventually.of_forall fun h => ?_
            have h0 : ((s + h : ℝ) : ℂ) • deriv f_n (t₀ : ℂ) -
                (s : ℂ) • deriv f_n (t₀ : ℂ) - h • deriv f_n (t₀ : ℂ) = 0 := by
              rw [← Complex.coe_smul h, Complex.ofReal_add, add_smul]
              abel
            rw [h0, norm_zero]
            exact mul_nonneg hε.le (norm_nonneg h)
          refine ⟨(hda1R.sub_const _).sub hda2R, ?_⟩
          -- Mean value bound on `u ↦ deriv f_n (t₀ + u)` between `0` and `s`!
          have hs_abs : |s| ≤ |t| := by
            rw [Set.mem_uIcc] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
            · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
          let df_real : ℝ → ℂ × ℂ := fun v => deriv f_n ((t₀ + v : ℝ) : ℂ)
          have hmv2 : ‖df_real s - df_real 0‖ ≤
              (D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ))) * ‖s - 0‖ := by
            refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f' := fun u => deriv (deriv f_n) ((t₀ + u : ℝ) : ℂ))
              (fun u _ => ?_) (fun u hu => ?_) (convex_uIcc 0 s)
              Set.left_mem_uIcc Set.right_mem_uIcc
            · have hda_u : HasDerivAt (deriv f_n) (deriv (deriv f_n) ((t₀ + u : ℝ) : ℂ))
                  ((t₀ + u : ℝ) : ℂ) := (hdf_entire _).hasDerivAt
              have hda_uR : HasDerivAt df_real
                  (deriv (deriv f_n) ((t₀ + u : ℝ) : ℂ)) u := by
                rw [hasDerivAt_iff_isLittleO_nhds_zero] at hda_u ⊢
                rw [Asymptotics.isLittleO_iff] at hda_u ⊢
                intro ε hε
                have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
                  Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
                filter_upwards [hlim.eventually (hda_u hε)] with h hh
                dsimp [df_real]
                have hpt_eq : ((t₀ + (u + h) : ℝ) : ℂ) = ((t₀ + u : ℝ) : ℂ) + (h : ℂ) := by
                  push_cast; ring
                rw [hpt_eq]
                simpa [Complex.coe_smul] using hh
              exact hda_uR.hasDerivWithinAt
            · apply hdf2_bd
              rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
              have hu_abs : |u| ≤ |s| := by
                rw [Set.mem_uIcc] at hu
                rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
                · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
              have : |t₀ + u| ≤ |t₀| + |u| := abs_add_le t₀ u
              have hm_ge : R ≤ (m : ℝ) := Nat.le_ceil R
              dsimp [R] at hm_ge
              linarith
          rw [Real.norm_eq_abs, sub_zero] at hmv2
          dsimp [df_real] at hmv2
          have h0_eq : ((t₀ + 0 : ℝ) : ℂ) = (t₀ : ℂ) := by simp
          rw [h0_eq] at hmv2
          refine hmv2.trans ?_
          calc D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) * |s|
              ≤ D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) * |t| :=
                mul_le_mul_of_nonneg_left hs_abs
                  (mul_nonneg D.opConst_nonneg (Real.exp_nonneg _))
            _ = _ := by ring
        have hgt_bd : ‖g t‖ ≤ (|t| ^ 2 * D.opConst) * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
          have hmv1 : ‖g t - g 0‖ ≤
              ((|t| * D.opConst) * Real.exp (-(194 / 100) * D.χ * (n : ℝ))) * ‖t - 0‖ :=
            Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun s hs => (hg_deriv s hs).1.hasDerivWithinAt)
              (fun s hs => (hg_deriv s hs).2)
              (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
          rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv1
          refine hmv1.trans (le_of_eq ?_)
          ring
        -- Relate `toC2 (D.Γ n (t₀ + t) - D.Γ n t₀ - t • D₀.Y_seq n)` to `g t`!
        let rem : ℝ × ℝ := D.Γ n (t₀ + t) - D.Γ n t₀ - t • D₀.Y_seq n
        have htoC_rem : toC2 rem = g t := by
          have hder_fn : deriv f_n (t₀ : ℂ) = deriv (D.Γ_C (n : ℤ)) (t₀ : ℂ) - toC2 (D.Y_seq n) := by
            have hd1 : HasDerivAt (D.Γ_C (n : ℤ)) (deriv (D.Γ_C (n : ℤ)) (t₀ : ℂ)) (t₀ : ℂ) :=
              (D.differentiable_Γ_C (n : ℤ) (t₀ : ℂ)).hasDerivAt
            have hid : HasDerivAt (fun w : ℂ => w) 1 (t₀ : ℂ) := hasDerivAt_id _
            have hlin : HasDerivAt (fun w : ℂ => w • toC2 (D.Y_seq n)) (toC2 (D.Y_seq n)) (t₀ : ℂ) := by
              have h := hid.smul_const (toC2 (D.Y_seq n))
              rw [one_smul] at h
              exact h
            have hd2 : HasDerivAt (fun w : ℂ => toC2 (sineOrbit D.K_seq D.z₀ n) + w • toC2 (D.Y_seq n))
                (0 + toC2 (D.Y_seq n)) (t₀ : ℂ) :=
              (hasDerivAt_const _ _).add hlin
            have hsub : HasDerivAt f_n (deriv (D.Γ_C (n : ℤ)) (t₀ : ℂ) - (0 + toC2 (D.Y_seq n))) (t₀ : ℂ) :=
              hd1.sub hd2
            rw [zero_add] at hsub
            exact hsub.deriv
          dsimp [rem, g, f_n]
          rw [toC2_sub, toC2_sub, toC2_smul, D.toC2_Γ, D.toC2_Γ, hder_fn,
            ← hderiv_trans n, D.toC2_deriv_Γ]
          push_cast
          simp only [smul_sub, add_smul]
          abel
        have hrem_norm : norm2 rem ≤
            (2 * D.opConst * (|t| ^ 2 + 1)) * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
          calc norm2 rem ≤ 2 * ‖toC2 rem‖ := eucNorm2_le_two_mul_norm_toC2 rem
            _ = 2 * ‖g t‖ := by rw [htoC_rem]
            _ ≤ 2 * ((|t| ^ 2 * D.opConst) * Real.exp (-(194 / 100) * D.χ * (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hgt_bd (by norm_num)
            _ ≤ _ := by
                have : 0 ≤ D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) :=
                  mul_nonneg D.opConst_nonneg (Real.exp_nonneg _)
                nlinarith
        have herr_eq : err n = d₀ * det2 (D₀.E_seq n) rem := by
          have hbr_n : d₀ * det2 (D₀.E_seq n) (D₀.Y_seq n) = 1 := by
            rw [← det2R_eq_det2, D₀.det_EY_eq n]
            exact mul_inv_cancel₀ hd₀
          have hEn : matApp (scheduleLiftDerivIter A d z.1.val n (C.Γ 0 t₀)) E₀ = D₀.E_seq n := by
            simp [D₀, mkRegularOrbitData, RegularOrbitData.E_seq, sineDerivProd_eq_scheduleLiftDerivIter]
          have hdisp : C.Γ n (t₀ + t) - scheduleLiftIter A d z.1.val n (C.Γ 0 t₀) =
              t • D₀.Y_seq n + rem := by
            rw [hiter_t₀ n, hC_eq, hC_eq]; dsimp [rem]; abel
          dsimp [err]
          rw [hEn, hdisp]
          have : det2 (D₀.E_seq n) (t • D₀.Y_seq n + rem) =
              t * det2 (D₀.E_seq n) (D₀.Y_seq n) + det2 (D₀.E_seq n) rem := by
            simp [det2]; ring
          rw [this]
          linear_combination t * hbr_n
        rw [herr_eq, abs_mul]
        calc |d₀| * |det2 (D₀.E_seq n) rem|
            ≤ |d₀| * (2 * norm2 (D₀.E_seq n) * norm2 rem) :=
              mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
          _ ≤ |d₀| * (2 * (K_E * Real.exp ((D.χ + D.eps) * (n : ℝ))) *
                ((2 * D.opConst * (|t| ^ 2 + 1)) * Real.exp (-(194 / 100) * D.χ * (n : ℝ)))) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have hKE_nn : 0 ≤ 2 * (K_E * Real.exp ((D.χ + D.eps) * (n : ℝ))) := by positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hE₀_le n) (by norm_num))
                hrem_norm (Real.sqrt_nonneg _) hKE_nn
          _ ≤ (8 * |d₀| * K_E * D.opConst * (|t| ^ 2 + 1)) *
                (Real.exp ((D.χ + D.eps) * (n : ℝ)) * Real.exp (-(194 / 100) * D.χ * (n : ℝ))) := by
              have : 0 ≤ |d₀| * K_E * D.opConst * (|t| ^ 2 + 1) *
                  (Real.exp ((D.χ + D.eps) * (n : ℝ)) * Real.exp (-(194 / 100) * D.χ * (n : ℝ))) := by
                have := D.opConst_nonneg; positivity
              nlinarith
          _ = (8 * |d₀| * K_E * D.opConst * (|t| ^ 2 + 1)) *
                Real.exp (-(93 / 100) * D.χ * (n : ℝ)) := by
              rw [← Real.exp_add]; dsimp [RegularOrbitData.eps]; congr 2; ring
      have h0 : Tendsto (fun n : ℕ =>
          (8 * |d₀| * K_E * D.opConst * (|t| ^ 2 + 1)) *
            Real.exp (-(93 / 100) * D.χ * (n : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_exp_neg_mul_nat (c := (93 / 100) * D.χ)
          (by linarith [D.χ_pos])).const_mul _
      exact squeeze_zero_norm' herr_bd h0
  }, fun _ _ => rfl⟩

end SmallParameterStandardMap.Rigidity.R23
