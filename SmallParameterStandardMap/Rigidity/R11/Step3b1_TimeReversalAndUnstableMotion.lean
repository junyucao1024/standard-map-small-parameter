module

public import SmallParameterStandardMap.Rigidity.R11.Step3a3b_DerivativeIdentityEq6

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3b1): Time-Reversal Conjugacy, Canonical Unstable Motion `R_t`, and Tail Quadratic Estimates

Uses the exact reverser `scheduleRev d (i, q, p) = (i - 1, p, q)` (`Defs.lean`) and `swap2 (u, v) = (v, u)`
to conjugate the unstable dynamics (`scheduleInvMap`, backward cocycle, unstable curves) directly to
`scheduleMap` and `CanonicalStableCurve`:
- `isScheduleRegular_scheduleRev_iff`: `IsScheduleRegular A d (scheduleRev d x) (swap2 Y) (swap2 E) χ ↔ IsScheduleRegular A d x E Y χ`.
- `revCrossingCode`, `unstableShiftRaw`, `unstableShiftFund`: measurable canonical unstable motion `R_t`.
- `canonicalCurve_tail_quadratic_le` and `canonicalCurve_tail_vel_le`: exponential `O(L^{-1.995 l})`
  tail quadratic bounds on position and velocity along `CanonicalStableCurve` (hence along unstable curves).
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

/-! ### 1. Exact time-reversal conjugacy via `scheduleRev` and `swap2` -/

/-- Reversed sheet index `i - 1 mod d.period`. -/
def revSheet (d : SineSchedule) (i : Fin d.period) : Fin d.period :=
  ⟨(i.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩

@[simp] lemma revSheet_revSheet (d : SineSchedule) (i : Fin d.period) :
    revSheet d (revSheet d i) = i := by
  ext; have hi := i.isLt
  cases d <;> simp [revSheet, SineSchedule.period] at hi ⊢ <;> omega

lemma scheduleRev_eq (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleRev d x = (revSheet d x.1, x.2.2, x.2.1) := rfl

@[simp] lemma scheduleRev_involutive (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleRev d (scheduleRev d x) = x := by
  rcases x with ⟨i, q, p⟩
  simp [scheduleRev_eq, revSheet_revSheet]

lemma scheduleRev_scheduleMap (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleRev d (scheduleMap A d x) = scheduleInvMap A d (scheduleRev d x) := by
  simp [scheduleInvMap, scheduleRev_involutive]

lemma scheduleRev_scheduleInvMap (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleRev d (scheduleInvMap A d x) = scheduleMap A d (scheduleRev d x) := by
  simp [scheduleInvMap, scheduleRev_involutive]

lemma scheduleRev_scheduleMap_iter (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) (n : ℕ) :
    scheduleRev d ((scheduleMap A d)^[n] x) = (scheduleInvMap A d)^[n] (scheduleRev d x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', scheduleRev_scheduleMap, ih]

lemma scheduleRev_scheduleInvMap_iter (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) (n : ℕ) :
    scheduleRev d ((scheduleInvMap A d)^[n] x) = (scheduleMap A d)^[n] (scheduleRev d x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', scheduleRev_scheduleInvMap, ih]

/-- Linear swap matrix `J_swap = !![0, 1; 1, 0]`. -/
def swap2Mat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

@[simp] lemma matApp_swap2Mat (v : ℝ × ℝ) : matApp swap2Mat v = swap2 v := by
  ext <;> simp [matApp, swap2Mat, swap2]

@[simp] lemma swap2Mat_mul_self : swap2Mat * swap2Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap2Mat, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma swap2Mat_det : swap2Mat.det = -1 := by
  simp [swap2Mat, Matrix.det_fin_two]

lemma scheduleDerivMat_scheduleRev (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    swap2Mat * scheduleDerivMat A d (scheduleRev d x) * swap2Mat = scheduleInvDerivMat A d x := by
  unfold scheduleInvDerivMat
  refine (Matrix.inv_eq_right_inv ?_).symm
  have hinv_eq : (scheduleInvMap A d x).1.val = (revSheet d x.1).val ∧
      (scheduleInvMap A d x).2.1 = x.2.2 := by
    rcases x with ⟨i, q, p⟩
    have hi := i.isLt
    simp only [scheduleInvMap, scheduleMap, scheduleRev_eq, revSheet]
    constructor
    · cases d
      · simp [SineSchedule.period] at hi ⊢
      · simp [SineSchedule.period] at hi ⊢; omega
    · trivial
  have h1 : scheduleDerivMat A d (scheduleInvMap A d x) =
      !![2 + A * d.entry (revSheet d x.1).val * cosRad x.2.2, -1; 1, 0] := by
    unfold scheduleDerivMat; rw [hinv_eq.1, hinv_eq.2]
  have h2 : scheduleDerivMat A d (scheduleRev d x) =
      !![2 + A * d.entry (revSheet d x.1).val * cosRad x.2.2, -1; 1, 0] := rfl
  rw [h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swap2Mat, Matrix.mul_apply, Fin.sum_univ_two]

lemma scheduleInvDerivMat_scheduleRev (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    swap2Mat * scheduleInvDerivMat A d (scheduleRev d x) * swap2Mat = scheduleDerivMat A d x := by
  have h := scheduleDerivMat_scheduleRev A d (scheduleRev d x)
  rw [scheduleRev_involutive] at h
  calc swap2Mat * scheduleInvDerivMat A d (scheduleRev d x) * swap2Mat
      = swap2Mat * (swap2Mat * scheduleDerivMat A d x * swap2Mat) * swap2Mat := by rw [← h]
    _ = (swap2Mat * swap2Mat) * scheduleDerivMat A d x * (swap2Mat * swap2Mat) := by
        simp only [Matrix.mul_assoc]
    _ = scheduleDerivMat A d x := by rw [swap2Mat_mul_self, one_mul, mul_one]

lemma cocycleProdGen_scheduleRev_fwd (A : ℝ) (d : SineSchedule)
    (x : Fin d.period × RadianTorus) (n : ℕ) (v : ℝ × ℝ) :
    matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleRev d x) n) (swap2 v) =
      swap2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) x n) v) := by
  induction n with
  | zero => simp [cocycleProdGen, matApp]
  | succ n ih =>
    simp only [cocycleProdGen, matApp_mul]
    rw [ih, ← scheduleRev_scheduleInvMap_iter, ← matApp_swap2Mat, ← matApp_mul, ← matApp_swap2Mat]
    have hstep : swap2Mat * scheduleDerivMat A d (scheduleRev d ((scheduleInvMap A d)^[n] x)) * swap2Mat =
        scheduleInvDerivMat A d ((scheduleInvMap A d)^[n] x) :=
      scheduleDerivMat_scheduleRev A d ((scheduleInvMap A d)^[n] x)
    let w := matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) x n) v
    calc matApp (scheduleDerivMat A d (scheduleRev d ((scheduleInvMap A d)^[n] x)) * swap2Mat) w
        = matApp ((swap2Mat * swap2Mat) * scheduleDerivMat A d (scheduleRev d ((scheduleInvMap A d)^[n] x)) * swap2Mat) w := by
            rw [swap2Mat_mul_self, one_mul]
      _ = matApp (swap2Mat * (swap2Mat * scheduleDerivMat A d (scheduleRev d ((scheduleInvMap A d)^[n] x)) * swap2Mat)) w := by
            simp only [Matrix.mul_assoc]
      _ = matApp (swap2Mat * scheduleInvDerivMat A d ((scheduleInvMap A d)^[n] x)) w := by rw [hstep]
      _ = matApp swap2Mat (matApp (scheduleInvDerivMat A d ((scheduleInvMap A d)^[n] x)) w) := by rw [matApp_mul]

lemma cocycleProdGen_scheduleRev_bwd (A : ℝ) (d : SineSchedule)
    (x : Fin d.period × RadianTorus) (n : ℕ) (v : ℝ × ℝ) :
    matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleRev d x) n) (swap2 v) =
      swap2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) x n) v) := by
  have h := cocycleProdGen_scheduleRev_fwd A d (scheduleRev d x) n (swap2 v)
  rw [scheduleRev_involutive, swap2_swap2] at h
  have h2 := congrArg swap2 h
  simpa only [swap2_swap2] using h2.symm

/-- Exact equivalence of `IsScheduleRegular` under time reversal `scheduleRev` (swapping `E` and `Y`). -/
theorem isScheduleRegular_scheduleRev_iff {A : ℝ} {d : SineSchedule}
    {x : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ} :
    IsScheduleRegular A d (scheduleRev d x) (swap2 Y) (swap2 E) χ ↔
      IsScheduleRegular A d x E Y χ := by
  have hdet : det2 (swap2 Y) (swap2 E) = det2 E Y := by dsimp [swap2, det2]; ring
  have hnorm_fwd : ∀ v : ℝ × ℝ, ∀ n : ℕ,
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleRev d x) n) (swap2 v)) =
        norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) x n) v) := fun v n => by
    rw [cocycleProdGen_scheduleRev_fwd, norm2_swap2]
  have hnorm_bwd : ∀ v : ℝ × ℝ, ∀ n : ℕ,
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleRev d x) n) (swap2 v)) =
        norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) x n) v) := fun v n => by
    rw [cocycleProdGen_scheduleRev_bwd, norm2_swap2]
  constructor
  · rintro ⟨hχ, hne, hE_fwd, hY_fwd, hE_bwd, hY_bwd⟩
    refine ⟨hχ, by rwa [← hdet], ?_, ?_, ?_, ?_⟩
    · simpa only [hnorm_bwd E] using hY_bwd
    · simpa only [hnorm_bwd Y] using hE_bwd
    · simpa only [hnorm_fwd E] using hY_fwd
    · simpa only [hnorm_fwd Y] using hE_fwd
  · rintro ⟨hχ, hne, hE_fwd, hY_fwd, hE_bwd, hY_bwd⟩
    refine ⟨hχ, by rwa [hdet], ?_, ?_, ?_, ?_⟩
    · simpa only [hnorm_fwd Y] using hY_bwd
    · simpa only [hnorm_fwd E] using hE_bwd
    · simpa only [hnorm_bwd Y] using hY_fwd
    · simpa only [hnorm_bwd E] using hE_fwd

/-- Forward iterates from `(revSheet d i, swap2 z)` match `swap2` of backward iterates from `(i, z)`. -/
lemma scheduleLiftIter_revSheet_swap2 (A : ℝ) (d : SineSchedule) (i : Fin d.period)
    (z : ℝ × ℝ) (n : ℕ) :
    swap2 (scheduleLiftIter A d (revSheet d i).val n (swap2 z)) =
      scheduleLiftPast A d i.val n z := by
  have hkick : ∀ k : ℕ, d.entry ((revSheet d i).val + k) = d.entry ((i.val : ℤ) - ((k : ℤ) + 1)).natAbs := fun k => by
    have hi := i.isLt
    cases d with
    | constant => rfl
    | alternating γ =>
      simp only [SineSchedule.entry, revSheet, SineSchedule.period] at hi ⊢
      have hmod : (((i.val + 1) % 2 + k) % 2 = 0) ↔
          (((i.val : ℤ) - ((k : ℤ) + 1)).natAbs % 2 = 0) := by omega
      have hsub : i.val + 2 - 1 = i.val + 1 := by omega
      simp only [hsub, hmod]
  have h2 : scheduleLiftIter A d (revSheet d i).val n (swap2 z) =
      sineOrbit (scheduleKickBwd A d i.val) (swap2 z) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [scheduleLiftIter, sineOrbit, ih]
      dsimp only [scheduleLift, sineStepR, scheduleKickBwd]
      have hent : d.entry ((revSheet d i).val + (n : ℤ)).natAbs = d.entry ((i.val : ℤ) - ((n : ℤ) + 1)).natAbs := by
        have hnat : ((revSheet d i).val + (n : ℤ)).natAbs = (revSheet d i).val + n := by omega
        rw [hnat, hkick n]
      rw [hent]
  have h1 := swap2_scheduleLiftPast A d i.val z n
  rw [h2, ← h1, swap2_swap2]

/-- Forward Jacobian along `(revSheet d i, swap2 z)` matches `swap2` of `scheduleVecPast` from `(i, z)`. -/
lemma scheduleLiftDerivIter_revSheet_swap2 (A : ℝ) (d : SineSchedule) (i : Fin d.period)
    (z v : ℝ × ℝ) (n : ℕ) :
    swap2 (matApp (scheduleLiftDerivIter A d (revSheet d i).val n (swap2 z)) (swap2 v)) =
      scheduleVecPast A d i.val z v n := by
  have hkick : ∀ k : ℕ, d.entry ((revSheet d i).val + k) = d.entry ((i.val : ℤ) - ((k : ℤ) + 1)).natAbs := fun k => by
    have hi := i.isLt
    cases d with
    | constant => rfl
    | alternating γ =>
      simp only [SineSchedule.entry, revSheet, SineSchedule.period] at hi ⊢
      have hmod : (((i.val + 1) % 2 + k) % 2 = 0) ↔
          (((i.val : ℤ) - ((k : ℤ) + 1)).natAbs % 2 = 0) := by omega
      have hsub : i.val + 2 - 1 = i.val + 1 := by omega
      simp only [hsub, hmod]
  have h2 : scheduleLiftDerivIter A d (revSheet d i).val n (swap2 z) =
      sineDerivProd (scheduleKickBwd A d i.val) (swap2 z) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [scheduleLiftDerivIter, sineDerivProd, ih]
      congr 1
      have horb : scheduleLiftIter A d (revSheet d i).val n (swap2 z) =
          sineOrbit (scheduleKickBwd A d i.val) (swap2 z) n := by
        have := congrArg swap2 (scheduleLiftIter_revSheet_swap2 A d i z n)
        simpa only [swap2_swap2, swap2_scheduleLiftPast] using this
      rw [horb]
      dsimp only [scheduleLiftDeriv, sineDerivMat, scheduleKickBwd]
      have hent : d.entry ((revSheet d i).val + (n : ℤ)).natAbs = d.entry ((i.val : ℤ) - ((n : ℤ) + 1)).natAbs := by
        have hnat : ((revSheet d i).val + (n : ℤ)).natAbs = (revSheet d i).val + n := by omega
        rw [hnat, hkick n]
      rw [hent]
  have h1 := swap2_scheduleVecPast A d i.val z v n
  rw [h2, ← h1, swap2_swap2]

lemma scheduleLiftPast_eq_scheduleLiftZ (A : ℝ) (d : SineSchedule) (i : Fin d.period)
    (z : ℝ × ℝ) (n : ℕ) :
    scheduleLiftZ A d i (-(n : ℤ)) z = scheduleLiftPast A d i.val n z := by
  have hprev : ∀ m : ℕ, (scheduleLiftStepBwd A d)^[m] (i, z) =
      (⟨(((i.val : ℤ) - (m : ℤ)) % (d.period : ℤ)).toNat, by
        cases d with | constant => simp [SineSchedule.period] | alternating _ => simp [SineSchedule.period]; omega⟩,
       scheduleLiftPast A d i.val m z) := fun m => by
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, scheduleLiftPast]
      apply Prod.ext
      · ext; have hi := i.isLt; cases d <;> simp [SineSchedule.period] at hi ⊢ <;> omega
      · rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm]
      simp only [scheduleLiftStepBwd, scheduleLiftPast, scheduleLiftInv]
      have hidx_eq : ((((i.val : ℤ) - (m : ℤ)) % (d.period : ℤ)).toNat + d.period - 1) % d.period =
          (((i.val : ℤ) - ((m + 1 : ℕ) : ℤ)) % (d.period : ℤ)).toNat := by
        cases d with | constant => simp [SineSchedule.period] | alternating _ => simp [SineSchedule.period]; omega
      have hent : d.entry (((((i.val : ℤ) - (m : ℤ)) % (d.period : ℤ)).toNat + d.period - 1) % d.period) =
          d.entry ((i.val : ℤ) - ((m + 1 : ℕ) : ℤ)).natAbs := by
        cases d with
        | constant => rfl
        | alternating γ =>
          have hmod : (((((i.val : ℤ) - (m : ℤ)) % ((SineSchedule.alternating γ).period : ℤ)).toNat +
                (SineSchedule.alternating γ).period - 1) % (SineSchedule.alternating γ).period % 2 = 0) ↔
              (((i.val : ℤ) - ((m + 1 : ℕ) : ℤ)).natAbs % 2 = 0) := by
            simp only [SineSchedule.period]; omega
          simp only [SineSchedule.entry, hmod]
      apply Prod.ext
      · ext; exact hidx_eq
      · simp only [scheduleLiftInvAt, finStepBwd, hent]
  cases n with
  | zero => rfl
  | succ n =>
    have hneg : -((n + 1 : ℕ) : ℤ) = Int.negSucc n := by omega
    rw [hneg]
    dsimp only [scheduleLiftZ, scheduleLiftStepZ]
    rw [hprev (n + 1)]

/-! ### 2. Reverser on `CrossingCode` / `LabeledCrossing` and Canonical Unstable Motion `R_t` -/

/-- Time-reversal involution on `CrossingCode`: applies `scheduleRev` to point and swaps `E ↔ Y`. -/
def revCrossingCode (c : CrossingCode) : CrossingCode :=
  let p := if c.1 then 2 else 1
  (c.1, c.2.1, c.2.2.1, (c.2.2.2.1 + p - 1) % p,
    (c.2.2.2.2.1.2, c.2.2.2.2.1.1), swap2 c.2.2.2.2.2.2, swap2 c.2.2.2.2.2.1)

lemma measurable_revCrossingCode : Measurable revCrossingCode := by
  have hc1 : Measurable (fun c : CrossingCode => c.1) := measurable_fst
  have hc2 : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp measurable_snd
  have hc3 : Measurable (fun c : CrossingCode => c.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hc4 : Measurable (fun c : CrossingCode => c.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hc5 : Measurable (fun c : CrossingCode => c.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hc6 : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd))))
  have hc7 : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd))))
  have hidx : Measurable (fun c : CrossingCode =>
      (c.2.2.2.1 + (if c.1 then 2 else 1) - 1) % (if c.1 then 2 else 1)) :=
    (Measurable.of_discrete : Measurable (fun p : Bool × ℕ =>
      (p.2 + (if p.1 then 2 else 1) - 1) % (if p.1 then 2 else 1))).comp (hc1.prodMk hc4)
  have htor : Measurable (fun c : CrossingCode => (c.2.2.2.2.1.2, c.2.2.2.2.1.1)) :=
    (measurable_snd.comp hc5).prodMk (measurable_fst.comp hc5)
  have hswap : Measurable swap2 := measurable_snd.prodMk measurable_fst
  exact hc1.prodMk (hc2.prodMk (hc3.prodMk (hidx.prodMk (htor.prodMk
    ((hswap.comp hc7).prodMk (hswap.comp hc6))))))

lemma labelCodeOf_revCrossingCode (c : CrossingCode) : labelCodeOf (revCrossingCode c) = labelCodeOf c := rfl

/-- Time-reversal involution on `LabeledCrossing γ`. -/
def revCrossing {γ : ℝ} (X : LabeledCrossing γ) : LabeledCrossing γ where
  label := X.label
  point := scheduleRev X.label.schedule X.point
  E := swap2 X.Y
  Y := swap2 X.E
  bracket_one := by
    have h : det2 (swap2 X.Y) (swap2 X.E) = det2 X.E X.Y := by dsimp [swap2, det2]; ring
    rw [h]; exact X.bracket_one

lemma revCrossing_encode {γ : ℝ} (X : LabeledCrossing γ) :
    (revCrossing X).encode = revCrossingCode X.encode := by
  rcases X with ⟨⟨d, hv, A, hAp, a, ha⟩, pt, E, Y, hbr⟩
  cases d <;> rfl

lemma revCrossing_involutive {γ : ℝ} (X : LabeledCrossing γ) :
    revCrossing (revCrossing X) = X := by
  rcases X with ⟨lbl, pt, E, Y, hbr⟩
  simp [revCrossing, scheduleRev_involutive, swap2_swap2]

lemma isRegCode_revCrossingCode {γ : ℝ} {c : CrossingCode} (h : IsRegCode γ c) :
    IsRegCode γ (revCrossingCode c) := by
  rcases c with ⟨cb, A, a, idx, ⟨q, p⟩, E, Y⟩
  have hdet : det2 (swap2 Y) (swap2 E) = det2 E Y := by dsimp [swap2, det2]; ring
  cases cb
  · simp only [IsRegCode, revCrossingCode, Bool.false_eq_true, ↓reduceIte, IsRegCodeAt] at h ⊢
    obtain ⟨hA, ha, hbr, hi, χ, hreg⟩ := h
    have hi' : (idx + 1 - 1) % 1 < SineSchedule.constant.period := Nat.mod_lt _ SineSchedule.constant.period_pos
    have hreg' := isScheduleRegular_scheduleRev_iff.mpr hreg
    have hpt : scheduleRev .constant (⟨idx, hi⟩, q, p) = (⟨(idx + 1 - 1) % 1, hi'⟩, p, q) := by
      apply Prod.ext; · ext; rfl
      · rfl
    rw [hpt] at hreg'
    exact ⟨hA, ha, by rwa [hdet], hi', χ, hreg'⟩
  · simp only [IsRegCode, revCrossingCode, ↓reduceIte, IsRegCodeAt] at h ⊢
    obtain ⟨hA, ha, hbr, hi, χ, hreg⟩ := h
    have hi' : (idx + 2 - 1) % 2 < (SineSchedule.alternating γ).period :=
      Nat.mod_lt _ (SineSchedule.alternating γ).period_pos
    have hreg' := isScheduleRegular_scheduleRev_iff.mpr hreg
    have hpt : scheduleRev (.alternating γ) (⟨idx, hi⟩, q, p) = (⟨(idx + 2 - 1) % 2, hi'⟩, p, q) := by
      apply Prod.ext; · ext; rfl
      · rfl
    rw [hpt] at hreg'
    exact ⟨hA, ha, by rwa [hdet], hi', χ, hreg'⟩

lemma stableShiftRaw_idx_lt (γ t : ℝ) (c : CrossingCode) :
    (stableShiftRaw γ t c).2.2.2.1 < (if (stableShiftRaw γ t c).1 then 2 else 1) := by
  unfold stableShiftRaw
  by_cases h1 : c.1
  · simp only [h1, ↓reduceIte, stableShiftRawAt, SineSchedule.isAlternating, SineSchedule.period]
    exact Nat.mod_lt _ (by norm_num)
  · simp only [h1, ↓reduceIte, stableShiftRawAt, SineSchedule.isAlternating, Bool.false_eq_true, SineSchedule.period]
    exact Nat.mod_lt _ (by norm_num)

lemma revCrossingCode_involutive_of_lt {c : CrossingCode}
    (hlt : c.2.2.2.1 < (if c.1 then 2 else 1)) :
    revCrossingCode (revCrossingCode c) = c := by
  rcases c with ⟨cb, A, a, idx, ⟨q, p⟩, E, Y⟩
  cases cb <;> simp [revCrossingCode, swap2] at hlt ⊢ <;> omega

/-- Raw canonical unstable motion `R_t` on `CrossingCode`: conjugate of `stableShiftRaw` by `revCrossingCode`. -/
def unstableShiftRaw (γ : ℝ) (t : ℝ) (c : CrossingCode) : CrossingCode :=
  revCrossingCode (stableShiftRaw γ t (revCrossingCode c))

/-- Fundamental-domain canonical unstable motion `R_t` on `CrossingCode`. -/
def unstableShiftFund (γ : ℝ) (t : ℝ) (c : CrossingCode) : CrossingCode :=
  codeToFund γ (unstableShiftRaw γ t c)

lemma measurable_unstableShiftRaw (γ : ℝ) : Measurable (Function.uncurry (unstableShiftRaw γ)) := by
  have h1 : Measurable (fun p : ℝ × CrossingCode => (p.1, revCrossingCode p.2)) :=
    measurable_fst.prodMk (measurable_revCrossingCode.comp measurable_snd)
  exact measurable_revCrossingCode.comp ((measurable_stableShiftRaw γ).comp h1)

lemma measurable_unstableShiftFund (γ : ℝ) : Measurable (Function.uncurry (unstableShiftFund γ)) :=
  (measurable_codeToFund γ).comp (measurable_unstableShiftRaw γ)

lemma measurable_unstableShiftRaw_comp_3b {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {ft : α → ℝ} {fc : α → CrossingCode} (hft : Measurable ft) (hfc : Measurable fc) :
    Measurable (fun x => unstableShiftRaw γ (ft x) (fc x)) := by
  change Measurable (Function.uncurry (unstableShiftRaw γ) ∘ fun x => (ft x, fc x))
  exact (measurable_unstableShiftRaw γ).comp (hft.prodMk hfc)

lemma measurable_unstableShiftFund_comp_3b {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {ft : α → ℝ} {fc : α → CrossingCode} (hft : Measurable ft) (hfc : Measurable fc) :
    Measurable (fun x => unstableShiftFund γ (ft x) (fc x)) := by
  change Measurable (Function.uncurry (unstableShiftFund γ) ∘ fun x => (ft x, fc x))
  exact (measurable_unstableShiftFund γ).comp (hft.prodMk hfc)

/-- Explicit description of `unstableShiftRaw γ t X.encode` for a regular `LabeledCrossing γ`. -/
lemma unstableShiftRaw_eq_of_regular {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ} {t : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (hreg_t : IsRegCode γ (unstableShiftRaw γ t X.encode)) :
    let X_rev := revCrossing X
    have hreg_rev : IsScheduleRegular X_rev.label.scale X_rev.label.schedule X_rev.point X_rev.E X_rev.Y χ :=
      isScheduleRegular_scheduleRev_iff.mpr hreg
    let C_rev := mkCurveB X_rev hreg_rev
    let z_t := radianLiftProj (swap2 (C_rev.Γ 0 t))
    let E_t := swap2 (deriv (C_rev.Γ 0) t)
    let Y_t := swap2 (stableShiftRaw γ t X_rev.encode).2.2.2.2.2.1
    ∃ hbr_t : X.label.multiplier * det2 E_t Y_t = 1,
      ∃ χ_t : ℝ,
        IsScheduleRegular X.label.scale X.label.schedule (X.point.1, z_t) E_t Y_t χ_t ∧
        unstableShiftRaw γ t X.encode =
          ({ label := X.label, point := (X.point.1, z_t), E := E_t, Y := Y_t,
             bracket_one := hbr_t } : LabeledCrossing γ).encode := by
  intro X_rev hreg_rev C_rev z_t E_t Y_t
  have hreg_rev_t : IsRegCode γ (stableShiftRaw γ t X_rev.encode) := by
    have h1 : IsRegCode γ (revCrossingCode (stableShiftRaw γ t X_rev.encode)) := by
      rw [revCrossing_encode]; exact hreg_t
    have hrev2 := isRegCode_revCrossingCode h1
    rwa [revCrossingCode_involutive_of_lt (stableShiftRaw_idx_lt γ t X_rev.encode)] at hrev2
  obtain ⟨hbr_rev, χ_t, hreg_st, henc_st⟩ := stableShiftRaw_eq_of_regular hreg_rev hreg_rev_t
  let W_st : LabeledCrossing γ :=
    { label := X_rev.label, point := (X_rev.point.1, radianLiftProj (C_rev.Γ 0 t)),
      E := (stableShiftRaw γ t X_rev.encode).2.2.2.2.2.1,
      Y := deriv (C_rev.Γ 0) t, bracket_one := hbr_rev }
  have hbr_t : X.label.multiplier * det2 E_t Y_t = 1 := by
    have hdet : det2 E_t Y_t = det2 (stableShiftRaw γ t X_rev.encode).2.2.2.2.2.1 (deriv (C_rev.Γ 0) t) := by
      dsimp only [E_t, Y_t, swap2, det2]; ring
    rw [hdet]; exact hbr_rev
  refine ⟨hbr_t, χ_t, ?_, ?_⟩
  · have hrev_pt : scheduleRev X.label.schedule (X_rev.point.1, radianLiftProj (C_rev.Γ 0 t)) = (X.point.1, z_t) := by
      dsimp only [X_rev, revCrossing, z_t]
      apply Prod.ext
      · exact revSheet_revSheet X.label.schedule X.point.1
      · rfl
    have hreg' : IsScheduleRegular X.label.scale X.label.schedule
        (scheduleRev X.label.schedule (X_rev.point.1, radianLiftProj (C_rev.Γ 0 t))) E_t Y_t χ_t :=
      isScheduleRegular_scheduleRev_iff.mpr hreg_st
    rwa [hrev_pt] at hreg'
  · have h1 : unstableShiftRaw γ t X.encode = (revCrossing W_st).encode := by
      dsimp only [unstableShiftRaw]
      rw [← revCrossing_encode X]
      exact (congrArg revCrossingCode henc_st).trans (revCrossing_encode W_st).symm
    rw [h1]
    congr 1
    dsimp only [revCrossing, W_st, X_rev]
    congr 1
    · apply Prod.ext
      · exact revSheet_revSheet X.label.schedule X.point.1
      · rfl

/-! ### 3. Exponential tail quadratic bounds along `CanonicalStableCurve` -/

private lemma norm2_nn_3b (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

private lemma norm2_sq_3b (v : ℝ × ℝ) : (norm2 v) ^ 2 = normSq2 v :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma abs_det2_le_3b (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
    rw [mul_pow, norm2_sq_3b, norm2_sq_3b]; unfold det2 normSq2
    nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  nlinarith [sq_abs (det2 u v), mul_nonneg (norm2_nn_3b u) (norm2_nn_3b v)]

private lemma matApp_sub_3b (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    matApp M (u - v) = matApp M u - matApp M v := by
  ext <;> (simp [matApp]; ring)

private lemma det2_add_left_3b (u v w : ℝ × ℝ) : det2 (u + v) w = det2 u w + det2 v w := by
  unfold det2; simp; ring

private lemma det2_add_right_3b (u v w : ℝ × ℝ) : det2 u (v + w) = det2 u v + det2 u w := by
  unfold det2; simp; ring

private lemma det2_sub_right_3b (u v w : ℝ × ℝ) : det2 u (v - w) = det2 u v - det2 u w := by
  unfold det2; simp; ring

private lemma det2_smul_right_3b (c : ℝ) (u v : ℝ × ℝ) : det2 u (c • v) = c * det2 u v := by
  unfold det2; simp; ring

private lemma geom_tail_le {u : ℕ → ℝ} {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hu : Tendsto u atTop (𝓝 0))
    (hdiff : ∀ n : ℕ, |u (n + 1) - u n| ≤ B * Real.exp (-c * (n : ℝ))) :
    ∀ l : ℕ, |u l| ≤ (B / (1 - Real.exp (-c))) * Real.exp (-c * (l : ℝ)) := fun l => by
  have hq_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - Real.exp (-c) := by linarith
  have hpart : ∀ N : ℕ, |u (N + l) - u l| ≤ (B / (1 - Real.exp (-c))) * Real.exp (-c * (l : ℝ)) := fun N => by
    have htel : u (N + l) - u l = ∑ k ∈ Finset.range N, (u (l + k + 1) - u (l + k)) := by
      induction N with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ← ihm, show m + 1 + l = l + m + 1 by omega, show m + l = l + m by omega]; ring
    rw [htel]
    calc |∑ k ∈ Finset.range N, (u (l + k + 1) - u (l + k))|
        ≤ ∑ k ∈ Finset.range N, |u (l + k + 1) - u (l + k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, B * Real.exp (-c * ((l + k : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ => hdiff (l + k)
      _ = (B * Real.exp (-c * (l : ℝ))) * ∑ k ∈ Finset.range N, (Real.exp (-c)) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      _ ≤ (B * Real.exp (-c * (l : ℝ))) * (1 - Real.exp (-c))⁻¹ := by
          gcongr
          rw [geom_sum_eq hq_lt.ne]
          have h1 : (Real.exp (-c) ^ N - 1) / (Real.exp (-c) - 1) = (1 - Real.exp (-c) ^ N) / (1 - Real.exp (-c)) := by
            field_simp [show Real.exp (-c) - 1 ≠ 0 by linarith, h1q.ne']; ring
          rw [h1, div_eq_mul_inv]
          simpa using mul_le_mul_of_nonneg_right (show 1 - Real.exp (-c) ^ N ≤ 1 by
            linarith [pow_nonneg (Real.exp_pos (-c)).le N]) (inv_nonneg.mpr h1q.le)
      _ = (B / (1 - Real.exp (-c))) * Real.exp (-c * (l : ℝ)) := by rw [div_eq_mul_inv]; ring
  have hlim : Tendsto (fun N : ℕ => |u (N + l) - u l|) atTop (𝓝 |0 - u l|) :=
    ((hu.comp (tendsto_add_atTop_nat l)).sub_const (u l)).abs
  simpa only [zero_sub, abs_neg] using le_of_tendsto hlim (Eventually.of_forall hpart)

/-- Quadratic remainder of `scheduleLift A d i`: `‖f(z + Δ) - f(z) - DF(z) Δ‖ ≤ (A * d.entry i) * ‖Δ‖²`. -/
lemma norm2_scheduleLift_taylor_le (A : ℝ) (d : SineSchedule) (i : ℤ) (z Δ : ℝ × ℝ) (hA : 0 < A)
    (hd_pos : 0 ≤ d.entry i.natAbs) :
    norm2 (scheduleLift A d i (z + Δ) - scheduleLift A d i z -
        matApp (scheduleLiftDeriv A d i z) Δ) ≤
      (A * d.entry i.natAbs) * (norm2 Δ) ^ 2 := by
  have hdiff : scheduleLift A d i (z + Δ) - scheduleLift A d i z - matApp (scheduleLiftDeriv A d i z) Δ =
      (A * d.entry i.natAbs * (Real.sin (z.1 + Δ.1) - Real.sin z.1 - Real.cos z.1 * Δ.1), 0) := by
    ext
    · simp [scheduleLift, scheduleLiftDeriv, matApp]; ring
    · simp [scheduleLift, scheduleLiftDeriv, matApp]
  rw [hdiff]
  have hnorm_pair : norm2 (A * d.entry i.natAbs * (Real.sin (z.1 + Δ.1) - Real.sin z.1 - Real.cos z.1 * Δ.1), 0) =
      |A * d.entry i.natAbs * (Real.sin (z.1 + Δ.1) - Real.sin z.1 - Real.cos z.1 * Δ.1)| := by
    unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]
  rw [hnorm_pair, abs_mul, abs_of_nonneg (mul_nonneg hA.le hd_pos)]
  have hsin : |Real.sin (z.1 + Δ.1) - Real.sin z.1 - Real.cos z.1 * Δ.1| ≤ Δ.1 ^ 2 := by
    -- By MVT on `g(u) = sin(z.1 + u) - sin(z.1) - cos(z.1) * u`: `|g'(u)| = |cos(z.1 + u) - cos(z.1)| ≤ |u|`
    let g : ℝ → ℝ := fun u => Real.sin (z.1 + u) - Real.sin z.1 - Real.cos z.1 * u
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (Real.cos (z.1 + u) - Real.cos z.1) u := fun u => by
      have h0 : HasDerivAt (fun v : ℝ => z.1 + v) 1 u := by
        simpa only [zero_add] using (hasDerivAt_const u z.1).fun_add (hasDerivAt_id' u)
      have h1 : HasDerivAt (fun v : ℝ => Real.sin (z.1 + v)) (Real.cos (z.1 + u) * 1) u :=
        (Real.hasDerivAt_sin (z.1 + u)).comp u h0
      have h2 := (h1.sub_const (Real.sin z.1)).fun_sub ((hasDerivAt_id' u).const_mul (Real.cos z.1))
      simpa only [mul_one] using h2
    have hbound : ∀ u ∈ Icc (min 0 Δ.1) (max 0 Δ.1), ‖Real.cos (z.1 + u) - Real.cos z.1‖ ≤ |Δ.1| := fun u hu => by
      rw [Real.norm_eq_abs]
      have hcos := Real.abs_cos_sub_cos_le (z.1 + u) z.1
      rw [add_sub_cancel_left] at hcos
      have hu_le : |u| ≤ |Δ.1| := by
        rw [abs_le]; rcases le_total 0 Δ.1 with h0 | h0
        · rw [min_eq_left h0, max_eq_right h0] at hu; rw [abs_of_nonneg h0]; exact ⟨by linarith [hu.1], hu.2⟩
        · rw [min_eq_right h0, max_eq_left h0] at hu; rw [abs_of_nonpos h0]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact hcos.trans hu_le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hg_deriv u).hasDerivWithinAt) hbound (convex_Icc _ _)
      (show (0 : ℝ) ∈ Icc (min 0 Δ.1) (max 0 Δ.1) from ⟨min_le_left _ _, le_max_left _ _⟩)
      (show Δ.1 ∈ Icc (min 0 Δ.1) (max 0 Δ.1) from ⟨min_le_right _ _, le_max_right _ _⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero] at hmvt
    calc |g Δ.1| ≤ |Δ.1| * |Δ.1| := hmvt
      _ = Δ.1 ^ 2 := by rw [← sq, sq_abs]
  have hfst_sq : Δ.1 ^ 2 ≤ (norm2 Δ) ^ 2 := by
    rw [norm2_sq_3b]; unfold normSq2; linarith [sq_nonneg Δ.2]
  exact mul_le_mul_of_nonneg_left (hsin.trans hfst_sq) (mul_nonneg hA.le hd_pos)

/-- Exponential tail quadratic estimate for `C.Γ l t - z_l - t • Y_l` along a `CanonicalStableCurve`. -/
theorem canonicalCurve_tail_quadratic_le {A d₀ χ₀ K K_t M_d t : ℝ} {d : SineSchedule}
    {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ}
    (hA : 0 < A) (hd₀ : d₀ ≠ 0) (hχ₀ : 0 < χ₀) (hK : 1 ≤ K) (hKt : 0 ≤ K_t)
    (hMd : ∀ j : ℕ, 0 ≤ d.entry j ∧ d.entry j ≤ M_d)
    (hbr : d₀ * det2 E₀ Y₀ = 1)
    (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ d₀)
    (hE : ∀ n : ℕ, norm2 (matApp (scheduleLiftDerivIter A d i₀ n z₀) E₀) ≤
      K * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (scheduleLiftDerivIter A d i₀ n z₀) Y₀) ≤
      K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hΓ : ∀ n : ℕ, norm2 (C.Γ n t - scheduleLiftIter A d i₀ n z₀) ≤
      K_t * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :
    ∃ C_q : ℝ, 0 ≤ C_q ∧ ∀ l : ℕ,
      norm2 (C.Γ l t - scheduleLiftIter A d i₀ l z₀ -
        t • matApp (scheduleLiftDerivIter A d i₀ l z₀) Y₀) ≤
      C_q * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by
  let z : ℕ → ℝ × ℝ := fun n => scheduleLiftIter A d i₀ n z₀
  let E : ℕ → ℝ × ℝ := fun n => matApp (scheduleLiftDerivIter A d i₀ n z₀) E₀
  let Y : ℕ → ℝ × ℝ := fun n => matApp (scheduleLiftDerivIter A d i₀ n z₀) Y₀
  let r : ℕ → ℝ × ℝ := fun n => C.Γ n t - z n - t • Y n
  let α : ℕ → ℝ := fun n => d₀ * det2 (r n) (Y n)
  let β : ℕ → ℝ := fun n => d₀ * det2 (E n) (r n)
  have hdet_P : ∀ n : ℕ, (scheduleLiftDerivIter A d i₀ n z₀).det = 1 := fun n => by
    induction n with
    | zero => simp [scheduleLiftDerivIter]
    | succ n ih =>
      simp only [scheduleLiftDerivIter, Matrix.det_mul, ih, mul_one]
      simp [scheduleLiftDeriv, Matrix.det_fin_two]
  have hbr_n : ∀ n : ℕ, d₀ * det2 (E n) (Y n) = 1 := fun n => by
    dsimp only [E, Y]; rw [det2_matApp, hdet_P n, one_mul]; exact hbr
  -- Cramer decomposition `r n = α n • E n + β n • Y n`
  have hcramer : ∀ n : ℕ, r n = α n • E n + β n • Y n := fun n => by
    have h1 := hbr_n n
    dsimp only [α, β, det2] at h1 ⊢
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc (r n).1 = (r n).1 * (d₀ * ((E n).1 * (Y n).2 - (E n).2 * (Y n).1)) := by rw [h1, mul_one]
        _ = d₀ * ((r n).1 * (Y n).2 - (r n).2 * (Y n).1) * (E n).1 +
            d₀ * ((E n).1 * (r n).2 - (E n).2 * (r n).1) * (Y n).1 := by ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc (r n).2 = (r n).2 * (d₀ * ((E n).1 * (Y n).2 - (E n).2 * (Y n).1)) := by rw [h1, mul_one]
        _ = d₀ * ((r n).1 * (Y n).2 - (r n).2 * (Y n).1) * (E n).2 +
            d₀ * ((E n).1 * (r n).2 - (E n).2 * (r n).1) * (Y n).2 := by ring
  -- Step recurrence `r (n + 1) = DF_n (r n) + rem n` with `‖rem n‖ ≤ A * M_d * K_t^2 * exp(-1.998 χ₀ n)`
  let rem : ℕ → ℝ × ℝ := fun n =>
    scheduleLift A d (i₀ + n) (C.Γ n t) - scheduleLift A d (i₀ + n) (z n) -
      matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (C.Γ n t - z n)
  have hr_step : ∀ n : ℕ, r (n + 1) = matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (r n) + rem n := fun n => by
    have hΓ_step : C.Γ ((n + 1 : ℕ) : ℤ) t = scheduleLift A d (i₀ + n) (C.Γ n t) := by
      rw [Nat.cast_add, Nat.cast_one]; exact C.transport (n : ℤ) t
    have hz_step : z (n + 1) = scheduleLift A d (i₀ + n) (z n) := rfl
    have hY_step : Y (n + 1) = matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (Y n) := by
      simp only [Y, scheduleLiftDerivIter, matApp_mul]; rfl
    dsimp only [r, rem]
    rw [hΓ_step, hz_step, hY_step, matApp_sub_3b, matApp_smul]
    abel
  have hMd_nn : 0 ≤ M_d := le_trans (hMd 0).1 (hMd 0).2
  have hrem_le : ∀ n : ℕ, norm2 (rem n) ≤ (A * M_d * K_t ^ 2) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := fun n => by
    have h1 := norm2_scheduleLift_taylor_le A d (i₀ + n) (z n) (C.Γ n t - z n) hA (hMd _).1
    rw [add_sub_cancel] at h1
    have h2 : A * d.entry (i₀ + n).natAbs ≤ A * M_d := mul_le_mul_of_nonneg_left (hMd _).2 hA.le
    have h3 : (norm2 (C.Γ n t - z n)) ^ 2 ≤ K_t ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by
      have hn := hΓ n
      calc (norm2 (C.Γ n t - z n)) ^ 2 ≤ (K_t * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm2_nn_3b _) hn 2
        _ = K_t ^ 2 * (Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) := by ring
        _ = K_t ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    calc norm2 (rem n) ≤ (A * d.entry (i₀ + n).natAbs) * (norm2 (C.Γ n t - z n)) ^ 2 := h1
      _ ≤ (A * M_d) * (K_t ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ))) :=
          mul_le_mul h2 h3 (sq_nonneg _) (mul_nonneg hA.le hMd_nn)
      _ = (A * M_d * K_t ^ 2) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by ring
  -- Component differences `α (n + 1) - α n` and `β (n + 1) - β n`
  have hDF_det : ∀ n : ℕ, (scheduleLiftDeriv A d (i₀ + n) (z n)).det = 1 := fun n => by
    simp [scheduleLiftDeriv, Matrix.det_fin_two]
  have hα_diff : ∀ n : ℕ, |α (n + 1) - α n| ≤
      (|d₀| * K * (A * M_d * K_t ^ 2)) * Real.exp (-((2997 / 1000) * χ₀) * (n : ℝ)) := fun n => by
    have heq : α (n + 1) - α n = d₀ * det2 (rem n) (Y (n + 1)) := by
      dsimp only [α]
      have hY1 : Y (n + 1) = matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (Y n) := by
        simp only [Y, scheduleLiftDerivIter, matApp_mul]; rfl
      rw [hr_step n, det2_add_left_3b, hY1, det2_matApp, hDF_det n, one_mul, ← hY1]; ring
    rw [heq, abs_mul]
    have hdet_le := abs_det2_le_3b (rem n) (Y (n + 1))
    have hY1 : norm2 (Y (n + 1)) ≤ K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) :=
      (hY (n + 1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith)) (by linarith))
    calc |d₀| * |det2 (rem n) (Y (n + 1))| ≤ |d₀| * (norm2 (rem n) * norm2 (Y (n + 1))) :=
          mul_le_mul_of_nonneg_left hdet_le (abs_nonneg _)
      _ ≤ |d₀| * (((A * M_d * K_t ^ 2) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ))) *
            (K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hrem_le n) hY1 (norm2_nn_3b _) (by positivity)) (abs_nonneg _)
      _ = (|d₀| * K * (A * M_d * K_t ^ 2)) * Real.exp (-((2997 / 1000) * χ₀) * (n : ℝ)) := by
          have : Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) =
              Real.exp (-((2997 / 1000) * χ₀) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc |d₀| * (A * M_d * K_t ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * ↑n) * (K * Real.exp (-(999 / 1000) * χ₀ * ↑n)))
              = (|d₀| * K * (A * M_d * K_t ^ 2)) * (Real.exp (-(1998 / 1000) * χ₀ * ↑n) * Real.exp (-(999 / 1000) * χ₀ * ↑n)) := by ring
            _ = _ := by rw [this]
  have hβ_diff : ∀ n : ℕ, |β (n + 1) - β n| ≤
      (|d₀| * K * Real.exp ((1001 / 1000) * χ₀) * (A * M_d * K_t ^ 2)) *
        Real.exp (-((997 / 1000) * χ₀) * (n : ℝ)) := fun n => by
    have heq : β (n + 1) - β n = d₀ * det2 (E (n + 1)) (rem n) := by
      dsimp only [β]
      have hE1 : E (n + 1) = matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (E n) := by
        simp only [E, scheduleLiftDerivIter, matApp_mul]; rfl
      rw [hr_step n, det2_add_right_3b, hE1, det2_matApp, hDF_det n, one_mul, ← hE1]; ring
    rw [heq, abs_mul]
    have hdet_le := abs_det2_le_3b (E (n + 1)) (rem n)
    have hE1 : norm2 (E (n + 1)) ≤ K * Real.exp ((1001 / 1000) * χ₀) *
        Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)) := by
      calc norm2 (E (n + 1)) ≤ K * Real.exp ((1001 / 1000) * χ₀ * ((n + 1 : ℕ) : ℝ)) := hE (n + 1)
        _ = K * Real.exp ((1001 / 1000) * χ₀) * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)) := by
            symm; rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    calc |d₀| * |det2 (E (n + 1)) (rem n)| ≤ |d₀| * (norm2 (E (n + 1)) * norm2 (rem n)) :=
          mul_le_mul_of_nonneg_left hdet_le (abs_nonneg _)
      _ ≤ |d₀| * ((K * Real.exp ((1001 / 1000) * χ₀) * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ))) *
            ((A * M_d * K_t ^ 2) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hE1 (hrem_le n) (norm2_nn_3b _) (by positivity)) (abs_nonneg _)
      _ = (|d₀| * K * Real.exp ((1001 / 1000) * χ₀) * (A * M_d * K_t ^ 2)) *
            Real.exp (-((997 / 1000) * χ₀) * (n : ℝ)) := by
          have : Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) =
              Real.exp (-((997 / 1000) * χ₀) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc |d₀| * (K * Real.exp (1001 / 1000 * χ₀) * Real.exp (1001 / 1000 * χ₀ * ↑n) *
                (A * M_d * K_t ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * ↑n)))
              = (|d₀| * K * Real.exp (1001 / 1000 * χ₀) * (A * M_d * K_t ^ 2)) *
                (Real.exp (1001 / 1000 * χ₀ * ↑n) * Real.exp (-(1998 / 1000) * χ₀ * ↑n)) := by ring
            _ = _ := by rw [this]
  -- Both `α n → 0` and `β n → 0` as `n → ∞`!
  have hα_tend : Tendsto α atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => |d₀| * ((K_t + |t| * K) * K) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun n : ℕ => Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun n : ℕ => -(1998 / 1000) * χ₀ * (n : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
        exact Real.tendsto_exp_atBot.comp hlin
      simpa using hexp.const_mul (|d₀| * ((K_t + |t| * K) * K))
    refine squeeze_zero_norm (fun n => ?_) h0
    rw [Real.norm_eq_abs]; dsimp only [α]; rw [abs_mul]
    have hr_n : norm2 (r n) ≤ (K_t + |t| * K) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) := by
      calc norm2 (r n) ≤ norm2 (C.Γ n t - z n) + norm2 (t • Y n) := norm2_sub_le _ _
        _ = norm2 (C.Γ n t - z n) + |t| * norm2 (Y n) := by rw [norm2_smul]
        _ ≤ K_t * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) +
            |t| * (K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :=
            add_le_add (hΓ n) (mul_le_mul_of_nonneg_left (hY n) (abs_nonneg _))
        _ = (K_t + |t| * K) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) := by ring
    calc |d₀| * |det2 (r n) (Y n)| ≤ |d₀| * (norm2 (r n) * norm2 (Y n)) :=
          mul_le_mul_of_nonneg_left (abs_det2_le_3b _ _) (abs_nonneg _)
      _ ≤ |d₀| * (((K_t + |t| * K) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) *
            (K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hr_n (hY n) (norm2_nn_3b _) (by positivity)) (abs_nonneg _)
      _ = |d₀| * ((K_t + |t| * K) * K) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by
          have : Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) =
              Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc |d₀| * ((K_t + |t| * K) * Real.exp (-(999 / 1000) * χ₀ * ↑n) * (K * Real.exp (-(999 / 1000) * χ₀ * ↑n)))
              = |d₀| * ((K_t + |t| * K) * K) * (Real.exp (-(999 / 1000) * χ₀ * ↑n) * Real.exp (-(999 / 1000) * χ₀ * ↑n)) := by ring
            _ = _ := by rw [this]
  have hβ_tend : Tendsto β atTop (𝓝 0) := by
    have hnorm_t := C.normalization t
    have heq : β = fun n : ℕ => d₀ * det2 (E n) (C.Γ n t - z n) - t := funext fun n => by
      dsimp only [β, r]; rw [det2_sub_right_3b, det2_smul_right_3b, mul_sub]
      have : d₀ * (t * det2 (E n) (Y n)) = t := by
        calc d₀ * (t * det2 (E n) (Y n)) = t * (d₀ * det2 (E n) (Y n)) := by ring
          _ = t := by rw [hbr_n n, mul_one]
      rw [this]
    rw [heq]; simpa using hnorm_t.sub_const t
  let B_α : ℝ := |d₀| * K * (A * M_d * K_t ^ 2)
  let B_β : ℝ := |d₀| * K * Real.exp ((1001 / 1000) * χ₀) * (A * M_d * K_t ^ 2)
  have hBα : 0 ≤ B_α := by positivity
  have hBβ : 0 ≤ B_β := by positivity
  have hα_le := geom_tail_le hBα (show 0 < (2997 / 1000) * χ₀ by positivity) hα_tend hα_diff
  have hβ_le := geom_tail_le hBβ (show 0 < (997 / 1000) * χ₀ by positivity) hβ_tend hβ_diff
  let C_q : ℝ := (B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * K +
    (B_β / (1 - Real.exp (-((997 / 1000) * χ₀)))) * K
  have hCq_nn : 0 ≤ C_q := by
    have h1 : 0 < 1 - Real.exp (-((2997 / 1000) * χ₀)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -((2997 / 1000) * χ₀) < 0 by linarith)]
    have h2 : 0 < 1 - Real.exp (-((997 / 1000) * χ₀)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -((997 / 1000) * χ₀) < 0 by linarith)]
    positivity
  refine ⟨C_q, hCq_nn, fun l => ?_⟩
  have h1 : norm2 (r l) ≤ |α l| * norm2 (E l) + |β l| * norm2 (Y l) := by
    rw [hcramer l]
    exact (norm2_add_le _ _).trans (by rw [norm2_smul, norm2_smul])
  have hterm1 : |α l| * norm2 (E l) ≤
      ((B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * K) * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by
    have hden : 0 < 1 - Real.exp (-((2997 / 1000) * χ₀)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -((2997 / 1000) * χ₀) < 0 by linarith)]
    calc |α l| * norm2 (E l)
        ≤ ((B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * Real.exp (-((2997 / 1000) * χ₀) * (l : ℝ))) *
            (K * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ))) :=
          mul_le_mul (hα_le l) (hE l) (norm2_nn_3b _) (by positivity)
      _ = ((B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * K) *
            Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
          have : Real.exp (-((2997 / 1000) * χ₀) * (l : ℝ)) * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) =
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc B_α / (1 - Real.exp (-(2997 / 1000 * χ₀))) * Real.exp (-(2997 / 1000 * χ₀) * ↑l) *
                (K * Real.exp (1001 / 1000 * χ₀ * ↑l))
              = (B_α / (1 - Real.exp (-(2997 / 1000 * χ₀))) * K) *
                (Real.exp (-(2997 / 1000 * χ₀) * ↑l) * Real.exp (1001 / 1000 * χ₀ * ↑l)) := by ring
            _ = _ := by rw [this]
      _ ≤ ((B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * K) *
            Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by gcongr; nlinarith
  have hterm2 : |β l| * norm2 (Y l) ≤
      ((B_β / (1 - Real.exp (-((997 / 1000) * χ₀)))) * K) * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by
    have hden : 0 < 1 - Real.exp (-((997 / 1000) * χ₀)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -((997 / 1000) * χ₀) < 0 by linarith)]
    calc |β l| * norm2 (Y l)
        ≤ ((B_β / (1 - Real.exp (-((997 / 1000) * χ₀)))) * Real.exp (-((997 / 1000) * χ₀) * (l : ℝ))) *
            (K * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) :=
          mul_le_mul (hβ_le l) (hY l) (norm2_nn_3b _) (by positivity)
      _ = ((B_β / (1 - Real.exp (-((997 / 1000) * χ₀)))) * K) *
            Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
          have : Real.exp (-((997 / 1000) * χ₀) * (l : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) =
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc B_β / (1 - Real.exp (-(997 / 1000 * χ₀))) * Real.exp (-(997 / 1000 * χ₀) * ↑l) *
                (K * Real.exp (-(999 / 1000) * χ₀ * ↑l))
              = (B_β / (1 - Real.exp (-(997 / 1000 * χ₀))) * K) *
                (Real.exp (-(997 / 1000 * χ₀) * ↑l) * Real.exp (-(999 / 1000) * χ₀ * ↑l)) := by ring
            _ = _ := by rw [this]
      _ ≤ ((B_β / (1 - Real.exp (-((997 / 1000) * χ₀)))) * K) *
            Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by gcongr; nlinarith
  have hsum := add_le_add hterm1 hterm2
  calc norm2 (r l) ≤ |α l| * norm2 (E l) + |β l| * norm2 (Y l) := h1
    _ ≤ C_q * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by
      dsimp only [C_q]; linarith only [hsum]

/-- Exponential tail velocity estimate for `deriv (C.Γ l) t - Y_l` along a `CanonicalStableCurve`,
with explicit uniform constant depending only on `(A, d₀, χ₀, K, K₁, K₂, M_d)`. -/
theorem canonicalCurve_tail_vel_le {A d₀ χ₀ K K₁ K₂ M_d t : ℝ} {d : SineSchedule}
    {i₀ : ℤ} {z₀ E₀ Y₀ : ℝ × ℝ}
    (hA : 0 < A) (hd₀ : d₀ ≠ 0) (hχ₀ : 0 < χ₀) (hK : 1 ≤ K) (hK1 : 0 ≤ K₁) (hK2 : 0 ≤ K₂)
    (hMd : ∀ j : ℕ, 0 ≤ d.entry j ∧ d.entry j ≤ M_d)
    (hbr : d₀ * det2 E₀ Y₀ = 1)
    (C : CanonicalStableCurve A d i₀ z₀ E₀ Y₀ d₀)
    (hE : ∀ n : ℕ, norm2 (matApp (scheduleLiftDerivIter A d i₀ n z₀) E₀) ≤
      K * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (scheduleLiftDerivIter A d i₀ n z₀) Y₀) ≤
      K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hΓ : ∀ s ∈ Icc (t - 1) (t + 1), ∀ n : ℕ,
      norm2 (C.Γ n s - scheduleLiftIter A d i₀ n z₀) ≤ K₁ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hΓ' : ∀ s ∈ Icc (t - 1) (t + 1), ∀ n : ℕ,
      norm2 (deriv (C.Γ n) s) ≤ K₂ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :
    ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ l : ℕ,
      norm2 (deriv (C.Γ l) t - matApp (scheduleLiftDerivIter A d i₀ l z₀) Y₀) ≤
      C_v * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by
  let z : ℕ → ℝ × ℝ := fun n => scheduleLiftIter A d i₀ n z₀
  let E : ℕ → ℝ × ℝ := fun n => matApp (scheduleLiftDerivIter A d i₀ n z₀) E₀
  let Y : ℕ → ℝ × ℝ := fun n => matApp (scheduleLiftDerivIter A d i₀ n z₀) Y₀
  let w : ℕ → ℝ × ℝ := fun n => deriv (C.Γ n) t - Y n
  have hMd_nn : 0 ≤ M_d := le_trans (hMd 0).1 (hMd 0).2
  have hDF_det : ∀ n : ℕ, (scheduleLiftDeriv A d (i₀ + n) (z n)).det = 1 := fun n => by
    simp [scheduleLiftDeriv, Matrix.det_fin_two]
  have hdet_P : ∀ n : ℕ, (scheduleLiftDerivIter A d i₀ n z₀).det = 1 := fun n => by
    induction n with
    | zero => simp [scheduleLiftDerivIter]
    | succ n ih =>
      simp only [scheduleLiftDerivIter, Matrix.det_mul, ih, mul_one]
      simp [scheduleLiftDeriv, Matrix.det_fin_two]
  have hbr_n : ∀ n : ℕ, d₀ * det2 (E n) (Y n) = 1 := fun n => by
    dsimp only [E, Y]; rw [det2_matApp, hdet_P n, one_mul]; exact hbr
  have hΓ_deriv_step : ∀ (n : ℕ) (s : ℝ),
      deriv (C.Γ ((n + 1 : ℕ) : ℤ)) s = matApp (scheduleLiftDeriv A d (i₀ + n) (C.Γ n s)) (deriv (C.Γ n) s) := fun n s => by
    have hfun : C.Γ ((n + 1 : ℕ) : ℤ) = fun u => scheduleLift A d (i₀ + n) (C.Γ n u) := funext fun u => by
      rw [Nat.cast_add, Nat.cast_one]; exact C.transport (n : ℤ) u
    rw [hfun]
    have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (C.Γ n s) := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (C.Γ n s) := hasFDerivAt_snd
    have hf_fd : HasFDerivAt (scheduleLift A d (i₀ + n))
        (matToCLM (scheduleLiftDeriv A d (i₀ + n) (C.Γ n s))) (C.Γ n s) := by
      have ha : HasFDerivAt (fun p : ℝ × ℝ => (2 : ℝ) * p.1) ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (C.Γ n s) :=
        hfst.const_mul 2
      have hb : HasFDerivAt (fun p : ℝ × ℝ => A * d.entry (i₀ + n).natAbs * Real.sin p.1)
          ((A * d.entry (i₀ + n).natAbs * Real.cos (C.Γ n s).1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (C.Γ n s) := by
        have hsin := (Real.hasDerivAt_sin (C.Γ n s).1).comp_hasFDerivAt (C.Γ n s) hfst
        have hcm := hsin.const_mul (A * d.entry (i₀ + n).natAbs)
        have hclm : (A * d.entry (i₀ + n).natAbs) • (Real.cos (C.Γ n s).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) =
            (A * d.entry (i₀ + n).natAbs * Real.cos (C.Γ n s).1) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
          smul_smul _ _ _
        rwa [hclm] at hcm
      have h1 := (ha.add hb).sub hsnd
      have hprod := h1.prodMk hfst
      have hclm : (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (A * d.entry (i₀ + n).natAbs * Real.cos (C.Γ n s).1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) =
          matToCLM (scheduleLiftDeriv A d (i₀ + n) (C.Γ n s)) := by
        apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
        ext
        · simp [matToCLM_apply, matApp, scheduleLiftDeriv, smul_eq_mul]; ring
        · simp [matToCLM_apply, matApp, scheduleLiftDeriv, smul_eq_mul]
      rwa [hclm] at hprod
    have hγ_d : HasDerivAt (C.Γ n) (deriv (C.Γ n) s) s :=
      (C.analytic n s (mem_univ _)).differentiableAt.hasDerivAt
    exact (hf_fd.comp_hasDerivAt s hγ_d).deriv
  have hDF_lip : ∀ (n : ℕ) (p q v : ℝ × ℝ),
      norm2 (matApp (scheduleLiftDeriv A d (i₀ + n) p) v - matApp (scheduleLiftDeriv A d (i₀ + n) q) v) ≤
        (A * M_d) * norm2 (p - q) * norm2 v := fun n p q v => by
    have hdiff : matApp (scheduleLiftDeriv A d (i₀ + n) p) v - matApp (scheduleLiftDeriv A d (i₀ + n) q) v =
        (A * d.entry (i₀ + n).natAbs * (Real.cos p.1 - Real.cos q.1) * v.1, 0) := by
      ext
      · simp [matApp, scheduleLiftDeriv]; ring
      · simp [matApp, scheduleLiftDeriv]
    rw [hdiff]
    have hnp : norm2 (A * d.entry (i₀ + n).natAbs * (Real.cos p.1 - Real.cos q.1) * v.1, 0) =
        |A * d.entry (i₀ + n).natAbs * (Real.cos p.1 - Real.cos q.1) * v.1| := by
      unfold norm2 normSq2; simp [Real.sqrt_sq_eq_abs]
    rw [hnp, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hA.le (hMd _).1)]
    have hcos := Real.abs_cos_sub_cos_le p.1 q.1
    have hpq : |p.1 - q.1| ≤ norm2 (p - q) := by
      have h1 : (p.1 - q.1) ^ 2 ≤ (norm2 (p - q)) ^ 2 := by
        rw [norm2_sq_3b]; unfold normSq2; simp; linarith [sq_nonneg (p.2 - q.2)]
      nlinarith [sq_abs (p.1 - q.1), norm2_nn_3b (p - q)]
    have hv1 : |v.1| ≤ norm2 v := by
      have h1 : v.1 ^ 2 ≤ (norm2 v) ^ 2 := by
        rw [norm2_sq_3b]; unfold normSq2; linarith [sq_nonneg v.2]
      nlinarith [sq_abs v.1, norm2_nn_3b v]
    have hAd : A * d.entry (i₀ + n).natAbs ≤ A * M_d := mul_le_mul_of_nonneg_left (hMd _).2 hA.le
    exact mul_le_mul (mul_le_mul hAd (hcos.trans hpq) (abs_nonneg _) (mul_nonneg hA.le hMd_nn))
      hv1 (abs_nonneg _) (mul_nonneg (mul_nonneg hA.le hMd_nn) (norm2_nn_3b _))
  -- Prove `g' n s = d₀ * det2 (E n) (deriv (C.Γ n) s) → 1` at `s = t` via uniform convergence + FTC
  let g : ℕ → ℝ → ℝ := fun n s => d₀ * det2 (E n) (C.Γ n s - z n)
  let g' : ℕ → ℝ → ℝ := fun n s => d₀ * det2 (E n) (deriv (C.Γ n) s)
  have hg_deriv : ∀ n s, HasDerivAt (g n) (g' n s) s := fun n s => by
    have hγ := (C.analytic n s (mem_univ _)).differentiableAt.hasDerivAt
    have h1 := hγ.sub_const (z n)
    have h1_fst : HasDerivAt (fun u => (C.Γ n u - z n).1) (deriv (C.Γ n) s).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h1
    have h1_snd : HasDerivAt (fun u => (C.Γ n u - z n).2) (deriv (C.Γ n) s).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h1
    have h2 : HasDerivAt (fun u => d₀ * ((E n).1 * (C.Γ n u - z n).2 - (E n).2 * (C.Γ n u - z n).1))
        (d₀ * ((E n).1 * (deriv (C.Γ n) s).2 - (E n).2 * (deriv (C.Γ n) s).1)) s :=
      ((h1_snd.const_mul (E n).1).sub (h1_fst.const_mul (E n).2)).const_mul d₀
    exact h2
  have hg'_diff : ∀ s ∈ Icc (t - 1) (t + 1), ∀ n : ℕ,
      |g' (n + 1) s - g' n s| ≤
        (|d₀| * K * Real.exp ((1001 / 1000) * χ₀) * (A * M_d * K₁ * K₂)) *
          Real.exp (-((997 / 1000) * χ₀) * (n : ℝ)) := fun s hs n => by
    let err := matApp (scheduleLiftDeriv A d (i₀ + n) (C.Γ n s)) (deriv (C.Γ n) s) -
      matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (deriv (C.Γ n) s)
    have heq : g' (n + 1) s - g' n s = d₀ * det2 (E (n + 1)) err := by
      dsimp only [g', err]
      have hE1 : E (n + 1) = matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (E n) := by
        simp only [E, scheduleLiftDerivIter, matApp_mul]; rfl
      rw [hΓ_deriv_step n s, det2_sub_right_3b, hE1, det2_matApp, hDF_det n, one_mul, ← hE1]; ring
    rw [heq, abs_mul]
    have herr_le : norm2 err ≤ (A * M_d * K₁ * K₂) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by
      calc norm2 err ≤ (A * M_d) * norm2 (C.Γ n s - z n) * norm2 (deriv (C.Γ n) s) :=
            hDF_lip n (C.Γ n s) (z n) (deriv (C.Γ n) s)
        _ ≤ (A * M_d) * (K₁ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) *
              (K₂ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hΓ s hs n) (mul_nonneg hA.le hMd_nn))
              (hΓ' s hs n) (norm2_nn_3b _) (by positivity)
        _ = (A * M_d * K₁ * K₂) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by
            have : Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) =
                Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            calc A * M_d * (K₁ * Real.exp (-(999 / 1000) * χ₀ * ↑n)) * (K₂ * Real.exp (-(999 / 1000) * χ₀ * ↑n))
                = (A * M_d * K₁ * K₂) * (Real.exp (-(999 / 1000) * χ₀ * ↑n) * Real.exp (-(999 / 1000) * χ₀ * ↑n)) := by ring
              _ = _ := by rw [this]
    have hE1 : norm2 (E (n + 1)) ≤ K * Real.exp ((1001 / 1000) * χ₀) *
        Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)) := by
      calc norm2 (E (n + 1)) ≤ K * Real.exp ((1001 / 1000) * χ₀ * ((n + 1 : ℕ) : ℝ)) := hE (n + 1)
        _ = K * Real.exp ((1001 / 1000) * χ₀) * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)) := by
            symm; rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    calc |d₀| * |det2 (E (n + 1)) err| ≤ |d₀| * (norm2 (E (n + 1)) * norm2 err) :=
          mul_le_mul_of_nonneg_left (abs_det2_le_3b _ _) (abs_nonneg _)
      _ ≤ |d₀| * ((K * Real.exp ((1001 / 1000) * χ₀) * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ))) *
            ((A * M_d * K₁ * K₂) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hE1 herr_le (norm2_nn_3b _) (by positivity)) (abs_nonneg _)
      _ = (|d₀| * K * Real.exp ((1001 / 1000) * χ₀) * (A * M_d * K₁ * K₂)) *
            Real.exp (-((997 / 1000) * χ₀) * (n : ℝ)) := by
          have : Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) =
              Real.exp (-((997 / 1000) * χ₀) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc |d₀| * (K * Real.exp (1001 / 1000 * χ₀) * Real.exp (1001 / 1000 * χ₀ * ↑n) *
                (A * M_d * K₁ * K₂ * Real.exp (-(1998 / 1000) * χ₀ * ↑n)))
              = (|d₀| * K * Real.exp (1001 / 1000 * χ₀) * (A * M_d * K₁ * K₂)) *
                (Real.exp (1001 / 1000 * χ₀ * ↑n) * Real.exp (-(1998 / 1000) * χ₀ * ↑n)) := by ring
            _ = _ := by rw [this]
  -- Uniform limit `G` of `g' n` on `Icc (t - 1) (t + 1)` and `G t = 1` via FTC
  let B_g : ℝ := |d₀| * K * Real.exp ((1001 / 1000) * χ₀) * (A * M_d * K₁ * K₂)
  let c_g : ℝ := (997 / 1000) * χ₀
  have hBg_nn : 0 ≤ B_g := by positivity
  have hcg_pos : 0 < c_g := by positivity
  have hsumm_g : Summable (fun n : ℕ => B_g * Real.exp (-c_g * (n : ℝ))) := by
    have h1 : Summable (fun n : ℕ => (Real.exp (-c_g)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine (h1.mul_left B_g).congr fun n => ?_
    rw [← Real.exp_natCast_mul]; congr 2; ring
  let G : ℝ → ℝ := fun s => g' 0 s + ∑' n : ℕ, (g' (n + 1) s - g' n s)
  have hg'_unif : TendstoUniformlyOn g' G atTop (Icc (t - 1) (t + 1)) := by
    have hsum_unif : TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, (g' (n + 1) s - g' n s))
        (fun s => ∑' n : ℕ, (g' (n + 1) s - g' n s)) atTop (Icc (t - 1) (t + 1)) :=
      tendstoUniformlyOn_tsum_nat hsumm_g (fun n s hs => by
        rw [Real.norm_eq_abs]; exact hg'_diff s hs n)
    have htel : ∀ N s, g' N s = g' 0 s + ∑ n ∈ Finset.range N, (g' (n + 1) s - g' n s) := fun N s => by
      induction N with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ← add_assoc, ← ihm]; ring
    have hconst : TendstoUniformlyOn (fun _ : ℕ => g' 0) (g' 0) atTop (Icc (t - 1) (t + 1)) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simp [hε]
    have hadd : TendstoUniformlyOn (fun N s => g' 0 s + ∑ n ∈ Finset.range N, (g' (n + 1) s - g' n s))
        G atTop (Icc (t - 1) (t + 1)) :=
      hconst.add hsum_unif
    exact hadd.congr (Eventually.of_forall fun N s _ => (htel N s).symm)
  have hg'_cont : ∀ n, ContinuousOn (g' n) (Icc (t - 1) (t + 1)) := fun n => by
    have hc : Continuous (fun s => deriv (C.Γ n) s) :=
      continuous_iff_continuousAt.mpr fun s => ((C.analytic n s (mem_univ _)).deriv).continuousAt
    exact (continuous_const.mul ((continuous_const.mul (continuous_snd.comp hc)).sub
      (continuous_const.mul (continuous_fst.comp hc)))).continuousOn
  have hG_cont : ContinuousOn G (Icc (t - 1) (t + 1)) :=
    hg'_unif.continuousOn (Frequently.of_forall hg'_cont)
  have hGt_eq_one : G t = 1 := by
    by_contra hne
    have hε : 0 < |G t - 1| / 2 := by have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
    have ht_mem : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
    have hcont_t := Metric.continuousWithinAt_iff.mp (hG_cont t ht_mem) (|G t - 1| / 2) hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_t
    let h : ℝ := min (1 / 2) (δ / 2)
    have hh_pos : 0 < h := lt_min (by norm_num) (by linarith)
    have hsub_I : uIcc t (t + h) ⊆ Icc (t - 1) (t + 1) := by
      rw [uIcc_of_le (by linarith)]; exact fun s ⟨hs1, hs2⟩ => ⟨by linarith, by linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]⟩
    have hint_lim : Tendsto (fun n => ∫ s in t..(t + h), g' n s) atTop (𝓝 (∫ s in t..(t + h), G s)) := by
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      have hunif := Metric.tendstoUniformlyOn_iff.mp (hg'_unif.mono hsub_I) (ε' / (2 * h)) (by positivity)
      rw [Filter.eventually_atTop] at hunif
      obtain ⟨N, hN⟩ := hunif
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        ((hg'_cont n).mono hsub_I |>.intervalIntegrable)
        ((hG_cont.mono hsub_I).intervalIntegrable)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
        (C := ε' / (2 * h)) (f := fun s => g' n s - G s) (fun s hs => by
          have hs_uIcc : s ∈ uIcc t (t + h) := uIoc_subset_uIcc hs
          have hdist := hN n hn s hs_uIcc
          rw [Real.dist_eq, abs_sub_comm] at hdist
          simpa only [Real.norm_eq_abs] using hdist.le)
      have hle' : |∫ s in t..(t + h), (g' n s - G s)| ≤ ε' / (2 * h) * h := by
        simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh_pos] using hle
      have hval : ε' / (2 * h) * h = ε' / 2 := by field_simp [hh_pos.ne']
      linarith
    have hint_eq : ∀ n, ∫ s in t..(t + h), g' n s = g n (t + h) - g n t := fun n =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg_deriv n s)
        ((hg'_cont n).mono hsub_I |>.intervalIntegrable)
    have hglim : Tendsto (fun n => g n (t + h) - g n t) atTop (𝓝 h) := by
      have h1 := (C.normalization (t + h)).sub (C.normalization t)
      simpa only [add_sub_cancel_left] using h1
    have hint_G : ∫ s in t..(t + h), G s = h :=
      tendsto_nhds_unique hint_lim (by simpa only [hint_eq] using hglim)
    have hdiff_int : |∫ s in t..(t + h), (G s - G t)| ≤ (|G t - 1| / 2) * h := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
        (C := |G t - 1| / 2) (f := fun s => G s - G t) (fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have hs_mem : s ∈ Icc (t - 1) (t + 1) := hsub_I (by rw [uIcc_of_le (by linarith)]; exact ⟨hs.1.le, hs.2⟩)
          have hds : dist s t < δ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, min_le_right (1 / 2 : ℝ) (δ / 2)]
          exact (hδ hs_mem hds).le)
      simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh_pos] using hle
    have hcalc : ∫ s in t..(t + h), (G s - G t) = h * (1 - G t) := by
      rw [intervalIntegral.integral_sub ((hG_cont.mono hsub_I).intervalIntegrable) intervalIntegrable_const,
        hint_G, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hcalc, abs_mul, abs_of_pos hh_pos, abs_sub_comm] at hdiff_int
    nlinarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
  have hβ_tend : Tendsto (fun n => d₀ * det2 (E n) (w n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => g' n t) atTop (𝓝 1) := by
      rw [← hGt_eq_one]; exact hg'_unif.tendsto_at ⟨by linarith, by linarith⟩
    have heq : (fun n => d₀ * det2 (E n) (w n)) = fun n => g' n t - 1 := funext fun n => by
      dsimp only [g', w]; rw [det2_sub_right_3b, mul_sub, hbr_n n]
    rw [heq]; simpa using hlim.sub_const 1
  -- Now finish via Cramer decomposition `w l = α l • E l + β l • Y l`
  let α : ℕ → ℝ := fun n => d₀ * det2 (w n) (Y n)
  let β : ℕ → ℝ := fun n => d₀ * det2 (E n) (w n)
  have hcramer : ∀ n : ℕ, w n = α n • E n + β n • Y n := fun n => by
    have h1 := hbr_n n; dsimp only [α, β, det2] at h1 ⊢
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc (w n).1 = (w n).1 * (d₀ * ((E n).1 * (Y n).2 - (E n).2 * (Y n).1)) := by rw [h1, mul_one]
        _ = d₀ * ((w n).1 * (Y n).2 - (w n).2 * (Y n).1) * (E n).1 +
            d₀ * ((E n).1 * (w n).2 - (E n).2 * (w n).1) * (Y n).1 := by ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc (w n).2 = (w n).2 * (d₀ * ((E n).1 * (Y n).2 - (E n).2 * (Y n).1)) := by rw [h1, mul_one]
        _ = d₀ * ((w n).1 * (Y n).2 - (w n).2 * (Y n).1) * (E n).2 +
            d₀ * ((E n).1 * (w n).2 - (E n).2 * (w n).1) * (Y n).2 := by ring
  have ht_Icc : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hα_tend : Tendsto α atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => |d₀| * ((K₂ + K) * K) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun n : ℕ => Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
      simpa using hexp.const_mul (|d₀| * ((K₂ + K) * K))
    refine squeeze_zero_norm (fun n => ?_) h0
    rw [Real.norm_eq_abs]; dsimp only [α]; rw [abs_mul]
    have hw_n : norm2 (w n) ≤ (K₂ + K) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) := by
      calc norm2 (w n) ≤ norm2 (deriv (C.Γ n) t) + norm2 (Y n) := norm2_sub_le _ _
        _ ≤ K₂ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) + K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) :=
            add_le_add (hΓ' t ht_Icc n) (hY n)
        _ = (K₂ + K) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) := by ring
    calc |d₀| * |det2 (w n) (Y n)| ≤ |d₀| * (norm2 (w n) * norm2 (Y n)) :=
          mul_le_mul_of_nonneg_left (abs_det2_le_3b _ _) (abs_nonneg _)
      _ ≤ |d₀| * (((K₂ + K) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) *
            (K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hw_n (hY n) (norm2_nn_3b _) (by positivity)) (abs_nonneg _)
      _ = |d₀| * ((K₂ + K) * K) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by
          have : Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) =
              Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc |d₀| * ((K₂ + K) * Real.exp (-(999 / 1000) * χ₀ * ↑n) * (K * Real.exp (-(999 / 1000) * χ₀ * ↑n)))
              = |d₀| * ((K₂ + K) * K) * (Real.exp (-(999 / 1000) * χ₀ * ↑n) * Real.exp (-(999 / 1000) * χ₀ * ↑n)) := by ring
            _ = _ := by rw [this]
  have hα_diff : ∀ n : ℕ, |α (n + 1) - α n| ≤
      (|d₀| * K * (A * M_d * K₁ * K₂)) * Real.exp (-((2997 / 1000) * χ₀) * (n : ℝ)) := fun n => by
    let err := matApp (scheduleLiftDeriv A d (i₀ + n) (C.Γ n t)) (deriv (C.Γ n) t) -
      matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (deriv (C.Γ n) t)
    have heq : α (n + 1) - α n = d₀ * det2 err (Y (n + 1)) := by
      dsimp only [α, w, err]
      have hY1 : Y (n + 1) = matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (Y n) := by
        simp only [Y, scheduleLiftDerivIter, matApp_mul]; rfl
      rw [hΓ_deriv_step n t, show matApp (scheduleLiftDeriv A d (i₀ + n) (C.Γ n t)) (deriv (C.Γ n) t) - Y (n + 1) =
        matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (deriv (C.Γ n) t - Y n) +
          (matApp (scheduleLiftDeriv A d (i₀ + n) (C.Γ n t)) (deriv (C.Γ n) t) -
            matApp (scheduleLiftDeriv A d (i₀ + n) (z n)) (deriv (C.Γ n) t)) by rw [matApp_sub_3b, ← hY1]; abel]
      rw [det2_add_left_3b, hY1, det2_matApp, hDF_det n, one_mul, ← hY1]; ring
    rw [heq, abs_mul]
    have herr_le : norm2 err ≤ (A * M_d * K₁ * K₂) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by
      calc norm2 err ≤ (A * M_d) * norm2 (C.Γ n t - z n) * norm2 (deriv (C.Γ n) t) :=
            hDF_lip n (C.Γ n t) (z n) (deriv (C.Γ n) t)
        _ ≤ (A * M_d) * (K₁ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) *
              (K₂ * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hΓ t ht_Icc n) (mul_nonneg hA.le hMd_nn))
              (hΓ' t ht_Icc n) (norm2_nn_3b _) (by positivity)
        _ = (A * M_d * K₁ * K₂) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by
            have : Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) =
                Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            calc A * M_d * (K₁ * Real.exp (-(999 / 1000) * χ₀ * ↑n)) * (K₂ * Real.exp (-(999 / 1000) * χ₀ * ↑n))
                = (A * M_d * K₁ * K₂) * (Real.exp (-(999 / 1000) * χ₀ * ↑n) * Real.exp (-(999 / 1000) * χ₀ * ↑n)) := by ring
              _ = _ := by rw [this]
    have hY1 : norm2 (Y (n + 1)) ≤ K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) :=
      (hY (n + 1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith)) (by linarith))
    calc |d₀| * |det2 err (Y (n + 1))| ≤ |d₀| * (norm2 err * norm2 (Y (n + 1))) :=
          mul_le_mul_of_nonneg_left (abs_det2_le_3b _ _) (abs_nonneg _)
      _ ≤ |d₀| * (((A * M_d * K₁ * K₂) * Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ))) *
            (K * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul herr_le hY1 (norm2_nn_3b _) (by positivity)) (abs_nonneg _)
      _ = (|d₀| * K * (A * M_d * K₁ * K₂)) * Real.exp (-((2997 / 1000) * χ₀) * (n : ℝ)) := by
          have : Real.exp (-(1998 / 1000) * χ₀ * (n : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)) =
              Real.exp (-((2997 / 1000) * χ₀) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc |d₀| * (A * M_d * K₁ * K₂ * Real.exp (-(1998 / 1000) * χ₀ * ↑n) * (K * Real.exp (-(999 / 1000) * χ₀ * ↑n)))
              = (|d₀| * K * (A * M_d * K₁ * K₂)) * (Real.exp (-(1998 / 1000) * χ₀ * ↑n) * Real.exp (-(999 / 1000) * χ₀ * ↑n)) := by ring
            _ = _ := by rw [this]
  have hβ_diff : ∀ n : ℕ, |β (n + 1) - β n| ≤ B_g * Real.exp (-c_g * (n : ℝ)) := fun n => by
    have heq : β (n + 1) - β n = g' (n + 1) t - g' n t := by
      dsimp only [β, g', w]; rw [det2_sub_right_3b, det2_sub_right_3b, mul_sub, mul_sub, hbr_n (n + 1), hbr_n n]; ring
    rw [heq]; exact hg'_diff t ht_Icc n
  let B_α : ℝ := |d₀| * K * (A * M_d * K₁ * K₂)
  have hBα_nn : 0 ≤ B_α := by positivity
  have hα_le := geom_tail_le hBα_nn (show 0 < (2997 / 1000) * χ₀ by positivity) hα_tend hα_diff
  have hβ_le := geom_tail_le hBg_nn hcg_pos hβ_tend hβ_diff
  let C_v : ℝ := (B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * K + (B_g / (1 - Real.exp (-c_g))) * K
  have hCv_nn : 0 ≤ C_v := by
    have h1 : 0 < 1 - Real.exp (-((2997 / 1000) * χ₀)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -((2997 / 1000) * χ₀) < 0 by linarith)]
    have h2 : 0 < 1 - Real.exp (-c_g) := by linarith [Real.exp_lt_one_iff.mpr (show -c_g < 0 by linarith)]
    positivity
  refine ⟨C_v, hCv_nn, fun l => ?_⟩
  have h1 : norm2 (w l) ≤ |α l| * norm2 (E l) + |β l| * norm2 (Y l) := by
    rw [hcramer l]; exact (norm2_add_le _ _).trans (by rw [norm2_smul, norm2_smul])
  have hterm1 : |α l| * norm2 (E l) ≤
      ((B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * K) * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by
    have hden : 0 < 1 - Real.exp (-((2997 / 1000) * χ₀)) := by
      linarith [Real.exp_lt_one_iff.mpr (show -((2997 / 1000) * χ₀) < 0 by linarith)]
    calc |α l| * norm2 (E l)
        ≤ ((B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * Real.exp (-((2997 / 1000) * χ₀) * (l : ℝ))) *
            (K * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ))) :=
          mul_le_mul (hα_le l) (hE l) (norm2_nn_3b _) (by positivity)
      _ = ((B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * K) * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
          have : Real.exp (-((2997 / 1000) * χ₀) * (l : ℝ)) * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) =
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc B_α / (1 - Real.exp (-(2997 / 1000 * χ₀))) * Real.exp (-(2997 / 1000 * χ₀) * ↑l) *
                (K * Real.exp (1001 / 1000 * χ₀ * ↑l))
              = (B_α / (1 - Real.exp (-(2997 / 1000 * χ₀))) * K) *
                (Real.exp (-(2997 / 1000 * χ₀) * ↑l) * Real.exp (1001 / 1000 * χ₀ * ↑l)) := by ring
            _ = _ := by rw [this]
      _ ≤ ((B_α / (1 - Real.exp (-((2997 / 1000) * χ₀)))) * K) * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by
          gcongr; nlinarith
  have hterm2 : |β l| * norm2 (Y l) ≤
      ((B_g / (1 - Real.exp (-c_g))) * K) * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by
    have hden : 0 < 1 - Real.exp (-c_g) := by linarith [Real.exp_lt_one_iff.mpr (show -c_g < 0 by linarith)]
    calc |β l| * norm2 (Y l)
        ≤ ((B_g / (1 - Real.exp (-c_g))) * Real.exp (-c_g * (l : ℝ))) *
            (K * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ))) :=
          mul_le_mul (hβ_le l) (hY l) (norm2_nn_3b _) (by positivity)
      _ = ((B_g / (1 - Real.exp (-c_g))) * K) * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
          have : Real.exp (-c_g * (l : ℝ)) * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) =
              Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp [c_g]; ring
          calc B_g / (1 - Real.exp (-c_g)) * Real.exp (-c_g * ↑l) * (K * Real.exp (-(999 / 1000) * χ₀ * ↑l))
              = (B_g / (1 - Real.exp (-c_g)) * K) * (Real.exp (-c_g * ↑l) * Real.exp (-(999 / 1000) * χ₀ * ↑l)) := by ring
            _ = _ := by rw [this]
      _ ≤ ((B_g / (1 - Real.exp (-c_g))) * K) * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by
          gcongr; nlinarith
  have hsum := add_le_add hterm1 hterm2
  calc norm2 (w l) ≤ |α l| * norm2 (E l) + |β l| * norm2 (Y l) := h1
    _ ≤ C_v * Real.exp (-(1995 / 1000) * χ₀ * (l : ℝ)) := by dsimp only [C_v]; linarith only [hsum]

end SmallParameterStandardMap.Rigidity.R11
