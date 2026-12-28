module

public import SmallParameterStandardMap.Rigidity.R11.Step2c2b1_DateAndFDisint

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c2b2): Exact Algebra of `compDateStepZ`, `stableShiftFund`, and `stableArcStep`

1. Integer iterates `compDateStepZ γ L₁ k`, cancellation `compDateStepZ_neg_cancel`, additivity
   `compDateStepZ_add`, and equivariance `compCode_dateShiftCoord`.
2. Exact pointwise identities for `stableShiftRaw` and `stableShiftFund` on regular crossings:
   - `isRegCode_coordToCode`, `stableShiftRaw_eq_of_regular`
   - `stableShiftRaw_shiftDate` (`stableShiftRaw γ t (X.shiftDate n).encode = codeShift γ n (stableShiftRaw γ t X.encode)`)
   - `stableShiftRaw_heightShift` (`stableShiftRaw γ (exp (-r) * t) (codeHeightShift r X.encode) = codeHeightShift r (stableShiftRaw γ t X.encode)`)
   - `stableShiftFund_neg_cancel` (`stableShiftFund γ (-t) (stableShiftFund γ t c) = c`)
   - `stableShiftFund_heightShift` (`stableShiftFund γ (exp (-r) * t) (codeToFund γ (codeHeightShift r c)) = codeToFund γ (codeHeightShift r (stableShiftRaw γ t c))`)
3. `stableArcStep γ L₁ t x`: the compensated simultaneous stable-arc transport map, with exact
   `compDateStep`-commutation `stableArcStep_compDateStep` and `F.μ`-bridge
   `compCode_stableShiftFund_eq_compDateStepZ_stableArcStep`.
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

/-! ### 1. Integer iterates `compDateStepZ` and `compCode` date-shift equivariance -/

/-- Integer iterate of `compDateStep γ L₁` (forward for `≥ 0`, `compDateStepInv` for `< 0`). -/
def compDateStepZ (γ : ℝ) (L₁ : RigidityLabel γ) :
    ℤ → (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) →
      (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)
  | Int.ofNat m, x => (compDateStep γ L₁)^[m] x
  | Int.negSucc m, x => (compDateStepInv γ L₁)^[m + 1] x

lemma measurable_compDateStepZ (γ : ℝ) (L₁ : RigidityLabel γ) (k : ℤ) :
    Measurable (compDateStepZ γ L₁ k) := by
  cases k with
  | ofNat m => exact (measurable_compDateStep γ L₁).iterate m
  | negSucc m => exact (measurable_compDateStepInv γ L₁).iterate (m + 1)

lemma compDateStep_supp {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) :
    labelCodeOf (compDateStep γ L₁ x).2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
    IsRegCode γ (compDateStep γ L₁ x).2 ∧
    (compDateStep γ L₁ x).2 ∈ fundDomCode γ :=
  labelCodeOf_codeToFund_heightShift_2b L₂ hlbl hr (logC1 L₁.scale L₁.schedule x.1)

lemma compDateStepInv_supp {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) :
    labelCodeOf (compDateStepInv γ L₁ x).2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
    IsRegCode γ (compDateStepInv γ L₁ x).2 ∧
    (compDateStepInv γ L₁ x).2 ∈ fundDomCode γ :=
  labelCodeOf_codeToFund_heightShift_2b L₂ hlbl hr (-logC1 L₁.scale L₁.schedule (orientedBaseMapInv L₁.scale L₁.schedule x.1))

lemma compDateStepZ_supp {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (k : ℤ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) (hfd : x.2 ∈ fundDomCode γ) :
    labelCodeOf (compDateStepZ γ L₁ k x).2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
    IsRegCode γ (compDateStepZ γ L₁ k x).2 ∧
    (compDateStepZ γ L₁ k x).2 ∈ fundDomCode γ := by
  cases k with
  | ofNat m =>
    induction m with
    | zero => exact ⟨hlbl, hr, hfd⟩
    | succ m ih =>
      rw [show compDateStepZ γ L₁ (Int.ofNat (m + 1)) x = compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) x) from
        Function.iterate_succ_apply' (compDateStep γ L₁) m x]
      exact compDateStep_supp L₁ L₂ ih.1 ih.2.1
  | negSucc m =>
    induction m with
    | zero => exact compDateStepInv_supp L₁ L₂ hlbl hr
    | succ m ih =>
      rw [show compDateStepZ γ L₁ (Int.negSucc (m + 1)) x = compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) x) from
        Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) x]
      exact compDateStepInv_supp L₁ L₂ ih.1 ih.2.1

lemma compDateStepZ_stepFwd {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (k : ℤ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) (hfd : x.2 ∈ fundDomCode γ) :
    compDateStep γ L₁ (compDateStepZ γ L₁ k x) = compDateStepZ γ L₁ (k + 1) x := by
  cases k with
  | ofNat m =>
    exact (Function.iterate_succ_apply' (compDateStep γ L₁) m x).symm
  | negSucc m =>
    cases m with
    | zero =>
      change compDateStep γ L₁ (compDateStepInv γ L₁ x) = x
      exact compDateStep_compDateStepInv L₁ L₂ hlbl hr hfd
    | succ m =>
      have h1 : compDateStepZ γ L₁ (Int.negSucc (m + 1)) x =
          compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) x) :=
        Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) x
      have hs := compDateStepZ_supp L₁ L₂ (Int.negSucc m) hlbl hr hfd
      rw [h1, compDateStep_compDateStepInv L₁ L₂ hs.1 hs.2.1 hs.2.2]
      rfl

lemma compDateStepZ_stepBwd {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (k : ℤ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) (hfd : x.2 ∈ fundDomCode γ) :
    compDateStepInv γ L₁ (compDateStepZ γ L₁ k x) = compDateStepZ γ L₁ (k - 1) x := by
  cases k with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m =>
      have h1 : compDateStepZ γ L₁ (Int.ofNat (m + 1)) x =
          compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) x) :=
        Function.iterate_succ_apply' (compDateStep γ L₁) m x
      have hs := compDateStepZ_supp L₁ L₂ (Int.ofNat m) hlbl hr hfd
      rw [h1, compDateStepInv_compDateStep L₁ L₂ hs.1 hs.2.1 hs.2.2]
      congr 1; simp [Int.ofNat_eq_natCast]
  | negSucc m =>
    exact (Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) x).symm

lemma compDateStepZ_add {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (j k : ℤ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) (hfd : x.2 ∈ fundDomCode γ) :
    compDateStepZ γ L₁ j (compDateStepZ γ L₁ k x) = compDateStepZ γ L₁ (j + k) x := by
  cases j with
  | ofNat m =>
    induction m with
    | zero => simp [compDateStepZ]
    | succ m ih =>
      have h1 : compDateStepZ γ L₁ (Int.ofNat (m + 1)) (compDateStepZ γ L₁ k x) =
          compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) (compDateStepZ γ L₁ k x)) :=
        Function.iterate_succ_apply' (compDateStep γ L₁) m _
      rw [h1, ih, compDateStepZ_stepFwd L₁ L₂ _ hlbl hr hfd]
      congr 1; simp [Int.ofNat_eq_natCast]; omega
  | negSucc m =>
    induction m with
    | zero =>
      change compDateStepInv γ L₁ (compDateStepZ γ L₁ k x) = compDateStepZ γ L₁ (-1 + k) x
      rw [compDateStepZ_stepBwd L₁ L₂ k hlbl hr hfd]; congr 1; omega
    | succ m ih =>
      have h1 : compDateStepZ γ L₁ (Int.negSucc (m + 1)) (compDateStepZ γ L₁ k x) =
          compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) (compDateStepZ γ L₁ k x)) :=
        Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) _
      rw [h1, ih, compDateStepZ_stepBwd L₁ L₂ _ hlbl hr hfd]
      congr 1; omega

lemma compDateStepZ_neg_cancel {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (k : ℤ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) (hfd : x.2 ∈ fundDomCode γ) :
    compDateStepZ γ L₁ (-k) (compDateStepZ γ L₁ k x) = x := by
  rw [compDateStepZ_add L₁ L₂ (-k) k hlbl hr hfd, neg_add_cancel]; rfl

lemma compCode_dateStepCoord {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {p₁ : CrossingCoord L₁.schedule} {c₂ : CrossingCode}
    (hlbl₂ : labelCodeOf c₂ = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr₂ : IsRegCode γ c₂) :
    compCode γ L₁ (coordToCode L₁ (dateStepCoord L₁.scale L₁.schedule p₁), c₂) =
      compDateStep γ L₁ (compCode γ L₁ (coordToCode L₁ p₁, c₂)) := by
  unfold compCode compMap compDateStep
  simp only [codeToCoord_coordToCode L₁, dateStepCoord]
  refine Prod.ext rfl ?_
  rw [codeToFund_heightShift_comp_2b L₂ hlbl₂ hr₂]
  apply congrArg (codeToFund γ)
  apply congrArg (fun r => codeHeightShift r c₂)
  unfold logC1; ring

lemma compCode_dateStepInvCoord {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {p₁ : CrossingCoord L₁.schedule} (hreg₁ : p₁.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule)
    {c₂ : CrossingCode}
    (hlbl₂ : labelCodeOf c₂ = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr₂ : IsRegCode γ c₂) :
    compCode γ L₁ (coordToCode L₁ (dateStepInvCoord L₁.scale L₁.schedule p₁), c₂) =
      compDateStepInv γ L₁ (compCode γ L₁ (coordToCode L₁ p₁, c₂)) := by
  let q := dateStepInvCoord L₁.scale L₁.schedule p₁
  have hback : dateStepCoord L₁.scale L₁.schedule q = p₁ := dateStepCoord_dateStepInvCoord hreg₁
  have h1 := compCode_dateStepCoord L₁ L₂ (p₁ := q) hlbl₂ hr₂
  rw [hback] at h1
  have hs := labelCodeOf_codeToFund_heightShift_2b L₂ hlbl₂ hr₂
    (-(q.2 - logNormStableVel L₁.scale L₁.schedule q.1))
  have hinv := compDateStepInv_compDateStep L₁ L₂ (x := compCode γ L₁ (coordToCode L₁ q, c₂))
    (by simpa [compCode, compMap, codeToCoord_coordToCode L₁] using hs.1)
    (by simpa [compCode, compMap, codeToCoord_coordToCode L₁] using hs.2.1)
    (by simpa [compCode, compMap, codeToCoord_coordToCode L₁] using hs.2.2)
  rw [← h1] at hinv; exact hinv.symm

lemma compCode_dateShiftCoord {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (k : ℤ)
    {p₁ : CrossingCoord L₁.schedule} (hreg₁ : p₁.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule)
    {c₂ : CrossingCode}
    (hlbl₂ : labelCodeOf c₂ = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr₂ : IsRegCode γ c₂) :
    compCode γ L₁ (coordToCode L₁ (dateShiftCoord L₁.scale L₁.schedule k p₁), c₂) =
      compDateStepZ γ L₁ k (compCode γ L₁ (coordToCode L₁ p₁, c₂)) := by
  have hs0 := labelCodeOf_codeToFund_heightShift_2b L₂ hlbl₂ hr₂
    (-(p₁.2 - logNormStableVel L₁.scale L₁.schedule p₁.1))
  have hsupp0 :
      labelCodeOf (compCode γ L₁ (coordToCode L₁ p₁, c₂)).2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ (compCode γ L₁ (coordToCode L₁ p₁, c₂)).2 ∧
      (compCode γ L₁ (coordToCode L₁ p₁, c₂)).2 ∈ fundDomCode γ := by
    simpa [compCode, compMap, codeToCoord_coordToCode L₁] using hs0
  cases k with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      have h1 : dateShiftCoord L₁.scale L₁.schedule (Int.ofNat (m + 1)) p₁ =
          dateStepCoord L₁.scale L₁.schedule (dateShiftCoord L₁.scale L₁.schedule (Int.ofNat m) p₁) :=
        Function.iterate_succ_apply' (dateStepCoord L₁.scale L₁.schedule) m p₁
      rw [h1, compCode_dateStepCoord L₁ L₂ hlbl₂ hr₂, ih,
        compDateStepZ_stepFwd L₁ L₂ _ hsupp0.1 hsupp0.2.1 hsupp0.2.2]
      rfl
  | negSucc m =>
    induction m with
    | zero => exact compCode_dateStepInvCoord L₁ L₂ hreg₁ hlbl₂ hr₂
    | succ m ih =>
      have h1 : dateShiftCoord L₁.scale L₁.schedule (Int.negSucc (m + 1)) p₁ =
          dateStepInvCoord L₁.scale L₁.schedule (dateShiftCoord L₁.scale L₁.schedule (Int.negSucc m) p₁) :=
        Function.iterate_succ_apply' (dateStepInvCoord L₁.scale L₁.schedule) (m + 1) p₁
      rw [h1, compCode_dateStepInvCoord L₁ L₂ (dateShiftCoord_reg hreg₁ (Int.negSucc m)) hlbl₂ hr₂, ih,
        compDateStepZ_stepBwd L₁ L₂ _ hsupp0.1 hsupp0.2.1 hsupp0.2.2]
      rfl

/-! ### 2. Exact pointwise algebra of `stableShiftRaw` and `stableShiftFund` -/

lemma isRegCode_coordToCode {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) :
    IsRegCode γ (coordToCode L p) := by
  obtain ⟨E₀, Y₀, χ₀, h0⟩ := hreg
  have hsel := scheduleSel_spec_of_regular h0
  obtain ⟨hbr_sel, hreg_sel, _⟩ := hsel.2.2.2.2.2.2 L.multiplier L.multiplier_ne_zero
  let s := orientSign p.1.2
  have hs_sq : s * s = 1 := by cases ho : p.1.2 <;> simp [s, orientSign, ho]
  have hbr0 : L.multiplier * det2 (s • scheduleESel L.scale L.schedule L.multiplier p.1.1)
      (s • scheduleYSel L.scale L.schedule p.1.1) = 1 := by
    have hd : det2 (s • scheduleESel L.scale L.schedule L.multiplier p.1.1)
        (s • scheduleYSel L.scale L.schedule p.1.1) =
        (s * s) * det2 (scheduleESel L.scale L.schedule L.multiplier p.1.1) (scheduleYSel L.scale L.schedule p.1.1) := by
      unfold det2; simp; ring
    rw [hd, hs_sq, one_mul]; exact hbr_sel
  let X₀ : LabeledCrossing γ :=
    { label := L, point := p.1.1,
      E := s • scheduleESel L.scale L.schedule L.multiplier p.1.1,
      Y := s • scheduleYSel L.scale L.schedule p.1.1,
      bracket_one := hbr0 }
  have hreg_X₀ : IsScheduleRegular L.scale L.schedule X₀.point X₀.E X₀.Y (scheduleChiSel L.scale L.schedule p.1.1) := by
    cases ho : p.1.2
    · have hs : s = -1 := by simp [s, orientSign, ho]
      change IsScheduleRegular L.scale L.schedule p.1.1 (s • _) (s • _) _
      rw [hs]
      exact isScheduleRegular_smul_b2 hreg_sel (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num : (-1 : ℝ) ≠ 0)
    · have hs : s = 1 := by simp [s, orientSign, ho]
      change IsScheduleRegular L.scale L.schedule p.1.1 (s • _) (s • _) _
      rw [hs, one_smul, one_smul]; exact hreg_sel
  have henc : (X₀.heightShift p.2).encode = coordToCode L p := by
    unfold LabeledCrossing.encode LabeledCrossing.heightShift coordToCode
    dsimp only [X₀]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))))
    · dsimp only; rw [coordE_eq_smul_scheduleESel p, smul_smul, mul_comm]
    · dsimp only; unfold coordY; rw [smul_smul, mul_comm]
  rw [← henc]
  exact isRegCode_of_regular (X₀.heightShift p.2) (isScheduleRegular_heightShift hreg_X₀ p.2)

private lemma stableShiftRaw_eq_at_2c2b2 {γ : ℝ} (X : LabeledCrossing γ) (t : ℝ) :
    stableShiftRaw γ t X.encode =
      stableShiftRawAt X.label.schedule X.label.scale X.label.multiplier X.point.1 X.point.2 X.Y t := by
  unfold stableShiftRaw LabeledCrossing.encode
  cases X with | mk L' pt E' Y' hbr' =>
  rcases L'.valid_schedule with hs | hs <;> cases L' <;> subst hs
  · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
  · simp only [SineSchedule.isAlternating, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]

private lemma curve0Raw_eq_mkCurveB_2c2b2 {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (t : ℝ) :
    curve0Raw (scheduleKickSeq X.label.scale X.label.schedule X.point.1.val)
      (torusCanonLift X.point.2) X.Y t = (mkCurveB X hreg).Γ 0 t := by
  have hz₀ : radianLiftProj (torusCanonLift X.point.2) = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  let D := mkRegularOrbitData X.label.scale_pos X.label.multiplier_ne_zero hz₀ hreg X.bracket_one
  let C₀ := mkCanonicalCurve X.label.scale_pos X.label.multiplier_ne_zero hz₀ hreg X.bracket_one
  have hB_ne : (B_orth X.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X.label.multiplier_ne_zero
  have huniq := (regularProfiles_proof.1 X.label.schedule X.label.scale (B_orth X.label.multiplier)
    X.label.scale_pos hB_ne).1 X.point (torusCanonLift X.point.2) X.E X.Y χ hz₀ hreg
    (by rw [det_B_orth]; exact X.bracket_one) |>.2.1
  let C₀' : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val (torusCanonLift X.point.2)
      X.E X.Y (B_orth X.label.multiplier).det :=
    { Γ := C₀.Γ, analytic := C₀.analytic, base := C₀.base, vel0 := C₀.vel0,
      transport := C₀.transport, decay := C₀.decay,
      normalization := fun s => by rw [det_B_orth]; exact C₀.normalization s }
  have hcurv : curve0Raw (scheduleKickSeq X.label.scale X.label.schedule X.point.1.val)
      (torusCanonLift X.point.2) X.Y t = D.Γ 0 t := curve0Raw_eq_Γ D t
  exact hcurv.trans (huniq C₀' (mkCurveB X hreg) 0 t)

/-- Explicit crossing formula for `stableShiftRaw γ t X.encode` when regular along `mkCurveB X hreg`. -/
lemma stableShiftRaw_eq_of_regular {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {t : ℝ} (hr_t : IsRegCode γ (stableShiftRaw γ t X.encode)) :
    let C := mkCurveB X hreg
    let e_t : ℝ × ℝ := (stableShiftRaw γ t X.encode).2.2.2.2.2.1
    ∃ (hbr_t : X.label.multiplier * det2 e_t (deriv (C.Γ 0) t) = 1) (χ_t : ℝ),
      IsScheduleRegular X.label.scale X.label.schedule
        (X.point.1, radianLiftProj (C.Γ 0 t)) e_t (deriv (C.Γ 0) t) χ_t ∧
      stableShiftRaw γ t X.encode =
        (LabeledCrossing.mk X.label (X.point.1, radianLiftProj (C.Γ 0 t)) e_t (deriv (C.Γ 0) t) hbr_t).encode := by
  intro C e_t
  obtain ⟨hvel, hbr_t, ⟨χ_t, hreg_t⟩, _⟩ := regular_at_t_of_isRegCode_stableShiftRaw hreg C hr_t
  refine ⟨hbr_t, χ_t, hreg_t, ?_⟩
  have hraw := stableShiftRaw_eq_at_2c2b2 X t
  have hcurv : curve0Raw (scheduleKickSeq X.label.scale X.label.schedule X.point.1.val)
      (torusCanonLift X.point.2) X.Y t = C.Γ 0 t := curve0Raw_eq_mkCurveB_2c2b2 X hreg t
  have hvel0 : vel0Raw (scheduleKickSeq X.label.scale X.label.schedule X.point.1.val)
      (torusCanonLift X.point.2) X.Y t = deriv (C.Γ 0) t := by
    have h1 := congrArg (fun c : CrossingCode => c.2.2.2.2.2.2) hraw
    simpa [stableShiftRawAt] using h1.symm.trans hvel
  have he_eq : expandVecLim X.label.scale X.label.schedule X.label.multiplier
      (X.point.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t) = e_t := by
    have h1 := congrArg (fun c : CrossingCode => c.2.2.2.2.2.1) hraw
    simpa [e_t, stableShiftRawAt, hcurv, hvel0] using h1.symm
  rw [hraw]; unfold stableShiftRawAt LabeledCrossing.encode; dsimp only
  rw [hcurv, hvel0, he_eq]

private lemma isCanonicalRecentering_of_regular_2c2b2 {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {t : ℝ} (hr_t : IsRegCode γ (stableShiftRaw γ t X.encode)) :
    let C := mkCurveB X hreg
    let e_t : ℝ × ℝ := (stableShiftRaw γ t X.encode).2.2.2.2.2.1
    ∃ (hbr_t : X.label.multiplier * det2 e_t (deriv (C.Γ 0) t) = 1),
      let W : LabeledCrossing γ :=
        { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 t)),
          E := e_t, Y := deriv (C.Γ 0) t, bracket_one := hbr_t }
      W.encode = stableShiftRaw γ t X.encode ∧
      (∃ χ_t : ℝ, IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ_t) ∧
      IsCanonicalRecentering X W t := by
  intro C e_t
  obtain ⟨hbr_t, χ_t, hreg_t, henc⟩ := stableShiftRaw_eq_of_regular hreg hr_t
  let C_X : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (torusCanonLift X.point.2) X.E X.Y X.label.multiplier :=
    { Γ := C.Γ, analytic := C.analytic, base := C.base, vel0 := C.vel0,
      transport := C.transport, decay := C.decay,
      normalization := fun s => by simpa [det_B_orth] using C.normalization s }
  refine ⟨hbr_t, henc.symm, ⟨χ_t, hreg_t⟩,
    ⟨torusCanonLift X.point.2, e_t, χ, χ_t, C_X, hbr_t, radianLiftProj_torusCanonLift _, hreg, hreg_t, ⟨0, rfl⟩⟩⟩

private lemma stableShiftRaw_stepFwd {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {t : ℝ} (hr_t : IsRegCode γ (stableShiftRaw γ t X.encode)) :
    IsRegCode γ (stableShiftRaw γ t X.stepFwd.encode) ∧
    stableShiftRaw γ t X.stepFwd.encode = codeShiftFwd γ (stableShiftRaw γ t X.encode) := by
  obtain ⟨hbr_t, hW_enc, ⟨χ_t, hW_reg⟩, hrec⟩ := isCanonicalRecentering_of_regular_2c2b2 hreg hr_t
  let C := mkCurveB X hreg
  let e_t : ℝ × ℝ := (stableShiftRaw γ t X.encode).2.2.2.2.2.1
  let W : LabeledCrossing γ :=
    { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 t)),
      E := e_t, Y := deriv (C.Γ 0) t, bracket_one := hbr_t }
  have hrec_fwd : IsCanonicalRecentering X.stepFwd W t :=
    isCanonicalRecentering_shiftDate hrec 1
  have hr_fwd : IsRegCode γ (stableShiftRaw γ t X.stepFwd.encode) :=
    isRegCode_stableShiftRaw_of_isCanonicalRecentering hrec_fwd
  refine ⟨hr_fwd, ?_⟩
  have hreg_fwd : IsScheduleRegular X.stepFwd.label.scale X.stepFwd.label.schedule
      X.stepFwd.point X.stepFwd.E X.stepFwd.Y χ := isScheduleRegular_scheduleMap hreg
  let C_fwd := mkCurveB X.stepFwd hreg_fwd
  let C1 := canonicalCurve_shift_nat (p := X.point) C 1
  have hDF0 : scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val 1 (torusCanonLift X.point.2) =
      scheduleDerivMat X.label.scale X.label.schedule X.point := by
    have hz₀ := radianLiftProj_torusCanonLift X.point.2
    simp only [scheduleLiftDerivIter, mul_one, scheduleLiftIter, Int.ofNat_zero, add_zero]
    unfold scheduleLiftDeriv scheduleDerivMat
    conv_rhs => rw [← hz₀]
    simp [radianLiftProj, cosRad]
  have hz1 : radianLiftProj (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val 1 (torusCanonLift X.point.2)) =
      X.stepFwd.point.2 := by
    have h1 := scheduleMap_iter_lift X.label.scale X.label.schedule X.point.1 (torusCanonLift X.point.2) 1
    rw [radianLiftProj_torusCanonLift] at h1; exact congrArg Prod.snd h1.symm
  let C_shift : CanonicalStableCurve X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
      (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val 1 (torusCanonLift X.point.2))
      X.stepFwd.E X.stepFwd.Y X.stepFwd.label.multiplier :=
    { Γ := C1.Γ, analytic := C1.analytic, base := C1.base,
      vel0 := C1.vel0.trans (congrArg (fun M => matApp M X.Y) hDF0),
      transport := C1.transport, decay := C1.decay,
      normalization := fun s => by
        refine (C1.normalization s).congr fun n => ?_
        have h1 : (B_orth X.label.multiplier).det = X.stepFwd.label.multiplier := det_B_orth X.label.multiplier
        have h2 : matApp (scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val 1 (torusCanonLift X.point.2)) X.E =
            X.stepFwd.E := congrArg (fun M => matApp M X.E) hDF0
        exact congrArg₂ (· * ·) h1 (congrArg (fun v => det2 (matApp _ v) _) h2) }
  let C_fwd' : CanonicalStableCurve X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
      (torusCanonLift X.stepFwd.point.2) X.stepFwd.E X.stepFwd.Y X.stepFwd.label.multiplier :=
    { Γ := C_fwd.Γ, analytic := C_fwd.analytic, base := C_fwd.base, vel0 := C_fwd.vel0,
      transport := C_fwd.transport, decay := C_fwd.decay,
      normalization := fun s => by simpa [det_B_orth] using C_fwd.normalization s }
  obtain ⟨b, _, hYb, hΓ_eq, hproj_eq⟩ :=
    radianLiftProj_canonicalCurve_eq_scale X.stepFwd.label.scale_pos X.stepFwd.label.multiplier_ne_zero
      hz1 hreg_fwd X.stepFwd.bracket_one C_shift
      X.stepFwd.label.multiplier_ne_zero (radianLiftProj_torusCanonLift _) hreg_fwd X.stepFwd.bracket_one C_fwd'
  have hb1 : b = 1 := by
    have hY_ne : X.stepFwd.Y ≠ 0 := fun h0 => by have := X.stepFwd.bracket_one; rw [h0] at this; simp [det2] at this
    have h1 : (b - 1) • X.stepFwd.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  have hpt_eq : (X.stepFwd.point.1, radianLiftProj (C_fwd.Γ 0 t)) = W.stepFwd.point := by
    have h1 : radianLiftProj (C_fwd.Γ 0 t) = radianLiftProj (C.Γ 1 t) := by
      change radianLiftProj (C_fwd'.Γ 0 t) = radianLiftProj (C_shift.Γ 0 t)
      rw [hproj_eq t, one_mul]
    have htr0 : C.Γ 1 t = scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 t) := by
      have h0 := C.transport 0 t; simpa using h0
    have h2 := scheduleMap_iter_lift X.label.scale X.label.schedule X.point.1 (C.Γ 0 t) 1
    rw [h1, htr0]
    exact Prod.ext rfl (congrArg Prod.snd h2.symm)
  have hvel_eq : deriv (C_fwd.Γ 0) t = W.stepFwd.Y := by
    have hfun : C_fwd.Γ 0 = fun s => torusCanonLift X.stepFwd.point.2 + (C.Γ 1 s -
        scheduleLiftIter X.label.scale X.label.schedule X.point.1.val 1 (torusCanonLift X.point.2)) := funext fun s => by
      change C_fwd'.Γ 0 s = _; rw [hΓ_eq s, one_mul]; rfl
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (C.Γ 1) t := (C.analytic 1 t (mem_univ t)).differentiableAt
    have hd1 : deriv (fun s => torusCanonLift X.stepFwd.point.2 + (C.Γ 1 s -
        scheduleLiftIter X.label.scale X.label.schedule X.point.1.val 1 (torusCanonLift X.point.2))) t = deriv (C.Γ 1) t := by
      have h := (hasDerivAt_const t (torusCanonLift X.stepFwd.point.2)).add
        (hdiff.hasDerivAt.sub_const (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val 1 (torusCanonLift X.point.2)))
      rw [zero_add] at h; exact h.deriv
    rw [hd1]
    have h2 := (canonicalCurve_deriv_iter C 1 t).2
    have hM : scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val 1 (C.Γ 0 t) =
        scheduleDerivMat X.label.scale X.label.schedule W.point := by
      simp only [scheduleLiftDerivIter, mul_one, scheduleLiftIter, Int.ofNat_zero, add_zero]
      unfold scheduleLiftDeriv scheduleDerivMat; simp [W, radianLiftProj, cosRad]
    rw [hM] at h2; exact h2
  obtain ⟨_, _, _, henc_f⟩ := stableShiftRaw_eq_of_regular hreg_fwd hr_fwd
  have hW_fwd_reg : IsScheduleRegular X.label.scale X.label.schedule W.stepFwd.point W.stepFwd.E W.stepFwd.Y χ_t :=
    isScheduleRegular_scheduleMap hW_reg
  have hE_eq : (stableShiftRaw γ t X.stepFwd.encode).2.2.2.2.2.1 = W.stepFwd.E := by
    have hraw := stableShiftRaw_eq_at_2c2b2 X.stepFwd t
    have hcurv : curve0Raw (scheduleKickSeq X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val)
        (torusCanonLift X.stepFwd.point.2) X.stepFwd.Y t = C_fwd.Γ 0 t :=
      curve0Raw_eq_mkCurveB_2c2b2 X.stepFwd hreg_fwd t
    have hvel0 : vel0Raw (scheduleKickSeq X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val)
        (torusCanonLift X.stepFwd.point.2) X.stepFwd.Y t = deriv (C_fwd.Γ 0) t := by
      have h1 := congrArg (fun c : CrossingCode => c.2.2.2.2.2.2) (hraw.symm.trans henc_f)
      simpa [stableShiftRawAt, LabeledCrossing.encode] using h1
    have h1 := congrArg (fun c : CrossingCode => c.2.2.2.2.2.1) hraw
    rw [h1]; unfold stableShiftRawAt; dsimp only
    rw [hcurv, hvel0, hpt_eq, hvel_eq]
    exact expandVecLim_eq_of_regular hW_fwd_reg W.stepFwd.bracket_one
  rw [← hW_enc, show codeShiftFwd γ W.encode = W.stepFwd.encode from codeShift_encode W 1, henc_f]
  unfold LabeledCrossing.encode
  have hpt1 : X.stepFwd.point.1.val = W.stepFwd.point.1.val := congrArg (fun p => p.1.val) hpt_eq
  have hpt2 : radianLiftProj (C_fwd.Γ 0 t) = W.stepFwd.point.2 := congrArg Prod.snd hpt_eq
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext hpt1 (Prod.ext hpt2 (Prod.ext hE_eq hvel_eq)))))

/-- `stableShiftRaw γ t` commutes with arbitrary integer date shifts `X.shiftDate n`. -/
lemma stableShiftRaw_shiftDate {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {t : ℝ} (hr_t : IsRegCode γ (stableShiftRaw γ t X.encode)) (n : ℤ) :
    IsRegCode γ (stableShiftRaw γ t (X.shiftDate n).encode) ∧
    stableShiftRaw γ t (X.shiftDate n).encode = codeShift γ n (stableShiftRaw γ t X.encode) := by
  have hstepBwd : ∀ {Z : LabeledCrossing γ} {χZ : ℝ},
      IsScheduleRegular Z.label.scale Z.label.schedule Z.point Z.E Z.Y χZ →
      IsRegCode γ (stableShiftRaw γ t Z.encode) →
      IsRegCode γ (stableShiftRaw γ t Z.stepBwd.encode) ∧
      stableShiftRaw γ t Z.stepBwd.encode = codeShiftBwd γ (stableShiftRaw γ t Z.encode) := fun {Z χZ} hZ hrZ => by
    obtain ⟨_, _, _, hrecZ⟩ := isCanonicalRecentering_of_regular_2c2b2 hZ hrZ
    have hr_bwd : IsRegCode γ (stableShiftRaw γ t Z.stepBwd.encode) := by
      have h1 := isRegCode_stableShiftRaw_of_isCanonicalRecentering (isCanonicalRecentering_shiftDate hrecZ (-1))
      exact h1
    have hZb_reg : IsScheduleRegular Z.stepBwd.label.scale Z.stepBwd.label.schedule
        Z.stepBwd.point Z.stepBwd.E Z.stepBwd.Y χZ := isScheduleRegular_scheduleInvMap hZ
    have hfwd := (stableShiftRaw_stepFwd hZb_reg hr_bwd).2
    rw [stepFwd_stepBwd_crossing] at hfwd
    obtain ⟨hbr_b, hWb_enc, _, _⟩ := isCanonicalRecentering_of_regular_2c2b2 hZb_reg hr_bwd
    let Wb : LabeledCrossing γ :=
      { label := Z.stepBwd.label,
        point := (Z.stepBwd.point.1, radianLiftProj ((mkCurveB Z.stepBwd hZb_reg).Γ 0 t)),
        E := (stableShiftRaw γ t Z.stepBwd.encode).2.2.2.2.2.1,
        Y := deriv ((mkCurveB Z.stepBwd hZb_reg).Γ 0) t,
        bracket_one := hbr_b }
    refine ⟨hr_bwd, ?_⟩
    rw [hfwd, ← hWb_enc, show codeShiftFwd γ Wb.encode = Wb.stepFwd.encode from codeShift_encode Wb (Int.ofNat 1),
      show codeShiftBwd γ Wb.stepFwd.encode = Wb.stepFwd.stepBwd.encode from codeShift_encode Wb.stepFwd (Int.negSucc 0),
      stepBwd_stepFwd_crossing]
  cases n with
  | ofNat m =>
    induction m with
    | zero => exact ⟨hr_t, rfl⟩
    | succ m ih =>
      have h1 : X.shiftDate (Int.ofNat (m + 1)) = (X.shiftDate (Int.ofNat m)).stepFwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepFwd m X
      have h2 : codeShift γ (Int.ofNat (m + 1)) (stableShiftRaw γ t X.encode) =
          codeShiftFwd γ (codeShift γ (Int.ofNat m) (stableShiftRaw γ t X.encode)) :=
        Function.iterate_succ_apply' (codeShiftFwd γ) m _
      rw [h1, h2]
      have hstep := stableShiftRaw_stepFwd (isScheduleRegular_shiftDate hreg (Int.ofNat m)) ih.1
      exact ⟨hstep.1, hstep.2.trans (congrArg (codeShiftFwd γ) ih.2)⟩
  | negSucc m =>
    induction m with
    | zero => exact hstepBwd hreg hr_t
    | succ m ih =>
      have h1 : X.shiftDate (Int.negSucc (m + 1)) = (X.shiftDate (Int.negSucc m)).stepBwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepBwd (m + 1) X
      have h2 : codeShift γ (Int.negSucc (m + 1)) (stableShiftRaw γ t X.encode) =
          codeShiftBwd γ (codeShift γ (Int.negSucc m) (stableShiftRaw γ t X.encode)) :=
        Function.iterate_succ_apply' (codeShiftBwd γ) (m + 1) _
      rw [h1, h2]
      have hstep := hstepBwd (isScheduleRegular_shiftDate hreg (Int.negSucc m)) ih.1
      exact ⟨hstep.1, hstep.2.trans (congrArg (codeShiftBwd γ) ih.2)⟩

private lemma heightShift_mkCurveB_2c2b2 {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (r : ℝ) :
    let Y := X.heightShift r
    have hrY := isScheduleRegular_heightShift hreg r
    ∀ (k : ℤ) (s : ℝ), (mkCurveB Y hrY).Γ k s = (mkCurveB X hreg).Γ k (Real.exp r * s) := by
  intro Y hrY
  have hB_ne : (B_orth X.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X.label.multiplier_ne_zero
  have hrp := (regularProfiles_proof.1 X.label.schedule X.label.scale (B_orth X.label.multiplier)
    X.label.scale_pos hB_ne).1 X.point (torusCanonLift X.point.2) X.E X.Y χ (radianLiftProj_torusCanonLift _) hreg
    (by rw [det_B_orth]; exact X.bracket_one)
  obtain ⟨C_b, hC_b⟩ := hrp.2.2.1 (mkCurveB X hreg) (Real.exp r) (Real.exp_pos r).ne'
  have huniq := (regularProfiles_proof.1 Y.label.schedule Y.label.scale (B_orth Y.label.multiplier)
    Y.label.scale_pos hB_ne).1 Y.point (torusCanonLift Y.point.2) Y.E Y.Y χ
    (radianLiftProj_torusCanonLift _) hrY (by rw [det_B_orth]; exact Y.bracket_one) |>.2.1
  let C_b' : CanonicalStableCurve Y.label.scale Y.label.schedule Y.point.1.val
      (torusCanonLift Y.point.2) Y.E Y.Y (B_orth Y.label.multiplier).det :=
    { Γ := C_b.Γ, analytic := C_b.analytic, base := C_b.base, vel0 := C_b.vel0,
      transport := C_b.transport, decay := C_b.decay,
      normalization := fun s => (C_b.normalization s).congr fun n => by
        dsimp only [Y, LabeledCrossing.heightShift]
        rw [Real.exp_neg] }
  intro k s
  rw [huniq (mkCurveB Y hrY) C_b' k s]
  exact hC_b k s

private lemma codeHeightShift_mk_2c2b2 (r : ℝ) (b : Bool) (A a : ℝ) (k : ℕ) (z : RadianTorus) (E Y : ℝ × ℝ) :
    codeHeightShift r (b, A, a, k, z, E, Y) = (b, A, a, k, z, Real.exp (-r) • E, Real.exp r • Y) := rfl

private lemma deriv_heightShift_mkCurveB_2c2b2 {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (r t : ℝ) :
    let Y := X.heightShift r
    have hrY := isScheduleRegular_heightShift hreg r
    (mkCurveB Y hrY).Γ 0 (Real.exp (-r) * t) = (mkCurveB X hreg).Γ 0 t ∧
    deriv ((mkCurveB Y hrY).Γ 0) (Real.exp (-r) * t) = Real.exp r • deriv ((mkCurveB X hreg).Γ 0) t := by
  intro Y hrY
  have hΓ := heightShift_mkCurveB_2c2b2 X hreg r
  have hrs : Real.exp r * (Real.exp (-r) * t) = t := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨by rw [hΓ 0, hrs], ?_⟩
  have hfun : (mkCurveB Y hrY).Γ 0 = fun u => (mkCurveB X hreg).Γ 0 (Real.exp r * u) := funext (hΓ 0)
  rw [hfun]
  have h1 := (((mkCurveB X hreg).analytic 0 (Real.exp r * (Real.exp (-r) * t)) (mem_univ _)).differentiableAt.hasDerivAt.scomp
    (Real.exp (-r) * t) (by simpa using (hasDerivAt_id (Real.exp (-r) * t)).const_mul (Real.exp r))).deriv
  rwa [hrs] at h1

/-- Exact height-shift / time-rescaling commutation for `stableShiftRaw`. -/
lemma stableShiftRaw_heightShift {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (r t : ℝ) (hr_t : IsRegCode γ (stableShiftRaw γ t X.encode)) :
    IsRegCode γ (stableShiftRaw γ (Real.exp (-r) * t) (codeHeightShift r X.encode)) ∧
    stableShiftRaw γ (Real.exp (-r) * t) (codeHeightShift r X.encode) =
      codeHeightShift r (stableShiftRaw γ t X.encode) := by
  let Y := X.heightShift r
  have hrY : IsScheduleRegular Y.label.scale Y.label.schedule Y.point Y.E Y.Y χ :=
    isScheduleRegular_heightShift hreg r
  let s := Real.exp (-r) * t
  obtain ⟨hΓ0, hd⟩ := deriv_heightShift_mkCurveB_2c2b2 X hreg r t
  obtain ⟨hbr_t, χ_t, hreg_t, henc_t⟩ := stableShiftRaw_eq_of_regular hreg hr_t
  let e_t := (stableShiftRaw γ t X.encode).2.2.2.2.2.1
  let W : LabeledCrossing γ :=
    { label := X.label, point := (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 t)),
      E := e_t, Y := deriv ((mkCurveB X hreg).Γ 0) t, bracket_one := hbr_t }
  have hbr_Y : Y.label.multiplier * det2 (Real.exp (-r) • e_t) (deriv ((mkCurveB Y hrY).Γ 0) s) = 1 := by
    rw [hd]; exact (W.heightShift r).bracket_one
  have hreg_Y : IsScheduleRegular Y.label.scale Y.label.schedule
      (Y.point.1, radianLiftProj ((mkCurveB Y hrY).Γ 0 s))
      (Real.exp (-r) • e_t) (deriv ((mkCurveB Y hrY).Γ 0) s) χ_t := by
    change IsScheduleRegular W.label.scale W.label.schedule _ _ _ χ_t
    rw [hΓ0, hd]
    exact isScheduleRegular_heightShift (X := W) hreg_t r
  have hr_s : IsRegCode γ (stableShiftRaw γ s Y.encode) := by
    let C_Y : CanonicalStableCurve Y.label.scale Y.label.schedule Y.point.1.val
        (torusCanonLift Y.point.2) Y.E Y.Y Y.label.multiplier :=
      { Γ := (mkCurveB Y hrY).Γ, analytic := (mkCurveB Y hrY).analytic, base := (mkCurveB Y hrY).base,
        vel0 := (mkCurveB Y hrY).vel0, transport := (mkCurveB Y hrY).transport, decay := (mkCurveB Y hrY).decay,
        normalization := fun u => ((mkCurveB Y hrY).normalization u).congr fun n =>
          congrArg (· * _) (det_B_orth Y.label.multiplier) }
    let W_Y : LabeledCrossing γ :=
      { label := Y.label, point := (Y.point.1, radianLiftProj ((mkCurveB Y hrY).Γ 0 s)),
        E := Real.exp (-r) • e_t, Y := deriv ((mkCurveB Y hrY).Γ 0) s, bracket_one := hbr_Y }
    exact isRegCode_stableShiftRaw_of_isCanonicalRecentering
      ⟨torusCanonLift Y.point.2, Real.exp (-r) • e_t, χ, χ_t, C_Y, hbr_Y,
        radianLiftProj_torusCanonLift _, hrY, hreg_Y, ⟨0, rfl⟩⟩
  rw [codeHeightShift_encode r X]
  refine ⟨hr_s, ?_⟩
  obtain ⟨_, _, _, henc_s⟩ := stableShiftRaw_eq_of_regular hrY hr_s
  have hE_eq : (stableShiftRaw γ s Y.encode).2.2.2.2.2.1 = Real.exp (-r) • e_t := by
    have hraw := stableShiftRaw_eq_at_2c2b2 Y s
    have hcurv : curve0Raw (scheduleKickSeq Y.label.scale Y.label.schedule Y.point.1.val)
        (torusCanonLift Y.point.2) Y.Y s = (mkCurveB Y hrY).Γ 0 s :=
      curve0Raw_eq_mkCurveB_2c2b2 Y hrY s
    have hvel0 : vel0Raw (scheduleKickSeq Y.label.scale Y.label.schedule Y.point.1.val)
        (torusCanonLift Y.point.2) Y.Y s = deriv ((mkCurveB Y hrY).Γ 0) s :=
      congrArg (fun c : CrossingCode => c.2.2.2.2.2.2) (hraw.symm.trans henc_s)
    have h1 := congrArg (fun c : CrossingCode => c.2.2.2.2.2.1) hraw
    rw [h1]; unfold stableShiftRawAt; dsimp only
    rw [hcurv, hvel0]
    exact expandVecLim_eq_of_regular hreg_Y hbr_Y
  have hpt_s : radianLiftProj ((mkCurveB Y hrY).Γ 0 s) = radianLiftProj ((mkCurveB X hreg).Γ 0 t) :=
    congrArg radianLiftProj hΓ0
  rw [henc_s, henc_t]
  unfold LabeledCrossing.encode
  rw [codeHeightShift_mk_2c2b2]
  have h3 : (radianLiftProj ((mkCurveB Y hrY).Γ 0 s), (stableShiftRaw γ s Y.encode).2.2.2.2.2.1,
        deriv ((mkCurveB Y hrY).Γ 0) s) =
      (radianLiftProj ((mkCurveB X hreg).Γ 0 t), Real.exp (-r) • e_t,
        Real.exp r • deriv ((mkCurveB X hreg).Γ 0) t) :=
    Prod.ext hpt_s (Prod.ext hE_eq hd)
  exact congrArg (fun p : RadianTorus × (ℝ × ℝ) × (ℝ × ℝ) =>
      (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier, X.point.1.val, p.1, p.2.1, p.2.2)) h3

/-- `stableShiftFund γ (-t)` is the exact inverse of `stableShiftFund γ t` on regular
fundamental-domain crossing codes with regular time-`t` point. -/
lemma stableShiftFund_neg_cancel {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode} {t : ℝ}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (hfd : c ∈ fundDomCode γ)
    (hr_t : IsRegCode γ (stableShiftRaw γ t c)) :
    labelCodeOf (stableShiftFund γ t c) = (L.schedule.isAlternating, L.scale, L.multiplier) ∧
    IsRegCode γ (stableShiftFund γ t c) ∧
    stableShiftFund γ t c ∈ fundDomCode γ ∧
    stableShiftFund γ (-t) (stableShiftFund γ t c) = c := by
  obtain ⟨X, χ, rfl, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  subst hX_enc
  obtain ⟨hbr_t, hW_enc, ⟨χ_t, hW_reg⟩, hrec⟩ := isCanonicalRecentering_of_regular_2c2b2 hreg hr_t
  let C := mkCurveB X hreg
  let e_t : ℝ × ℝ := (stableShiftRaw γ t X.encode).2.2.2.2.2.1
  let W : LabeledCrossing γ :=
    { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 t)),
      E := e_t, Y := deriv (C.Γ 0) t, bracket_one := hbr_t }
  have hSt_eq : stableShiftFund γ t X.encode = codeToFund γ W.encode :=
    stableShiftFund_eq_of_isCanonicalRecentering hrec
  have hW_lbl : labelCodeOf W.encode = (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier) := rfl
  have hW_isReg : IsRegCode γ W.encode := isRegCode_of_regular W hW_reg
  have hsupp_t : labelCodeOf (codeToFund γ W.encode) =
      (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier) ∧
      IsRegCode γ (codeToFund γ W.encode) ∧ codeToFund γ W.encode ∈ fundDomCode γ := by
    have h0 : codeHeightShift 0 W.encode = W.encode := by rcases W.encode with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
    simpa [h0] using labelCodeOf_codeToFund_heightShift_2b X.label hW_lbl hW_isReg 0
  refine ⟨by rw [hSt_eq]; exact hsupp_t.1, by rw [hSt_eq]; exact hsupp_t.2.1,
    by rw [hSt_eq]; exact hsupp_t.2.2, ?_⟩
  -- Recenter `C` at `t` using `regularProfiles_proof` to get `IsCanonicalRecentering W X (-t)`!
  have hB_ne : (B_orth X.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X.label.multiplier_ne_zero
  have hrp := (regularProfiles_proof.1 X.label.schedule X.label.scale (B_orth X.label.multiplier)
    X.label.scale_pos hB_ne).1 X.point (torusCanonLift X.point.2) X.E X.Y χ
    (radianLiftProj_torusCanonLift _) hreg (by rw [det_B_orth]; exact X.bracket_one)
  obtain ⟨C_t, hC_t⟩ := hrp.2.2.2 C t e_t χ_t hW_reg
    ((congrArg (· * det2 e_t (deriv (C.Γ 0) t)) (det_B_orth X.label.multiplier)).trans hbr_t)
  let C_t' : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val
      (C.Γ 0 t) W.E W.Y W.label.multiplier :=
    { Γ := C_t.Γ, analytic := C_t.analytic, base := C_t.base, vel0 := C_t.vel0,
      transport := C_t.transport, decay := C_t.decay,
      normalization := fun s => by simpa [det_B_orth] using C_t.normalization s }
  have hpt_back : C_t'.Γ 0 (-t) = torusCanonLift X.point.2 := by
    change C_t.Γ 0 (-t) = _
    rw [hC_t 0 (-t), add_neg_cancel, C.base]
  have hvel_back : deriv (C_t'.Γ 0) (-t) = X.Y := by
    have hfun : C_t'.Γ 0 = fun s => C.Γ 0 (t + s) := funext (hC_t 0)
    rw [hfun]
    have h1 := (C.analytic 0 (t + (-t)) (mem_univ _)).differentiableAt.hasDerivAt.scomp (-t)
      ((hasDerivAt_id (-t)).const_add t)
    have hd : deriv (fun s => C.Γ 0 (t + s)) (-t) = deriv (C.Γ 0) (t + (-t)) := by
      simpa only [Function.comp_def, one_smul] using h1.deriv
    rw [hd, add_neg_cancel, C.vel0]
  have hbr_back : W.label.multiplier * det2 X.E (deriv (C_t'.Γ 0) (-t)) = 1 := by
    rw [hvel_back]; exact X.bracket_one
  let W_back : LabeledCrossing γ :=
    { label := W.label, point := (W.point.1, radianLiftProj (C_t'.Γ 0 (-t))),
      E := X.E, Y := deriv (C_t'.Γ 0) (-t), bracket_one := hbr_back }
  have hW_back_eq : W_back = X := by
    rcases X with ⟨L, pt, E, Y, hbr⟩
    dsimp only [W_back, W] at hpt_back hvel_back ⊢
    congr 1
    exact Prod.ext rfl (by rw [hpt_back, radianLiftProj_torusCanonLift])
  have hreg_back : IsScheduleRegular W.label.scale W.label.schedule
      (W.point.1, radianLiftProj (C_t'.Γ 0 (-t))) X.E (deriv (C_t'.Γ 0) (-t)) χ := by
    change IsScheduleRegular W_back.label.scale W_back.label.schedule W_back.point W_back.E W_back.Y χ
    rw [hW_back_eq]; exact hreg
  have hrec_back : IsCanonicalRecentering W X (-t) :=
    ⟨C.Γ 0 t, X.E, χ_t, χ, C_t', hbr_back, rfl, hW_reg, hreg_back, ⟨0, hW_back_eq.symm⟩⟩
  obtain ⟨n₀, hn₀⟩ := exists_shiftDate_eq_codeToFund W hW_reg
  rw [hSt_eq, hn₀, stableShiftFund_eq_of_isCanonicalRecentering (isCanonicalRecentering_shiftDate hrec_back n₀)]
  exact codeToFund_eq_self_of_fundDom X.label hlbl hr hfd

/-- `stableShiftFund` commutes with `codeToFund ∘ codeHeightShift r` via time rescaling `e^{-r} * t`. -/
lemma stableShiftFund_heightShift {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode} (r t : ℝ)
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (hr_t : IsRegCode γ (stableShiftRaw γ t c)) :
    IsRegCode γ (stableShiftRaw γ (Real.exp (-r) * t) (codeToFund γ (codeHeightShift r c))) ∧
    stableShiftFund γ (Real.exp (-r) * t) (codeToFund γ (codeHeightShift r c)) =
      codeToFund γ (codeHeightShift r (stableShiftRaw γ t c)) := by
  obtain ⟨X, χ, rfl, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  subst hX_enc
  let Y := X.heightShift r
  have hrY := isScheduleRegular_heightShift hreg r
  obtain ⟨n₀, hn₀⟩ := exists_shiftDate_eq_codeToFund Y hrY
  have hY_sh := stableShiftRaw_heightShift hreg r t hr_t
  rw [codeHeightShift_encode r X] at hY_sh ⊢
  rw [hn₀]
  have hZ_sh := stableShiftRaw_shiftDate hrY hY_sh.1 n₀
  refine ⟨hZ_sh.1, ?_⟩
  unfold stableShiftFund
  rw [hZ_sh.2, hY_sh.2]
  obtain ⟨hbr_t, hW_enc, _, _⟩ := isCanonicalRecentering_of_regular_2c2b2 hreg hr_t
  let W : LabeledCrossing γ :=
    { label := X.label, point := (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 t)),
      E := (stableShiftRaw γ t X.encode).2.2.2.2.2.1,
      Y := deriv ((mkCurveB X hreg).Γ 0) t, bracket_one := hbr_t }
  rw [← hW_enc, codeHeightShift_encode r W, codeShift_encode (W.heightShift r) n₀, codeToFund_shiftDate]

/-! ### 3. Compensated stable-arc transport `stableArcStep` and exact commutation -/

/-- Compensated simultaneous stable-arc transport `(t, (q, W)) ↦ compCode (S_t^raw (norm q), S_t^raw W)`. -/
def stableArcStep (γ : ℝ) (L₁ : RigidityLabel γ) (t : ℝ)
    (x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :
    ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode :=
  compCode γ L₁ (stableShiftRaw γ t (normCrossingCode L₁ x.1), stableShiftRaw γ t x.2)

lemma measurable_stableArcStep (γ : ℝ) (L₁ : RigidityLabel γ) :
    Measurable (Function.uncurry (stableArcStep γ L₁)) := by
  have hnorm_m : Measurable (normCrossingCode L₁) :=
    (measurable_coordToCode L₁).comp (measurable_id.prodMk (measurable_logNormStableVel L₁.scale L₁.schedule))
  have h1 : Measurable (fun p : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) =>
      stableShiftRaw γ p.1 (normCrossingCode L₁ p.2.1)) := by
    change Measurable (Function.uncurry (stableShiftRaw γ) ∘
      fun p : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) => (p.1, normCrossingCode L₁ p.2.1))
    exact (measurable_stableShiftRaw γ).comp (measurable_fst.prodMk (hnorm_m.comp (measurable_fst.comp measurable_snd)))
  have h2 : Measurable (fun p : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) =>
      stableShiftRaw γ p.1 p.2.2) := by
    change Measurable (Function.uncurry (stableShiftRaw γ) ∘
      fun p : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) => (p.1, p.2.2))
    exact (measurable_stableShiftRaw γ).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  change Measurable (compCode γ L₁ ∘ fun p : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) =>
    (stableShiftRaw γ p.1 (normCrossingCode L₁ p.2.1), stableShiftRaw γ p.1 p.2.2))
  exact (measurable_compCode γ L₁).comp (h1.prodMk h2)

lemma normCrossingCode_orientedBaseMap {γ : ℝ} (L₁ : RigidityLabel γ)
    {q : (Fin L₁.schedule.period × RadianTorus) × Bool}
    (hreg : q.1 ∈ scheduleRegSet L₁.scale L₁.schedule) :
    normCrossingCode L₁ (orientedBaseMap L₁.scale L₁.schedule q) =
      codeHeightShift (logC1 L₁.scale L₁.schedule q) (codeShiftFwd γ (normCrossingCode L₁ q)) := by
  unfold normCrossingCode
  have hsh := codeShift_coordToCode L₁ (p := (q, logNormStableVel L₁.scale L₁.schedule q)) hreg (Int.ofNat 1)
  change codeShiftFwd γ (coordToCode L₁ (q, logNormStableVel L₁.scale L₁.schedule q)) =
    coordToCode L₁ (dateStepCoord L₁.scale L₁.schedule (q, logNormStableVel L₁.scale L₁.schedule q)) at hsh
  rw [hsh, codeHeightShift_coordToCode L₁]
  congr 1
  unfold dateStepCoord heightShiftCoord logC1
  exact Prod.ext rfl (by ring)

/-- Exact commutation of `stableArcStep` with `compDateStep` via time rescaling `exp (-logC1 q) * t`. -/
lemma stableArcStep_compDateStep {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode} {t : ℝ}
    (hreg₁ : x.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule)
    (hlbl₂ : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr₂ : IsRegCode γ x.2)
    (ht₁ : IsRegCode γ (stableShiftRaw γ t (normCrossingCode L₁ x.1)))
    (ht₂ : IsRegCode γ (stableShiftRaw γ t x.2)) :
    let r := logC1 L₁.scale L₁.schedule x.1
    IsRegCode γ (stableShiftRaw γ (Real.exp (-r) * t) (normCrossingCode L₁ (compDateStep γ L₁ x).1)) ∧
    IsRegCode γ (stableShiftRaw γ (Real.exp (-r) * t) (compDateStep γ L₁ x).2) ∧
    stableArcStep γ L₁ (Real.exp (-r) * t) (compDateStep γ L₁ x) =
      compDateStep γ L₁ (stableArcStep γ L₁ t x) := by
  intro r
  have h1_lbl : labelCodeOf (normCrossingCode L₁ x.1) = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) := rfl
  have h1_reg : IsRegCode γ (normCrossingCode L₁ x.1) := isRegCode_coordToCode L₁ hreg₁
  obtain ⟨X₁, χ₁, rfl, hX₁_enc, hX₁_reg⟩ := crossing_of_isRegCode_label_2b L₁ h1_lbl h1_reg
  obtain ⟨X₂, χ₂, hL₂, hX₂_enc, hX₂_reg⟩ := crossing_of_isRegCode_label_2b L₂ hlbl₂ hr₂
  have h1_fwd := stableShiftRaw_shiftDate hX₁_reg (by rw [hX₁_enc]; exact ht₁) 1
  have h1_sh := stableShiftRaw_heightShift (isScheduleRegular_shiftDate hX₁_reg 1) r t h1_fwd.1
  have hnorm_eq : normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1) =
      codeHeightShift r (X₁.shiftDate 1).encode := by
    rw [normCrossingCode_orientedBaseMap X₁.label hreg₁, ← hX₁_enc,
      show codeShiftFwd γ X₁.encode = (X₁.shiftDate 1).encode from codeShift_encode X₁ 1]
  have ht₁' : IsRegCode γ (stableShiftRaw γ (Real.exp (-r) * t) (normCrossingCode X₁.label (compDateStep γ X₁.label x).1)) := by
    change IsRegCode γ (stableShiftRaw γ (Real.exp (-r) * t) (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)))
    rw [hnorm_eq]; exact h1_sh.1
  have h2_sh := stableShiftFund_heightShift L₂ r t hlbl₂ hr₂ ht₂
  have ht₂' : IsRegCode γ (stableShiftRaw γ (Real.exp (-r) * t) (compDateStep γ X₁.label x).2) := h2_sh.1
  refine ⟨ht₁', ht₂', ?_⟩
  -- Compute both sides of `stableArcStep`!
  have hraw1 : stableShiftRaw γ (Real.exp (-r) * t) (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)) =
      codeHeightShift r (codeShiftFwd γ (stableShiftRaw γ t (normCrossingCode X₁.label x.1))) := by
    rw [hnorm_eq, h1_sh.2, h1_fwd.2, hX₁_enc]; rfl
  obtain ⟨_, hW₁_enc, ⟨_, hW₁_reg⟩, _⟩ := isCanonicalRecentering_of_regular_2c2b2 hX₁_reg (by rw [hX₁_enc]; exact ht₁)
  have ht₁_lbl : labelCodeOf (stableShiftRaw γ t (normCrossingCode X₁.label x.1)) =
      (X₁.label.schedule.isAlternating, X₁.label.scale, X₁.label.multiplier) := by
    rw [← hX₁_enc, ← hW₁_enc]; rfl
  obtain ⟨_, hp₁_reg, hp₁_enc, _, _⟩ := regular_of_isRegCode_label ht₁_lbl ht₁
  let p₁_t := codeToCoord X₁.label (stableShiftRaw γ t (normCrossingCode X₁.label x.1))
  have hraw1_coord : codeToCoord X₁.label (stableShiftRaw γ (Real.exp (-r) * t)
      (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1))) =
      heightShiftCoord r (dateStepCoord X₁.label.scale X₁.label.schedule p₁_t) := by
    rw [hraw1, ← hp₁_enc, show codeShiftFwd γ (coordToCode X₁.label p₁_t) =
      coordToCode X₁.label (dateStepCoord X₁.label.scale X₁.label.schedule p₁_t) from
        codeShift_coordToCode X₁.label hp₁_reg 1,
      codeHeightShift_coordToCode X₁.label, codeToCoord_coordToCode X₁.label]
  obtain ⟨_, hW₂_enc, ⟨_, hW₂_reg⟩, _⟩ := isCanonicalRecentering_of_regular_2c2b2 hX₂_reg (by rw [hX₂_enc]; exact ht₂)
  have ht₂_lbl : labelCodeOf (stableShiftRaw γ t x.2) = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) := by
    rw [← hX₂_enc, ← hW₂_enc]; simp [LabeledCrossing.encode, labelCodeOf, hL₂]
  let Y₂ := X₂.heightShift r
  have hrY₂ := isScheduleRegular_heightShift hX₂_reg r
  obtain ⟨n₀, hn₀⟩ := exists_shiftDate_eq_codeToFund Y₂ hrY₂
  have hcomp2_eq : codeToFund γ (codeHeightShift r x.2) = (Y₂.shiftDate n₀).encode := by
    rw [← hX₂_enc, codeHeightShift_encode r X₂, hn₀]
  have h2_raw_sh := stableShiftRaw_heightShift hX₂_reg r t (by rw [hX₂_enc]; exact ht₂)
  rw [codeHeightShift_encode r X₂] at h2_raw_sh
  have hraw2 : stableShiftRaw γ (Real.exp (-r) * t) (codeToFund γ (codeHeightShift r x.2)) =
      codeShift γ n₀ (codeHeightShift r (stableShiftRaw γ t x.2)) := by
    rw [hcomp2_eq, (stableShiftRaw_shiftDate hrY₂ h2_raw_sh.1 n₀).2, h2_raw_sh.2, hX₂_enc]
  unfold stableArcStep compCode compMap compDateStep
  dsimp only
  change ((codeToCoord X₁.label (stableShiftRaw γ (Real.exp (-r) * t)
      (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)))).1,
    codeToFund γ (codeHeightShift (-((codeToCoord X₁.label (stableShiftRaw γ (Real.exp (-r) * t)
      (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)))).2 -
      logNormStableVel X₁.label.scale X₁.label.schedule (codeToCoord X₁.label (stableShiftRaw γ (Real.exp (-r) * t)
        (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)))).1))
      (stableShiftRaw γ (Real.exp (-r) * t) (codeToFund γ (codeHeightShift r x.2))))) = _
  rw [hraw1_coord, hraw2]
  dsimp only [heightShiftCoord, dateStepCoord]
  refine Prod.ext rfl ?_
  let u_t := p₁_t.2 - logNormStableVel X₁.label.scale X₁.label.schedule p₁_t.1
  let u' := p₁_t.2 + logDerivY X₁.label.scale X₁.label.schedule p₁_t.1.1 + r -
    logNormStableVel X₁.label.scale X₁.label.schedule (orientedBaseMap X₁.label.scale X₁.label.schedule p₁_t.1)
  have hu'_eq : -u' + r = logC1 X₁.label.scale X₁.label.schedule p₁_t.1 + (-u_t) := by
    simp only [u', u_t, logC1]; ring
  have hlhs : codeToFund γ (codeHeightShift (-u') (codeShift γ n₀ (codeHeightShift r (stableShiftRaw γ t x.2)))) =
      codeToFund γ (codeHeightShift (-u' + r) (stableShiftRaw γ t x.2)) := by
    obtain ⟨Z, _, _, hZ_enc, _⟩ := crossing_of_isRegCode_label_2b L₂ ht₂_lbl ht₂
    rw [← hZ_enc, codeHeightShift_encode r Z, codeShift_encode (Z.heightShift r) n₀,
      codeHeightShift_encode (-u') ((Z.heightShift r).shiftDate n₀),
      ← shiftDate_heightShift, codeToFund_shiftDate]
    have hadd : (Z.heightShift r).heightShift (-u') = Z.heightShift (-u' + r) := by
      cases Z; unfold LabeledCrossing.heightShift; congr 1
      · rw [smul_smul, ← Real.exp_add]; congr 2; ring
      · rw [smul_smul, ← Real.exp_add]
    rw [hadd, ← codeHeightShift_encode]
  change codeToFund γ (codeHeightShift (-u') (codeShift γ n₀ (codeHeightShift r (stableShiftRaw γ t x.2)))) =
    codeToFund γ (codeHeightShift (logC1 X₁.label.scale X₁.label.schedule p₁_t.1)
      (codeToFund γ (codeHeightShift (-u_t) (stableShiftRaw γ t x.2))))
  rw [hlhs, hu'_eq, codeToFund_heightShift_comp_2b L₂ ht₂_lbl ht₂]

/-- Exact bridge between `S_{e^{-u} t}` on `F.μ` and `stableArcStep γ L₁ t` on `compCode γ L₁ p`. -/
lemma compCode_stableShiftFund_eq_compDateStepZ_stableArcStep {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {p : CrossingCode × CrossingCode} {t : ℝ}
    (hlbl₁ : labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier))
    (hlbl₂ : labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr₁ : IsRegCode γ p.1) (hr₂ : IsRegCode γ p.2)
    (hfd₂ : p.2 ∈ fundDomCode γ)
    (ht₁_raw : IsRegCode γ (stableShiftRaw γ (Real.exp (-((codeToCoord L₁ p.1).2 -
        logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1)) * t) p.1))
    (ht₂_raw : IsRegCode γ (stableShiftRaw γ (Real.exp (-((codeToCoord L₁ p.1).2 -
        logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1)) * t) p.2)) :
    let u := (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1
    let x := compCode γ L₁ p
    IsRegCode γ (stableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
    IsRegCode γ (stableShiftRaw γ t x.2) ∧
    labelCodeOf (stableArcStep γ L₁ t x).2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
    IsRegCode γ (stableArcStep γ L₁ t x).2 ∧
    (stableArcStep γ L₁ t x).2 ∈ fundDomCode γ ∧
    ∃ k : ℤ,
      compCode γ L₁ (stableShiftFund γ (Real.exp (-u) * t) p.1, stableShiftFund γ (Real.exp (-u) * t) p.2) =
        compDateStepZ γ L₁ k (stableArcStep γ L₁ t x) := by
  intro u x
  obtain ⟨_, hp₁_reg, hp₁_enc, _, _⟩ := regular_of_isRegCode_label hlbl₁ hr₁
  let q := (codeToCoord L₁ p.1).1
  have hx1 : x.1 = q := rfl
  have hp1_eq : p.1 = codeHeightShift u (normCrossingCode L₁ q) := by
    rw [← hp₁_enc]; unfold normCrossingCode
    rw [codeHeightShift_coordToCode L₁]
    congr 1; unfold heightShiftCoord; exact Prod.ext rfl (by simp [u, q])
  obtain ⟨X₁, χ₁, rfl, hX₁_enc, hX₁_reg⟩ := crossing_of_isRegCode_label_2b L₁ hlbl₁ hr₁
  have hnorm_eq : normCrossingCode X₁.label q = codeHeightShift (-u) X₁.encode := by
    rw [hX₁_enc, hp1_eq]
    rcases normCrossingCode X₁.label q with ⟨b, A, a, k, z, E, Y⟩
    simp only [codeHeightShift, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have ht1_norm : IsRegCode γ (stableShiftRaw γ t (normCrossingCode X₁.label q)) := by
    have h1 := (stableShiftRaw_heightShift hX₁_reg (-u) (Real.exp (-u) * t) (by rw [hX₁_enc]; exact ht₁_raw)).1
    have htime : Real.exp (- -u) * (Real.exp (-u) * t) = t := by
      rw [neg_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [htime, ← hnorm_eq] at h1
  have h2_sh_neg := stableShiftFund_heightShift L₂ (-u) (Real.exp (-u) * t) hlbl₂ hr₂ ht₂_raw
  have htime2 : Real.exp (- -u) * (Real.exp (-u) * t) = t := by
    rw [neg_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have ht2_x : IsRegCode γ (stableShiftRaw γ t x.2) := by
    have h1 := h2_sh_neg.1
    rw [htime2] at h1
    exact h1
  have hx2_eq : x.2 = codeToFund γ (codeHeightShift (-u) p.2) := rfl
  have hx2_supp := labelCodeOf_codeToFund_heightShift_2b L₂ hlbl₂ hr₂ (-u)
  obtain ⟨X₂_x, χ₂_x, hL₂_x, hX₂x_enc, hX₂x_reg⟩ := crossing_of_isRegCode_label_2b L₂ hx2_supp.1 hx2_supp.2.1
  obtain ⟨_, hW₂x_enc, _, _⟩ := isCanonicalRecentering_of_regular_2c2b2 hX₂x_reg (by rw [hX₂x_enc]; exact ht2_x)
  have ht2x_lbl : labelCodeOf (stableShiftRaw γ t x.2) = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) := by
    rw [hx2_eq, ← hX₂x_enc, ← hW₂x_enc]; simp [LabeledCrossing.encode, labelCodeOf, hL₂_x]
  have hsupp_arc := labelCodeOf_codeToFund_heightShift_2b L₂ ht2x_lbl ht2_x
    (-((codeToCoord X₁.label (stableShiftRaw γ t (normCrossingCode X₁.label x.1))).2 -
      logNormStableVel X₁.label.scale X₁.label.schedule (codeToCoord X₁.label (stableShiftRaw γ t (normCrossingCode X₁.label x.1))).1))
  refine ⟨ht1_norm, ht2_x, hsupp_arc.1, hsupp_arc.2.1, hsupp_arc.2.2, ?_⟩
  have hnorm_reg : IsRegCode γ (normCrossingCode X₁.label q) := by
    rw [hnorm_eq, codeHeightShift_encode (-u) X₁]
    exact isRegCode_of_regular (X₁.heightShift (-u)) (isScheduleRegular_heightShift hX₁_reg (-u))
  obtain ⟨Xn, χn, hLn, hXn_enc, hXn_reg⟩ := crossing_of_isRegCode_label_2b X₁.label rfl hnorm_reg
  have h1_sh := stableShiftRaw_heightShift hXn_reg u t (by rw [hXn_enc]; exact ht1_norm)
  have hraw1_p : stableShiftRaw γ (Real.exp (-u) * t) p.1 =
      codeHeightShift u (stableShiftRaw γ t (normCrossingCode X₁.label q)) := by
    rw [hp1_eq, ← hXn_enc, h1_sh.2]
  obtain ⟨_, hWn_enc, _, _⟩ := isCanonicalRecentering_of_regular_2c2b2 hXn_reg (by rw [hXn_enc]; exact ht1_norm)
  have ht1n_lbl : labelCodeOf (stableShiftRaw γ t (normCrossingCode X₁.label q)) =
      (X₁.label.schedule.isAlternating, X₁.label.scale, X₁.label.multiplier) := by
    rw [← hXn_enc, ← hWn_enc]; simp [LabeledCrossing.encode, labelCodeOf, hLn]
  obtain ⟨_, hpn_reg, hpn_enc, _, _⟩ := regular_of_isRegCode_label ht1n_lbl ht1_norm
  let p_n := codeToCoord X₁.label (stableShiftRaw γ t (normCrossingCode X₁.label q))
  have hS1_eq : stableShiftFund γ (Real.exp (-u) * t) p.1 =
      coordToCode X₁.label (dateShiftCoord X₁.label.scale X₁.label.schedule
        (fundDomDate X₁.label (heightShiftCoord u p_n)) (heightShiftCoord u p_n)) := by
    unfold stableShiftFund
    rw [hraw1_p, ← hpn_enc, codeHeightShift_coordToCode X₁.label,
      codeToFund_coordToCode X₁.label (p := heightShiftCoord u p_n) hpn_reg]
    rfl
  have hp2_eq : p.2 = codeToFund γ (codeHeightShift u x.2) := by
    change p.2 = codeToFund γ (codeHeightShift u (codeToFund γ (codeHeightShift (-u) p.2)))
    rw [codeToFund_heightShift_comp_2b L₂ hlbl₂ hr₂ u (-u), add_neg_cancel]
    have h0 : codeHeightShift 0 p.2 = p.2 := by rcases p.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
    rw [h0]; exact (codeToFund_eq_self_of_fundDom L₂ hlbl₂ hr₂ hfd₂).symm
  have hS2_eq : stableShiftFund γ (Real.exp (-u) * t) p.2 =
      codeToFund γ (codeHeightShift u (stableShiftRaw γ t x.2)) := by
    conv_lhs => rw [hp2_eq]
    exact (stableShiftFund_heightShift L₂ u t hx2_supp.1 hx2_supp.2.1 ht2_x).2
  refine ⟨fundDomDate X₁.label (heightShiftCoord u p_n), ?_⟩
  have hS2_supp := labelCodeOf_codeToFund_heightShift_2b L₂ ht2x_lbl ht2_x u
  rw [hS1_eq, hS2_eq,
    compCode_dateShiftCoord X₁.label L₂ (fundDomDate X₁.label (heightShiftCoord u p_n))
      (p₁ := heightShiftCoord u p_n) hpn_reg hS2_supp.1 hS2_supp.2.1]
  congr 1
  unfold stableArcStep compCode compMap
  simp only [codeToCoord_coordToCode X₁.label, heightShiftCoord]
  refine Prod.ext rfl ?_
  rw [codeToFund_heightShift_comp_2b L₂ ht2x_lbl ht2_x]
  apply congrArg (codeToFund γ)
  apply congrArg (fun r => codeHeightShift r (stableShiftRaw γ t x.2))
  have hq_eq : (compCode γ X₁.label p).1 = (codeToCoord X₁.label p.1).1 := rfl
  simp only [p_n, q, x, hq_eq]; ring

end SmallParameterStandardMap.Rigidity.R11
