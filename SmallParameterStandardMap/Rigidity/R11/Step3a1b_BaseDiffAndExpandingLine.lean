module

public import SmallParameterStandardMap.Rigidity.R11.Step3a1a_DensityDiffAndLifts
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3a1b): Base Differential `L_mat`, Eq. (4), and Expanding-Line Preservation

On the countable disjoint Lipschitz graph decomposition `D : GraphDecomp C`:
1. Two-sided base orbit `orientedBaseMapZ`, cumulative speed cocycle `logC1Z`, exact `shiftDate`
   coordinates, and target-date representation of `compDateStepZ γ L₁ k x`.
2. Globally Lipschitz extension `D.liftPosExt n` of each graph piece `D.liftPos n`, Borel-measurable
   base differential matrix `D.L_mat x`, null-set transfer from `volume` to `C.σ_fin`, and a.e.
   differentiability and density points on every graph piece.
3. `GraphDecomp.baseDiff_compDateStepZ_ae`: exact Eq. (4) (`L_{F^k z} DF^k(z) = DH^m(w) L_z`) and
   target velocity transport `C.σ_fin`-a.e. for every `k : ℤ`.
4. `GraphDecomp.L_mat_preserves_expanding_line_ae`: via backward Poincaré recurrence of
   `compDateStepInv γ L₁` on finite `C.σ_fin`, `L_z` sends the source expanding line into the target
   expanding line (`det2 (matApp (D.L_mat x) E₁) E₂ = 0`) `C.σ_fin`-a.e.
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

/-! ### 1. Two-sided `orientedBaseMapZ`, `logC1Z`, and `compDateStepZ` target-date formula -/

/-- Two-sided iterate of `orientedBaseMap A d` on `(Fin d.period × RadianTorus) × Bool`. -/
def orientedBaseMapZ (A : ℝ) (d : SineSchedule) :
    ℤ → ((Fin d.period × RadianTorus) × Bool) → ((Fin d.period × RadianTorus) × Bool)
  | Int.ofNat m, q => (orientedBaseMap A d)^[m] q
  | Int.negSucc m, q => (orientedBaseMapInv A d)^[m + 1] q

/-- Cumulative forward `logC1` cocycle over `ℕ`. -/
def logC1Fwd (A : ℝ) (d : SineSchedule) : ℕ → ((Fin d.period × RadianTorus) × Bool) → ℝ
  | 0, _ => 0
  | m + 1, q => logC1 A d ((orientedBaseMap A d)^[m] q) + logC1Fwd A d m q

/-- Cumulative backward `logC1` cocycle over `ℕ` (corresponding to `-(m : ℤ)` steps). -/
def logC1Bwd (A : ℝ) (d : SineSchedule) : ℕ → ((Fin d.period × RadianTorus) × Bool) → ℝ
  | 0, _ => 0
  | m + 1, q => -logC1 A d ((orientedBaseMapInv A d)^[m + 1] q) + logC1Bwd A d m q

/-- Two-sided cumulative `logC1` cocycle `log c_k(z, o)` along `orientedBaseMapZ`. -/
def logC1Z (A : ℝ) (d : SineSchedule) : ℤ → ((Fin d.period × RadianTorus) × Bool) → ℝ
  | Int.ofNat m, q => logC1Fwd A d m q
  | Int.negSucc m, q => logC1Bwd A d (m + 1) q

private lemma scheduleRegSet_scheduleMap_3a {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) :
    scheduleMap A d z ∈ scheduleRegSet A d := by
  obtain ⟨E, Y, χ, hreg⟩ := hz
  exact ⟨_, _, χ, isScheduleRegular_scheduleMap hreg⟩

private lemma scheduleRegSet_scheduleInvMap_3a {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} (hz : z ∈ scheduleRegSet A d) :
    scheduleInvMap A d z ∈ scheduleRegSet A d := by
  obtain ⟨E, Y, χ, hreg⟩ := hz
  exact ⟨_, _, χ, isScheduleRegular_scheduleInvMap hreg⟩

lemma orientedBaseMapZ_fst (A : ℝ) (d : SineSchedule) (k : ℤ)
    (q : (Fin d.period × RadianTorus) × Bool) :
    (orientedBaseMapZ A d k q).1 = orbitAt A d q.1 k := by
  cases k with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : orientedBaseMapZ A d (Int.ofNat (m + 1)) q =
          orientedBaseMap A d (orientedBaseMapZ A d (Int.ofNat m) q) :=
        Function.iterate_succ_apply' (orientedBaseMap A d) m q
      have horb : orbitAt A d q.1 (Int.ofNat (m + 1)) =
          scheduleMap A d (orbitAt A d q.1 (Int.ofNat m)) :=
        Function.iterate_succ_apply' (scheduleMap A d) m q.1
      rw [hstep, horb, ← ih]; rfl
  | negSucc m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : (orientedBaseMapInv A d)^[m + 2] q =
          orientedBaseMapInv A d ((orientedBaseMapInv A d)^[m + 1] q) :=
        Function.iterate_succ_apply' (orientedBaseMapInv A d) (m + 1) q
      have horb : orbitAt A d q.1 (Int.negSucc (m + 1)) =
          scheduleInvMap A d (orbitAt A d q.1 (Int.negSucc m)) :=
        Function.iterate_succ_apply' (scheduleInvMap A d) (m + 1) q.1
      change ((orientedBaseMapInv A d)^[m + 2] q).1 = orbitAt A d q.1 (Int.negSucc (m + 1))
      rw [hstep, horb, ← ih]; rfl

lemma normStableVel_orientedBaseMapInv {A : ℝ} {d : SineSchedule}
    {q : (Fin d.period × RadianTorus) × Bool} (hreg : q.1 ∈ scheduleRegSet A d) :
    normStableVel A d (orientedBaseMapInv A d q) =
      Real.exp (-logC1 A d (orientedBaseMapInv A d q)) •
        matApp (scheduleInvDerivMat A d q.1) (normStableVel A d q) := by
  have hreg_inv : (orientedBaseMapInv A d q).1 ∈ scheduleRegSet A d :=
    scheduleRegSet_scheduleInvMap_3a hreg
  have hfwd := normStableVel_orientedBaseMap hreg_inv
  rw [orientedBaseMap_orientedBaseMapInv] at hfwd
  have hM : scheduleInvDerivMat A d q.1 * scheduleDerivMat A d (orientedBaseMapInv A d q).1 = 1 := by
    change (scheduleDerivMat A d (scheduleInvMap A d q.1))⁻¹ *
      scheduleDerivMat A d (scheduleInvMap A d q.1) = 1
    exact Matrix.nonsing_inv_mul _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
  have h1 := congrArg (fun v => Real.exp (-logC1 A d (orientedBaseMapInv A d q)) •
      matApp (scheduleInvDerivMat A d q.1) v) hfwd
  rw [matApp_smul, ← matApp_mul, hM, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_smul] at h1
  simpa [matApp] using h1.symm

lemma normStableVel_orientedBaseMapZ {A : ℝ} {d : SineSchedule} (k : ℤ)
    {q : (Fin d.period × RadianTorus) × Bool} (hreg : q.1 ∈ scheduleRegSet A d) :
    normStableVel A d (orientedBaseMapZ A d k q) =
      Real.exp (logC1Z A d k q) • matApp (cocycleZMat A d q.1 k) (normStableVel A d q) := by
  cases k with
  | ofNat m =>
    induction m with
    | zero => simp [orientedBaseMapZ, logC1Z, logC1Fwd, cocycleZMat, cocycleProdGen, matApp]
    | succ m ih =>
      have hreg_m : (orientedBaseMapZ A d (Int.ofNat m) q).1 ∈ scheduleRegSet A d := by
        rw [orientedBaseMapZ_fst]
        clear ih
        induction m with
        | zero => exact hreg
        | succ j ihj =>
          change (scheduleMap A d)^[j + 1] q.1 ∈ scheduleRegSet A d
          rw [Function.iterate_succ_apply']
          exact scheduleRegSet_scheduleMap_3a ihj
      have hstep : orientedBaseMapZ A d (Int.ofNat (m + 1)) q =
          orientedBaseMap A d (orientedBaseMapZ A d (Int.ofNat m) q) :=
        Function.iterate_succ_apply' (orientedBaseMap A d) m q
      rw [hstep, normStableVel_orientedBaseMap hreg_m, ih, matApp_smul, smul_smul, ← Real.exp_add,
        ← matApp_mul]
      have hfst : (orientedBaseMapZ A d (Int.ofNat m) q).1 = (scheduleMap A d)^[m] q.1 :=
        orientedBaseMapZ_fst A d (Int.ofNat m) q
      rw [hfst]
      rfl
  | negSucc m =>
    induction m with
    | zero =>
      simpa [orientedBaseMapZ, logC1Z, logC1Bwd, cocycleZMat, cocycleProdGen] using
        normStableVel_orientedBaseMapInv hreg
    | succ m ih =>
      have hreg_m : (orientedBaseMapZ A d (Int.negSucc m) q).1 ∈ scheduleRegSet A d := by
        rw [orientedBaseMapZ_fst]
        change (scheduleInvMap A d)^[m + 1] q.1 ∈ scheduleRegSet A d
        clear ih
        induction (m + 1) with
        | zero => exact hreg
        | succ j ihj =>
          rw [Function.iterate_succ_apply']
          exact scheduleRegSet_scheduleInvMap_3a ihj
      have hstep : orientedBaseMapZ A d (Int.negSucc (m + 1)) q =
          orientedBaseMapInv A d (orientedBaseMapZ A d (Int.negSucc m) q) :=
        Function.iterate_succ_apply' (orientedBaseMapInv A d) (m + 1) q
      rw [hstep, normStableVel_orientedBaseMapInv hreg_m, ih, matApp_smul, smul_smul, ← Real.exp_add,
        ← matApp_mul]
      have hfst : (orientedBaseMapZ A d (Int.negSucc m) q).1 = (scheduleInvMap A d)^[m + 1] q.1 :=
        orientedBaseMapZ_fst A d (Int.negSucc m) q
      rw [hfst]
      have hstep' : orientedBaseMapInv A d (orientedBaseMapZ A d (Int.negSucc m) q) =
          (orientedBaseMapInv A d)^[m + 2] q :=
        (Function.iterate_succ_apply' (orientedBaseMapInv A d) (m + 1) q).symm
      rw [hstep']
      rfl

lemma shiftDate_encode_fields {γ : ℝ} (X : LabeledCrossing γ) (m : ℤ) :
    (X.shiftDate m).label = X.label ∧
    (X.shiftDate m).point.1.val = (orbitAt X.label.scale X.label.schedule X.point m).1.val ∧
    (X.shiftDate m).point.2 = (orbitAt X.label.scale X.label.schedule X.point m).2 ∧
    (X.shiftDate m).E = matApp (cocycleZMat X.label.scale X.label.schedule X.point m) X.E ∧
    (X.shiftDate m).Y = matApp (cocycleZMat X.label.scale X.label.schedule X.point m) X.Y := by
  cases m with
  | ofNat k =>
    induction k with
    | zero => simp [LabeledCrossing.shiftDate, orbitAt, cocycleZMat, cocycleProdGen, matApp]
    | succ k ih =>
      have hstep : X.shiftDate (Int.ofNat (k + 1)) = (X.shiftDate (Int.ofNat k)).stepFwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepFwd k X
      rw [hstep]
      generalize hZ : X.shiftDate (Int.ofNat k) = Z at ih ⊢
      rcases Z with ⟨LZ, ptZ, EZ, YZ, hbrZ⟩
      dsimp only at ih ⊢
      rcases ih with ⟨hL, hp1, hp2, hE, hY⟩
      subst hL
      have hpt : ptZ = (scheduleMap X.label.scale X.label.schedule)^[k] X.point :=
        Prod.ext (Fin.ext hp1) hp2
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · change (scheduleMap X.label.scale X.label.schedule ptZ).1.val =
          ((scheduleMap X.label.scale X.label.schedule)^[k + 1] X.point).1.val
        rw [hpt, Function.iterate_succ_apply']
      · change (scheduleMap X.label.scale X.label.schedule ptZ).2 =
          ((scheduleMap X.label.scale X.label.schedule)^[k + 1] X.point).2
        rw [hpt, Function.iterate_succ_apply']
      · change matApp (scheduleDerivMat X.label.scale X.label.schedule ptZ) EZ = _
        rw [hpt, hE, ← matApp_mul]; rfl
      · change matApp (scheduleDerivMat X.label.scale X.label.schedule ptZ) YZ = _
        rw [hpt, hY, ← matApp_mul]; rfl
  | negSucc k =>
    induction k with
    | zero =>
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · change matApp (scheduleInvDerivMat X.label.scale X.label.schedule X.point) X.E =
          matApp (scheduleInvDerivMat X.label.scale X.label.schedule X.point * 1) X.E
        rw [mul_one]
      · change matApp (scheduleInvDerivMat X.label.scale X.label.schedule X.point) X.Y =
          matApp (scheduleInvDerivMat X.label.scale X.label.schedule X.point * 1) X.Y
        rw [mul_one]
    | succ k ih =>
      have hstep : X.shiftDate (Int.negSucc (k + 1)) = (X.shiftDate (Int.negSucc k)).stepBwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepBwd (k + 1) X
      rw [hstep]
      generalize hZ : X.shiftDate (Int.negSucc k) = Z at ih ⊢
      rcases Z with ⟨LZ, ptZ, EZ, YZ, hbrZ⟩
      dsimp only at ih ⊢
      rcases ih with ⟨hL, hp1, hp2, hE, hY⟩
      subst hL
      have hpt : ptZ = (scheduleInvMap X.label.scale X.label.schedule)^[k + 1] X.point :=
        Prod.ext (Fin.ext hp1) hp2
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · change (scheduleInvMap X.label.scale X.label.schedule ptZ).1.val =
          ((scheduleInvMap X.label.scale X.label.schedule)^[k + 2] X.point).1.val
        rw [hpt, ← Function.iterate_succ_apply' (scheduleInvMap X.label.scale X.label.schedule) (k + 1)]
      · change (scheduleInvMap X.label.scale X.label.schedule ptZ).2 =
          ((scheduleInvMap X.label.scale X.label.schedule)^[k + 2] X.point).2
        rw [hpt, ← Function.iterate_succ_apply' (scheduleInvMap X.label.scale X.label.schedule) (k + 1)]
      · change matApp (scheduleInvDerivMat X.label.scale X.label.schedule ptZ) EZ = _
        rw [hpt, hE, ← matApp_mul]; rfl
      · change matApp (scheduleInvDerivMat X.label.scale X.label.schedule ptZ) YZ = _
        rw [hpt, hY, ← matApp_mul]; rfl

lemma compDateStepZ_eq_codeToFund_heightShift {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (k : ℤ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) (hfd : x.2 ∈ fundDomCode γ) :
    compDateStepZ γ L₁ k x =
      (orientedBaseMapZ L₁.scale L₁.schedule k x.1,
        codeToFund γ (codeHeightShift (logC1Z L₁.scale L₁.schedule k x.1) x.2)) := by
  cases k with
  | ofNat m =>
    induction m with
    | zero =>
      refine Prod.ext rfl ?_
      have h0 : codeHeightShift 0 x.2 = x.2 := by
        rcases x.2 with ⟨b, A, a, j, z, E, Y⟩; simp [codeHeightShift]
      change x.2 = codeToFund γ (codeHeightShift 0 x.2)
      rw [h0, codeToFund_eq_self_of_fundDom L₂ hlbl hr hfd]
    | succ m ih =>
      have hstep : compDateStepZ γ L₁ (Int.ofNat (m + 1)) x =
          compDateStep γ L₁ (compDateStepZ γ L₁ (Int.ofNat m) x) :=
        Function.iterate_succ_apply' (compDateStep γ L₁) m x
      rw [hstep, ih]
      unfold compDateStep; dsimp only
      refine Prod.ext (Function.iterate_succ_apply' (orientedBaseMap L₁.scale L₁.schedule) m x.1).symm ?_
      rw [codeToFund_heightShift_comp_2b L₂ hlbl hr]
      rfl
  | negSucc m =>
    induction m with
    | zero =>
      change compDateStepInv γ L₁ x = _
      unfold compDateStepInv; dsimp only
      refine Prod.ext rfl ?_
      change codeToFund γ (codeHeightShift (-logC1 L₁.scale L₁.schedule (orientedBaseMapInv L₁.scale L₁.schedule x.1)) x.2) =
        codeToFund γ (codeHeightShift (-logC1 L₁.scale L₁.schedule (orientedBaseMapInv L₁.scale L₁.schedule x.1) + 0) x.2)
      rw [add_zero]
    | succ m ih =>
      have hstep : compDateStepZ γ L₁ (Int.negSucc (m + 1)) x =
          compDateStepInv γ L₁ (compDateStepZ γ L₁ (Int.negSucc m) x) :=
        Function.iterate_succ_apply' (compDateStepInv γ L₁) (m + 1) x
      rw [hstep, ih]
      unfold compDateStepInv; dsimp only
      have hfst : orientedBaseMapInv L₁.scale L₁.schedule ((orientedBaseMapInv L₁.scale L₁.schedule)^[m + 1] x.1) =
          (orientedBaseMapInv L₁.scale L₁.schedule)^[m + 2] x.1 :=
        (Function.iterate_succ_apply' (orientedBaseMapInv L₁.scale L₁.schedule) (m + 1) x.1).symm
      refine Prod.ext hfst ?_
      rw [codeToFund_heightShift_comp_2b L₂ hlbl hr]
      change codeToFund γ (codeHeightShift (-logC1 L₁.scale L₁.schedule (orientedBaseMapInv L₁.scale L₁.schedule ((orientedBaseMapInv L₁.scale L₁.schedule)^[m + 1] x.1)) + logC1Bwd L₁.scale L₁.schedule (m + 1) x.1) x.2) = _
      rw [hfst]
      rfl

/-- Target date shift and exact orbit/vector transport for `compDateStepZ γ L₁ k x`. -/
lemma exists_target_date_compDateStepZ {γ : ℝ} (L₁ L₂ : RigidityLabel γ) (k : ℤ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hlbl : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr : IsRegCode γ x.2) (hfd : x.2 ∈ fundDomCode γ) :
    ∃ (i₂ : Fin L₂.schedule.period) (m : ℤ),
      i₂.val = x.2.2.2.2.1 ∧
      (compDateStepZ γ L₁ k x).2.2.2.2.1 = (orbitAt L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) m).1.val ∧
      (compDateStepZ γ L₁ k x).2.2.2.2.2.1 = (orbitAt L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) m).2 ∧
      (compDateStepZ γ L₁ k x).2.2.2.2.2.2.1 =
        Real.exp (-logC1Z L₁.scale L₁.schedule k x.1) •
          matApp (cocycleZMat L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) m) x.2.2.2.2.2.2.1 ∧
      (compDateStepZ γ L₁ k x).2.2.2.2.2.2.2 =
        Real.exp (logC1Z L₁.scale L₁.schedule k x.1) •
          matApp (cocycleZMat L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) m) x.2.2.2.2.2.2.2 := by
  obtain ⟨X, χ, hXL, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L₂ hlbl hr
  subst hXL
  let r := logC1Z L₁.scale L₁.schedule k x.1
  let Y := X.heightShift r
  have hr_Y : IsScheduleRegular Y.label.scale Y.label.schedule Y.point Y.E Y.Y χ :=
    isScheduleRegular_heightShift hreg r
  obtain ⟨m, hm⟩ := exists_shiftDate_eq_codeToFund Y hr_Y
  have hcomp := compDateStepZ_eq_codeToFund_heightShift L₁ X.label k hlbl hr hfd
  have h2 : (compDateStepZ γ L₁ k x).2 = (Y.shiftDate m).encode := by
    rw [congrArg Prod.snd hcomp, ← hX_enc, codeHeightShift_encode, hm]
  have hsh := shiftDate_encode_fields Y m
  have hi2 : X.point.1.val = x.2.2.2.2.1 := by rw [← hX_enc]; rfl
  have hz2 : X.point.2 = x.2.2.2.2.2.1 := by rw [← hX_enc]; rfl
  have hE2 : X.E = x.2.2.2.2.2.2.1 := by rw [← hX_enc]; rfl
  have hY2 : X.Y = x.2.2.2.2.2.2.2 := by rw [← hX_enc]; rfl
  have hpt : X.point = (X.point.1, x.2.2.2.2.2.1) := Prod.ext rfl hz2
  refine ⟨X.point.1, m, hi2, ?_, ?_, ?_, ?_⟩
  · rw [h2]; change (Y.shiftDate m).point.1.val = _; rw [hsh.2.1]; dsimp [Y, LabeledCrossing.heightShift]; rw [hpt]
  · rw [h2]; change (Y.shiftDate m).point.2 = _; rw [hsh.2.2.1]; dsimp [Y, LabeledCrossing.heightShift]; rw [hpt]
  · rw [h2]; change (Y.shiftDate m).E = _; rw [hsh.2.2.2.1]; dsimp [Y, LabeledCrossing.heightShift]
    rw [hpt, hE2, matApp_smul]
  · rw [h2]; change (Y.shiftDate m).Y = _; rw [hsh.2.2.2.2]; dsimp [Y, LabeledCrossing.heightShift]
    rw [hpt, hY2, matApp_smul]

/-! ### 2. Globally Lipschitz extension `liftPosExt` and Borel base differential `L_mat` -/

namespace GraphDecomp

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} (D : GraphDecomp C)

/-- Lifted base projection `E_base n ⊆ ℝ × ℝ` of the `n`-th compact piece `(D.P n).K`. -/
def E_base (n : ℕ) : Set (ℝ × ℝ) := (D.P n).z₁ '' (D.P n).K

lemma isCompact_E_base (n : ℕ) : IsCompact (D.E_base n) :=
  (D.P n).K_compact.image_of_continuousOn (D.P n).z₁_cont

lemma measurableSet_E_base (n : ℕ) : MeasurableSet (D.E_base n) :=
  (D.isCompact_E_base n).isClosed.measurableSet

lemma z₁_injOn_P_K (n : ℕ) {x x' : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ (D.P n).K) (hx' : x' ∈ (D.P n).K) (hz : (D.P n).z₁ x = (D.P n).z₁ x') : x = x' := by
  have hm := (D.P n).mem_spec x hx
  have hm' := (D.P n).mem_spec x' hx'
  have hfst : x.1 = x'.1 := by
    refine Prod.ext (Prod.ext (hm.1.trans hm'.1.symm) ?_) (hm.2.1.trans hm'.2.1.symm)
    rw [← hm.2.2.2.2.1, ← hm'.2.2.2.2.1, hz]
  exact Prod.ext hfst (by rw [← D.Θ_eq n x hx, ← D.Θ_eq n x' hx', hfst])

/-- Raw lifted target position map `z₁ x ↦ z₂ x` on `D.E_base n`. -/
def liftPos (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if h : z ∈ D.E_base n then (D.P n).z₂ (Classical.choose h) else (0, 0)

lemma liftPos_eq (n : ℕ) {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ (D.P n).K) : D.liftPos n ((D.P n).z₁ x) = (D.P n).z₂ x := by
  have hmem : (D.P n).z₁ x ∈ D.E_base n := ⟨x, hx, rfl⟩
  simp only [liftPos, hmem, ↓reduceDIte]
  have hchoose := Classical.choose_spec hmem
  exact congrArg (D.P n).z₂ (D.z₁_injOn_P_K n hchoose.1 hx hchoose.2)

/-- `ℝ≥0` Lipschitz constant `2 * C_lip n` for `D.liftPos n` in the `max` norm on `ℝ × ℝ`. -/
def liftPosLipConst (n : ℕ) : ℝ≥0 :=
  ⟨2 * D.C_lip n, mul_nonneg (by norm_num) (D.hClip_nn n)⟩

lemma lipschitzOnWith_liftPos (n : ℕ) :
    LipschitzOnWith (D.liftPosLipConst n) (D.liftPos n) (D.E_base n) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  rw [D.liftPos_eq n hx, D.liftPos_eq n hx', dist_eq_norm, dist_eq_norm]
  have hlip := (D.hP_lip n x' hx' x hx).1
  have h1 : ‖(D.P n).z₂ x - (D.P n).z₂ x'‖ ≤ norm2 ((D.P n).z₂ x - (D.P n).z₂ x') := norm_le_norm2 _
  have h2 : norm2 ((D.P n).z₂ x - (D.P n).z₂ x') ≤ projJetDist (D.P n) x' x := by
    unfold projJetDist
    linarith [norm2_nonneg_r11 (x.2.2.2.2.2.2.2 - x'.2.2.2.2.2.2.2),
      norm2_nonneg_r11 ((2 : ℝ) • ((D.P n).w2₂_0 x + (D.P n).b₁ x • x.2.2.2.2.2.2.2) -
        (2 : ℝ) • ((D.P n).w2₂_0 x' + (D.P n).b₁ x' • x'.2.2.2.2.2.2.2))]
  have h3 : norm2 ((D.P n).z₁ x - (D.P n).z₁ x') ≤ 2 * ‖(D.P n).z₁ x - (D.P n).z₁ x'‖ :=
    norm2_le_two_mul_norm _
  have hC := D.hClip_nn n
  change ‖(D.P n).z₂ x - (D.P n).z₂ x'‖ ≤ (2 * D.C_lip n) * ‖(D.P n).z₁ x - (D.P n).z₁ x'‖
  calc ‖(D.P n).z₂ x - (D.P n).z₂ x'‖ ≤ projJetDist (D.P n) x' x := h1.trans h2
    _ ≤ D.C_lip n * norm2 ((D.P n).z₁ x - (D.P n).z₁ x') := hlip
    _ ≤ D.C_lip n * (2 * ‖(D.P n).z₁ x - (D.P n).z₁ x'‖) := mul_le_mul_of_nonneg_left h3 hC
    _ = 2 * D.C_lip n * ‖(D.P n).z₁ x - (D.P n).z₁ x'‖ := by ring

lemma exists_liftPosExt (n : ℕ) :
    ∃ g : (ℝ × ℝ) → (ℝ × ℝ),
      LipschitzWith (D.liftPosLipConst n) g ∧
      EqOn (D.liftPos n) g (D.E_base n) := by
  have hlip := D.lipschitzOnWith_liftPos n
  have h1 : LipschitzOnWith (D.liftPosLipConst n) (fun z => (D.liftPos n z).1) (D.E_base n) := by
    rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
    intro x hx y hy
    exact (le_max_left _ _).trans (hlip x hx y hy)
  have h2 : LipschitzOnWith (D.liftPosLipConst n) (fun z => (D.liftPos n z).2) (D.E_base n) := by
    rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
    intro x hx y hy
    exact (le_max_right _ _).trans (hlip x hx y hy)
  obtain ⟨g₁, hg₁_lip, hg₁_eq⟩ := h1.extend_real
  obtain ⟨g₂, hg₂_lip, hg₂_eq⟩ := h2.extend_real
  refine ⟨fun z => (g₁ z, g₂ z), ?_, fun z hz => Prod.ext (hg₁_eq hz) (hg₂_eq hz)⟩
  rw [lipschitzWith_iff_dist_le_mul] at hg₁_lip hg₂_lip ⊢
  intro x y
  exact max_le (hg₁_lip x y) (hg₂_lip x y)

/-- Globally Lipschitz extension of `D.liftPos n` from `D.E_base n` to `ℝ × ℝ`. -/
def liftPosExt (n : ℕ) : (ℝ × ℝ) → (ℝ × ℝ) := (D.exists_liftPosExt n).choose

lemma lipschitzWith_liftPosExt (n : ℕ) :
    LipschitzWith (D.liftPosLipConst n) (D.liftPosExt n) :=
  (D.exists_liftPosExt n).choose_spec.1

lemma liftPosExt_eq (n : ℕ) {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ (D.P n).K) : D.liftPosExt n ((D.P n).z₁ x) = (D.P n).z₂ x := by
  unfold liftPosExt
  rw [← (D.exists_liftPosExt n).choose_spec.2 ⟨x, hx, rfl⟩, D.liftPos_eq n hx]

/-- Borel-measurable `2 × 2` matrix of `fderiv ℝ (D.liftPosExt n)`. -/
def baseDiffMat (n : ℕ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  clmToMat (fderiv ℝ (D.liftPosExt n) z)

lemma measurable_baseDiffMat_entry (n : ℕ) (i j : Fin 2) :
    Measurable (fun z : ℝ × ℝ => D.baseDiffMat n z i j) := by
  have hm1 : Measurable (fun z : ℝ × ℝ => fderiv ℝ (D.liftPosExt n) z (1, 0)) :=
    measurable_fderiv_apply_const ℝ (D.liftPosExt n) (1, 0)
  have hm2 : Measurable (fun z : ℝ × ℝ => fderiv ℝ (D.liftPosExt n) z (0, 1)) :=
    measurable_fderiv_apply_const ℝ (D.liftPosExt n) (0, 1)
  fin_cases i <;> fin_cases j
  · exact measurable_fst.comp hm1
  · exact measurable_fst.comp hm2
  · exact measurable_snd.comp hm1
  · exact measurable_snd.comp hm2

/-- Measurable lifted coordinate `z₁` on `(D.P n).K` (extended by `(0, 0)` outside). -/
def z₁_piece (n : ℕ) (x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) : ℝ × ℝ :=
  if x ∈ (D.P n).K then (D.P n).z₁ x else (0, 0)

lemma measurable_z₁_piece (n : ℕ) : Measurable (D.z₁_piece n) := by
  have : PolishSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    polishSpace_compSpace L₁.schedule
  have : BorelSpace (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) := by
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    have : SecondCountableTopology RadianCircle := inferInstance
    have : BorelSpace RadianCircle := inferInstance
    have : BorelSpace RadianTorus := inferInstance
    have : BorelSpace (Fin L₁.schedule.period × RadianTorus) := inferInstance
    have : BorelSpace ((Fin L₁.schedule.period × RadianTorus) × Bool) := inferInstance
    have : BorelSpace ((ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : BorelSpace (RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : BorelSpace (ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : BorelSpace (ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : BorelSpace (ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)) := inferInstance
    have : BorelSpace CrossingCode := inferInstance
    exact inferInstance
  have hKm : MeasurableSet (D.P n).K := D.measurableSet_P_K n
  refine measurable_of_isClosed fun B hB => ?_
  have hpre_sub : MeasurableSet ((D.P n).K ∩ (D.P n).z₁ ⁻¹' B) := by
    have hcl_sub : IsClosed { y : (D.P n).K | (D.P n).z₁ y.1 ∈ B } :=
      hB.preimage (continuousOn_iff_continuous_domRestrict.mp (D.P n).z₁_cont)
    have : CompactSpace (D.P n).K := isCompact_iff_compactSpace.mp (D.P n).K_compact
    have hcomp_img : IsCompact (((↑) : (D.P n).K →
        (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)) ''
          { y : (D.P n).K | (D.P n).z₁ y.1 ∈ B }) :=
      hcl_sub.isCompact.image continuous_subtypeVal
    have himg : ((↑) : (D.P n).K →
        (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode)) ''
          { y : (D.P n).K | (D.P n).z₁ y.1 ∈ B } =
        (D.P n).K ∩ (D.P n).z₁ ⁻¹' B := by
      ext y; simp only [mem_image, mem_preimage, mem_inter_iff, mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, hyK, hyB, heq⟩ => by subst heq; exact ⟨hyK, hyB⟩,
        fun ⟨hyK, hyB⟩ => ⟨y, hyK, hyB, rfl⟩⟩
    rw [← himg]
    exact hcomp_img.isClosed.measurableSet
  have hsplit : D.z₁_piece n ⁻¹' B =
      ((D.P n).K ∩ (D.P n).z₁ ⁻¹' B) ∪ ((D.P n).Kᶜ ∩ if (0, 0) ∈ B then univ else ∅) := by
    ext x; by_cases hx : x ∈ (D.P n).K
    · simp [z₁_piece, hx]
    · simp only [mem_preimage, z₁_piece, hx, ↓reduceIte, mem_union, mem_inter_iff,
        mem_compl_iff, false_and, false_or]
      by_cases h0 : ((0 : ℝ), (0 : ℝ)) ∈ B <;> simp [h0]
  rw [hsplit]
  refine hpre_sub.union (hKm.compl.inter ?_)
  split_ifs <;> simp

/-- Combined Borel-measurable base differential matrix `L_z` on compensated space. -/
def L_mat (x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∑' n : ℕ, if x ∈ D.G n then D.baseDiffMat n (D.z₁_piece n x) i j else 0

lemma L_mat_eq_on_G {n : ℕ} {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    (hx : x ∈ D.G n) : D.L_mat x = D.baseDiffMat n ((D.P n).z₁ x) := by
  have hxK : x ∈ (D.P n).K := by rw [D.G_eq_diff n] at hx; exact hx.1
  ext i j
  simp only [L_mat, Matrix.of_apply]
  rw [tsum_eq_single n]
  · simp only [hx, ↓reduceIte, z₁_piece, hxK]
  · intro m hmn
    have hnot : x ∉ D.G m := fun hxm => Set.disjoint_left.mp (D.G_pairwiseDisjoint hmn) hxm hx
    simp only [hnot, ↓reduceIte]

lemma measurable_L_mat_entry (i j : Fin 2) :
    Measurable (fun x => D.L_mat x i j) := by
  let S_N : ℕ → (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) → ℝ :=
    fun N x => ∑ n ∈ Finset.range N, if x ∈ D.G n then D.baseDiffMat n (D.z₁_piece n x) i j else 0
  have hm_S : ∀ N, Measurable (S_N N) := fun N =>
    Finset.measurable_sum _ fun n _ =>
      Measurable.ite (D.measurableSet_G n)
        ((D.measurable_baseDiffMat_entry n i j).comp (D.measurable_z₁_piece n)) measurable_const
  refine measurable_of_tendsto_metrizable hm_S (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases hex : ∃ n, x ∈ D.G n
  · obtain ⟨n₀, hn₀⟩ := hex
    have hval : D.L_mat x i j = D.baseDiffMat n₀ (D.z₁_piece n₀ x) i j := by
      have hxK : x ∈ (D.P n₀).K := by rw [D.G_eq_diff n₀] at hn₀; exact hn₀.1
      rw [D.L_mat_eq_on_G hn₀]; simp [z₁_piece, hxK]
    refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN => ?_
    rw [hval]
    dsimp only [S_N]
    rw [Finset.sum_eq_single n₀]
    · simp [hn₀]
    · intro m _ hmn
      have hnot : x ∉ D.G m := fun hxm => Set.disjoint_left.mp (D.G_pairwiseDisjoint hmn) hxm hn₀
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · push Not at hex
    have hval : D.L_mat x i j = 0 := by simp [L_mat, hex]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => ?_
    rw [hval]; simp [S_N, hex]

/-- Null-set transfer from `volume` on `ℝ × ℝ` to `C.σ_fin` on piece `D.G n`. -/
lemma σ_fin_null_of_z₁_mem_null (n : ℕ) {N : Set (ℝ × ℝ)}
    (hN : (volume : Measure (ℝ × ℝ)) N = 0) :
    C.σ_fin { x | x ∈ D.G n ∧ (D.P n).z₁ x ∈ N } = 0 := by
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  let T : Set RadianTorus := radianLiftProj '' N'
  have hTm : MeasurableSet T := by
    have heq : T = ⋃ k : ℤ × ℤ,
        (fun w : RadianTorus => torusCanonLift w + (k.1 * (2 * Real.pi), k.2 * (2 * Real.pi))) ⁻¹' N' := by
      ext w; simp only [T, mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨z, hzN', rfl⟩
        have hproj : radianLiftProj z = radianLiftProj (torusCanonLift (radianLiftProj z)) :=
          (radianLiftProj_torusCanonLift _).symm
        obtain ⟨k₁, k₂, hk⟩ := (radianLiftProj_eq_iff _ _).mp hproj
        refine ⟨(k₁, k₂), ?_⟩
        convert hzN' using 1
        conv_rhs => rw [hk]
        ext <;> simp
      · rintro ⟨⟨k₁, k₂⟩, hwN'⟩
        refine ⟨torusCanonLift w + (k₁ * (2 * Real.pi), k₂ * (2 * Real.pi)), hwN', ?_⟩
        have hproj : radianLiftProj (torusCanonLift w + (k₁ * (2 * Real.pi), k₂ * (2 * Real.pi))) =
            radianLiftProj (torusCanonLift w) :=
          (radianLiftProj_eq_iff _ _).mpr ⟨k₁, k₂, by ext <;> simp⟩
        rw [hproj, radianLiftProj_torusCanonLift]
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      ((measurable_torusCanonLift.add measurable_const) hN'm)
  have hT_null : radianArea T = 0 := radianArea_image_eq_zero_of_volume_zero hN'0 hTm
  let Q_null : Set ((Fin L₁.schedule.period × RadianTorus) × Bool) :=
    { q | q.1.2 ∈ T }
  have hQ_null : orientedArea L₁.schedule Q_null = 0 := by
    have hsub : Q_null = ((univ : Set (Fin L₁.schedule.period)) ×ˢ T) ×ˢ (univ : Set Bool) := by
      ext ⟨⟨i, w⟩, b⟩; simp [Q_null]
    rw [hsub, orientedArea, scheduleArea, Measure.prod_prod, Measure.prod_prod, hT_null, mul_zero, zero_mul]
  have hfst_null : C.σ_fin.fst Q_null = 0 := σ_fin_fst_ac_orientedArea (C := C) hQ_null
  have hpre_null : C.σ_fin (Prod.fst ⁻¹' Q_null) = 0 := by
    obtain ⟨U, hQU, hUm, hU0⟩ := exists_measurable_superset_of_null hfst_null
    refine measure_mono_null (preimage_mono hQU) ?_
    rwa [← Measure.map_apply measurable_fst hUm]
  refine measure_mono_null (fun x ⟨hxG, hxz⟩ => ?_) hpre_null
  have hxK : x ∈ (D.P n).K := by rw [D.G_eq_diff n] at hxG; exact hxG.1
  have hproj := ((D.P n).mem_spec x hxK).2.2.2.2.1
  exact ⟨(D.P n).z₁ x, hNN' hxz, hproj⟩

lemma hasFDerivAt_liftPosExt_ae (n : ℕ) :
    ∀ᵐ x ∂C.σ_fin, x ∈ D.G n →
      HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat x)) ((D.P n).z₁ x) := by
  have hrad : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ (D.liftPosExt n) z :=
    (D.lipschitzWith_liftPosExt n).ae_differentiableAt
  have hnull : (volume : Measure (ℝ × ℝ)) { z | ¬ DifferentiableAt ℝ (D.liftPosExt n) z } = 0 :=
    ae_iff.mp hrad
  have hσ := D.σ_fin_null_of_z₁_mem_null n hnull
  filter_upwards [compl_mem_ae_iff.mpr hσ] with x hx hxG
  have hdiff : DifferentiableAt ℝ (D.liftPosExt n) ((D.P n).z₁ x) := by
    by_contra hnot; exact hx ⟨hxG, hnot⟩
  rw [D.L_mat_eq_on_G hxG, baseDiffMat, matToCLM_clmToMat]
  exact hdiff.hasFDerivAt

lemma isDensityPoint_ae_on_G (n : ℕ) (A : Set (ℝ × ℝ)) :
    ∀ᵐ x ∂C.σ_fin, x ∈ D.G n → (D.P n).z₁ x ∈ A → IsDensityPoint A ((D.P n).z₁ x) := by
  obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_isDensityPoint A))
  rw [Measure.restrict_apply hSm] at hS0
  have hnull : (volume : Measure (ℝ × ℝ)) { z | z ∈ A ∧ ¬ IsDensityPoint A z } = 0 :=
    measure_mono_null (s := { z | z ∈ A ∧ ¬ IsDensityPoint A z }) (t := S ∩ A)
      (fun z ⟨hzA, hnot⟩ => ⟨hsub hnot, hzA⟩) hS0
  have hσ := D.σ_fin_null_of_z₁_mem_null n hnull
  filter_upwards [compl_mem_ae_iff.mpr hσ] with x hx hxG hzA
  by_contra hnot; exact hx ⟨hxG, hzA, hnot⟩

/-! ### 3. Differentiation of Eq. (4) along `compDateStepZ` -/

/-- Eq. (4): for every `k : ℤ` and `C.σ_fin`-a.e. `x`, the target date shift `m` satisfies both
the velocity transport identity and `L_{F^k z} DF^k(z) = DH^m(w) L_z`. -/
lemma baseDiff_compDateStepZ_ae (k : ℤ) :
    ∀ᵐ x ∂C.σ_fin,
      ∃ (i₂ : Fin L₂.schedule.period) (m : ℤ),
        i₂.val = x.2.2.2.2.1 ∧
        (compDateStepZ γ L₁ k x).2.2.2.2.2.2.2 =
          Real.exp (logC1Z L₁.scale L₁.schedule k x.1) •
            matApp (cocycleZMat L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) m) x.2.2.2.2.2.2.2 ∧
        D.L_mat (compDateStepZ γ L₁ k x) * cocycleZMat L₁.scale L₁.schedule x.1.1 k =
          cocycleZMat L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) m * D.L_mat x := by
  have hinv_k : C.σ_fin.map (compDateStepZ γ L₁ k) = C.σ_fin := σ_fin_inv_compDateStepZ C k
  have hmp_k : MeasurePreserving (compDateStepZ γ L₁ k) C.σ_fin C.σ_fin :=
    ⟨measurable_compDateStepZ γ L₁ k, hinv_k⟩
  have hcov : ∀ᵐ x ∂C.σ_fin, x ∈ ⋃ n : ℕ, D.G n := ae_iff.mpr D.iUnion_G_compl_null
  have hcov_k : ∀ᵐ x ∂C.σ_fin, compDateStepZ γ L₁ k x ∈ ⋃ n : ℕ, D.G n :=
    hmp_k.quasiMeasurePreserving.ae hcov
  have hdiff_all : ∀ᵐ x ∂C.σ_fin, ∀ n : ℕ, x ∈ D.G n →
      HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat x)) ((D.P n).z₁ x) :=
    ae_all_iff.mpr D.hasFDerivAt_liftPosExt_ae
  have hdiff_k : ∀ᵐ x ∂C.σ_fin, ∀ n : ℕ, compDateStepZ γ L₁ k x ∈ D.G n →
      HasFDerivAt (D.liftPosExt n) (matToCLM (D.L_mat (compDateStepZ γ L₁ k x)))
        ((D.P n).z₁ (compDateStepZ γ L₁ k x)) :=
    hmp_k.quasiMeasurePreserving.ae hdiff_all
  -- Agreement sets indexed by countable tuple `(n₁, n₂, m, l₁, l₂)`
  let Agr (n₁ n₂ : ℕ) (m : ℤ) (l₁ l₂ : ℤ × ℤ) : Set (ℝ × ℝ) :=
    { z | ∃ x ∈ D.G n₁, (D.P n₁).z₁ x = z ∧ compDateStepZ γ L₁ k x ∈ D.G n₂ ∧
        (D.P n₂).z₁ (compDateStepZ γ L₁ k x) =
          scheduleLiftZ L₁.scale L₁.schedule (D.P n₁).i₁ k z +
            (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi)) ∧
        (D.P n₂).z₂ (compDateStepZ γ L₁ k x) =
          scheduleLiftZ L₂.scale L₂.schedule (D.P n₁).i₂ m ((D.P n₁).z₂ x) +
            (l₂.1 * (2 * Real.pi), l₂.2 * (2 * Real.pi)) }
  have hdens_all : ∀ᵐ x ∂C.σ_fin,
      ∀ (n₁ n₂ : ℕ) (m : ℤ) (l₁ l₂ : ℤ × ℤ),
        x ∈ D.G n₁ → (D.P n₁).z₁ x ∈ Agr n₁ n₂ m l₁ l₂ →
          IsDensityPoint (Agr n₁ n₂ m l₁ l₂) ((D.P n₁).z₁ x) := by
    refine ae_all_iff.mpr fun n₁ => ae_all_iff.mpr fun n₂ => ae_all_iff.mpr fun m =>
      ae_all_iff.mpr fun l₁ => ae_all_iff.mpr fun l₂ => ?_
    exact D.isDensityPoint_ae_on_G n₁ (Agr n₁ n₂ m l₁ l₂)
  filter_upwards [C.supp_ae, hcov, hcov_k, hdiff_all, hdiff_k, hdens_all] with
      x hx_supp hxcov hxk_cov hdiff hdiffk hdens
  obtain ⟨n₁, hxn₁⟩ := mem_iUnion.mp hxcov
  obtain ⟨n₂, hxn₂⟩ := mem_iUnion.mp hxk_cov
  have hxK₁ : x ∈ (D.P n₁).K := by rw [D.G_eq_diff n₁] at hxn₁; exact hxn₁.1
  have hxK₂ : compDateStepZ γ L₁ k x ∈ (D.P n₂).K := by rw [D.G_eq_diff n₂] at hxn₂; exact hxn₂.1
  have hm₁ := (D.P n₁).mem_spec x hxK₁
  have hm₂ := (D.P n₂).mem_spec (compDateStepZ γ L₁ k x) hxK₂
  obtain ⟨i₂, m, hi2_val, _, hw_eq, _, hY_eq⟩ :=
    exists_target_date_compDateStepZ L₁ L₂ k hx_supp.2.1 hx_supp.2.2.1 hx_supp.2.2.2
  have hi2_eq : i₂ = (D.P n₁).i₂ := Fin.ext (hi2_val.trans hm₁.2.2.2.1)
  subst hi2_eq
  refine ⟨(D.P n₁).i₂, m, hi2_val, hY_eq, ?_⟩
  let z₁ := (D.P n₁).z₁ x
  let z₂ := (D.P n₁).z₂ x
  have hproj₁ : radianLiftProj ((D.P n₂).z₁ (compDateStepZ γ L₁ k x)) =
      radianLiftProj (scheduleLiftZ L₁.scale L₁.schedule (D.P n₁).i₁ k z₁) := by
    have h1 := scheduleLiftStepZ_proj L₁.scale L₁.schedule (D.P n₁).i₁ k z₁
    have h2 : (compDateStepZ γ L₁ k x).1.1 = orbitAt L₁.scale L₁.schedule x.1.1 k := by
      have hc := compDateStepZ_eq_codeToFund_heightShift L₁ L₂ k hx_supp.2.1 hx_supp.2.2.1 hx_supp.2.2.2
      rw [congrArg Prod.fst hc, orientedBaseMapZ_fst]
    have hx1 : x.1.1 = ((D.P n₁).i₁, radianLiftProj z₁) :=
      Prod.ext hm₁.1 hm₁.2.2.2.2.1.symm
    rw [hm₂.2.2.2.2.1, show (compDateStepZ γ L₁ k x).1.1.2 = (orbitAt L₁.scale L₁.schedule x.1.1 k).2 from
      congrArg Prod.snd h2, hx1, ← congrArg Prod.snd h1]
  have hproj₂ : radianLiftProj ((D.P n₂).z₂ (compDateStepZ γ L₁ k x)) =
      radianLiftProj (scheduleLiftZ L₂.scale L₂.schedule (D.P n₁).i₂ m z₂) := by
    have h1 := scheduleLiftStepZ_proj L₂.scale L₂.schedule (D.P n₁).i₂ m z₂
    rw [hm₂.2.2.2.2.2.1, hw_eq, ← hm₁.2.2.2.2.2.1, ← congrArg Prod.snd h1]
  obtain ⟨k1a, k1b, hl1⟩ := (radianLiftProj_eq_iff _ _).mp hproj₁
  obtain ⟨k2a, k2b, hl2⟩ := (radianLiftProj_eq_iff _ _).mp hproj₂
  let l₁ : ℤ × ℤ := (k1a, k1b)
  let l₂ : ℤ × ℤ := (k2a, k2b)
  have hl1' : (D.P n₂).z₁ (compDateStepZ γ L₁ k x) =
      scheduleLiftZ L₁.scale L₁.schedule (D.P n₁).i₁ k z₁ +
        (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi)) := by
    ext <;> simp [l₁, hl1]
  have hl2' : (D.P n₂).z₂ (compDateStepZ γ L₁ k x) =
      scheduleLiftZ L₂.scale L₂.schedule (D.P n₁).i₂ m z₂ +
        (l₂.1 * (2 * Real.pi), l₂.2 * (2 * Real.pi)) := by
    ext <;> simp [l₂, hl2]
  have hz_mem : z₁ ∈ Agr n₁ n₂ m l₁ l₂ := ⟨x, hxn₁, rfl, hxn₂, hl1', hl2'⟩
  have hdens_z : IsDensityPoint (Agr n₁ n₂ m l₁ l₂) z₁ := hdens n₁ n₂ m l₁ l₂ hxn₁ hz_mem
  let Φ₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun z =>
    scheduleLiftZ L₁.scale L₁.schedule (D.P n₁).i₁ k z + (l₁.1 * (2 * Real.pi), l₁.2 * (2 * Real.pi))
  let Φ₂ : (ℝ × ℝ) → (ℝ × ℝ) := fun w =>
    scheduleLiftZ L₂.scale L₂.schedule (D.P n₁).i₂ m w + (l₂.1 * (2 * Real.pi), l₂.2 * (2 * Real.pi))
  have hf_eq : EqOn (D.liftPosExt n₂ ∘ Φ₁) (Φ₂ ∘ D.liftPosExt n₁) (Agr n₁ n₂ m l₁ l₂) := by
    rintro z ⟨y, hyn₁, rfl, hyn₂, hy1, hy2⟩
    have hyK₁ : y ∈ (D.P n₁).K := by rw [D.G_eq_diff n₁] at hyn₁; exact hyn₁.1
    have hyK₂ : compDateStepZ γ L₁ k y ∈ (D.P n₂).K := by rw [D.G_eq_diff n₂] at hyn₂; exact hyn₂.1
    simp only [Function.comp_apply, Φ₁, Φ₂]
    rw [← hy1, D.liftPosExt_eq n₂ hyK₂, hy2, D.liftPosExt_eq n₁ hyK₁]
  have hΦ₁_fd : HasFDerivAt Φ₁ (matToCLM (cocycleZMat L₁.scale L₁.schedule x.1.1 k)) z₁ := by
    have h1 := (hasFDerivAt_scheduleLiftZ L₁.scale L₁.schedule (D.P n₁).i₁ k z₁).add_const
      ((l₁.1 : ℝ) * (2 * Real.pi), (l₁.2 : ℝ) * (2 * Real.pi))
    have hx1 : ((D.P n₁).i₁, radianLiftProj z₁) = x.1.1 := Prod.ext hm₁.1.symm hm₁.2.2.2.2.1
    rwa [hx1] at h1
  have hΦ₂_fd : HasFDerivAt Φ₂
      (matToCLM (cocycleZMat L₂.scale L₂.schedule ((D.P n₁).i₂, x.2.2.2.2.2.1) m)) z₂ := by
    have h1 := (hasFDerivAt_scheduleLiftZ L₂.scale L₂.schedule (D.P n₁).i₂ m z₂).add_const
      ((l₂.1 : ℝ) * (2 * Real.pi), (l₂.2 : ℝ) * (2 * Real.pi))
    rwa [hm₁.2.2.2.2.2.1] at h1
  have hf_fd : HasFDerivAt (D.liftPosExt n₂ ∘ Φ₁)
      ((matToCLM (D.L_mat (compDateStepZ γ L₁ k x))).comp
        (matToCLM (cocycleZMat L₁.scale L₁.schedule x.1.1 k))) z₁ := by
    have h2 := hdiffk n₂ hxn₂
    rw [hl1'] at h2
    exact h2.comp z₁ hΦ₁_fd
  have hg_fd : HasFDerivAt (Φ₂ ∘ D.liftPosExt n₁)
      ((matToCLM (cocycleZMat L₂.scale L₂.schedule ((D.P n₁).i₂, x.2.2.2.2.2.1) m)).comp
        (matToCLM (D.L_mat x))) z₁ := by
    have h1 := hdiff n₁ hxn₁
    have hz2_eq : D.liftPosExt n₁ z₁ = z₂ := D.liftPosExt_eq n₁ hxK₁
    rw [← hz2_eq] at hΦ₂_fd
    exact hΦ₂_fd.comp z₁ h1
  have hclm_eq := fderivWithin_eq_of_eqOn_density
    (hf_fd.hasFDerivWithinAt (s := Agr n₁ n₂ m l₁ l₂))
    (hg_fd.hasFDerivWithinAt (s := Agr n₁ n₂ m l₁ l₂))
    (by simpa only [inter_self] using hf_eq)
    ⟨hz_mem, hz_mem⟩
    (by simpa only [inter_self] using hdens_z)
  have hmat := congrArg clmToMat hclm_eq
  simpa only [clmToMat_comp, clmToMat_matToCLM] using hmat

/-! ### 4. Backward recurrence and preservation of the expanding line -/

private lemma tendsto_norm2_cocycle_bwd_Y {A : ℝ} {d : SineSchedule}
    {p : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d p E Y χ) :
    Tendsto (fun n : ℕ =>
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) Y))
      atTop atTop := by
  have hpos := hreg.1
  have hlim := hreg.2.2.2.2.2
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hev := hlim.eventually (lt_mem_nhds (half_lt_self hpos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (2 * max 1 B / χ))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hN₂)) hn2
  have hlog : χ / 2 * n <
      Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) Y)) :=
    (lt_div_iff₀ hn_pos).mp (hN₁ n hn1)
  have hB_le : max 1 B < χ / 2 * n := by
    have hgt : 2 * max 1 B / χ < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN₂) hn2
    have := (div_lt_iff₀ hpos).mp hgt
    linarith
  have hlog_pos : max 1 B <
      Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) Y)) :=
    lt_trans hB_le hlog
  have hval_pos : 0 < norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) Y) := by
    by_contra h0
    have heq : norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) Y) = 0 :=
      le_antisymm (not_lt.mp h0) (Real.sqrt_nonneg _)
    rw [heq, Real.log_zero] at hlog_pos
    linarith [le_max_left (1 : ℝ) B]
  calc B ≤ max 1 B := le_max_right 1 B
    _ ≤ max 1 B + 1 := by linarith
    _ ≤ Real.exp (max 1 B) := le_of_lt (Real.add_one_lt_exp (by linarith [le_max_left (1 : ℝ) B]))
    _ ≤ Real.exp (Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) Y))) :=
      Real.exp_le_exp.mpr hlog_pos.le
    _ = norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) Y) :=
      Real.exp_log hval_pos

private lemma tendsto_norm2_cocycle_bwd_E {A : ℝ} {d : SineSchedule}
    {p : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d p E Y χ) :
    Tendsto (fun n : ℕ =>
      norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) E))
      atTop (𝓝 0) := by
  have hpos := hreg.1
  have hlim := hreg.2.2.2.2.1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := hlim.eventually (gt_mem_nhds (show -χ < -(χ / 2) by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (2 * |Real.log ε| / χ + 1))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hN₂)) hn2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm2_nonneg_r11 _)]
  by_cases h0 : norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) E) = 0
  · rwa [h0]
  · have hv_pos : 0 < norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) E) :=
      lt_of_le_of_ne (norm2_nonneg_r11 _) (Ne.symm h0)
    have hlog := (div_lt_iff₀ hn_pos).mp (hN₁ n hn1)
    have hlt_log : Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) p n) E)) <
        Real.log ε := by
      have hgt : 2 * |Real.log ε| / χ + 1 < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN₂) hn2
      have h1 : 2 * |Real.log ε| < χ * n := by
        have := (div_lt_iff₀ hpos).mp (show 2 * |Real.log ε| / χ < n by linarith)
        linarith
      linarith [neg_abs_le (Real.log ε)]
    rw [← Real.exp_log hv_pos, ← Real.exp_log hε]
    exact Real.exp_lt_exp.mpr hlt_log

private lemma bddAbove_norm2_cocycle_fwd_Y {A : ℝ} {d : SineSchedule}
    {p : Fin d.period × RadianTorus} {E Y : ℝ × ℝ} {χ : ℝ}
    (hreg : IsScheduleRegular A d p E Y χ) :
    ∃ B : ℝ, ∀ m : ℕ,
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m) Y) ≤ B := by
  have hpos := hreg.1
  have hev := hreg.2.2.2.1.eventually (gt_mem_nhds (show -χ < -(χ / 2) by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let S : Finset ℕ := Finset.range (N + 1)
  let B₀ : ℝ := S.sup' (by simp [S]) (fun m =>
    norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m) Y))
  refine ⟨max 1 B₀, fun m => ?_⟩
  by_cases hm : m ≤ N
  · exact (Finset.le_sup' (f := fun j =>
      norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p j) Y))
      (Finset.mem_range.mpr (by omega))).trans (le_max_right 1 B₀)
  · have hmN : N ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlog := (div_lt_iff₀ hm_pos).mp (hN m hmN)
    have hneg : Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m) Y)) < 0 := by
      nlinarith
    by_cases h0 : norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m) Y) = 0
    · rw [h0]; exact le_trans zero_le_one (le_max_left 1 B₀)
    · have hv_pos : 0 < norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m) Y) :=
        lt_of_le_of_ne (norm2_nonneg_r11 _) (Ne.symm h0)
      have hle1 : norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p m) Y) ≤ 1 := by
        rw [← Real.exp_log hv_pos, ← Real.exp_zero]; exact Real.exp_le_exp.mpr hneg.le
      exact hle1.trans (le_max_left 1 B₀)

private lemma norm2_matApp_le_of_entry_bound {M : Matrix (Fin 2) (Fin 2) ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hM : ∀ i j, |M i j| ≤ R) (v : ℝ × ℝ) :
    norm2 (matApp M v) ≤ 2 * R * norm2 v := by
  have hcs1 : (M 0 0 * v.1 + M 0 1 * v.2) ^ 2 ≤ 2 * R ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
    have h00 : M 0 0 ^ 2 ≤ R ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact hM 0 0)
    have h01 : M 0 1 ^ 2 ≤ R ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact hM 0 1)
    have hcs : (M 0 0 * v.1 + M 0 1 * v.2) ^ 2 ≤ (M 0 0 ^ 2 + M 0 1 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
      nlinarith [sq_nonneg (M 0 0 * v.2 - M 0 1 * v.1)]
    have hv_nn : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
    nlinarith
  have hcs2 : (M 1 0 * v.1 + M 1 1 * v.2) ^ 2 ≤ 2 * R ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
    have h10 : M 1 0 ^ 2 ≤ R ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact hM 1 0)
    have h11 : M 1 1 ^ 2 ≤ R ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact hM 1 1)
    have hcs : (M 1 0 * v.1 + M 1 1 * v.2) ^ 2 ≤ (M 1 0 ^ 2 + M 1 1 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
      nlinarith [sq_nonneg (M 1 0 * v.2 - M 1 1 * v.1)]
    have hv_nn : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
    nlinarith
  have hsum : normSq2 (matApp M v) ≤ (2 * R) ^ 2 * normSq2 v := by
    unfold normSq2 matApp; dsimp only; linarith
  unfold norm2
  calc Real.sqrt (normSq2 (matApp M v))
      ≤ Real.sqrt ((2 * R) ^ 2 * normSq2 v) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((2 * R) ^ 2) * Real.sqrt (normSq2 v) := Real.sqrt_mul (by positivity) _
    _ = 2 * R * Real.sqrt (normSq2 v) := by rw [Real.sqrt_sq (by positivity)]

/-- `D.L_mat x` sends the source expanding vector `normExpandVel` into the target expanding line
(`det2 (matApp (D.L_mat x) E₁) E₂ = 0`) `C.σ_fin`-a.e. -/
lemma L_mat_preserves_expanding_line_ae :
    ∀ᵐ x ∂C.σ_fin,
      det2 (matApp (D.L_mat x) (normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1))
        x.2.2.2.2.2.2.1 = 0 := by
  have : IsFiniteMeasure C.σ_fin := C.σ_fin_finite
  have hcons : Conservative (compDateStepInv γ L₁) C.σ_fin :=
    (MeasurePreserving.mk (measurable_compDateStepInv γ L₁) (σ_fin_inv_compDateStepInv C)).conservative
  -- Bounded measurable sets `B N` exhausting `C.σ_fin`
  let B (N : ℕ) : Set (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :=
    { x | (∀ i j : Fin 2, |D.L_mat x i j| ≤ (N : ℝ)) ∧
          (1 / ((N : ℝ) + 1) ≤ norm2 x.2.2.2.2.2.2.2) ∧
          (norm2 x.2.2.2.2.2.2.2 ≤ (N : ℝ) + 1) }
  have hB_meas : ∀ N : ℕ, MeasurableSet (B N) := fun N => by
    have hmL : MeasurableSet { x | ∀ i j : Fin 2, |D.L_mat x i j| ≤ (N : ℝ) } := by
      have heq : { x | ∀ i j : Fin 2, |D.L_mat x i j| ≤ (N : ℝ) } =
          ⋂ i : Fin 2, ⋂ j : Fin 2, (fun x => |D.L_mat x i j|) ⁻¹' Iic (N : ℝ) := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        (continuous_abs.measurable.comp (D.measurable_L_mat_entry i j)) measurableSet_Iic
    have hmY : Measurable (fun x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode =>
        norm2 x.2.2.2.2.2.2.2) :=
      (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    exact hmL.inter ((hmY measurableSet_Ici).inter (hmY measurableSet_Iic))
  have hrec_all : ∀ᵐ x ∂C.σ_fin, ∀ N : ℕ, x ∈ B N →
      ∃ᶠ n : ℕ in atTop, (compDateStepInv γ L₁)^[n] x ∈ B N :=
    ae_all_iff.mpr fun N => hcons.ae_mem_imp_frequently_image_mem (hB_meas N).nullMeasurableSet
  have heq4_all : ∀ᵐ x ∂C.σ_fin, ∀ k : ℤ,
      ∃ (i₂ : Fin L₂.schedule.period) (m : ℤ),
        i₂.val = x.2.2.2.2.1 ∧
        (compDateStepZ γ L₁ k x).2.2.2.2.2.2.2 =
          Real.exp (logC1Z L₁.scale L₁.schedule k x.1) •
            matApp (cocycleZMat L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) m) x.2.2.2.2.2.2.2 ∧
        D.L_mat (compDateStepZ γ L₁ k x) * cocycleZMat L₁.scale L₁.schedule x.1.1 k =
          cocycleZMat L₂.scale L₂.schedule (i₂, x.2.2.2.2.2.1) m * D.L_mat x :=
    ae_all_iff.mpr D.baseDiff_compDateStepZ_ae
  filter_upwards [C.supp_ae, hrec_all, heq4_all] with x hx_supp hrec heq4
  -- Source regularity for `(E₁, Y₁)`
  let E₁ := normExpandVel L₁.scale L₁.schedule L₁.multiplier x.1
  let Y₁ := normStableVel L₁.scale L₁.schedule x.1
  obtain ⟨E₁_0, Y₁_0, χ₁_0, hreg₁_0⟩ := hx_supp.1
  have hsel₁ := scheduleSel_spec_of_regular hreg₁_0
  obtain ⟨_, hreg₁_sel, _⟩ := hsel₁.2.2.2.2.2.2 L₁.multiplier L₁.multiplier_ne_zero
  have hreg₁ : IsScheduleRegular L₁.scale L₁.schedule x.1.1 E₁ Y₁
      (scheduleChiSel L₁.scale L₁.schedule x.1.1) := by
    let p₁ : CrossingCoord L₁.schedule := (x.1, logNormStableVel L₁.scale L₁.schedule x.1)
    have hE₁ : E₁ = (orientSign x.1.2 * Real.exp (-p₁.2)) •
        scheduleESel L₁.scale L₁.schedule L₁.multiplier x.1.1 := coordE_eq_smul_scheduleESel p₁
    have hY₁ : Y₁ = (orientSign x.1.2 * Real.exp p₁.2) •
        scheduleYSel L₁.scale L₁.schedule x.1.1 := by
      unfold Y₁ normStableVel coordY; dsimp only [p₁]
    -- Use `isScheduleRegular_heightShift` + sign flip directly via scaling of `hreg₁_sel`
    have hsE_ne : orientSign x.1.2 * Real.exp (-p₁.2) ≠ 0 :=
      mul_ne_zero (by cases x.1.2 <;> simp [orientSign]) (Real.exp_ne_zero _)
    have hsY_ne : orientSign x.1.2 * Real.exp p₁.2 ≠ 0 :=
      mul_ne_zero (by cases x.1.2 <;> simp [orientSign]) (Real.exp_ne_zero _)
    have hscale : ∀ (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) (s μ : ℝ),
        s ≠ 0 → (∀ n, (f n).det = 1) → v ≠ 0 →
        Tendsto (fun n : ℕ => Real.log (norm2 (matApp (f n) v)) / n) atTop (𝓝 μ) →
        Tendsto (fun n : ℕ => Real.log (norm2 (matApp (f n) (s • v))) / n) atTop (𝓝 μ) := by
      intro f v s μ hs hdet hv hlim
      have hconst : Tendsto (fun n : ℕ => Real.log |s| / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsum := hconst.add hlim
      rw [zero_add] at hsum
      refine hsum.congr' (Eventually.of_forall fun n => ?_)
      have hfv_ne : matApp (f n) v ≠ 0 := fun h0 => by
        have hM := det2_matApp (f n) v (1, 0)
        have hM2 := det2_matApp (f n) v (0, 1)
        rw [h0, hdet n, one_mul, show det2 (0 : ℝ × ℝ) _ = 0 by simp [det2]] at hM hM2
        simp only [det2, mul_zero, mul_one, zero_sub, sub_zero] at hM hM2
        exact hv (Prod.ext (by change v.1 = 0; linarith) (by change v.2 = 0; linarith))
      have hpos : 0 < norm2 (matApp (f n) v) := by
        unfold norm2; apply Real.sqrt_pos.mpr; unfold normSq2
        by_contra hle; push Not at hle
        have h1 : (matApp (f n) v).1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (matApp (f n) v).1, sq_nonneg (matApp (f n) v).2])
        have h2 : (matApp (f n) v).2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (matApp (f n) v).1, sq_nonneg (matApp (f n) v).2])
        exact hfv_ne (Prod.ext h1 h2)
      dsimp only
      rw [matApp_smul, norm2_smul, Real.log_mul (abs_ne_zero.mpr hs) hpos.ne', add_div]
    have hdet_fwd : ∀ n : ℕ, (cocycleProdGen (scheduleMap L₁.scale L₁.schedule)
        (scheduleDerivMat L₁.scale L₁.schedule) x.1.1 n).det = 1 := fun n => by
      induction n with
      | zero => simp [cocycleProdGen]
      | succ n ih => simp [cocycleProdGen, Matrix.det_mul, ih, scheduleDerivMat_det]
    have hdet_bwd : ∀ n : ℕ, (cocycleProdGen (scheduleInvMap L₁.scale L₁.schedule)
        (scheduleInvDerivMat L₁.scale L₁.schedule) x.1.1 n).det = 1 := fun n => by
      induction n with
      | zero => simp [cocycleProdGen]
      | succ n ih =>
        simp only [cocycleProdGen, Matrix.det_mul, ih, mul_one]
        unfold scheduleInvDerivMat; rw [Matrix.det_nonsing_inv, scheduleDerivMat_det, Ring.inverse_one]
    have hE0_ne : scheduleESel L₁.scale L₁.schedule L₁.multiplier x.1.1 ≠ 0 := fun h0 => by
      have := hreg₁_sel.2.1; rw [h0] at this; simp [det2] at this
    have hY0_ne : scheduleYSel L₁.scale L₁.schedule x.1.1 ≠ 0 := fun h0 => by
      have := hreg₁_sel.2.1; rw [h0] at this; simp [det2] at this
    rw [hE₁, hY₁]
    refine ⟨hreg₁_sel.1, ?_,
      hscale _ _ _ _ hsE_ne hdet_fwd hE0_ne hreg₁_sel.2.2.1,
      hscale _ _ _ _ hsY_ne hdet_fwd hY0_ne hreg₁_sel.2.2.2.1,
      hscale _ _ _ _ hsE_ne hdet_bwd hE0_ne hreg₁_sel.2.2.2.2.1,
      hscale _ _ _ _ hsY_ne hdet_bwd hY0_ne hreg₁_sel.2.2.2.2.2⟩
    have hdet : det2 ((orientSign x.1.2 * Real.exp (-p₁.2)) • scheduleESel L₁.scale L₁.schedule L₁.multiplier x.1.1)
        ((orientSign x.1.2 * Real.exp p₁.2) • scheduleYSel L₁.scale L₁.schedule x.1.1) =
        (orientSign x.1.2 * Real.exp (-p₁.2)) * (orientSign x.1.2 * Real.exp p₁.2) *
          det2 (scheduleESel L₁.scale L₁.schedule L₁.multiplier x.1.1) (scheduleYSel L₁.scale L₁.schedule x.1.1) := by
      unfold det2; simp; ring
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hsE_ne hsY_ne) hreg₁_sel.2.1
  -- Target regularity for `(E₂, Y₂)`
  obtain ⟨X₂, χ₂, hX₂L, hX₂_enc, hreg₂_X⟩ := crossing_of_isRegCode_label_2b L₂ hx_supp.2.1 hx_supp.2.2.1
  subst hX₂L
  let i₂ : Fin X₂.label.schedule.period := X₂.point.1
  let E₂ := x.2.2.2.2.2.2.1
  let Y₂ := x.2.2.2.2.2.2.2
  have hpt₂ : X₂.point = (i₂, x.2.2.2.2.2.1) := Prod.ext rfl (by rw [← hX₂_enc]; rfl)
  have hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule (i₂, x.2.2.2.2.2.1) E₂ Y₂ χ₂ := by
    have hE₂ : X₂.E = E₂ := by change X₂.E = x.2.2.2.2.2.2.1; rw [← hX₂_enc]; rfl
    have hY₂ : X₂.Y = Y₂ := by change X₂.Y = x.2.2.2.2.2.2.2; rw [← hX₂_enc]; rfl
    rwa [hpt₂, hE₂, hY₂] at hreg₂_X
  have hY₂_pos : 0 < norm2 Y₂ := by
    by_contra h0
    have h0' : norm2 Y₂ = 0 := le_antisymm (not_lt.mp h0) (norm2_nonneg_r11 _)
    have hY0 : Y₂ = 0 := by
      unfold norm2 normSq2 at h0'; have hsq := Real.sqrt_eq_zero'.mp h0'
      exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg Y₂.1, sq_nonneg Y₂.2]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg Y₂.1, sq_nonneg Y₂.2]))
    have := hreg₂.2.1; rw [hY0] at this; simp [det2] at this
  -- Choose `N : ℕ` so that `x ∈ B N`
  let M_L := max (max |D.L_mat x 0 0| |D.L_mat x 0 1|) (max |D.L_mat x 1 0| |D.L_mat x 1 1|)
  obtain ⟨N, hN⟩ := exists_nat_gt (max M_L (max (norm2 Y₂) (norm2 Y₂)⁻¹))
  have hxBN : x ∈ B N := by
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have hle : |D.L_mat x i j| ≤ M_L := by
        fin_cases i <;> fin_cases j
        · exact (le_max_left _ _).trans (le_max_left _ _)
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      exact hle.trans ((le_max_left _ _).trans hN.le)
    · have hinv : (norm2 Y₂)⁻¹ ≤ (N : ℝ) + 1 :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans hN.le)).trans (by linarith)
      rw [one_div]
      exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1) hY₂_pos).mpr hinv
    · exact ((le_max_left _ _).trans ((le_max_right _ _).trans hN.le)).trans (by linarith)
  have hfreq := hrec N hxBN
  -- Expand `L_mat x E₁ = α • E₂ + β • Y₂` in the basis `{E₂, Y₂}`
  let v := matApp (D.L_mat x) E₁
  let d₂ := det2 E₂ Y₂
  have hd₂_ne : d₂ ≠ 0 := hreg₂.2.1
  let α_c := det2 v Y₂ / d₂
  let β_c := det2 E₂ v / d₂
  have hv_decomp : v = α_c • E₂ + β_c • Y₂ := by
    ext
    · change v.1 = (det2 v Y₂ / d₂) * E₂.1 + (det2 E₂ v / d₂) * Y₂.1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd₂_ne]; dsimp only [d₂]; unfold det2; ring
    · change v.2 = (det2 v Y₂ / d₂) * E₂.2 + (det2 E₂ v / d₂) * Y₂.2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd₂_ne]; dsimp only [d₂]; unfold det2; ring
  -- Show `β_c = 0` by contradiction using backward recurrence along `B N`
  suffices hβ : β_c = 0 by
    have hdet0 : det2 E₂ v = 0 := by
      have := mul_eq_zero_of_left hβ d₂
      rwa [div_mul_cancel₀ _ hd₂_ne] at this
    unfold det2 at hdet0 ⊢; linarith
  by_contra hβ_ne
  have hβ_pos : 0 < |β_c| := abs_pos.mpr hβ_ne
  obtain ⟨B_fwd, hB_fwd⟩ := bddAbove_norm2_cocycle_fwd_Y hreg₂
  have hE1_lim := tendsto_norm2_cocycle_bwd_E hreg₁
  have hY1_lim := tendsto_norm2_cocycle_bwd_Y hreg₁
  have hE2_lim := tendsto_norm2_cocycle_bwd_E hreg₂
  have hY2_lim := tendsto_norm2_cocycle_bwd_Y hreg₂
  -- Pick threshold `M_0` for `m ≤ -M_0` so `|α_c| * ‖DH^m E₂‖ ≤ 1` and `|β_c| * ‖DH^m Y₂‖ ≥ 3`
  have hM1 : ∃ K₁ : ℕ, ∀ j ≥ K₁,
      |α_c| * norm2 (matApp (cocycleProdGen (scheduleInvMap X₂.label.scale X₂.label.schedule)
        (scheduleInvDerivMat X₂.label.scale X₂.label.schedule) (i₂, x.2.2.2.2.2.1) j) E₂) ≤ 1 := by
    have hlim := (tendsto_const_nhds (x := |α_c|)).mul hE2_lim
    rw [mul_zero] at hlim
    have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K₁, hK₁⟩ := hev
    exact ⟨K₁, fun j hj => (hK₁ j hj).le⟩
  have hM2 : ∃ K₂ : ℕ, ∀ j ≥ K₂,
      3 ≤ |β_c| * norm2 (matApp (cocycleProdGen (scheduleInvMap X₂.label.scale X₂.label.schedule)
        (scheduleInvDerivMat X₂.label.scale X₂.label.schedule) (i₂, x.2.2.2.2.2.1) j) Y₂) := by
    have hev := (Filter.tendsto_atTop_atTop.mp hY2_lim) (3 / |β_c|)
    obtain ⟨K₂, hK₂⟩ := hev
    exact ⟨K₂, fun j hj => by have := hK₂ j hj; rwa [div_le_iff₀' hβ_pos] at this⟩
  obtain ⟨K₁, hK₁⟩ := hM1
  obtain ⟨K₂, hK₂⟩ := hM2
  let K₀ := max K₁ K₂
  -- Uniform bound on `norm2 (DH^{-j} Y₂)` for `0 ≤ j ≤ K₀`
  let B_fin : ℝ := (Finset.range (K₀ + 1)).sup' (by simp) (fun j =>
    norm2 (matApp (cocycleProdGen (scheduleInvMap X₂.label.scale X₂.label.schedule)
      (scheduleInvDerivMat X₂.label.scale X₂.label.schedule) (i₂, x.2.2.2.2.2.1) j) Y₂))
  let B_all := max B_fwd B_fin + 1
  -- Pick `n_0 ≥ 1` so for all `n ≥ n_0`:
  -- (a) `2 * N * norm2 (DF^{-n} E₁) ≤ 1`,
  -- (b) `(1 / (N + 1)) * (norm2 (DF^{-n} Y₁) / √2) > B_all`
  have hN1 : ∃ n₁ : ℕ, ∀ n ≥ n₁,
      2 * (N : ℝ) * norm2 (matApp (cocycleProdGen (scheduleInvMap L₁.scale L₁.schedule)
        (scheduleInvDerivMat L₁.scale L₁.schedule) x.1.1 n) E₁) ≤ 1 := by
    have hlim := (tendsto_const_nhds (x := 2 * (N : ℝ))).mul hE1_lim
    rw [mul_zero] at hlim
    have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨n₁, hn₁⟩ := hev
    exact ⟨n₁, fun n hn => (hn₁ n hn).le⟩
  have hN2 : ∃ n₂ : ℕ, ∀ n ≥ n₂,
      Real.sqrt 2 * ((N : ℝ) + 1) * B_all <
        norm2 (matApp (cocycleProdGen (scheduleInvMap L₁.scale L₁.schedule)
          (scheduleInvDerivMat L₁.scale L₁.schedule) x.1.1 n) Y₁) := by
    have hev := (Filter.tendsto_atTop_atTop.mp hY1_lim) (Real.sqrt 2 * ((N : ℝ) + 1) * B_all + 1)
    obtain ⟨n₂, hn₂⟩ := hev
    exact ⟨n₂, fun n hn => by linarith [hn₂ n hn]⟩
  obtain ⟨n₁, hn₁⟩ := hN1
  obtain ⟨n₂, hn₂⟩ := hN2
  -- Extract a recurrent `n ≥ max 1 (max n₁ n₂)`
  obtain ⟨n, hn_ge, hxn_B⟩ := Filter.frequently_atTop.mp hfreq (max 1 (max n₁ n₂))
  have hn_pos : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_ge1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge)
  have hn_ge2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)
  -- Express `k = -(n : ℤ) = Int.negSucc (n - 1)`
  let n' := n - 1
  have hn_eq : n = n' + 1 := by omega
  let k : ℤ := Int.negSucc n'
  have hxn_eq : compDateStepZ γ L₁ k x = (compDateStepInv γ L₁)^[n] x := by
    change (compDateStepInv γ L₁)^[n' + 1] x = _; rw [← hn_eq]
  obtain ⟨i₂', m, hi2'_val, hY_trans, hL_trans⟩ := heq4 k
  have hi2'_eq : i₂' = i₂ := Fin.ext (hi2'_val.trans (by rw [← hX₂_enc]; rfl))
  subst hi2'_eq
  -- Upper bound on `exp (logC1Z k x.1)` from `normStableVel`
  have hY1_trans := normStableVel_orientedBaseMapZ k hx_supp.1
  have hY1_norm_le : norm2 (normStableVel L₁.scale L₁.schedule (orientedBaseMapZ L₁.scale L₁.schedule k x.1)) ≤
      Real.sqrt 2 := (norm2_normStableVel_bounds L₁.scale L₁.schedule _).2
  rw [hY1_trans, norm2_smul, abs_of_pos (Real.exp_pos _)] at hY1_norm_le
  have hcoc_eq : cocycleZMat L₁.scale L₁.schedule x.1.1 k =
      cocycleProdGen (scheduleInvMap L₁.scale L₁.schedule) (scheduleInvDerivMat L₁.scale L₁.schedule) x.1.1 n := by
    change cocycleProdGen _ _ _ (n' + 1) = _; rw [← hn_eq]
  rw [hcoc_eq] at hY1_norm_le
  -- Lower bound on `norm2 (DH^m Y₂)` from `x_n ∈ B N`
  have hY2_lower : B_all < norm2 (matApp (cocycleZMat X₂.label.scale X₂.label.schedule (i₂, x.2.2.2.2.2.1) m) Y₂) := by
    have hxn_Y : 1 / ((N : ℝ) + 1) ≤ norm2 (compDateStepZ γ L₁ k x).2.2.2.2.2.2.2 := by
      rw [hxn_eq]; exact hxn_B.2.1
    rw [hY_trans, norm2_smul, abs_of_pos (Real.exp_pos _)] at hxn_Y
    have hexp_pos : 0 < Real.exp (logC1Z L₁.scale L₁.schedule k x.1) := Real.exp_pos _
    have hY1_gt := hn₂ n hn_ge2
    have hB_pos : 0 < B_all := by
      have h0 : 0 ≤ norm2 (matApp (cocycleProdGen (scheduleMap X₂.label.scale X₂.label.schedule)
          (scheduleDerivMat X₂.label.scale X₂.label.schedule) (i₂, x.2.2.2.2.2.1) 0) Y₂) := norm2_nonneg_r11 _
      have h1 : 0 ≤ B_fwd := h0.trans (hB_fwd 0)
      linarith [le_max_left B_fwd B_fin]
    have h1 : Real.exp (logC1Z L₁.scale L₁.schedule k x.1) *
        (Real.sqrt 2 * ((N : ℝ) + 1) * B_all) < Real.sqrt 2 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hY1_gt hexp_pos) hY1_norm_le
    have h2 : Real.exp (logC1Z L₁.scale L₁.schedule k x.1) * B_all < 1 / ((N : ℝ) + 1) := by
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hNpos : 0 < (N : ℝ) + 1 := by positivity
      rw [lt_div_iff₀ hNpos]
      nlinarith
    have h3 : Real.exp (logC1Z L₁.scale L₁.schedule k x.1) * B_all <
        Real.exp (logC1Z L₁.scale L₁.schedule k x.1) *
          norm2 (matApp (cocycleZMat X₂.label.scale X₂.label.schedule (i₂, x.2.2.2.2.2.1) m) Y₂) :=
      lt_of_lt_of_le h2 hxn_Y
    exact lt_of_mul_lt_mul_left h3 hexp_pos.le
  -- Consequently `m = Int.negSucc j'` with `j := j' + 1 ≥ K₀`
  have hm_neg : ∃ j : ℕ, K₀ ≤ j ∧
      cocycleZMat X₂.label.scale X₂.label.schedule (i₂, x.2.2.2.2.2.1) m =
        cocycleProdGen (scheduleInvMap X₂.label.scale X₂.label.schedule)
          (scheduleInvDerivMat X₂.label.scale X₂.label.schedule) (i₂, x.2.2.2.2.2.1) j := by
    cases m with
    | ofNat m₀ =>
      exfalso
      have hle := hB_fwd m₀
      change norm2 (matApp (cocycleProdGen _ _ _ m₀) Y₂) ≤ B_fwd at hle
      change B_all < norm2 (matApp (cocycleProdGen _ _ _ m₀) Y₂) at hY2_lower
      linarith [le_max_left B_fwd B_fin]
    | negSucc j' =>
      refine ⟨j' + 1, ?_, rfl⟩
      by_contra hlt
      push Not at hlt
      have hle : norm2 (matApp (cocycleProdGen (scheduleInvMap X₂.label.scale X₂.label.schedule)
          (scheduleInvDerivMat X₂.label.scale X₂.label.schedule) (i₂, x.2.2.2.2.2.1) (j' + 1)) Y₂) ≤ B_fin :=
        Finset.le_sup' (f := fun j =>
          norm2 (matApp (cocycleProdGen (scheduleInvMap X₂.label.scale X₂.label.schedule)
            (scheduleInvDerivMat X₂.label.scale X₂.label.schedule) (i₂, x.2.2.2.2.2.1) j) Y₂))
          (Finset.mem_range.mpr (by omega))
      change B_all < norm2 (matApp (cocycleProdGen _ _ _ (j' + 1)) Y₂) at hY2_lower
      linarith [le_max_right B_fwd B_fin]
  obtain ⟨j, hj_ge, hj_coc⟩ := hm_neg
  -- Now compare LHS and RHS of Eq. (4) applied to `E₁`
  have hEq4_E1 := congrArg (fun M => matApp M E₁) hL_trans
  rw [matApp_mul, matApp_mul] at hEq4_E1
  have hlhs_le : norm2 (matApp (D.L_mat (compDateStepZ γ L₁ k x))
      (matApp (cocycleZMat L₁.scale L₁.schedule x.1.1 k) E₁)) ≤ 1 := by
    rw [hcoc_eq]
    calc norm2 (matApp (D.L_mat (compDateStepZ γ L₁ k x))
            (matApp (cocycleProdGen (scheduleInvMap L₁.scale L₁.schedule)
              (scheduleInvDerivMat L₁.scale L₁.schedule) x.1.1 n) E₁))
        ≤ 2 * (N : ℝ) * norm2 (matApp (cocycleProdGen (scheduleInvMap L₁.scale L₁.schedule)
            (scheduleInvDerivMat L₁.scale L₁.schedule) x.1.1 n) E₁) :=
          norm2_matApp_le_of_entry_bound (Nat.cast_nonneg N) (by rw [hxn_eq]; exact hxn_B.1) _
      _ ≤ 1 := hn₁ n hn_ge1
  have hrhs_ge : 2 ≤ norm2 (matApp (cocycleZMat X₂.label.scale X₂.label.schedule (i₂, x.2.2.2.2.2.1) m) v) := by
    rw [hj_coc, hv_decomp, matApp_add, matApp_smul, matApp_smul]
    set uE := matApp (cocycleProdGen (scheduleInvMap X₂.label.scale X₂.label.schedule)
      (scheduleInvDerivMat X₂.label.scale X₂.label.schedule) (i₂, x.2.2.2.2.2.1) j) E₂
    set uY := matApp (cocycleProdGen (scheduleInvMap X₂.label.scale X₂.label.schedule)
      (scheduleInvDerivMat X₂.label.scale X₂.label.schedule) (i₂, x.2.2.2.2.2.1) j) Y₂
    have htri : norm2 (β_c • uY) ≤ norm2 (α_c • uE + β_c • uY) + norm2 (-(α_c • uE)) := by
      have heq : β_c • uY = (α_c • uE + β_c • uY) + -(α_c • uE) := by ext <;> simp
      conv_lhs => rw [heq]
      exact norm2_add_le _ _
    have hneg : norm2 (-(α_c • uE)) = |α_c| * norm2 uE := by
      have : norm2 (-(α_c • uE)) = norm2 (α_c • uE) := by
        unfold norm2 normSq2; simp
      rw [this, norm2_smul]
    rw [norm2_smul, hneg] at htri
    have h1 := hK₁ j (le_trans (le_max_left _ _) hj_ge)
    have h2 := hK₂ j (le_trans (le_max_right _ _) hj_ge)
    linarith
  have heq_norm : norm2 (matApp (D.L_mat (compDateStepZ γ L₁ k x))
      (matApp (cocycleZMat L₁.scale L₁.schedule x.1.1 k) E₁)) =
      norm2 (matApp (cocycleZMat X₂.label.scale X₂.label.schedule (i₂, x.2.2.2.2.2.1) m) v) :=
    congrArg norm2 hEq4_E1
  linarith

end GraphDecomp

end SmallParameterStandardMap.Rigidity.R11
