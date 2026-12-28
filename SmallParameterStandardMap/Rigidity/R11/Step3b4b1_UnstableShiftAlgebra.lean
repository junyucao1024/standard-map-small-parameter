/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Step3b4a1_PERecoveryAndBoundary

@[expose] public section

/-!
# R11 Stage 3b4b1: Exact Algebra of `unstableShiftRaw`, `unstableShiftFund`, and `unstableArcStep`

Mirrors `Step2c2b2_StableShiftAlgebra.lean` for the reverse-time unstable motion `R_t`:
1. Conjugation identities for `revCrossing` / `revCrossingCode` with `codeHeightShift` and `shiftDate`.
2. `unstableShiftRaw_shiftDate`, `unstableShiftRaw_heightShift` (with reciprocal time rescaling
   `Real.exp r * t`!), `unstableShiftFund_neg_cancel`, and `unstableShiftFund_heightShift`.
3. `unstableArcStep γ L₁ t x`: the compensated simultaneous unstable-arc transport map, with
   `measurable_unstableArcStep`, `unstableArcStep_compDateStep`, and
   `compCode_unstableShiftFund_eq_compDateStepZ_unstableArcStep`.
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

/-! ### 1. Reversal Conjugation with `codeHeightShift` and `shiftDate` -/

lemma revCrossingCode_codeHeightShift (r : ℝ) (c : CrossingCode) :
    revCrossingCode (codeHeightShift r c) = codeHeightShift (-r) (revCrossingCode c) := by
  rcases c with ⟨b, A, a, k, pt, E, Y⟩
  simp only [revCrossingCode, codeHeightShift, neg_neg]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))))
  · ext <;> simp [swap2, smul_eq_mul]
  · ext <;> simp [swap2, smul_eq_mul]

lemma labelCodeOf_unstableShiftRaw (γ t : ℝ) (c : CrossingCode) :
    labelCodeOf (unstableShiftRaw γ t c) = labelCodeOf c := by
  rcases c with ⟨b, A, a, k, pt, E, Y⟩
  cases b <;> simp [unstableShiftRaw, revCrossingCode, stableShiftRaw, stableShiftRawAt, labelCodeOf, SineSchedule.isAlternating]

lemma labelCodeOf_stableShiftRaw (γ t : ℝ) (c : CrossingCode) :
    labelCodeOf (stableShiftRaw γ t c) = labelCodeOf c := by
  rcases c with ⟨b, A, a, k, pt, E, Y⟩
  cases b <;> simp [stableShiftRaw, stableShiftRawAt, labelCodeOf, SineSchedule.isAlternating]

lemma revCrossing_heightShift {γ : ℝ} (X : LabeledCrossing γ) (r : ℝ) :
    revCrossing (X.heightShift r) = (revCrossing X).heightShift (-r) := by
  rcases X with ⟨L, pt, E, Y, hbr⟩
  simp only [revCrossing, LabeledCrossing.heightShift, neg_neg, LabeledCrossing.mk.injEq, true_and]
  exact ⟨HEq.rfl, by ext <;> simp [swap2, smul_eq_mul], by ext <;> simp [swap2, smul_eq_mul]⟩

lemma revCrossing_stepFwd {γ : ℝ} (X : LabeledCrossing γ) :
    revCrossing X.stepFwd = (revCrossing X).stepBwd := by
  rcases X with ⟨L, pt, E, Y, hbr⟩
  unfold revCrossing LabeledCrossing.stepFwd LabeledCrossing.stepBwd
  dsimp only
  have hpt : scheduleRev L.schedule (scheduleMap L.scale L.schedule pt) =
      scheduleInvMap L.scale L.schedule (scheduleRev L.schedule pt) :=
    scheduleRev_scheduleMap L.scale L.schedule pt
  have hM : swap2Mat * scheduleDerivMat L.scale L.schedule pt =
      scheduleInvDerivMat L.scale L.schedule (scheduleRev L.schedule pt) * swap2Mat := by
    have h1 := scheduleInvDerivMat_scheduleRev L.scale L.schedule pt
    rw [← h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, swap2Mat_mul_self, one_mul]
  have hvec : ∀ v : ℝ × ℝ, swap2 (matApp (scheduleDerivMat L.scale L.schedule pt) v) =
      matApp (scheduleInvDerivMat L.scale L.schedule (scheduleRev L.schedule pt)) (swap2 v) := fun v => by
    rw [← matApp_swap2Mat, ← matApp_mul, hM, matApp_mul, matApp_swap2Mat]
  simp only [LabeledCrossing.mk.injEq, true_and]
  exact ⟨heq_of_eq hpt, hvec Y, hvec E⟩

lemma revCrossing_stepBwd {γ : ℝ} (X : LabeledCrossing γ) :
    revCrossing X.stepBwd = (revCrossing X).stepFwd := by
  rcases X with ⟨L, pt, E, Y, hbr⟩
  unfold revCrossing LabeledCrossing.stepFwd LabeledCrossing.stepBwd
  dsimp only
  have hpt : scheduleRev L.schedule (scheduleInvMap L.scale L.schedule pt) =
      scheduleMap L.scale L.schedule (scheduleRev L.schedule pt) :=
    scheduleRev_scheduleInvMap L.scale L.schedule pt
  have hM : swap2Mat * scheduleInvDerivMat L.scale L.schedule pt =
      scheduleDerivMat L.scale L.schedule (scheduleRev L.schedule pt) * swap2Mat := by
    have h1 := scheduleDerivMat_scheduleRev L.scale L.schedule pt
    rw [← h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, swap2Mat_mul_self, one_mul]
  have hvec : ∀ v : ℝ × ℝ, swap2 (matApp (scheduleInvDerivMat L.scale L.schedule pt) v) =
      matApp (scheduleDerivMat L.scale L.schedule (scheduleRev L.schedule pt)) (swap2 v) := fun v => by
    rw [← matApp_swap2Mat, ← matApp_mul, hM, matApp_mul, matApp_swap2Mat]
  simp only [LabeledCrossing.mk.injEq, true_and]
  exact ⟨heq_of_eq hpt, hvec Y, hvec E⟩

lemma revCrossing_shiftDate {γ : ℝ} (X : LabeledCrossing γ) (n : ℤ) :
    revCrossing (X.shiftDate n) = (revCrossing X).shiftDate (-n) := by
  have hf : ∀ m : ℕ, revCrossing (LabeledCrossing.stepFwd^[m] X) =
      LabeledCrossing.stepBwd^[m] (revCrossing X) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', revCrossing_stepFwd, ih]
  have hb : ∀ m : ℕ, revCrossing (LabeledCrossing.stepBwd^[m] X) =
      LabeledCrossing.stepFwd^[m] (revCrossing X) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', revCrossing_stepBwd, ih]
  cases n with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m =>
      change revCrossing (LabeledCrossing.stepFwd^[m + 1] X) = LabeledCrossing.stepBwd^[m + 1] (revCrossing X)
      exact hf (m + 1)
  | negSucc m =>
    change revCrossing (LabeledCrossing.stepBwd^[m + 1] X) = LabeledCrossing.stepFwd^[m + 1] (revCrossing X)
    exact hb (m + 1)

lemma revCrossingCode_codeShift_encode {γ : ℝ} (X : LabeledCrossing γ) (n : ℤ) :
    revCrossingCode (codeShift γ n X.encode) = codeShift γ (-n) (revCrossing X).encode := by
  rw [codeShift_encode, ← revCrossing_encode, revCrossing_shiftDate, ← codeShift_encode]

/-! ### 2. Exact Algebra of `unstableShiftRaw` and `unstableShiftFund` -/

lemma unstableShiftRaw_shiftDate {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {t : ℝ} (hr_t : IsRegCode γ (unstableShiftRaw γ t X.encode)) (n : ℤ) :
    IsRegCode γ (unstableShiftRaw γ t (X.shiftDate n).encode) ∧
    unstableShiftRaw γ t (X.shiftDate n).encode = codeShift γ n (unstableShiftRaw γ t X.encode) := by
  have hrev_reg : IsScheduleRegular (revCrossing X).label.scale (revCrossing X).label.schedule
      (revCrossing X).point (revCrossing X).E (revCrossing X).Y χ :=
    isScheduleRegular_scheduleRev_iff.mpr hreg
  have hst_reg : IsRegCode γ (stableShiftRaw γ t (revCrossing X).encode) := by
    have h1 := isRegCode_revCrossingCode hr_t
    have hlt := stableShiftRaw_idx_lt γ t (revCrossingCode X.encode)
    rw [unstableShiftRaw, revCrossingCode_involutive_of_lt hlt, ← revCrossing_encode] at h1
    exact h1
  have hst_sh := stableShiftRaw_shiftDate hrev_reg hst_reg (-n)
  have heq : unstableShiftRaw γ t (X.shiftDate n).encode =
      revCrossingCode (codeShift γ (-n) (stableShiftRaw γ t (revCrossing X).encode)) := by
    unfold unstableShiftRaw
    rw [← revCrossing_encode, revCrossing_shiftDate, hst_sh.2]
  have hreg_n : IsRegCode γ (unstableShiftRaw γ t (X.shiftDate n).encode) := by
    unfold unstableShiftRaw
    rw [← revCrossing_encode, revCrossing_shiftDate]
    exact isRegCode_revCrossingCode hst_sh.1
  refine ⟨hreg_n, ?_⟩
  have hlbl_u : labelCodeOf (unstableShiftRaw γ t X.encode) =
      (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier) :=
    labelCodeOf_unstableShiftRaw γ t X.encode
  obtain ⟨Xu, _, hXuL, hXu_enc, _⟩ := crossing_of_isRegCode_label_2b X.label hlbl_u hr_t
  have hst_eq : stableShiftRaw γ t (revCrossing X).encode = (revCrossing Xu).encode := by
    rw [revCrossing_encode Xu, hXu_enc]
    have hlt := stableShiftRaw_idx_lt γ t (revCrossingCode X.encode)
    rw [unstableShiftRaw, revCrossingCode_involutive_of_lt hlt, ← revCrossing_encode]
  rw [heq, hst_eq, revCrossingCode_codeShift_encode, revCrossing_involutive, neg_neg, hXu_enc]

lemma unstableShiftRaw_heightShift {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (r t : ℝ) (hr_t : IsRegCode γ (unstableShiftRaw γ t X.encode)) :
    IsRegCode γ (unstableShiftRaw γ (Real.exp r * t) (codeHeightShift r X.encode)) ∧
    unstableShiftRaw γ (Real.exp r * t) (codeHeightShift r X.encode) =
      codeHeightShift r (unstableShiftRaw γ t X.encode) := by
  have hrev_reg : IsScheduleRegular (revCrossing X).label.scale (revCrossing X).label.schedule
      (revCrossing X).point (revCrossing X).E (revCrossing X).Y χ :=
    isScheduleRegular_scheduleRev_iff.mpr hreg
  have hst_reg : IsRegCode γ (stableShiftRaw γ t (revCrossing X).encode) := by
    have h1 := isRegCode_revCrossingCode hr_t
    have hlt := stableShiftRaw_idx_lt γ t (revCrossingCode X.encode)
    rw [unstableShiftRaw, revCrossingCode_involutive_of_lt hlt, ← revCrossing_encode] at h1
    exact h1
  have hst_sh := stableShiftRaw_heightShift hrev_reg (-r) t hst_reg
  rw [neg_neg] at hst_sh
  have heq : unstableShiftRaw γ (Real.exp r * t) (codeHeightShift r X.encode) =
      codeHeightShift r (unstableShiftRaw γ t X.encode) := by
    unfold unstableShiftRaw
    rw [revCrossingCode_codeHeightShift, ← revCrossing_encode, hst_sh.2,
      revCrossingCode_codeHeightShift, neg_neg]
  refine ⟨?_, heq⟩
  unfold unstableShiftRaw
  rw [revCrossingCode_codeHeightShift, ← revCrossing_encode]
  exact isRegCode_revCrossingCode hst_sh.1

/-- `unstableShiftFund γ (-t)` is the exact inverse of `unstableShiftFund γ t` on regular
fundamental-domain codes with regular time-`t` unstable image. -/
lemma unstableShiftFund_neg_cancel {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode} {t : ℝ}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (hfd : c ∈ fundDomCode γ)
    (hr_t : IsRegCode γ (unstableShiftRaw γ t c)) :
    labelCodeOf (unstableShiftFund γ t c) = (L.schedule.isAlternating, L.scale, L.multiplier) ∧
    IsRegCode γ (unstableShiftFund γ t c) ∧
    unstableShiftFund γ t c ∈ fundDomCode γ ∧
    unstableShiftFund γ (-t) (unstableShiftFund γ t c) = c := by
  obtain ⟨X, χ, rfl, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  subst hX_enc
  have hlbl_u : labelCodeOf (unstableShiftRaw γ t X.encode) =
      (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier) :=
    labelCodeOf_unstableShiftRaw γ t X.encode
  have hsupp_t : labelCodeOf (unstableShiftFund γ t X.encode) =
      (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier) ∧
      IsRegCode γ (unstableShiftFund γ t X.encode) ∧
      unstableShiftFund γ t X.encode ∈ fundDomCode γ := by
    have h0 : codeHeightShift 0 (unstableShiftRaw γ t X.encode) = unstableShiftRaw γ t X.encode := by
      rcases unstableShiftRaw γ t X.encode with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
    simpa [unstableShiftFund, h0] using labelCodeOf_codeToFund_heightShift_2b X.label hlbl_u hr_t 0
  refine ⟨hsupp_t.1, hsupp_t.2.1, hsupp_t.2.2, ?_⟩
  -- Conjugate through `revCrossing X` and reuse `stableShiftFund_neg_cancel`!
  let Xr := revCrossing X
  have hXr_reg : IsScheduleRegular Xr.label.scale Xr.label.schedule Xr.point Xr.E Xr.Y χ :=
    isScheduleRegular_scheduleRev_iff.mpr hreg
  obtain ⟨nr, hnr⟩ := exists_shiftDate_eq_codeToFund Xr hXr_reg
  let c_r := (Xr.shiftDate nr).encode
  have hcr_lbl : labelCodeOf c_r = (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier) := by
    have hf : ∀ m : ℕ, (LabeledCrossing.stepFwd^[m] Xr).label = X.label := fun m => by
      induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
    have hb : ∀ m : ℕ, (LabeledCrossing.stepBwd^[m] Xr).label = X.label := fun m => by
      induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
    have hl : (Xr.shiftDate nr).label = X.label := by
      cases nr with | ofNat m => exact hf m | negSucc m => exact hb (m + 1)
    change ((Xr.shiftDate nr).label.schedule.isAlternating, (Xr.shiftDate nr).label.scale,
      (Xr.shiftDate nr).label.multiplier) = _
    rw [hl]
  have hcr_reg : IsRegCode γ c_r := isRegCode_of_regular _ (isScheduleRegular_shiftDate hXr_reg nr)
  have hcr_fd : c_r ∈ fundDomCode γ := by
    rw [show c_r = codeToFund γ Xr.encode from hnr.symm]
    have h0 : codeHeightShift 0 Xr.encode = Xr.encode := by rcases Xr.encode with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
    simpa [h0] using (labelCodeOf_codeToFund_heightShift_2b X.label rfl (isRegCode_of_regular Xr hXr_reg) 0).2.2
  have hst_reg0 : IsRegCode γ (stableShiftRaw γ t Xr.encode) := by
    have h1 := isRegCode_revCrossingCode hr_t
    have hlt := stableShiftRaw_idx_lt γ t (revCrossingCode X.encode)
    rw [unstableShiftRaw, revCrossingCode_involutive_of_lt hlt, ← revCrossing_encode] at h1
    exact h1
  have hst_sh := stableShiftRaw_shiftDate hXr_reg hst_reg0 nr
  have hcancel := (stableShiftFund_neg_cancel X.label hcr_lbl hcr_reg hcr_fd hst_sh.1).2.2.2
  -- Extract `Xu` for `unstableShiftRaw γ t X.encode`, with `unstableShiftFund γ t X.encode = (Xu.shiftDate ku).encode`
  obtain ⟨Xu, χu, hXuL, hXu_enc, hXu_reg⟩ := crossing_of_isRegCode_label_2b X.label hlbl_u hr_t
  obtain ⟨ku, hku⟩ := exists_shiftDate_eq_codeToFund Xu hXu_reg
  have huf_eq : unstableShiftFund γ t X.encode = (Xu.shiftDate ku).encode := by
    unfold unstableShiftFund; rw [← hXu_enc, hku]
  have hrev_Xu : (revCrossing Xu).encode = stableShiftRaw γ t Xr.encode := by
    rw [revCrossing_encode Xu, hXu_enc]
    have hlt := stableShiftRaw_idx_lt γ t (revCrossingCode X.encode)
    rw [unstableShiftRaw, revCrossingCode_involutive_of_lt hlt, ← revCrossing_encode]
  have hrev_Xu_reg : IsScheduleRegular (revCrossing Xu).label.scale (revCrossing Xu).label.schedule
      (revCrossing Xu).point (revCrossing Xu).E (revCrossing Xu).Y χu :=
    isScheduleRegular_scheduleRev_iff.mpr hXu_reg
  obtain ⟨ks, hks⟩ := exists_shiftDate_eq_codeToFund (revCrossing Xu) hrev_Xu_reg
  have hsf_eq : stableShiftFund γ t c_r = ((revCrossing Xu).shiftDate ks).encode := by
    unfold stableShiftFund
    rw [hst_sh.2, ← hrev_Xu, codeShift_encode, codeToFund_shiftDate, hks]
  have hst_back_ks : codeToFund γ (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode) = c_r := by
    rw [← hsf_eq]; exact hcancel
  have hst_back_ks_reg : IsRegCode γ (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode) := by
    have hne : codeToFund γ (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode) ≠ sentinelCode := by
      rw [hst_back_ks]; intro hsent; rw [hsent] at hcr_reg; simp [IsRegCode, IsRegCodeAt, sentinelCode] at hcr_reg
    have hex : ∃! j : ℤ, codeShift γ j (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode) ∈ fundDomCode γ := by
      by_contra hno; exact hne (by unfold codeToFund; simp [hno])
    have hcf : codeShift γ (Classical.choose hex.exists) (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode) = c_r := by
      rw [← hst_back_ks]; unfold codeToFund; simp only [hex, ↓reduceDIte]
    let j := Classical.choose hex.exists
    have hcr_code : codeShift γ j (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode) = (Xr.shiftDate nr).encode := hcf
    have hlt_s : (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode).2.2.2.1 <
        (codeSchedule γ (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode).1).period := by
      have h0 := stableShiftRaw_idx_lt γ (-t) ((revCrossing Xu).shiftDate ks).encode
      cases hb : (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode).1 <;>
        simpa [hb, codeSchedule, SineSchedule.period] using h0
    have hback_enc : stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode = ((Xr.shiftDate nr).shiftDate (-j)).encode := by
      rw [← codeShift_encode (Xr.shiftDate nr) (-j), ← hcr_code, ← codeShift_add_of_idx_lt _ hlt_s (-j) j,
        neg_add_cancel]; rfl
    rw [hback_enc]
    exact isRegCode_of_regular _ (isScheduleRegular_shiftDate (isScheduleRegular_shiftDate hXr_reg nr) (-j))
  -- Now shift `((revCrossing Xu).shiftDate ks)` by `-ks - ku` to land on `revCrossing (Xu.shiftDate ku)`!
  have hst_back_shift := stableShiftRaw_shiftDate (isScheduleRegular_shiftDate hrev_Xu_reg ks) hst_back_ks_reg (-ks - ku)
  have hpt_eq : ((revCrossing Xu).shiftDate ks).shiftDate (-ks - ku) = revCrossing (Xu.shiftDate ku) := by
    rw [← shiftDate_add_crossing, revCrossing_shiftDate]; congr 1; omega
  rw [hpt_eq] at hst_back_shift
  -- And `codeToFund γ (stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode) = c_r = (Xr.shiftDate nr).encode`
  -- implies `stableShiftRaw γ (-t) ((revCrossing Xu).shiftDate ks).encode = (Xr.shiftDate (nr - j₀)).encode` for some `j₀`!
  obtain ⟨W_b, _, hWbL, hWb_enc, hWb_reg⟩ := crossing_of_isRegCode_label_2b X.label
    (by
      rw [labelCodeOf_stableShiftRaw]
      have hf : ∀ m : ℕ, (LabeledCrossing.stepFwd^[m] (revCrossing Xu)).label = X.label := fun m => by
        induction m with | zero => exact hXuL | succ m ih => rw [Function.iterate_succ_apply']; exact ih
      have hb : ∀ m : ℕ, (LabeledCrossing.stepBwd^[m] (revCrossing Xu)).label = X.label := fun m => by
        induction m with | zero => exact hXuL | succ m ih => rw [Function.iterate_succ_apply']; exact ih
      have hl : ((revCrossing Xu).shiftDate ks).label = X.label := by
        cases ks with | ofNat m => exact hf m | negSucc m => exact hb (m + 1)
      change (((revCrossing Xu).shiftDate ks).label.schedule.isAlternating,
        ((revCrossing Xu).shiftDate ks).label.scale, ((revCrossing Xu).shiftDate ks).label.multiplier) = _
      rw [hl])
    hst_back_ks_reg
  obtain ⟨jb, hjb⟩ := exists_shiftDate_eq_codeToFund W_b hWb_reg
  have hWb_shift_eq : (W_b.shiftDate jb).encode = (Xr.shiftDate nr).encode := by
    rw [← hjb, hWb_enc]; exact hst_back_ks
  have hWb_eq_Xr : W_b.encode = (Xr.shiftDate (nr - jb)).encode := by
    have h1 := congrArg (codeShift γ (-jb)) hWb_shift_eq
    rw [codeShift_encode, codeShift_encode, ← shiftDate_add_crossing, ← shiftDate_add_crossing,
      neg_add_cancel] at h1
    simpa [LabeledCrossing.shiftDate, sub_eq_add_neg, add_comm] using h1
  rw [huf_eq]
  unfold unstableShiftFund unstableShiftRaw
  rw [← revCrossing_encode, hst_back_shift.2, ← hWb_enc, hWb_eq_Xr,
    codeShift_encode, ← shiftDate_add_crossing, ← revCrossing_encode, revCrossing_shiftDate,
    revCrossing_involutive, codeToFund_shiftDate]
  exact codeToFund_eq_self_of_fundDom X.label hlbl hr hfd

/-- `unstableShiftFund` commutes with `codeToFund ∘ codeHeightShift r` via reciprocal time rescaling `e^{+r} * t`. -/
lemma unstableShiftFund_heightShift {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode} (r t : ℝ)
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (hr_t : IsRegCode γ (unstableShiftRaw γ t c)) :
    IsRegCode γ (unstableShiftRaw γ (Real.exp r * t) (codeToFund γ (codeHeightShift r c))) ∧
    unstableShiftFund γ (Real.exp r * t) (codeToFund γ (codeHeightShift r c)) =
      codeToFund γ (codeHeightShift r (unstableShiftRaw γ t c)) := by
  obtain ⟨X, χ, rfl, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  subst hX_enc
  let Y := X.heightShift r
  have hrY := isScheduleRegular_heightShift hreg r
  obtain ⟨n₀, hn₀⟩ := exists_shiftDate_eq_codeToFund Y hrY
  have hY_sh := unstableShiftRaw_heightShift hreg r t hr_t
  rw [codeHeightShift_encode r X] at hY_sh ⊢
  rw [hn₀]
  have hZ_sh := unstableShiftRaw_shiftDate hrY hY_sh.1 n₀
  refine ⟨hZ_sh.1, ?_⟩
  unfold unstableShiftFund
  rw [hZ_sh.2, hY_sh.2]
  have hlbl_u : labelCodeOf (unstableShiftRaw γ t X.encode) =
      (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier) :=
    labelCodeOf_unstableShiftRaw γ t X.encode
  obtain ⟨W, _, _, hW_enc, _⟩ := crossing_of_isRegCode_label_2b X.label hlbl_u hr_t
  rw [← hW_enc, codeHeightShift_encode r W, codeShift_encode (W.heightShift r) n₀, codeToFund_shiftDate]

/-! ### 3. Compensated Unstable-Arc Transport `unstableArcStep` and Exact Commutation -/

/-- Compensated simultaneous unstable-arc transport `(t, (q, W)) ↦ compCode (R_t^raw (norm q), R_t^raw W)`. -/
def unstableArcStep (γ : ℝ) (L₁ : RigidityLabel γ) (t : ℝ)
    (x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :
    ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode :=
  compCode γ L₁ (unstableShiftRaw γ t (normCrossingCode L₁ x.1), unstableShiftRaw γ t x.2)

lemma measurable_unstableArcStep (γ : ℝ) (L₁ : RigidityLabel γ) :
    Measurable (Function.uncurry (unstableArcStep γ L₁)) := by
  have hnorm_m : Measurable (normCrossingCode L₁) :=
    (measurable_coordToCode L₁).comp (measurable_id.prodMk (measurable_logNormStableVel L₁.scale L₁.schedule))
  have h1 : Measurable (fun p : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) =>
      unstableShiftRaw γ p.1 (normCrossingCode L₁ p.2.1)) :=
    measurable_unstableShiftRaw_comp_3b γ measurable_fst (hnorm_m.comp (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) =>
      unstableShiftRaw γ p.1 p.2.2) :=
    measurable_unstableShiftRaw_comp_3b γ measurable_fst (measurable_snd.comp measurable_snd)
  change Measurable (compCode γ L₁ ∘ fun p : ℝ × (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) =>
    (unstableShiftRaw γ p.1 (normCrossingCode L₁ p.2.1), unstableShiftRaw γ p.1 p.2.2))
  exact (measurable_compCode γ L₁).comp (h1.prodMk h2)

/-- Exact commutation of `unstableArcStep` with `compDateStep` via reciprocal time rescaling `exp (+logC1 q) * t`. -/
lemma unstableArcStep_compDateStep {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode} {t : ℝ}
    (hreg₁ : x.1.1 ∈ scheduleRegSet L₁.scale L₁.schedule)
    (hlbl₂ : labelCodeOf x.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr₂ : IsRegCode γ x.2)
    (ht₁ : IsRegCode γ (unstableShiftRaw γ t (normCrossingCode L₁ x.1)))
    (ht₂ : IsRegCode γ (unstableShiftRaw γ t x.2)) :
    let r := logC1 L₁.scale L₁.schedule x.1
    IsRegCode γ (unstableShiftRaw γ (Real.exp r * t) (normCrossingCode L₁ (compDateStep γ L₁ x).1)) ∧
    IsRegCode γ (unstableShiftRaw γ (Real.exp r * t) (compDateStep γ L₁ x).2) ∧
    unstableArcStep γ L₁ (Real.exp r * t) (compDateStep γ L₁ x) =
      compDateStep γ L₁ (unstableArcStep γ L₁ t x) := by
  intro r
  have h1_lbl : labelCodeOf (normCrossingCode L₁ x.1) = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) := rfl
  have h1_reg : IsRegCode γ (normCrossingCode L₁ x.1) := isRegCode_coordToCode L₁ hreg₁
  obtain ⟨X₁, χ₁, rfl, hX₁_enc, hX₁_reg⟩ := crossing_of_isRegCode_label_2b L₁ h1_lbl h1_reg
  obtain ⟨X₂, χ₂, hL₂, hX₂_enc, hX₂_reg⟩ := crossing_of_isRegCode_label_2b L₂ hlbl₂ hr₂
  have h1_fwd := unstableShiftRaw_shiftDate hX₁_reg (by rw [hX₁_enc]; exact ht₁) 1
  have h1_sh := unstableShiftRaw_heightShift (isScheduleRegular_shiftDate hX₁_reg 1) r t h1_fwd.1
  have hnorm_eq : normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1) =
      codeHeightShift r (X₁.shiftDate 1).encode := by
    rw [normCrossingCode_orientedBaseMap X₁.label hreg₁, ← hX₁_enc,
      show codeShiftFwd γ X₁.encode = (X₁.shiftDate 1).encode from codeShift_encode X₁ 1]
  have ht₁' : IsRegCode γ (unstableShiftRaw γ (Real.exp r * t) (normCrossingCode X₁.label (compDateStep γ X₁.label x).1)) := by
    change IsRegCode γ (unstableShiftRaw γ (Real.exp r * t) (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)))
    rw [hnorm_eq]; exact h1_sh.1
  have h2_sh := unstableShiftFund_heightShift L₂ r t hlbl₂ hr₂ ht₂
  have ht₂' : IsRegCode γ (unstableShiftRaw γ (Real.exp r * t) (compDateStep γ X₁.label x).2) := h2_sh.1
  refine ⟨ht₁', ht₂', ?_⟩
  have hraw1 : unstableShiftRaw γ (Real.exp r * t) (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)) =
      codeHeightShift r (codeShiftFwd γ (unstableShiftRaw γ t (normCrossingCode X₁.label x.1))) := by
    rw [hnorm_eq, h1_sh.2, h1_fwd.2, hX₁_enc]; rfl
  have ht₁_lbl : labelCodeOf (unstableShiftRaw γ t (normCrossingCode X₁.label x.1)) =
      (X₁.label.schedule.isAlternating, X₁.label.scale, X₁.label.multiplier) :=
    labelCodeOf_unstableShiftRaw γ t _
  obtain ⟨_, hp₁_reg, hp₁_enc, _, _⟩ := regular_of_isRegCode_label ht₁_lbl ht₁
  let p₁_t := codeToCoord X₁.label (unstableShiftRaw γ t (normCrossingCode X₁.label x.1))
  have hraw1_coord : codeToCoord X₁.label (unstableShiftRaw γ (Real.exp r * t)
      (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1))) =
      heightShiftCoord r (dateStepCoord X₁.label.scale X₁.label.schedule p₁_t) := by
    rw [hraw1, ← hp₁_enc, show codeShiftFwd γ (coordToCode X₁.label p₁_t) =
      coordToCode X₁.label (dateStepCoord X₁.label.scale X₁.label.schedule p₁_t) from
        codeShift_coordToCode X₁.label hp₁_reg 1,
      codeHeightShift_coordToCode X₁.label, codeToCoord_coordToCode X₁.label]
  have ht₂_lbl : labelCodeOf (unstableShiftRaw γ t x.2) = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) :=
    (labelCodeOf_unstableShiftRaw γ t x.2).trans hlbl₂
  let Y₂ := X₂.heightShift r
  have hrY₂ := isScheduleRegular_heightShift hX₂_reg r
  obtain ⟨n₀, hn₀⟩ := exists_shiftDate_eq_codeToFund Y₂ hrY₂
  have hcomp2_eq : codeToFund γ (codeHeightShift r x.2) = (Y₂.shiftDate n₀).encode := by
    rw [← hX₂_enc, codeHeightShift_encode r X₂, hn₀]
  have h2_raw_sh := unstableShiftRaw_heightShift hX₂_reg r t (by rw [hX₂_enc]; exact ht₂)
  rw [codeHeightShift_encode r X₂] at h2_raw_sh
  have hraw2 : unstableShiftRaw γ (Real.exp r * t) (codeToFund γ (codeHeightShift r x.2)) =
      codeShift γ n₀ (codeHeightShift r (unstableShiftRaw γ t x.2)) := by
    rw [hcomp2_eq, (unstableShiftRaw_shiftDate hrY₂ h2_raw_sh.1 n₀).2, h2_raw_sh.2, hX₂_enc]
  unfold unstableArcStep compCode compMap compDateStep
  dsimp only
  change ((codeToCoord X₁.label (unstableShiftRaw γ (Real.exp r * t)
      (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)))).1,
    codeToFund γ (codeHeightShift (-((codeToCoord X₁.label (unstableShiftRaw γ (Real.exp r * t)
      (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)))).2 -
      logNormStableVel X₁.label.scale X₁.label.schedule (codeToCoord X₁.label (unstableShiftRaw γ (Real.exp r * t)
        (normCrossingCode X₁.label (orientedBaseMap X₁.label.scale X₁.label.schedule x.1)))).1))
      (unstableShiftRaw γ (Real.exp r * t) (codeToFund γ (codeHeightShift r x.2))))) = _
  rw [hraw1_coord, hraw2]
  dsimp only [heightShiftCoord, dateStepCoord]
  refine Prod.ext rfl ?_
  let u_t := p₁_t.2 - logNormStableVel X₁.label.scale X₁.label.schedule p₁_t.1
  let u' := p₁_t.2 + logDerivY X₁.label.scale X₁.label.schedule p₁_t.1.1 + r -
    logNormStableVel X₁.label.scale X₁.label.schedule (orientedBaseMap X₁.label.scale X₁.label.schedule p₁_t.1)
  have hu'_eq : -u' + r = logC1 X₁.label.scale X₁.label.schedule p₁_t.1 + (-u_t) := by
    simp only [u', u_t, logC1]; ring
  have hlhs : codeToFund γ (codeHeightShift (-u') (codeShift γ n₀ (codeHeightShift r (unstableShiftRaw γ t x.2)))) =
      codeToFund γ (codeHeightShift (-u' + r) (unstableShiftRaw γ t x.2)) := by
    obtain ⟨Z, _, _, hZ_enc, _⟩ := crossing_of_isRegCode_label_2b L₂ ht₂_lbl ht₂
    rw [← hZ_enc, codeHeightShift_encode r Z, codeShift_encode (Z.heightShift r) n₀,
      codeHeightShift_encode (-u') ((Z.heightShift r).shiftDate n₀),
      ← shiftDate_heightShift, codeToFund_shiftDate]
    have hadd : (Z.heightShift r).heightShift (-u') = Z.heightShift (-u' + r) := by
      cases Z; unfold LabeledCrossing.heightShift; congr 1
      · rw [smul_smul, ← Real.exp_add]; congr 2; ring
      · rw [smul_smul, ← Real.exp_add]
    rw [hadd, ← codeHeightShift_encode]
  change codeToFund γ (codeHeightShift (-u') (codeShift γ n₀ (codeHeightShift r (unstableShiftRaw γ t x.2)))) =
    codeToFund γ (codeHeightShift (logC1 X₁.label.scale X₁.label.schedule p₁_t.1)
      (codeToFund γ (codeHeightShift (-u_t) (unstableShiftRaw γ t x.2))))
  rw [hlhs, hu'_eq, codeToFund_heightShift_comp_2b L₂ ht₂_lbl ht₂]

/-- Exact bridge between `R_{e^{+u} t}` on `F.μ` and `unstableArcStep γ L₁ t` on `compCode γ L₁ p`. -/
lemma compCode_unstableShiftFund_eq_compDateStepZ_unstableArcStep {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    {p : CrossingCode × CrossingCode} {t : ℝ}
    (hlbl₁ : labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier))
    (hlbl₂ : labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier))
    (hr₁ : IsRegCode γ p.1) (hr₂ : IsRegCode γ p.2)
    (hfd₂ : p.2 ∈ fundDomCode γ)
    (ht₁_raw : IsRegCode γ (unstableShiftRaw γ (Real.exp ((codeToCoord L₁ p.1).2 -
        logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1) * t) p.1))
    (ht₂_raw : IsRegCode γ (unstableShiftRaw γ (Real.exp ((codeToCoord L₁ p.1).2 -
        logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1) * t) p.2)) :
    let u := (codeToCoord L₁ p.1).2 - logNormStableVel L₁.scale L₁.schedule (codeToCoord L₁ p.1).1
    let x := compCode γ L₁ p
    IsRegCode γ (unstableShiftRaw γ t (normCrossingCode L₁ x.1)) ∧
    IsRegCode γ (unstableShiftRaw γ t x.2) ∧
    labelCodeOf (unstableArcStep γ L₁ t x).2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
    IsRegCode γ (unstableArcStep γ L₁ t x).2 ∧
    (unstableArcStep γ L₁ t x).2 ∈ fundDomCode γ ∧
    ∃ k : ℤ,
      compCode γ L₁ (unstableShiftFund γ (Real.exp u * t) p.1, unstableShiftFund γ (Real.exp u * t) p.2) =
        compDateStepZ γ L₁ k (unstableArcStep γ L₁ t x) := by
  intro u x
  obtain ⟨_, hp₁_reg, hp₁_enc, _, _⟩ := regular_of_isRegCode_label hlbl₁ hr₁
  let q := (codeToCoord L₁ p.1).1
  have hp1_eq : p.1 = codeHeightShift u (normCrossingCode L₁ q) := by
    rw [← hp₁_enc]; unfold normCrossingCode
    rw [codeHeightShift_coordToCode L₁]
    congr 1; unfold heightShiftCoord; exact Prod.ext rfl (by simp [u, q])
  obtain ⟨X₁, χ₁, rfl, hX₁_enc, hX₁_reg⟩ := crossing_of_isRegCode_label_2b L₁ hlbl₁ hr₁
  have hnorm_eq : normCrossingCode X₁.label q = codeHeightShift (-u) X₁.encode := by
    rw [hX₁_enc, hp1_eq]
    rcases normCrossingCode X₁.label q with ⟨b, A, a, k, z, E, Y⟩
    simp only [codeHeightShift, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have ht1_norm : IsRegCode γ (unstableShiftRaw γ t (normCrossingCode X₁.label q)) := by
    have h1 := (unstableShiftRaw_heightShift hX₁_reg (-u) (Real.exp u * t) (by rw [hX₁_enc]; exact ht₁_raw)).1
    have htime : Real.exp (-u) * (Real.exp u * t) = t := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rwa [htime, ← hnorm_eq] at h1
  have h2_sh_neg := unstableShiftFund_heightShift L₂ (-u) (Real.exp u * t) hlbl₂ hr₂ ht₂_raw
  have htime2 : Real.exp (-u) * (Real.exp u * t) = t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have ht2_x : IsRegCode γ (unstableShiftRaw γ t x.2) := by
    have h1 := h2_sh_neg.1; rwa [htime2] at h1
  have hx2_eq : x.2 = codeToFund γ (codeHeightShift (-u) p.2) := rfl
  have hx2_supp := labelCodeOf_codeToFund_heightShift_2b L₂ hlbl₂ hr₂ (-u)
  obtain ⟨X₂_x, _, hL₂_x, hX₂x_enc, _⟩ := crossing_of_isRegCode_label_2b L₂ hx2_supp.1 hx2_supp.2.1
  have ht2x_lbl : labelCodeOf (unstableShiftRaw γ t x.2) = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) :=
    (labelCodeOf_unstableShiftRaw γ t x.2).trans hx2_supp.1
  have hsupp_arc := labelCodeOf_codeToFund_heightShift_2b L₂ ht2x_lbl ht2_x
    (-((codeToCoord X₁.label (unstableShiftRaw γ t (normCrossingCode X₁.label x.1))).2 -
      logNormStableVel X₁.label.scale X₁.label.schedule (codeToCoord X₁.label (unstableShiftRaw γ t (normCrossingCode X₁.label x.1))).1))
  refine ⟨ht1_norm, ht2_x, hsupp_arc.1, hsupp_arc.2.1, hsupp_arc.2.2, ?_⟩
  have hnorm_reg : IsRegCode γ (normCrossingCode X₁.label q) := by
    rw [hnorm_eq, codeHeightShift_encode (-u) X₁]
    exact isRegCode_of_regular (X₁.heightShift (-u)) (isScheduleRegular_heightShift hX₁_reg (-u))
  obtain ⟨Xn, _, hLn, hXn_enc, hXn_reg⟩ := crossing_of_isRegCode_label_2b X₁.label rfl hnorm_reg
  have h1_sh := unstableShiftRaw_heightShift hXn_reg u t (by rw [hXn_enc]; exact ht1_norm)
  have hraw1_p : unstableShiftRaw γ (Real.exp u * t) p.1 =
      codeHeightShift u (unstableShiftRaw γ t (normCrossingCode X₁.label q)) := by
    rw [hp1_eq, ← hXn_enc, h1_sh.2]
  have ht1n_lbl : labelCodeOf (unstableShiftRaw γ t (normCrossingCode X₁.label q)) =
      (X₁.label.schedule.isAlternating, X₁.label.scale, X₁.label.multiplier) :=
    labelCodeOf_unstableShiftRaw γ t _
  obtain ⟨_, hpn_reg, hpn_enc, _, _⟩ := regular_of_isRegCode_label ht1n_lbl ht1_norm
  let p_n := codeToCoord X₁.label (unstableShiftRaw γ t (normCrossingCode X₁.label q))
  have hR1_eq : unstableShiftFund γ (Real.exp u * t) p.1 =
      coordToCode X₁.label (dateShiftCoord X₁.label.scale X₁.label.schedule
        (fundDomDate X₁.label (heightShiftCoord u p_n)) (heightShiftCoord u p_n)) := by
    unfold unstableShiftFund
    rw [hraw1_p, ← hpn_enc, codeHeightShift_coordToCode X₁.label,
      codeToFund_coordToCode X₁.label (p := heightShiftCoord u p_n) hpn_reg]
    rfl
  have hp2_eq : p.2 = codeToFund γ (codeHeightShift u x.2) := by
    change p.2 = codeToFund γ (codeHeightShift u (codeToFund γ (codeHeightShift (-u) p.2)))
    rw [codeToFund_heightShift_comp_2b L₂ hlbl₂ hr₂ u (-u), add_neg_cancel]
    have h0 : codeHeightShift 0 p.2 = p.2 := by rcases p.2 with ⟨b, A, a, k, z, E, Y⟩; simp [codeHeightShift]
    rw [h0]; exact (codeToFund_eq_self_of_fundDom L₂ hlbl₂ hr₂ hfd₂).symm
  have hR2_eq : unstableShiftFund γ (Real.exp u * t) p.2 =
      codeToFund γ (codeHeightShift u (unstableShiftRaw γ t x.2)) := by
    conv_lhs => rw [hp2_eq]
    exact (unstableShiftFund_heightShift L₂ u t hx2_supp.1 hx2_supp.2.1 ht2_x).2
  refine ⟨fundDomDate X₁.label (heightShiftCoord u p_n), ?_⟩
  have hR2_supp := labelCodeOf_codeToFund_heightShift_2b L₂ ht2x_lbl ht2_x u
  rw [hR1_eq, hR2_eq,
    compCode_dateShiftCoord X₁.label L₂ (fundDomDate X₁.label (heightShiftCoord u p_n))
      (p₁ := heightShiftCoord u p_n) hpn_reg hR2_supp.1 hR2_supp.2.1]
  congr 1
  unfold unstableArcStep compCode compMap
  simp only [codeToCoord_coordToCode X₁.label, heightShiftCoord]
  refine Prod.ext rfl ?_
  rw [codeToFund_heightShift_comp_2b L₂ ht2x_lbl ht2_x]
  apply congrArg (codeToFund γ)
  apply congrArg (fun r => codeHeightShift r (unstableShiftRaw γ t x.2))
  have hq_eq : (compCode γ X₁.label p).1 = (codeToCoord X₁.label p.1).1 := rfl
  simp only [p_n, q, x, hq_eq]; ring

end SmallParameterStandardMap.Rigidity.R11
