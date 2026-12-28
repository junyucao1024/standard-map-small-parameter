module

public import SmallParameterStandardMap.Rigidity.R11.Step3b1_TimeReversalAndUnstableMotion

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3b4a1): `CrossingCodePE` Recovery, Marginal Boundary Null, and `codeShiftPE` Continuity

Provides the topological/algebraic building blocks for `R_t`-invariance (`Step3b4a3`):
1. `CrossingCodePE`, `projPE`, `recoverCode`, `recoverCode_projPE_of_regular`, `codeShift_fundDom_unique`,
   and `unstableShiftRaw_eq_of_recover_regular`: recovering the full `CrossingCode` (and regularity of
   `unstableShiftRaw`) purely from `(idx, point, E)`.
2. `marginal_boundary_null_of_ac` and `F_boundary_null`: `F.μ` assigns zero measure to codes whose
   date-shifted expanding vector ever hits the `fundDomCode` boundary `norm2 E = 1`.
3. `codeShiftPE` and `continuous_codeShiftPE`: continuity of integer date shifts on fixed-label
   `(Fin L.schedule.period × RadianTorus × (ℝ × ℝ))`.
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

private lemma norm2_nn_3b4a1 (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

private lemma norm2_sq_3b4a1 (v : ℝ × ℝ) : (norm2 v) ^ 2 = normSq2 v :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma dist_pair_le_norm2 (u v : ℝ × ℝ) : dist u v ≤ norm2 (u - v) := by
  rw [Prod.dist_eq, max_le_iff]
  have h1 : |u.1 - v.1| ≤ norm2 (u - v) := by
    have hsq : (u.1 - v.1) ^ 2 ≤ (norm2 (u - v)) ^ 2 := by
      rw [norm2_sq_3b4a1]; unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]; linarith [sq_nonneg (u.2 - v.2)]
    exact abs_le_of_sq_le_sq hsq (norm2_nn_3b4a1 _)
  have h2 : |u.2 - v.2| ≤ norm2 (u - v) := by
    have hsq : (u.2 - v.2) ^ 2 ≤ (norm2 (u - v)) ^ 2 := by
      rw [norm2_sq_3b4a1]; unfold normSq2; simp only [Prod.fst_sub, Prod.snd_sub]; linarith [sq_nonneg (u.1 - v.1)]
    exact abs_le_of_sq_le_sq hsq (norm2_nn_3b4a1 _)
  exact ⟨by simpa [Real.dist_eq] using h1, by simpa [Real.dist_eq] using h2⟩

private lemma dist_addCircle_le_abs (a b : ℝ) :
    dist ((a : RadianCircle)) ((b : RadianCircle)) ≤ |a - b| := by
  have hsub : dist ((a : RadianCircle)) ((b : RadianCircle)) = ‖((a - b : ℝ) : RadianCircle)‖ := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  rw [hsub]
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi)) (m := a - b))

lemma dist_radianLiftProj_le_norm2 (u v : ℝ × ℝ) :
    dist (radianLiftProj u) (radianLiftProj v) ≤ norm2 (u - v) := by
  rw [Prod.dist_eq, max_le_iff]
  have h1 : dist ((u.1 : RadianCircle)) ((v.1 : RadianCircle)) ≤ |u.1 - v.1| := dist_addCircle_le_abs u.1 v.1
  have h2 : dist ((u.2 : RadianCircle)) ((v.2 : RadianCircle)) ≤ |u.2 - v.2| := dist_addCircle_le_abs u.2 v.2
  have hle := dist_pair_le_norm2 u v
  rw [Prod.dist_eq, max_le_iff] at hle
  exact ⟨h1.trans (by simpa [Real.dist_eq] using hle.1), h2.trans (by simpa [Real.dist_eq] using hle.2)⟩

/-! ### 1. `CrossingCodePE`, `projPE`, `recoverCode`, and `codeShift` Algebra -/

/-- Polish metric projection of `CrossingCode` keeping only `(sheet, point, E)`. -/
abbrev CrossingCodePE := ℝ × RadianTorus × (ℝ × ℝ)

/-- Projection `CrossingCode → CrossingCodePE` forgetting `label` and `Y`. -/
def projPE (c : CrossingCode) : CrossingCodePE :=
  ((c.2.2.2.1 : ℝ), c.2.2.2.2.1, c.2.2.2.2.2.1)

lemma measurable_projPE : Measurable projPE :=
  ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))

/-- Measurable recovery of a full `CrossingCode` with label `L` from `q : CrossingCodePE`
by computing `Y` from `scheduleYSel` and the bracket relation `L.multiplier * det2 E Y = 1`. -/
def recoverCode {γ : ℝ} (L : RigidityLabel γ) (q : CrossingCodePE) : CrossingCode :=
  let idx : ℕ := Nat.floor (max 0 q.1) % L.schedule.period
  let i : Fin L.schedule.period := ⟨idx, Nat.mod_lt _ L.schedule.period_pos⟩
  let ysel : ℝ × ℝ := scheduleYSel L.scale L.schedule (i, q.2.1)
  let Y : ℝ × ℝ := (L.multiplier * det2 q.2.2 ysel)⁻¹ • ysel
  (L.schedule.isAlternating, L.scale, L.multiplier, idx, q.2.1, q.2.2, Y)

lemma measurable_recoverCode {γ : ℝ} (L : RigidityLabel γ) : Measurable (recoverCode L) := by
  have hidx : Measurable (fun q : CrossingCodePE => Nat.floor (max 0 q.1) % L.schedule.period) :=
    (measurable_of_countable (fun n : ℕ => n % L.schedule.period)).comp
      (Nat.measurable_floor.comp (measurable_const.max measurable_fst))
  have hi : Measurable (fun q : CrossingCodePE =>
      (⟨Nat.floor (max 0 q.1) % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period)) :=
    (measurable_of_countable (fun n : ℕ =>
      (⟨n % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period))).comp
      (Nat.measurable_floor.comp (measurable_const.max measurable_fst))
  have hpt : Measurable (fun q : CrossingCodePE => q.2.1) := measurable_fst.comp measurable_snd
  have hE : Measurable (fun q : CrossingCodePE => q.2.2) := measurable_snd.comp measurable_snd
  have hysel : Measurable (fun q : CrossingCodePE =>
      scheduleYSel L.scale L.schedule
        (⟨Nat.floor (max 0 q.1) % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, q.2.1)) :=
    (measurable_scheduleYSel L.scale L.schedule).comp (hi.prodMk hpt)
  have hdet : Measurable (fun q : CrossingCodePE =>
      det2 q.2.2 (scheduleYSel L.scale L.schedule
        (⟨Nat.floor (max 0 q.1) % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, q.2.1))) :=
    (hE.fst.mul hysel.snd).sub (hE.snd.mul hysel.fst)
  have hcoeff : Measurable (fun q : CrossingCodePE =>
      (L.multiplier * det2 q.2.2 (scheduleYSel L.scale L.schedule
        (⟨Nat.floor (max 0 q.1) % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, q.2.1)))⁻¹) :=
    (measurable_const.mul hdet).inv
  have hY : Measurable (fun q : CrossingCodePE =>
      ((L.multiplier * det2 q.2.2 (scheduleYSel L.scale L.schedule
        (⟨Nat.floor (max 0 q.1) % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, q.2.1)))⁻¹) •
      scheduleYSel L.scale L.schedule
        (⟨Nat.floor (max 0 q.1) % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, q.2.1)) :=
    (hcoeff.mul hysel.fst).prodMk (hcoeff.mul hysel.snd)
  exact measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (hidx.prodMk (hpt.prodMk (hE.prodMk hY)))))

lemma recoverCode_projPE_of_regular {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) :
    recoverCode L (projPE c) = c := by
  obtain ⟨X, χ, hXL, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  subst hXL
  rw [← hX_enc]
  unfold recoverCode projPE LabeledCrossing.encode
  dsimp only
  have hfloor : Nat.floor (max 0 (X.point.1.val : ℝ)) = X.point.1.val := by
    rw [max_eq_right (Nat.cast_nonneg _), Nat.floor_natCast]
  have hmod : X.point.1.val % X.label.schedule.period = X.point.1.val := Nat.mod_eq_of_lt X.point.1.isLt
  have hfin : (⟨Nat.floor (max 0 (X.point.1.val : ℝ)) % X.label.schedule.period,
      Nat.mod_lt _ X.label.schedule.period_pos⟩ : Fin X.label.schedule.period) = X.point.1 := by
    apply Fin.ext; dsimp only; rw [hfloor, hmod]
  have hY_eq : (X.label.multiplier * det2 X.E (scheduleYSel X.label.scale X.label.schedule X.point))⁻¹ •
      scheduleYSel X.label.scale X.label.schedule X.point = X.Y := by
    have hYE := coordY_coordE_of_crossingToCoord X hreg
    have hY_col : ∃ s : ℝ, X.Y = s • scheduleYSel X.label.scale X.label.schedule X.point :=
      ⟨orientSign (crossingToCoord X).1.2 * Real.exp (crossingToCoord X).2, hYE.1.symm⟩
    obtain ⟨s, hs⟩ := hY_col
    have hbr := X.bracket_one
    rw [hs] at hbr ⊢
    have hdet : X.label.multiplier * det2 X.E (s • scheduleYSel X.label.scale X.label.schedule X.point) =
        s * (X.label.multiplier * det2 X.E (scheduleYSel X.label.scale X.label.schedule X.point)) := by
      unfold det2; simp; ring
    rw [hdet] at hbr
    have hs_eq : s = (X.label.multiplier * det2 X.E (scheduleYSel X.label.scale X.label.schedule X.point))⁻¹ :=
      eq_inv_of_mul_eq_one_left hbr
    rw [hs_eq]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; rw [hfloor, hmod])
    (Prod.ext rfl (Prod.ext rfl ?_)))))
  dsimp only; rw [hfin]; exact hY_eq

lemma codeShiftFwd_codeShiftBwd {γ : ℝ} (c : CrossingCode)
    (hi : c.2.2.2.1 < (codeSchedule γ c.1).period) :
    codeShiftFwd γ (codeShiftBwd γ c) = c := by
  rcases c with ⟨b, A, a, idx, z, E, Y⟩
  unfold codeShiftFwd codeShiftBwd codePoint
  dsimp only at hi ⊢
  set d := codeSchedule γ b
  have hpt : ((⟨idx % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period), z) =
      ((⟨idx, hi⟩ : Fin d.period), z) := by
    apply Prod.ext; · exact Fin.ext (Nat.mod_eq_of_lt hi)
    · rfl
  have hpt2 : ((⟨(scheduleInvMap A d (⟨idx, hi⟩, z)).1.val % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period),
      (scheduleInvMap A d (⟨idx, hi⟩, z)).2) = scheduleInvMap A d (⟨idx, hi⟩, z) := by
    apply Prod.ext; · exact Fin.ext (Nat.mod_eq_of_lt (scheduleInvMap A d (⟨idx, hi⟩, z)).1.isLt)
    · rfl
  rw [hpt, hpt2]
  have hz : scheduleMap A d (scheduleInvMap A d (⟨idx, hi⟩, z)) = (⟨idx, hi⟩, z) :=
    R08.scheduleMap_scheduleInvMap A d (⟨idx, hi⟩, z)
  have hM : scheduleDerivMat A d (scheduleInvMap A d (⟨idx, hi⟩, z)) *
      scheduleInvDerivMat A d (⟨idx, hi⟩, z) = 1 := by
    unfold scheduleInvDerivMat
    exact Matrix.mul_nonsing_inv _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
  rw [hz, ← matApp_mul, ← matApp_mul, hM]
  simp [matApp]

lemma codeShiftBwd_codeShiftFwd {γ : ℝ} (c : CrossingCode)
    (hi : c.2.2.2.1 < (codeSchedule γ c.1).period) :
    codeShiftBwd γ (codeShiftFwd γ c) = c := by
  rcases c with ⟨b, A, a, idx, z, E, Y⟩
  unfold codeShiftFwd codeShiftBwd codePoint
  dsimp only at hi ⊢
  set d := codeSchedule γ b
  have hpt : ((⟨idx % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period), z) =
      ((⟨idx, hi⟩ : Fin d.period), z) := by
    apply Prod.ext; · exact Fin.ext (Nat.mod_eq_of_lt hi)
    · rfl
  have hpt2 : ((⟨(scheduleMap A d (⟨idx, hi⟩, z)).1.val % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period),
      (scheduleMap A d (⟨idx, hi⟩, z)).2) = scheduleMap A d (⟨idx, hi⟩, z) := by
    apply Prod.ext; · exact Fin.ext (Nat.mod_eq_of_lt (scheduleMap A d (⟨idx, hi⟩, z)).1.isLt)
    · rfl
  rw [hpt, hpt2]
  have hz : scheduleInvMap A d (scheduleMap A d (⟨idx, hi⟩, z)) = (⟨idx, hi⟩, z) :=
    R08.scheduleInvMap_scheduleMap A d (⟨idx, hi⟩, z)
  have hM : scheduleInvDerivMat A d (scheduleMap A d (⟨idx, hi⟩, z)) *
      scheduleDerivMat A d (⟨idx, hi⟩, z) = 1 := by
    unfold scheduleInvDerivMat; rw [hz]
    exact Matrix.nonsing_inv_mul _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
  rw [hz, ← matApp_mul, ← matApp_mul, hM]
  simp [matApp]

lemma codeShift_idx_lt {γ : ℝ} (c : CrossingCode) (hi : c.2.2.2.1 < (codeSchedule γ c.1).period) (k : ℤ) :
    (codeShift γ k c).2.2.2.1 < (codeSchedule γ (codeShift γ k c).1).period := by
  have hfwd : ∀ m : ℕ, ((codeShiftFwd γ)^[m] c).1 = c.1 ∧
      ((codeShiftFwd γ)^[m] c).2.2.2.1 < (codeSchedule γ c.1).period := fun m => by
    induction m with
    | zero => exact ⟨rfl, hi⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1, ?_⟩
      dsimp only [codeShiftFwd]
      have hlt := (scheduleMap ((codeShiftFwd γ)^[m] c).2.1
        (codeSchedule γ ((codeShiftFwd γ)^[m] c).1) (codePoint γ ((codeShiftFwd γ)^[m] c))).1.isLt
      exact lt_of_lt_of_eq hlt (congrArg (fun b => (codeSchedule γ b).period) ih.1)
  have hbwd : ∀ m : ℕ, ((codeShiftBwd γ)^[m] c).1 = c.1 ∧
      ((codeShiftBwd γ)^[m] c).2.2.2.1 < (codeSchedule γ c.1).period := fun m => by
    induction m with
    | zero => exact ⟨rfl, hi⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1, ?_⟩
      dsimp only [codeShiftBwd]
      have hlt := (scheduleInvMap ((codeShiftBwd γ)^[m] c).2.1
        (codeSchedule γ ((codeShiftBwd γ)^[m] c).1) (codePoint γ ((codeShiftBwd γ)^[m] c))).1.isLt
      exact lt_of_lt_of_eq hlt (congrArg (fun b => (codeSchedule γ b).period) ih.1)
  cases k with
  | ofNat m =>
    change ((codeShiftFwd γ)^[m] c).2.2.2.1 < (codeSchedule γ ((codeShiftFwd γ)^[m] c).1).period
    rw [(hfwd m).1]; exact (hfwd m).2
  | negSucc m =>
    change ((codeShiftBwd γ)^[m + 1] c).2.2.2.1 < (codeSchedule γ ((codeShiftBwd γ)^[m + 1] c).1).period
    rw [(hbwd (m + 1)).1]; exact (hbwd (m + 1)).2

lemma codeShift_add_of_idx_lt {γ : ℝ} (c : CrossingCode)
    (hi : c.2.2.2.1 < (codeSchedule γ c.1).period) (m n : ℤ) :
    codeShift γ (m + n) c = codeShift γ m (codeShift γ n c) := by
  have hstep1 : ∀ (k : ℤ) (w : CrossingCode), w.2.2.2.1 < (codeSchedule γ w.1).period →
      codeShift γ (1 + k) w = codeShiftFwd γ (codeShift γ k w) := fun k w hw => by
    cases k with
    | ofNat r =>
      change (codeShiftFwd γ)^[1 + r] w = codeShiftFwd γ ((codeShiftFwd γ)^[r] w)
      rw [Nat.add_comm, Function.iterate_succ_apply']
    | negSucc r =>
      cases r with
      | zero => exact (codeShiftFwd_codeShiftBwd w hw).symm
      | succ r =>
        change (codeShiftBwd γ)^[r + 1] w = codeShiftFwd γ ((codeShiftBwd γ)^[r + 2] w)
        rw [Function.iterate_succ_apply' (codeShiftBwd γ) (r + 1) w]
        exact (codeShiftFwd_codeShiftBwd _ (codeShift_idx_lt w hw (Int.negSucc r))).symm
  have hstepm1 : ∀ (k : ℤ) (w : CrossingCode), w.2.2.2.1 < (codeSchedule γ w.1).period →
      codeShift γ (-1 + k) w = codeShiftBwd γ (codeShift γ k w) := fun k w hw => by
    have h1 := hstep1 (-1 + k) w hw
    rw [show 1 + (-1 + k) = k by omega] at h1
    have h2 := congrArg (codeShiftBwd γ) h1
    rw [codeShiftBwd_codeShiftFwd _ (codeShift_idx_lt w hw (-1 + k))] at h2
    exact h2.symm
  induction m using Int.induction_on with
  | zero => simp [codeShift]
  | succ k ih =>
    rw [show ((k : ℤ) + 1) + n = 1 + ((k : ℤ) + n) by omega, hstep1 _ c hi, ih,
      show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, hstep1 _ _ (codeShift_idx_lt c hi n)]
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) + n = -1 + (-(k : ℤ) + n) by omega, hstepm1 _ c hi, ih,
      show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, hstepm1 _ _ (codeShift_idx_lt c hi n)]

lemma codeShift_fundDom_unique {γ : ℝ} {c : CrossingCode}
    (hi : c.2.2.2.1 < (codeSchedule γ c.1).period) {n₁ n₂ : ℤ}
    (h1 : codeShift γ n₁ c ∈ fundDomCode γ) (h2 : codeShift γ n₂ c ∈ fundDomCode γ) :
    n₁ = n₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n₂ = ((m + 1 : ℕ) : ℤ) + n₁ :=
      ⟨(n₂ - n₁ - 1).toNat, by omega⟩
    have hshift : codeShift γ n₂ c = (codeShiftFwd γ)^[m + 1] (codeShift γ n₁ c) := by
      rw [hm, codeShift_add_of_idx_lt c hi]; rfl
    have hge := h1.2 m
    rw [← hshift] at hge
    linarith [h2.1]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n₁ = ((m + 1 : ℕ) : ℤ) + n₂ :=
      ⟨(n₁ - n₂ - 1).toNat, by omega⟩
    have hshift : codeShift γ n₁ c = (codeShiftFwd γ)^[m + 1] (codeShift γ n₂ c) := by
      rw [hm, codeShift_add_of_idx_lt c hi]; rfl
    have hge := h2.2 m
    rw [← hshift] at hge
    linarith [h1.1]

lemma codeShift_eq_on_PE {γ : ℝ} {c₁ c₂ : CrossingCode}
    (hl : labelCodeOf c₁ = labelCodeOf c₂) (hpe : projPE c₁ = projPE c₂) (k : ℤ) :
    labelCodeOf (codeShift γ k c₁) = labelCodeOf (codeShift γ k c₂) ∧
    projPE (codeShift γ k c₁) = projPE (codeShift γ k c₂) := by
  have h1 : ∀ w₁ w₂ : CrossingCode, labelCodeOf w₁ = labelCodeOf w₂ → projPE w₁ = projPE w₂ →
      labelCodeOf (codeShiftFwd γ w₁) = labelCodeOf (codeShiftFwd γ w₂) ∧
      projPE (codeShiftFwd γ w₁) = projPE (codeShiftFwd γ w₂) := by
    intro w₁ w₂ hl' hpe'
    rcases w₁ with ⟨b1, A1, a1, i1, z1, E1, Y1⟩
    rcases w₂ with ⟨b2, A2, a2, i2, z2, E2, Y2⟩
    simp only [labelCodeOf, Prod.mk.injEq] at hl'
    simp only [projPE, Prod.mk.injEq, Nat.cast_inj] at hpe'
    rcases hl' with ⟨rfl, rfl, rfl⟩
    rcases hpe' with ⟨rfl, rfl, rfl⟩
    simp [codeShiftFwd, codePoint, labelCodeOf, projPE]
  have h2 : ∀ w₁ w₂ : CrossingCode, labelCodeOf w₁ = labelCodeOf w₂ → projPE w₁ = projPE w₂ →
      labelCodeOf (codeShiftBwd γ w₁) = labelCodeOf (codeShiftBwd γ w₂) ∧
      projPE (codeShiftBwd γ w₁) = projPE (codeShiftBwd γ w₂) := by
    intro w₁ w₂ hl' hpe'
    rcases w₁ with ⟨b1, A1, a1, i1, z1, E1, Y1⟩
    rcases w₂ with ⟨b2, A2, a2, i2, z2, E2, Y2⟩
    simp only [labelCodeOf, Prod.mk.injEq] at hl'
    simp only [projPE, Prod.mk.injEq, Nat.cast_inj] at hpe'
    rcases hl' with ⟨rfl, rfl, rfl⟩
    rcases hpe' with ⟨rfl, rfl, rfl⟩
    simp [codeShiftBwd, codePoint, labelCodeOf, projPE]
  cases k with
  | ofNat m =>
    induction m with
    | zero => exact ⟨hl, hpe⟩
    | succ m ih =>
      change labelCodeOf ((codeShiftFwd γ)^[m + 1] c₁) = labelCodeOf ((codeShiftFwd γ)^[m + 1] c₂) ∧
        projPE ((codeShiftFwd γ)^[m + 1] c₁) = projPE ((codeShiftFwd γ)^[m + 1] c₂)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact h1 _ _ ih.1 ih.2
  | negSucc m =>
    induction m with
    | zero => exact h2 c₁ c₂ hl hpe
    | succ m ih =>
      change labelCodeOf ((codeShiftBwd γ)^[m + 2] c₁) = labelCodeOf ((codeShiftBwd γ)^[m + 2] c₂) ∧
        projPE ((codeShiftBwd γ)^[m + 2] c₁) = projPE ((codeShiftBwd γ)^[m + 2] c₂)
      rw [Function.iterate_succ_apply' (codeShiftBwd γ) (m + 1),
        Function.iterate_succ_apply' (codeShiftBwd γ) (m + 1)]
      exact h2 _ _ ih.1 ih.2

/-- If `u_raw := unstableShiftRaw γ t c` shifts into `fundDomCode γ` at integer date `k`, and its
recovered full code `w := recoverCode L (projPE (codeShift γ k u_raw))` is regular, then `u_raw`
itself is regular and `unstableShiftFund γ t c = w`. -/
lemma unstableShiftRaw_eq_of_recover_regular {γ t : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) {k : ℤ}
    (hfd_k : codeShift γ k (unstableShiftRaw γ t c) ∈ fundDomCode γ)
    (hw_reg : IsRegCode γ (recoverCode L (projPE (codeShift γ k (unstableShiftRaw γ t c))))) :
    IsRegCode γ (unstableShiftRaw γ t c) ∧
    unstableShiftFund γ t c = recoverCode L (projPE (codeShift γ k (unstableShiftRaw γ t c))) := by
  let u_raw := unstableShiftRaw γ t c
  let w := recoverCode L (projPE (codeShift γ k u_raw))
  have hu_idx : u_raw.2.2.2.1 < (codeSchedule γ u_raw.1).period := by
    have hlt := stableShiftRaw_idx_lt γ t (revCrossingCode c)
    have hdef : u_raw = revCrossingCode (stableShiftRaw γ t (revCrossingCode c)) := rfl
    rw [hdef]
    rcases hst : stableShiftRaw γ t (revCrossingCode c) with ⟨sb, sA, sa, si, ⟨sq, sp⟩, sE, sY⟩
    rw [hst] at hlt
    cases sb <;> simp [revCrossingCode, codeSchedule, SineSchedule.period] at hlt ⊢ <;> omega
  have hu_lbl : labelCodeOf u_raw = (L.schedule.isAlternating, L.scale, L.multiplier) := by
    obtain ⟨X, _, hXL, hX_enc, _⟩ := crossing_of_isRegCode_label_2b L hlbl hr
    subst hXL
    dsimp only [u_raw, unstableShiftRaw]
    rw [← hX_enc]
    rcases X.label.valid_schedule with hs | hs
    · simp [revCrossingCode, labelCodeOf, stableShiftRaw, stableShiftRawAt, LabeledCrossing.encode, hs, SineSchedule.isAlternating]
    · simp [revCrossingCode, labelCodeOf, stableShiftRaw, stableShiftRawAt, LabeledCrossing.encode, hs, SineSchedule.isAlternating]
  have hk_lbl : labelCodeOf (codeShift γ k u_raw) = (L.schedule.isAlternating, L.scale, L.multiplier) := by
    have h1 : ∀ m : ℕ, labelCodeOf ((codeShiftFwd γ)^[m] u_raw) = labelCodeOf u_raw := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply']; exact ih
    have h2 : ∀ m : ℕ, labelCodeOf ((codeShiftBwd γ)^[m] u_raw) = labelCodeOf u_raw := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply']; exact ih
    cases k with
    | ofNat m => exact (h1 m).trans hu_lbl
    | negSucc m => exact (h2 (m + 1)).trans hu_lbl
  have hw_lbl : labelCodeOf w = (L.schedule.isAlternating, L.scale, L.multiplier) := rfl
  have hk_idx : (codeShift γ k u_raw).2.2.2.1 < L.schedule.period := by
    have hlt := codeShift_idx_lt u_raw hu_idx k
    have hb : (codeShift γ k u_raw).1 = L.schedule.isAlternating := congrArg Prod.fst hk_lbl
    rw [hb, codeSchedule_eq_of_valid L.valid_schedule] at hlt; exact hlt
  have hw_pe : projPE w = projPE (codeShift γ k u_raw) := by
    dsimp only [w, recoverCode, projPE]
    have hfl : Nat.floor (max 0 ((codeShift γ k u_raw).2.2.2.1 : ℝ)) % L.schedule.period =
        (codeShift γ k u_raw).2.2.2.1 := by
      rw [max_eq_right (Nat.cast_nonneg _), Nat.floor_natCast, Nat.mod_eq_of_lt hk_idx]
    exact Prod.ext (congrArg (Nat.cast (R := ℝ)) hfl) (Prod.ext rfl rfl)
  obtain ⟨W, χ_W, hWL, hW_enc, hW_reg⟩ := crossing_of_isRegCode_label_2b L hw_lbl hw_reg
  subst hWL
  let W₀ := W.shiftDate (-k)
  have hW₀_reg := isScheduleRegular_shiftDate hW_reg (-k)
  have hW₀_enc : W₀.encode = codeShift γ (-k) w := by rw [← hW_enc, codeShift_encode]
  have hW₀_lbl : W₀.label = W.label := by
    have h1 : ∀ (m : ℕ), (LabeledCrossing.stepFwd^[m] W).label = W.label := fun m => by
      induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
    have h2 : ∀ (m : ℕ), (LabeledCrossing.stepBwd^[m] W).label = W.label := fun m => by
      induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply']; exact ih
    cases hk : (-k) with
    | ofNat m => change (LabeledCrossing.shiftDate (-k) W).label = W.label; rw [hk]; exact h1 m
    | negSucc m => change (LabeledCrossing.shiftDate (-k) W).label = W.label; rw [hk]; exact h2 (m + 1)
  have hpe_back := codeShift_eq_on_PE (γ := γ) (hw_lbl.trans hk_lbl.symm) hw_pe (-k)
  rw [← hW₀_enc, ← codeShift_add_of_idx_lt u_raw hu_idx (-k) k, neg_add_cancel] at hpe_back
  have h0_eq : codeShift γ 0 u_raw = u_raw := rfl
  rw [h0_eq] at hpe_back
  have hW₀_eq_u : W₀.encode = u_raw := by
    have hrev_reg : IsScheduleRegular W₀.label.scale W₀.label.schedule
        (revCrossing W₀).point (revCrossing W₀).E (revCrossing W₀).Y χ_W :=
      isScheduleRegular_scheduleRev_iff.mpr hW₀_reg
    have hexp : expandVecLim W₀.label.scale W₀.label.schedule W₀.label.multiplier
        (revCrossing W₀).point (revCrossing W₀).Y = (revCrossing W₀).E :=
      expandVecLim_eq_of_regular hrev_reg (revCrossing W₀).bracket_one
    have hidx_eq : W₀.point.1.val = u_raw.2.2.2.1 := by
      have := congrArg Prod.fst hpe_back.2
      simpa [projPE, LabeledCrossing.encode] using this
    have hpt_eq : W₀.point.2 = u_raw.2.2.2.2.1 := congrArg (fun x => x.2.1) hpe_back.2
    have hE_eq : W₀.E = u_raw.2.2.2.2.2.1 := congrArg (fun x => x.2.2) hpe_back.2
    have hY_eq : W₀.Y = u_raw.2.2.2.2.2.2 := by
      have hst_eq : (stableShiftRaw γ t (revCrossingCode c)).2.2.2.2.2.1 =
          expandVecLim W₀.label.scale W₀.label.schedule W₀.label.multiplier
            (revCrossing W₀).point (revCrossing W₀).Y := by
        have hcb : (revCrossingCode c).1 = W₀.label.schedule.isAlternating := by
          have hc1 : c.1 = W₀.label.schedule.isAlternating := by rw [hW₀_lbl]; exact congrArg Prod.fst hlbl
          cases hc : c.1 <;> simp [revCrossingCode] at hc1 ⊢ <;> exact hc1
        have hcA : (revCrossingCode c).2.1 = W₀.label.scale := by
          rw [hW₀_lbl]; exact congrArg (fun x => x.2.1) hlbl
        have hca : (revCrossingCode c).2.2.1 = W₀.label.multiplier := by
          rw [hW₀_lbl]; exact congrArg (fun x => x.2.2) hlbl
        have hrev_idx : (revCrossing W₀).point.1.val =
            (stableShiftRaw γ t (revCrossingCode c)).2.2.2.1 := by
          have hi_st := stableShiftRaw_idx_lt γ t (revCrossingCode c)
          have hst_b : (stableShiftRaw γ t (revCrossingCode c)).1 = W₀.label.schedule.isAlternating := by
            unfold stableShiftRaw
            rcases W₀.label.valid_schedule with hs | hs
            · have hb : (revCrossingCode c).1 = false := by rw [hcb, hs]; rfl
              simp [hb, stableShiftRawAt, hs, SineSchedule.isAlternating]
            · have hb : (revCrossingCode c).1 = true := by rw [hcb, hs]; rfl
              simp [hb, stableShiftRawAt, hs, SineSchedule.isAlternating]
          have hrev_u : u_raw.2.2.2.1 =
              ((stableShiftRaw γ t (revCrossingCode c)).2.2.2.1 + W₀.label.schedule.period - 1) %
                W₀.label.schedule.period := by
            dsimp only [u_raw, unstableShiftRaw]
            rcases hst : stableShiftRaw γ t (revCrossingCode c) with ⟨sb, sA, sa, si, spt, sE, sY⟩
            rw [hst] at hst_b
            dsimp only at hst_b
            rcases W₀.label.valid_schedule with hs | hs
            · have : sb = false := by rw [hst_b, hs]; rfl
              subst this; simp [revCrossingCode, hs, SineSchedule.period]
            · have : sb = true := by rw [hst_b, hs]; rfl
              subst this; simp [revCrossingCode, hs, SineSchedule.period]
          have hlt_st : (stableShiftRaw γ t (revCrossingCode c)).2.2.2.1 < W₀.label.schedule.period := by
            rw [hst_b] at hi_st
            rcases W₀.label.valid_schedule with hs | hs <;> simp [hs, SineSchedule.isAlternating, SineSchedule.period] at hi_st ⊢ <;> omega
          dsimp only [revCrossing, scheduleRev, revSheet]
          rw [hidx_eq, hrev_u]
          rcases W₀.label.valid_schedule with hs | hs <;> simp [hs, SineSchedule.period] at hlt_st ⊢ <;> omega
        have hrev_pt : (revCrossing W₀).point.2 =
            (stableShiftRaw γ t (revCrossingCode c)).2.2.2.2.1 := by
          dsimp only [revCrossing, scheduleRev]
          have h1 : u_raw.2.2.2.2.1 =
              ((stableShiftRaw γ t (revCrossingCode c)).2.2.2.2.1.2,
               (stableShiftRaw γ t (revCrossingCode c)).2.2.2.2.1.1) := rfl
          rw [hpt_eq, h1]
        have hrev_Y : (revCrossing W₀).Y = (stableShiftRaw γ t (revCrossingCode c)).2.2.2.2.2.2 := by
          dsimp only [revCrossing]
          have h1 : u_raw.2.2.2.2.2.1 = swap2 (stableShiftRaw γ t (revCrossingCode c)).2.2.2.2.2.2 := rfl
          rw [hE_eq, h1, swap2_swap2]
        have hst_congr : ∀ (d : SineSchedule) (hd : W₀.label.schedule = d)
            (hidx_d : (revCrossing W₀).point.1.val = (revCrossingCode c).2.2.2.1 % d.period)
            (hpt_d : (revCrossing W₀).point.2 =
              radianLiftProj (curve0Raw (scheduleKickSeq W₀.label.scale d ((revCrossingCode c).2.2.2.1 % d.period))
                (torusCanonLift (revCrossingCode c).2.2.2.2.1) (revCrossingCode c).2.2.2.2.2.2 t))
            (hY_d : (revCrossing W₀).Y =
              vel0Raw (scheduleKickSeq W₀.label.scale d ((revCrossingCode c).2.2.2.1 % d.period))
                (torusCanonLift (revCrossingCode c).2.2.2.2.1) (revCrossingCode c).2.2.2.2.2.2 t),
            (stableShiftRawAt d W₀.label.scale W₀.label.multiplier
              ⟨(revCrossingCode c).2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩
              (revCrossingCode c).2.2.2.2.1 (revCrossingCode c).2.2.2.2.2.2 t).2.2.2.2.2.1 =
            expandVecLim W₀.label.scale W₀.label.schedule W₀.label.multiplier
              (revCrossing W₀).point (revCrossing W₀).Y := by
          intro d hd hidx_d hpt_d hY_d
          cases hd
          have hpt_eq' : (revCrossing W₀).point =
              (⟨(revCrossingCode c).2.2.2.1 % W₀.label.schedule.period, Nat.mod_lt _ W₀.label.schedule.period_pos⟩,
                radianLiftProj (curve0Raw (scheduleKickSeq W₀.label.scale W₀.label.schedule
                  ((revCrossingCode c).2.2.2.1 % W₀.label.schedule.period))
                  (torusCanonLift (revCrossingCode c).2.2.2.2.1) (revCrossingCode c).2.2.2.2.2.2 t)) :=
            Prod.ext (Fin.ext hidx_d) hpt_d
          dsimp only [stableShiftRawAt]
          rw [hY_d, hpt_eq']; simp only [Int.natCast_emod]; rfl
        unfold stableShiftRaw at hrev_idx hrev_pt hrev_Y ⊢
        rcases W₀.label.valid_schedule with hs | hs
        · have hb : (revCrossingCode c).1 = false := by rw [hcb, hs]; rfl
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hcA, hca] at hrev_idx hrev_pt hrev_Y ⊢
          exact hst_congr .constant hs hrev_idx hrev_pt hrev_Y
        · have hb : (revCrossingCode c).1 = true := by rw [hcb, hs]; rfl
          simp only [hb, ↓reduceIte, hcA, hca] at hrev_idx hrev_pt hrev_Y ⊢
          exact hst_congr (.alternating γ) hs hrev_idx hrev_pt hrev_Y
      have huY : u_raw.2.2.2.2.2.2 = swap2 (stableShiftRaw γ t (revCrossingCode c)).2.2.2.2.2.1 := rfl
      rw [huY, hst_eq, hexp]
      exact (swap2_swap2 W₀.Y).symm
    rcases hu_eq : u_raw with ⟨ub, uA, ua, ui, upt, uE, uY⟩
    rw [hu_eq] at hu_lbl hidx_eq hpt_eq hE_eq hY_eq
    simp only [labelCodeOf, Prod.mk.injEq] at hu_lbl
    unfold LabeledCrossing.encode
    simp only [Prod.mk.injEq, hW₀_lbl]
    exact ⟨hu_lbl.1.symm, hu_lbl.2.1.symm, hu_lbl.2.2.symm, hidx_eq, hpt_eq, hE_eq, hY_eq⟩
  refine ⟨by change IsRegCode γ u_raw; rw [← hW₀_eq_u]; exact isRegCode_of_regular W₀ hW₀_reg, ?_⟩
  have huniq : ∃! n : ℤ, codeShift γ n u_raw ∈ fundDomCode γ :=
    ⟨k, hfd_k, fun n hn => codeShift_fundDom_unique hu_idx hn hfd_k⟩
  have hfund : unstableShiftFund γ t c = codeShift γ k u_raw := by
    unfold unstableShiftFund codeToFund
    change (if h : ∃! n : ℤ, codeShift γ n u_raw ∈ fundDomCode γ then
      codeShift γ (Classical.choose h.exists) u_raw else sentinelCode) = codeShift γ k u_raw
    simp only [huniq, ↓reduceDIte]
    rw [huniq.unique (Classical.choose_spec huniq.exists) hfd_k]
  rw [hfund, ← hW₀_eq_u, hW₀_enc, ← codeShift_add_of_idx_lt w (by
    have hb : w.1 = W.label.schedule.isAlternating := congrArg Prod.fst hw_lbl
    rw [hb, codeSchedule_eq_of_valid W.label.valid_schedule]
    exact Nat.mod_lt _ W.label.schedule.period_pos) k (-k), add_neg_cancel]
  rfl

/-! ### 2. Marginal Boundary Null (`norm2 (codeShift j c).E = 1` has measure `0`) -/

lemma marginal_boundary_null_of_ac {γ : ℝ} (L : RigidityLabel γ) {ν : Measure CrossingCode}
    (hac : ν.map (codeToCoord L) ≪ (crossingRef L.schedule).restrict (fundDomCoord L))
    (hsupp : ν { c | labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) ∧
      IsRegCode γ c ∧ c ∈ fundDomCode γ }ᶜ = 0) :
    ν { c | ∃ j : ℤ, norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } = 0 := by
  have hU : { c : CrossingCode | ∃ j : ℤ, norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } =
      ⋃ j : ℤ, { c : CrossingCode | norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } := by
    ext c; simp
  rw [hU]
  refine measure_iUnion_null fun j => ?_
  let S_good : Set CrossingCode := { c | labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) ∧
    IsRegCode γ c ∧ c ∈ fundDomCode γ }
  have hsub : { c : CrossingCode | norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } ⊆
      ({ c : CrossingCode | norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } ∩ S_good) ∪ S_goodᶜ := by
    intro c hc
    by_cases h : c ∈ S_good
    · exact Or.inl ⟨hc, h⟩
    · exact Or.inr h
  refine measure_mono_null hsub (measure_union_null ?_ hsupp)
  let B_j : Set (CrossingCoord L.schedule) :=
    { y | y ∈ fundDomCoord L ∧ norm2 (codeShift γ j (coordToCode L y)).2.2.2.2.2.1 = 1 }
  have hBm : MeasurableSet B_j := by
    have hE_m : Measurable (fun y : CrossingCoord L.schedule =>
        norm2 (codeShift γ j (coordToCode L y)).2.2.2.2.2.1) := by
      have h1 : Measurable (fun y : CrossingCoord L.schedule =>
          (codeShift γ j (coordToCode L y)).2.2.2.2.2.1) :=
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp
          ((measurable_codeShift γ j).comp (measurable_coordToCode L))
      unfold norm2 normSq2
      exact Real.continuous_sqrt.measurable.comp ((h1.fst.pow_const 2).add (h1.snd.pow_const 2))
    exact (measurableSet_fundDomCoord L).inter (hE_m (measurableSet_singleton 1))
  have hpre : { c : CrossingCode | norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } ∩ S_good ⊆
      codeToCoord L ⁻¹' B_j := by
    rintro c ⟨hc1, hlbl, hreg, hfd⟩
    obtain ⟨X, χ, hXL, hX_enc, hX_reg⟩ := crossing_of_isRegCode_label_2b L hlbl hreg
    subst hXL
    have henc_data := codeToCoord_encode_of_label (L := X.label) rfl hX_reg
    rw [hX_enc] at henc_data
    have hcc : coordToCode X.label (codeToCoord X.label c) = c := henc_data.1
    have hmem : codeToCoord X.label c ∈ fundDomCoord X.label := by
      have hreg_x : (codeToCoord X.label c).1.1 ∈ scheduleRegSet X.label.scale X.label.schedule :=
        henc_data.2.2
      refine ⟨hreg_x, ?_, fun k => ?_⟩
      · have hE0 : coordE X.label.scale X.label.schedule X.label.multiplier (codeToCoord X.label c) = c.2.2.2.2.2.1 :=
          congrArg (fun w => w.2.2.2.2.2.1) hcc
        rw [hE0]; exact hfd.1
      · have hiter := codeShift_coordToCode X.label hreg_x ((k + 1 : ℕ) : ℤ)
        rw [hcc] at hiter
        have hE := coordE_dateShiftCoord_nat X.label.multiplier_ne_zero hreg_x (k + 1)
        have hE' : ((codeShiftFwd γ)^[k + 1] c).2.2.2.2.2.1 =
            coordE X.label.scale X.label.schedule X.label.multiplier
              (dateShiftCoord X.label.scale X.label.schedule ((k + 1 : ℕ) : ℤ) (codeToCoord X.label c)) :=
          congrArg (fun w => w.2.2.2.2.2.1) hiter
        rw [← hE, ← hE']; exact hfd.2 k
    exact ⟨hmem, by rw [hcc]; exact hc1⟩
  refine measure_mono_null hpre ?_
  rw [← Measure.map_apply (measurable_codeToCoord L) hBm]
  apply hac
  rw [Measure.restrict_apply hBm]
  have hsub_B : B_j ∩ fundDomCoord L ⊆
      { y : CrossingCoord L.schedule | y.1.1 ∈ scheduleRegSet L.scale L.schedule ∧
        norm2 (coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule j y)) = 1 } := by
    rintro y ⟨⟨hfd, hnorm⟩, _⟩
    refine ⟨hfd.1, ?_⟩
    have hsh := codeShift_coordToCode L hfd.1 j
    have hE : (codeShift γ j (coordToCode L y)).2.2.2.2.2.1 =
        coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule j y) :=
      congrArg (fun w => w.2.2.2.2.2.1) hsh
    rw [← hE]; exact hnorm
  refine measure_mono_null hsub_B ?_
  have hm_set : MeasurableSet { y : CrossingCoord L.schedule |
      y.1.1 ∈ scheduleRegSet L.scale L.schedule ∧
      norm2 (coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule j y)) = 1 } := by
    have hE_m : Measurable (fun y : CrossingCoord L.schedule =>
        norm2 (coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule j y))) := by
      have h1 := (measurable_coordE L.scale L.schedule L.multiplier).comp
        (measurable_dateShiftCoord L.scale L.schedule j)
      unfold norm2 normSq2
      exact Real.continuous_sqrt.measurable.comp ((h1.fst.pow_const 2).add (h1.snd.pow_const 2))
    exact ((measurable_fst.comp measurable_fst) (measurableSet_scheduleRegSet L.scale L.schedule)).inter
      (hE_m (measurableSet_singleton 1))
  unfold crossingRef
  rw [Measure.prod_apply hm_set]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm_set)).mpr ?_
  refine Eventually.of_forall fun q => ?_
  by_cases hreg : q.1 ∈ scheduleRegSet L.scale L.schedule
  · have hsub_fib : Prod.mk q ⁻¹' { y : CrossingCoord L.schedule |
        y.1.1 ∈ scheduleRegSet L.scale L.schedule ∧
        norm2 (coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule j y)) = 1 } ⊆
        { u : ℝ | u = Real.log (norm2 (coordE L.scale L.schedule L.multiplier
          (dateShiftCoord L.scale L.schedule j (q, 0)))) } := by
      intro u hu
      have hnorm : norm2 (coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule j (q, u))) = 1 :=
        hu.2
      have hscale : coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule j (q, u)) =
          Real.exp (-u) • coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule j (q, 0)) := by
        have hstep : ∀ (k : ℤ), (dateShiftCoord L.scale L.schedule k (q, u)).1 =
            (dateShiftCoord L.scale L.schedule k (q, 0)).1 ∧
            (dateShiftCoord L.scale L.schedule k (q, u)).2 =
              (dateShiftCoord L.scale L.schedule k (q, 0)).2 + u := fun k => by
          have h1 : ∀ (f : ((Fin L.schedule.period × RadianTorus) × Bool) → ((Fin L.schedule.period × RadianTorus) × Bool))
              (g : ((Fin L.schedule.period × RadianTorus) × Bool) → ℝ) (m : ℕ),
              ((fun p : CrossingCoord L.schedule => (f p.1, p.2 + g p.1))^[m] (q, u)).1 =
                ((fun p : CrossingCoord L.schedule => (f p.1, p.2 + g p.1))^[m] (q, 0)).1 ∧
              ((fun p : CrossingCoord L.schedule => (f p.1, p.2 + g p.1))^[m] (q, u)).2 =
                ((fun p : CrossingCoord L.schedule => (f p.1, p.2 + g p.1))^[m] (q, 0)).2 + u := by
            intro f g m; induction m with
            | zero => simp
            | succ m ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact ⟨by dsimp only; rw [ih.1], by dsimp only; rw [ih.1, ih.2]; ring⟩
          cases k with
          | ofNat m =>
            change ((fun p : CrossingCoord L.schedule =>
              (orientedBaseMap L.scale L.schedule p.1, p.2 + logDerivY L.scale L.schedule p.1.1))^[m] (q, u)).1 = _ ∧ _
            exact h1 (orientedBaseMap L.scale L.schedule) (fun p => logDerivY L.scale L.schedule p.1) m
          | negSucc m =>
            change ((fun p : CrossingCoord L.schedule =>
              ((scheduleInvMap L.scale L.schedule p.1.1,
                if orientFlipInv L.scale L.schedule p.1.1 then p.1.2 else !p.1.2),
               p.2 + logInvDerivY L.scale L.schedule p.1.1))^[m + 1] (q, u)).1 = _ ∧ _
            exact h1 (fun p => (scheduleInvMap L.scale L.schedule p.1,
              if orientFlipInv L.scale L.schedule p.1 then p.2 else !p.2))
              (fun p => logInvDerivY L.scale L.schedule p.1) (m + 1)
        have hst := hstep j
        rw [coordE_eq_smul_scheduleESel, coordE_eq_smul_scheduleESel, hst.1, hst.2, smul_smul]
        congr 1; rw [neg_add, Real.exp_add]; ring
      rw [hscale, norm2_smul, abs_of_pos (Real.exp_pos _)] at hnorm
      have hexp : Real.exp u = norm2 (coordE L.scale L.schedule L.multiplier
          (dateShiftCoord L.scale L.schedule j (q, 0))) := by
        have := congrArg (fun x => Real.exp u * x) hnorm
        rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
        exact this.symm
      change u = Real.log (norm2 (coordE L.scale L.schedule L.multiplier
          (dateShiftCoord L.scale L.schedule j (q, 0))))
      rw [← hexp, Real.log_exp]
    exact measure_mono_null hsub_fib (by simp)
  · have hempty : Prod.mk q ⁻¹' { y : CrossingCoord L.schedule |
        y.1.1 ∈ scheduleRegSet L.scale L.schedule ∧
        norm2 (coordE L.scale L.schedule L.multiplier (dateShiftCoord L.scale L.schedule j y)) = 1 } = ∅ := by
      ext u; simp [hreg]
    change (volume : Measure ℝ) (Prod.mk q ⁻¹' _) = 0
    rw [hempty, measure_empty]

lemma F_boundary_null {γ : ℝ} {L₁ L₂ : RigidityLabel γ} (F : FixedLabelMatchLaw γ L₁ L₂) :
    F.μ { p : CrossingCode × CrossingCode |
      (∃ j : ℤ, norm2 (codeShift γ j p.1).2.2.2.2.2.1 = 1) ∨
      (∃ j : ℤ, norm2 (codeShift γ j p.2).2.2.2.2.2.1 = 1) } = 0 := by
  have h1 : F.μ.fst { c | ∃ j : ℤ, norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } = 0 := by
    refine marginal_boundary_null_of_ac L₁ F.ac₁ ?_
    rw [Measure.fst, Measure.map_apply measurable_fst (by
      have hreg := measurableSet_isRegCode γ
      have hfd := measurableSet_fundDomCode γ
      have hlbl : MeasurableSet { c : CrossingCode |
          labelCodeOf c = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) } :=
        measurable_labelCodeOf (measurableSet_singleton _)
      exact (hlbl.inter (hreg.inter hfd)).compl)]
    refine measure_mono_null (fun p hp => ?_) F.supp
    intro h; exact hp ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩
  have h2 : F.μ.snd { c | ∃ j : ℤ, norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } = 0 := by
    refine marginal_boundary_null_of_ac L₂ F.ac₂ ?_
    rw [Measure.snd, Measure.map_apply measurable_snd (by
      have hreg := measurableSet_isRegCode γ
      have hfd := measurableSet_fundDomCode γ
      have hlbl : MeasurableSet { c : CrossingCode |
          labelCodeOf c = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) } :=
        measurable_labelCodeOf (measurableSet_singleton _)
      exact (hlbl.inter (hreg.inter hfd)).compl)]
    refine measure_mono_null (fun p hp => ?_) F.supp
    intro h; exact hp ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  have hbm : MeasurableSet { c : CrossingCode | ∃ j : ℤ, norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } := by
    have hU : { c : CrossingCode | ∃ j : ℤ, norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } =
        ⋃ j : ℤ, { c : CrossingCode | norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 } := by ext c; simp
    rw [hU]
    refine MeasurableSet.iUnion fun j => ?_
    have hE_m : Measurable (fun c : CrossingCode => norm2 (codeShift γ j c).2.2.2.2.2.1) := by
      have h1 := (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_codeShift γ j)
      unfold norm2 normSq2
      exact Real.continuous_sqrt.measurable.comp ((h1.fst.pow_const 2).add (h1.snd.pow_const 2))
    exact hE_m (measurableSet_singleton 1)
  have hsub : { p : CrossingCode × CrossingCode |
      (∃ j : ℤ, norm2 (codeShift γ j p.1).2.2.2.2.2.1 = 1) ∨
      (∃ j : ℤ, norm2 (codeShift γ j p.2).2.2.2.2.2.1 = 1) } =
      (Prod.fst ⁻¹' { c | ∃ j : ℤ, norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 }) ∪
      (Prod.snd ⁻¹' { c | ∃ j : ℤ, norm2 (codeShift γ j c).2.2.2.2.2.1 = 1 }) := by
    ext p; rfl
  rw [hsub]
  refine measure_union_null ?_ ?_
  · rw [← Measure.map_apply measurable_fst hbm]; exact h1
  · rw [← Measure.map_apply measurable_snd hbm]; exact h2

/-! ### 3. Continuity of `codeShift` on Fixed-Label `CrossingCodePE` -/

/-- Fixed-label `(Fin d.period × RadianTorus × (ℝ × ℝ))` date shift (acts identically to `codeShift`). -/
def codeShiftPE {γ : ℝ} (L : RigidityLabel γ) (k : ℤ)
    (q : Fin L.schedule.period × RadianTorus × (ℝ × ℝ)) :
    Fin L.schedule.period × RadianTorus × (ℝ × ℝ) :=
  let c : CrossingCode :=
    (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0))
  let c' := codeShift γ k c
  (⟨c'.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c'.2.2.2.2.1, c'.2.2.2.2.2.1)

lemma continuous_scheduleMap_fixed (A : ℝ) (d : SineSchedule) :
    Continuous (scheduleMap A d) := by
  have hsin : Continuous sineRad := Real.continuous_sin.quotient_liftOn' _
  have hi : Continuous (fun z : Fin d.period × RadianTorus =>
      (⟨(z.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
    (continuous_of_discreteTopology (f := fun i : Fin d.period =>
      (⟨(i.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp continuous_fst
  have hq : Continuous (fun z : Fin d.period × RadianTorus => z.2.1) := continuous_fst.comp continuous_snd
  have hp : Continuous (fun z : Fin d.period × RadianTorus => z.2.2) := continuous_snd.comp continuous_snd
  have hent : Continuous (fun z : Fin d.period × RadianTorus => d.entry z.1.val) :=
    (continuous_of_discreteTopology (f := fun i : Fin d.period => d.entry i.val)).comp continuous_fst
  have hq' : Continuous (fun z : Fin d.period × RadianTorus =>
      z.2.1 + z.2.1 - z.2.2 + ((A * d.entry z.1.val * sineRad z.2.1 : ℝ) : RadianCircle)) :=
    ((hq.add hq).sub hp).add (QuotientAddGroup.continuous_mk.comp
      ((continuous_const.mul hent).mul (hsin.comp hq)))
  exact hi.prodMk (hq'.prodMk hq)

lemma continuous_scheduleInvMap_fixed (A : ℝ) (d : SineSchedule) :
    Continuous (scheduleInvMap A d) := by
  have hrev : Continuous (scheduleRev d) := by
    have hi : Continuous (fun z : Fin d.period × RadianTorus => revSheet d z.1) :=
      (continuous_of_discreteTopology (f := revSheet d)).comp continuous_fst
    exact hi.prodMk ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))
  exact hrev.comp ((continuous_scheduleMap_fixed A d).comp hrev)

lemma continuous_codeShiftPE {γ : ℝ} (L : RigidityLabel γ) (k : ℤ) :
    Continuous (codeShiftPE L k) := by
  let stepFwd : Fin L.schedule.period × RadianTorus × (ℝ × ℝ) → Fin L.schedule.period × RadianTorus × (ℝ × ℝ) :=
    fun q =>
      let z' := scheduleMap L.scale L.schedule (q.1, q.2.1)
      let M := scheduleDerivMat L.scale L.schedule (q.1, q.2.1)
      (z'.1, z'.2, matApp M q.2.2)
  let stepBwd : Fin L.schedule.period × RadianTorus × (ℝ × ℝ) → Fin L.schedule.period × RadianTorus × (ℝ × ℝ) :=
    fun q =>
      let z' := scheduleInvMap L.scale L.schedule (q.1, q.2.1)
      let M := scheduleInvDerivMat L.scale L.schedule (q.1, q.2.1)
      (z'.1, z'.2, matApp M q.2.2)
  have hcos : Continuous cosRad := Real.continuous_cos.quotient_liftOn' _
  have hcont_matApp : ∀ (f : Fin L.schedule.period × RadianTorus → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, Continuous (fun z => f z i j)) →
      Continuous (fun q : Fin L.schedule.period × RadianTorus × (ℝ × ℝ) => matApp (f (q.1, q.2.1)) q.2.2) := by
    intro f hf
    have hz : Continuous (fun q : Fin L.schedule.period × RadianTorus × (ℝ × ℝ) => (q.1, q.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hv1 : Continuous (fun q : Fin L.schedule.period × RadianTorus × (ℝ × ℝ) => q.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hv2 : Continuous (fun q : Fin L.schedule.period × RadianTorus × (ℝ × ℝ) => q.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    exact (((hf 0 0).comp hz |>.mul hv1).add ((hf 0 1).comp hz |>.mul hv2)).prodMk
      (((hf 1 0).comp hz |>.mul hv1).add ((hf 1 1).comp hz |>.mul hv2))
  have hDF_c : ∀ i j, Continuous (fun z : Fin L.schedule.period × RadianTorus =>
      scheduleDerivMat L.scale L.schedule z i j) := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [scheduleDerivMat]
    · exact continuous_const.add ((continuous_const.mul
        ((continuous_of_discreteTopology (f := fun i : Fin L.schedule.period => L.schedule.entry i.val)).comp continuous_fst)).mul
        (hcos.comp (continuous_fst.comp continuous_snd)))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hDFi_c : ∀ i j, Continuous (fun z : Fin L.schedule.period × RadianTorus =>
      scheduleInvDerivMat L.scale L.schedule z i j) := fun i j => by
    have hinv_eq : ∀ z, scheduleInvDerivMat L.scale L.schedule z =
        (!![0, 1; -1, 2 + L.scale * L.schedule.entry (scheduleInvMap L.scale L.schedule z).1.val *
          cosRad (scheduleInvMap L.scale L.schedule z).2.1] : Matrix (Fin 2) (Fin 2) ℝ) := fun z => by
      unfold scheduleInvDerivMat
      refine Matrix.inv_eq_right_inv
        (A := scheduleDerivMat L.scale L.schedule (scheduleInvMap L.scale L.schedule z)) ?_
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [scheduleDerivMat, Matrix.mul_apply, Fin.sum_univ_two]
    simp_rw [hinv_eq]
    fin_cases i <;> fin_cases j <;> simp
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.add ((continuous_const.mul
        (((continuous_of_discreteTopology (f := fun i : Fin L.schedule.period => L.schedule.entry i.val)).comp continuous_fst).comp
          (continuous_scheduleInvMap_fixed _ _))).mul
        (hcos.comp ((continuous_fst.comp continuous_snd).comp (continuous_scheduleInvMap_fixed _ _))))
  have hstepFwd_c : Continuous stepFwd := by
    have hz : Continuous (fun q : Fin L.schedule.period × RadianTorus × (ℝ × ℝ) =>
        scheduleMap L.scale L.schedule (q.1, q.2.1)) :=
      (continuous_scheduleMap_fixed L.scale L.schedule).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_fst.comp hz).prodMk ((continuous_snd.comp hz).prodMk (hcont_matApp _ hDF_c))
  have hstepBwd_c : Continuous stepBwd := by
    have hz : Continuous (fun q : Fin L.schedule.period × RadianTorus × (ℝ × ℝ) =>
        scheduleInvMap L.scale L.schedule (q.1, q.2.1)) :=
      (continuous_scheduleInvMap_fixed L.scale L.schedule).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_fst.comp hz).prodMk ((continuous_snd.comp hz).prodMk (hcont_matApp _ hDFi_c))
  have heq : codeShiftPE L k = match k with
      | Int.ofNat m => stepFwd^[m]
      | Int.negSucc m => stepBwd^[m + 1] := by
    funext q
    have h1 : ∀ m : ℕ, codeShiftPE L (Int.ofNat m) q = stepFwd^[m] q := fun m => by
      induction m with
      | zero =>
        dsimp only [codeShiftPE, codeShift, Function.iterate_zero_apply]
        apply Prod.ext; · exact Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
        · rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ← ih]
        dsimp only [codeShiftPE, codeShift, stepFwd]
        set c_m := (codeShiftFwd γ)^[m] (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0))
        have hb : c_m.1 = L.schedule.isAlternating := by
          have : ∀ r : ℕ, ((codeShiftFwd γ)^[r] (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0))).1 =
              L.schedule.isAlternating := fun r => by induction r with | zero => rfl | succ r h => rw [Function.iterate_succ_apply']; exact h
          exact this m
        have hA : c_m.2.1 = L.scale := by
          have : ∀ r : ℕ, ((codeShiftFwd γ)^[r] (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0))).2.1 =
              L.scale := fun r => by induction r with | zero => rfl | succ r h => rw [Function.iterate_succ_apply']; exact h
          exact this m
        have hstep : (codeShiftFwd γ)^[m + 1] (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0)) =
            codeShiftFwd γ c_m := Function.iterate_succ_apply' (codeShiftFwd γ) m _
        have hcm_step : ∀ w : CrossingCode, w.1 = L.schedule.isAlternating → w.2.1 = L.scale →
            (⟨(codeShiftFwd γ w).2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩,
              (codeShiftFwd γ w).2.2.2.2.1, (codeShiftFwd γ w).2.2.2.2.2.1) =
            stepFwd (⟨w.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, w.2.2.2.2.1, w.2.2.2.2.2.1) := by
          rintro ⟨wb, wA, wa, wi, wpt, wE, wY⟩ hwb hwA
          dsimp only at hwb hwA; subst hwb; subst hwA
          rcases L.valid_schedule with hs | hs <;> cases L <;> dsimp only at hs ⊢ <;> subst hs
          · simp [codeShiftFwd, codePoint, codeSchedule, stepFwd, SineSchedule.isAlternating, Nat.mod_eq_of_lt]
          · simp [codeShiftFwd, codePoint, codeSchedule, stepFwd, SineSchedule.isAlternating, Nat.mod_eq_of_lt]
        have hres := hcm_step c_m hb hA
        apply Prod.ext
        · apply Fin.ext; dsimp only; rw [hstep]; exact congrArg (fun p => p.1.val) hres
        · apply Prod.ext
          · dsimp only; rw [hstep]; exact congrArg (fun p => p.2.1) hres
          · dsimp only; rw [hstep]; exact congrArg (fun p => p.2.2) hres
    have h2 : ∀ m : ℕ, codeShiftPE L (Int.negSucc m) q = stepBwd^[m + 1] q := fun m => by
      have hcm_step : ∀ w : CrossingCode, w.1 = L.schedule.isAlternating → w.2.1 = L.scale →
          (⟨(codeShiftBwd γ w).2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩,
            (codeShiftBwd γ w).2.2.2.2.1, (codeShiftBwd γ w).2.2.2.2.2.1) =
          stepBwd (⟨w.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, w.2.2.2.2.1, w.2.2.2.2.2.1) := by
        rintro ⟨wb, wA, wa, wi, wpt, wE, wY⟩ hwb hwA
        dsimp only at hwb hwA; subst hwb; subst hwA
        rcases L.valid_schedule with hs | hs <;> cases L <;> dsimp only at hs ⊢ <;> subst hs
        · simp [codeShiftBwd, codePoint, codeSchedule, stepBwd, SineSchedule.isAlternating, Nat.mod_eq_of_lt]
        · simp [codeShiftBwd, codePoint, codeSchedule, stepBwd, SineSchedule.isAlternating, Nat.mod_eq_of_lt]
      induction m with
      | zero =>
        dsimp only [codeShiftPE, codeShift, Function.iterate_one]
        have h0 := hcm_step (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0)) rfl rfl
        have hq : (⟨q.1.val % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, q.2.1, q.2.2) = q := by
          apply Prod.ext; · exact Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
          · rfl
        rwa [hq] at h0
      | succ m ih =>
        rw [Function.iterate_succ_apply' stepBwd (m + 1), ← ih]
        dsimp only [codeShiftPE, codeShift]
        set c_m := (codeShiftBwd γ)^[m + 1] (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0))
        have hb : c_m.1 = L.schedule.isAlternating := by
          have : ∀ r : ℕ, ((codeShiftBwd γ)^[r] (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0))).1 =
              L.schedule.isAlternating := fun r => by induction r with | zero => rfl | succ r h => rw [Function.iterate_succ_apply']; exact h
          exact this (m + 1)
        have hA : c_m.2.1 = L.scale := by
          have : ∀ r : ℕ, ((codeShiftBwd γ)^[r] (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0))).2.1 =
              L.scale := fun r => by induction r with | zero => rfl | succ r h => rw [Function.iterate_succ_apply']; exact h
          exact this (m + 1)
        have hstep : (codeShiftBwd γ)^[m + 2] (L.schedule.isAlternating, L.scale, L.multiplier, q.1.val, q.2.1, q.2.2, (0, 0)) =
            codeShiftBwd γ c_m := Function.iterate_succ_apply' (codeShiftBwd γ) (m + 1) _
        have hres := hcm_step c_m hb hA
        apply Prod.ext
        · apply Fin.ext; dsimp only; rw [hstep]; exact congrArg (fun p => p.1.val) hres
        · apply Prod.ext
          · dsimp only; rw [hstep]; exact congrArg (fun p => p.2.1) hres
          · dsimp only; rw [hstep]; exact congrArg (fun p => p.2.2) hres
    cases k with
    | ofNat m => exact h1 m
    | negSucc m => exact h2 m
  rw [heq]
  cases k with
  | ofNat m => exact hstepFwd_c.iterate m
  | negSucc m => exact hstepBwd_c.iterate (m + 1)

end SmallParameterStandardMap.Rigidity.R11
