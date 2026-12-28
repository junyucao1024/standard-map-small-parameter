module

public import SmallParameterStandardMap.TwoPeak.R18.Step5c_ScheduleConjugacy

@[expose] public section

/-!
# `R18` Step 5d: `mkLimitingCrossing` & Integer Date Shifts (`R18` L102–110)

Constructs the canonical total measurable `LabeledCrossing (D_minus / D_plus)` constructor
`mkLimitingCrossing`, proves its equivariance under `heightShift`, and characterizes integer
date shifts `LabeledCrossing.shiftDate` on `CrossingCode`, proving `measurableCrossingRV_shiftDate`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Canonical Measurable `LabeledCrossing` Constructor `mkLimitingCrossing` -/

/-- Canonical total measurable constructor producing a `LabeledCrossing (D_minus / D_plus)` from
an inward state `w : LimitingState` and an inward tangent vector `E : ℝ × ℝ`. -/
noncomputable def mkLimitingCrossing {D_plus D_minus C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) (w : LimitingState) (E : ℝ × ℝ) :
    LabeledCrossing (D_minus / D_plus) :=
  let lbl := limLabel hDp hDm isLeft w
  let Y₀ := (limSys D_plus D_minus hC).Y_dir w
  let d := lbl.multiplier * det2 E Y₀
  { label := lbl
    point := limPointAt (D_minus / D_plus) w.1 w
    E := if d = 0 then (1, 0) else E
    Y := if d = 0 then (0, (lbl.multiplier)⁻¹) else d⁻¹ • Y₀
    bracket_one := by
      by_cases hd : d = 0
      · simp only [hd, ↓reduceIte, det2, one_mul, mul_zero, sub_zero]
        exact mul_inv_cancel₀ lbl.multiplier_ne_zero
      · simp only [hd, ↓reduceIte, det2_smul_right]
        dsimp only [d]
        have hEY : det2 E Y₀ ≠ 0 := right_ne_zero_of_mul hd
        field_simp [lbl.multiplier_ne_zero, hEY] }

lemma measurableCrossingRV_mkLimitingCrossing {Ω : Type*} [MeasurableSpace Ω]
    {D_plus D_minus C : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) {W : Ω → LimitingState} {E : Ω → ℝ × ℝ}
    (hW : Measurable W) (hE : Measurable E) :
    MeasurableCrossingRV (fun ω => mkLimitingCrossing hDp hDm hC isLeft (W ω) (E ω)) := by
  have hpos : MeasurableSet { ω : Ω | 0 < (W ω).1 } := (measurable_fst.comp hW) measurableSet_Ioi
  have hm_alt : Measurable fun ω =>
      (limSchedule (D_minus / D_plus) (W ω).1).isAlternating := by
    have heq : (fun ω => (limSchedule (D_minus / D_plus) (W ω).1).isAlternating) =
        fun ω => if 0 < (W ω).1 then false else true := by
      funext ω; dsimp [limSchedule]; split_ifs <;> rfl
    rw [heq]; exact Measurable.ite hpos measurable_const measurable_const
  have hm_sc : Measurable fun ω => limScale D_plus D_minus (W ω) :=
    (measurable_limScale D_plus D_minus).comp hW
  have hm_mu : Measurable fun ω => limMult isLeft (W ω).1 :=
    (measurable_limMult isLeft).comp (measurable_fst.comp hW)
  have hm_idx : Measurable fun ω => limIdxValAt (W ω).1 (W ω).2.1 :=
    Measurable.ite hpos measurable_const
      (Measurable.ite ((measurable_fst.comp (measurable_snd.comp hW))
        (MeasurableSingletonClass.measurableSet_singleton true)) measurable_const measurable_const)
  have hm_pt : Measurable fun ω => (W ω).2.2 := measurable_snd.comp (measurable_snd.comp hW)
  have hm_Y₀ : Measurable fun ω => (limSys D_plus D_minus hC).Y_dir (W ω) :=
    (limSys D_plus D_minus hC).measurable_Y_dir.comp hW
  have hm_d : Measurable fun ω =>
      limMult isLeft (W ω).1 * det2 (E ω) ((limSys D_plus D_minus hC).Y_dir (W ω)) :=
    hm_mu.mul (((measurable_fst.comp hE).mul (measurable_snd.comp hm_Y₀)).sub
      ((measurable_snd.comp hE).mul (measurable_fst.comp hm_Y₀)))
  have hd0 : MeasurableSet
      { ω : Ω | limMult isLeft (W ω).1 * det2 (E ω) ((limSys D_plus D_minus hC).Y_dir (W ω)) = 0 } :=
    hm_d (MeasurableSingletonClass.measurableSet_singleton 0)
  have hm_E' : Measurable fun ω =>
      if limMult isLeft (W ω).1 * det2 (E ω) ((limSys D_plus D_minus hC).Y_dir (W ω)) = 0 then
        ((1 : ℝ), (0 : ℝ))
      else E ω :=
    Measurable.ite hd0 measurable_const hE
  have hm_Y' : Measurable fun ω =>
      if limMult isLeft (W ω).1 * det2 (E ω) ((limSys D_plus D_minus hC).Y_dir (W ω)) = 0 then
        ((0 : ℝ), (limMult isLeft (W ω).1)⁻¹)
      else (limMult isLeft (W ω).1 * det2 (E ω) ((limSys D_plus D_minus hC).Y_dir (W ω)))⁻¹ •
        (limSys D_plus D_minus hC).Y_dir (W ω) :=
    Measurable.ite hd0 (measurable_const.prodMk hm_mu.inv)
      ((hm_d.inv.mul (measurable_fst.comp hm_Y₀)).prodMk (hm_d.inv.mul (measurable_snd.comp hm_Y₀)))
  exact hm_alt.prodMk (hm_sc.prodMk (hm_mu.prodMk (hm_idx.prodMk (hm_pt.prodMk (hm_E'.prodMk hm_Y')))))

theorem mkLimitingCrossing_regular {D_plus D_minus C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) {w : LimitingState} {E : ℝ × ℝ} {c : ℝ}
    (hw : w ∈ (limSys D_plus D_minus hC).oseledetsSet)
    (hχ : 0 < (limSys D_plus D_minus hC).chi w)
    (hc : c ≠ 0) (hE : E = c • (limSys D_plus D_minus hC).E_dir w) :
    let X := mkLimitingCrossing hDp hDm hC isLeft w E
    X.E = E ∧
    X.Y = (X.label.multiplier * det2 E ((limSys D_plus D_minus hC).Y_dir w))⁻¹ •
      (limSys D_plus D_minus hC).Y_dir w ∧
    IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y
      ((limSys D_plus D_minus hC).chi w) := by
  have hsp := (limSys D_plus D_minus hC).pos_chi_splitting hw hχ
  have hd_ne : (limLabel hDp hDm isLeft w).multiplier *
      det2 E ((limSys D_plus D_minus hC).Y_dir w) ≠ 0 := by
    rw [hE, det2_smul_left]
    exact mul_ne_zero (limMult_ne_zero isLeft w.1) (mul_ne_zero hc hsp.1)
  have hE_eq : (mkLimitingCrossing hDp hDm hC isLeft w E).E = E := by
    dsimp only [mkLimitingCrossing]; exact ite_eq_right_iff.mpr fun h0 => absurd h0 hd_ne
  have hY_eq : (mkLimitingCrossing hDp hDm hC isLeft w E).Y =
      ((limLabel hDp hDm isLeft w).multiplier *
        det2 E ((limSys D_plus D_minus hC).Y_dir w))⁻¹ •
        (limSys D_plus D_minus hC).Y_dir w := by
    dsimp only [mkLimitingCrossing]; exact ite_eq_right_iff.mpr fun h0 => absurd h0 hd_ne
  refine ⟨hE_eq, hY_eq, ?_⟩
  rw [hE_eq, hY_eq, hE]
  exact isScheduleRegular_smul (limSys_isScheduleRegular hDp hC hw hχ)
    hc (inv_ne_zero (hE ▸ hd_ne))

private lemma labeledCrossing_eq_of_same_base {γ : ℝ} {lbl : RigidityLabel γ}
    {pt : Fin lbl.schedule.period × RadianTorus} {E₁ Y₁ E₂ Y₂ : ℝ × ℝ}
    {hb₁ : lbl.multiplier * det2 E₁ Y₁ = 1} {hb₂ : lbl.multiplier * det2 E₂ Y₂ = 1}
    (hE : E₁ = E₂) (hY : Y₁ = Y₂) :
    ({ label := lbl, point := pt, E := E₁, Y := Y₁, bracket_one := hb₁ } : LabeledCrossing γ) =
      { label := lbl, point := pt, E := E₂, Y := Y₂, bracket_one := hb₂ } := by
  subst hE hY; rfl

lemma mkLimitingCrossing_heightShift {D_plus D_minus C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) (w : LimitingState) (E : ℝ × ℝ) (r : ℝ)
    (hd : (limLabel hDp hDm isLeft w).multiplier *
      det2 E ((limSys D_plus D_minus hC).Y_dir w) ≠ 0) :
    mkLimitingCrossing hDp hDm hC isLeft w (Real.exp (-r) • E) =
      (mkLimitingCrossing hDp hDm hC isLeft w E).heightShift r := by
  have hd_r : (limLabel hDp hDm isLeft w).multiplier *
      det2 (Real.exp (-r) • E) ((limSys D_plus D_minus hC).Y_dir w) ≠ 0 := by
    rw [det2_smul_left, ← mul_assoc, mul_comm _ (Real.exp (-r)), mul_assoc]
    exact mul_ne_zero (Real.exp_ne_zero _) hd
  unfold mkLimitingCrossing LabeledCrossing.heightShift
  dsimp only
  refine labeledCrossing_eq_of_same_base ?_ ?_
  · rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hd_r,
      ite_eq_right_iff.mpr fun h0 => absurd h0 hd]
  · rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hd_r,
      ite_eq_right_iff.mpr fun h0 => absurd h0 hd, det2_smul_left, smul_smul]
    congr 1
    rw [← mul_assoc, mul_comm _ (Real.exp (-r)), mul_assoc, mul_inv, Real.exp_neg, inv_inv]

/-! ## 2. Integer Date Shifts on `CrossingCode` and `LabeledCrossing` -/

/-- Two-sided integer iterate of `scheduleMap` / `scheduleInvMap`. -/
noncomputable def scheduleShiftPoint (A : ℝ) (d : SineSchedule) :
    ℤ → (Fin d.period × RadianTorus) → (Fin d.period × RadianTorus)
  | Int.ofNat m, z => (scheduleMap A d)^[m] z
  | Int.negSucc m, z => (scheduleInvMap A d)^[m + 1] z

/-- Two-sided integer derivative cocycle of `scheduleMap` / `scheduleInvMap`. -/
noncomputable def scheduleShiftCocycle (A : ℝ) (d : SineSchedule) :
    ℤ → (Fin d.period × RadianTorus) → Matrix (Fin 2) (Fin 2) ℝ
  | Int.ofNat m, z => cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z m
  | Int.negSucc m, z => cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z (m + 1)

lemma scheduleShiftCocycle_det_one (A : ℝ) (d : SineSchedule) (k : ℤ)
    (z : Fin d.period × RadianTorus) :
    (scheduleShiftCocycle A d k z).det = 1 := by
  have hgen : ∀ (f : Fin d.period × RadianTorus → Fin d.period × RadianTorus)
      (M : Fin d.period × RadianTorus → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ x, (M x).det = 1) → ∀ m : ℕ, (cocycleProdGen f M z m).det = 1 := by
    intro f M hM m; induction m with
    | zero => exact Matrix.det_one
    | succ m ih => dsimp [cocycleProdGen]; rw [Matrix.det_mul, hM _, ih, mul_one]
  cases k with
  | ofNat m => exact hgen _ _ (scheduleDerivMat_det A d) m
  | negSucc m => exact hgen _ _ (scheduleInvDerivMat_det A d) (m + 1)

lemma measurePreserving_scheduleShiftPoint (A : ℝ) (d : SineSchedule) (k : ℤ) :
    MeasurePreserving (scheduleShiftPoint A d k) (scheduleArea d) (scheduleArea d) := by
  cases k with
  | ofNat m => exact (measurePreserving_scheduleMap A d).iterate m
  | negSucc m => exact (measurePreserving_scheduleInvMap A d).iterate (m + 1)

lemma shiftDate_encode {γ : ℝ} (k : ℤ) (X : LabeledCrossing γ) :
    (X.shiftDate k).encode =
      let z_k := scheduleShiftPoint X.label.scale X.label.schedule k X.point
      let M_k := scheduleShiftCocycle X.label.scale X.label.schedule k X.point
      (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier,
        z_k.1.val, z_k.2, matApp M_k X.E, matApp M_k X.Y) := by
  have hfwd : ∀ (m : ℕ) (W : LabeledCrossing γ),
      (LabeledCrossing.stepFwd^[m] W).encode =
        let z_m := (scheduleMap W.label.scale W.label.schedule)^[m] W.point
        let M_m := cocycleProdGen (scheduleMap W.label.scale W.label.schedule)
          (scheduleDerivMat W.label.scale W.label.schedule) W.point m
        (W.label.schedule.isAlternating, W.label.scale, W.label.multiplier,
          z_m.1.val, z_m.2, matApp M_m W.E, matApp M_m W.Y) := by
    intro m; induction m with
    | zero =>
      intro W; simp [LabeledCrossing.encode, cocycleProdGen, show matApp 1 W.E = W.E from
        sl2MatApp_one W.E, show matApp 1 W.Y = W.Y from sl2MatApp_one W.Y]
    | succ m ih =>
      intro W
      rw [Function.iterate_succ_apply, ih W.stepFwd]
      let f := scheduleMap W.label.scale W.label.schedule
      let M := scheduleDerivMat W.label.scale W.label.schedule
      have hcoc : cocycleProdGen f M (f W.point) m * M W.point =
          cocycleProdGen f M W.point (m + 1) := by
        rw [← cocycleFwd_eq_cocycleProdGen, ← cocycleFwd_eq_cocycleProdGen]
        simpa only [Nat.add_comm 1 m, Function.iterate_one, cocycleFwd,
          Function.iterate_zero, id_eq, Matrix.mul_one] using
          (cocycleFwd_add f M W.point 1 m).symm
      have hE_s : matApp (cocycleProdGen f M (f W.point) m) (matApp (M W.point) W.E) =
          matApp (cocycleProdGen f M W.point (m + 1)) W.E := by
        rw [← hcoc]; exact (sl2MatApp_mul _ _ W.E).symm
      have hY_s : matApp (cocycleProdGen f M (f W.point) m) (matApp (M W.point) W.Y) =
          matApp (cocycleProdGen f M W.point (m + 1)) W.Y := by
        rw [← hcoc]; exact (sl2MatApp_mul _ _ W.Y).symm
      dsimp only [LabeledCrossing.stepFwd]
      rw [show (scheduleMap W.label.scale W.label.schedule)^[m]
          (scheduleMap W.label.scale W.label.schedule W.point) =
          (scheduleMap W.label.scale W.label.schedule)^[m + 1] W.point from
          (Function.iterate_succ_apply _ m _).symm, hE_s, hY_s]
  have hbwd : ∀ (m : ℕ) (W : LabeledCrossing γ),
      (LabeledCrossing.stepBwd^[m] W).encode =
        let z_m := (scheduleInvMap W.label.scale W.label.schedule)^[m] W.point
        let M_m := cocycleProdGen (scheduleInvMap W.label.scale W.label.schedule)
          (scheduleInvDerivMat W.label.scale W.label.schedule) W.point m
        (W.label.schedule.isAlternating, W.label.scale, W.label.multiplier,
          z_m.1.val, z_m.2, matApp M_m W.E, matApp M_m W.Y) := by
    intro m; induction m with
    | zero =>
      intro W; simp [LabeledCrossing.encode, cocycleProdGen, show matApp 1 W.E = W.E from
        sl2MatApp_one W.E, show matApp 1 W.Y = W.Y from sl2MatApp_one W.Y]
    | succ m ih =>
      intro W
      rw [Function.iterate_succ_apply, ih W.stepBwd]
      let f := scheduleInvMap W.label.scale W.label.schedule
      let M := scheduleInvDerivMat W.label.scale W.label.schedule
      have hcoc : cocycleProdGen f M (f W.point) m * M W.point =
          cocycleProdGen f M W.point (m + 1) := by
        rw [← cocycleFwd_eq_cocycleProdGen, ← cocycleFwd_eq_cocycleProdGen]
        simpa only [Nat.add_comm 1 m, Function.iterate_one, cocycleFwd,
          Function.iterate_zero, id_eq, Matrix.mul_one] using
          (cocycleFwd_add f M W.point 1 m).symm
      have hE_s : matApp (cocycleProdGen f M (f W.point) m) (matApp (M W.point) W.E) =
          matApp (cocycleProdGen f M W.point (m + 1)) W.E := by
        rw [← hcoc]; exact (sl2MatApp_mul _ _ W.E).symm
      have hY_s : matApp (cocycleProdGen f M (f W.point) m) (matApp (M W.point) W.Y) =
          matApp (cocycleProdGen f M W.point (m + 1)) W.Y := by
        rw [← hcoc]; exact (sl2MatApp_mul _ _ W.Y).symm
      dsimp only [LabeledCrossing.stepBwd]
      rw [show (scheduleInvMap W.label.scale W.label.schedule)^[m]
          (scheduleInvMap W.label.scale W.label.schedule W.point) =
          (scheduleInvMap W.label.scale W.label.schedule)^[m + 1] W.point from
          (Function.iterate_succ_apply _ m _).symm, hE_s, hY_s]
  cases k with
  | ofNat m => exact hfwd m X
  | negSucc m => exact hbwd (m + 1) X

private lemma measurable_scheduleMap_uncurry (d : SineSchedule) :
    Measurable fun p : ℝ × (Fin d.period × RadianTorus) => scheduleMap p.1 d p.2 := by
  have hm_idx : Measurable fun p : ℝ × (Fin d.period × RadianTorus) =>
      (⟨(p.2.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period) :=
    (measurable_of_finite fun i : Fin d.period =>
      (⟨(i.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)).comp
      (measurable_fst.comp measurable_snd)
  have hm_c : Measurable fun p : ℝ × (Fin d.period × RadianTorus) =>
      p.1 * d.entry p.2.1.val :=
    measurable_fst.mul ((measurable_of_finite fun i : Fin d.period => d.entry i.val).comp
      (measurable_fst.comp measurable_snd))
  exact hm_idx.prodMk
    (measurable_radianShear_uncurry.comp (hm_c.prodMk (measurable_snd.comp measurable_snd)))

private lemma measurable_scheduleInvMap_uncurry (d : SineSchedule) :
    Measurable fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvMap p.1 d p.2 := by
  have hm_rev : Measurable (scheduleRev d) :=
    ((measurable_of_finite fun i : Fin d.period =>
      (⟨(i.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)).comp
      measurable_fst).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  exact hm_rev.comp ((measurable_scheduleMap_uncurry d).comp
    (measurable_fst.prodMk (hm_rev.comp measurable_snd)))

private lemma measurable_scheduleDerivMat_uncurry (d : SineSchedule) :
    Measurable fun p : ℝ × (Fin d.period × RadianTorus) => scheduleDerivMat p.1 d p.2 := by
  rw [measurable_matrix_iff]; intro i j
  have h00 : Measurable fun p : ℝ × (Fin d.period × RadianTorus) =>
      2 + p.1 * d.entry p.2.1.val * cosRad p.2.2.1 :=
    measurable_const.add ((measurable_fst.mul
      ((measurable_of_finite fun idx : Fin d.period => d.entry idx.val).comp
        (measurable_fst.comp measurable_snd))).mul
      (measurable_cosRad.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  fin_cases i <;> fin_cases j <;> dsimp only [scheduleDerivMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    [exact h00; exact measurable_const; exact measurable_const; exact measurable_const]

private lemma measurable_cocycle_uncurry {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : α → β → β} {M : α → β → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : Measurable fun p : α × β => F p.1 p.2)
    (hM : Measurable fun p : α × β => M p.1 p.2) (m : ℕ) :
    Measurable (fun p : α × β => (F p.1)^[m] p.2) ∧
    Measurable (fun p : α × β => cocycleProdGen (F p.1) (M p.1) p.2 m) := by
  induction m with
  | zero => exact ⟨measurable_snd, measurable_const⟩
  | succ m ih =>
    have hnext : Measurable fun p : α × β => (F p.1)^[m + 1] p.2 := by
      simpa only [Function.iterate_succ_apply', Function.comp_def] using
        hF.comp (measurable_fst.prodMk ih.1)
    have hmat : Measurable fun p : α × β => M p.1 ((F p.1)^[m] p.2) :=
      hM.comp (measurable_fst.prodMk ih.1)
    exact ⟨hnext, measurable_matrix_mul hmat ih.2⟩

lemma measurable_scheduleShift_uncurry (d : SineSchedule) (k : ℤ) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleShiftPoint p.1 d k p.2) ∧
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleShiftCocycle p.1 d k p.2) := by
  cases k with
  | ofNat m =>
    exact measurable_cocycle_uncurry (F := fun A z => scheduleMap A d z)
      (M := fun A z => scheduleDerivMat A d z) (measurable_scheduleMap_uncurry d)
      (measurable_scheduleDerivMat_uncurry d) m
  | negSucc m =>
    have hm_invD : Measurable fun p : ℝ × (Fin d.period × RadianTorus) =>
        scheduleInvDerivMat p.1 d p.2 := by
      have heq : (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvDerivMat p.1 d p.2) =
          fun p => sl2DetInv (scheduleDerivMat p.1 d (scheduleInvMap p.1 d p.2)) := by
        funext p; unfold scheduleInvDerivMat
        exact (sl2DetInv_eq_inv (by rw [scheduleDerivMat_det, one_pow])).symm
      rw [heq]
      exact measurable_sl2DetInv_comp ((measurable_scheduleDerivMat_uncurry d).comp
        (measurable_fst.prodMk (measurable_scheduleInvMap_uncurry d)))
    exact measurable_cocycle_uncurry (F := fun A z => scheduleInvMap A d z)
      (M := fun A z => scheduleInvDerivMat A d z) (measurable_scheduleInvMap_uncurry d)
      hm_invD (m + 1)

lemma measurableCrossingRV_shiftDate {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} {K : Ω → ℤ}
    (hX : MeasurableCrossingRV X) (hK : Measurable K) :
    MeasurableCrossingRV (fun ω => (X ω).shiftDate (K ω)) := by
  have hfixed : ∀ k : ℤ, Measurable fun ω => ((X ω).shiftDate k).encode := fun k => by
    let dc : SineSchedule := .constant
    let da : SineSchedule := .alternating γ
    have hc := measurable_scheduleShift_uncurry dc k
    have ha := measurable_scheduleShift_uncurry da k
    have hm_b : Measurable fun ω => (X ω).label.schedule.isAlternating := measurable_fst.comp hX
    have hm_A : Measurable fun ω => (X ω).label.scale :=
      measurable_fst.comp (measurable_snd.comp hX)
    have hm_a : Measurable fun ω => (X ω).label.multiplier :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hX))
    have hm_i : Measurable fun ω => (X ω).point.1.val :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hX)))
    have hm_qp : Measurable fun ω => (X ω).point.2 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp hX))))
    have hm_E : Measurable fun ω => (X ω).E :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hX)))))
    have hm_Y : Measurable fun ω => (X ω).Y :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hX)))))
    let zc (ω : Ω) : Fin dc.period × RadianTorus := (⟨0, dc.period_pos⟩, (X ω).point.2)
    let za (ω : Ω) : Fin da.period × RadianTorus :=
      (⟨(X ω).point.1.val % 2, Nat.mod_lt _ (by decide)⟩, (X ω).point.2)
    have hm_zc : Measurable zc := measurable_const.prodMk hm_qp
    have hm_za : Measurable za :=
      ((Measurable.of_discrete (f := fun n : ℕ =>
        (⟨n % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))).comp hm_i).prodMk hm_qp
    let fc (ω : Ω) : CrossingCode :=
      let zk := scheduleShiftPoint (X ω).label.scale dc k (zc ω)
      let Mk := scheduleShiftCocycle (X ω).label.scale dc k (zc ω)
      (false, (X ω).label.scale, (X ω).label.multiplier, zk.1.val, zk.2,
        matApp Mk (X ω).E, matApp Mk (X ω).Y)
    let fa (ω : Ω) : CrossingCode :=
      let zk := scheduleShiftPoint (X ω).label.scale da k (za ω)
      let Mk := scheduleShiftCocycle (X ω).label.scale da k (za ω)
      (true, (X ω).label.scale, (X ω).label.multiplier, zk.1.val, zk.2,
        matApp Mk (X ω).E, matApp Mk (X ω).Y)
    have hm_app : ∀ {M : Ω → Matrix (Fin 2) (Fin 2) ℝ} {v : Ω → ℝ × ℝ},
        Measurable M → Measurable v → Measurable fun ω => matApp (M ω) (v ω) := by
      intro M v hM hv
      rw [measurable_matrix_iff] at hM
      exact (((hM 0 0).mul (measurable_fst.comp hv)).add ((hM 0 1).mul (measurable_snd.comp hv))).prodMk
        (((hM 1 0).mul (measurable_fst.comp hv)).add ((hM 1 1).mul (measurable_snd.comp hv)))
    have hm_fc : Measurable fc := by
      have hzk := hc.1.comp (hm_A.prodMk hm_zc)
      have hMk := hc.2.comp (hm_A.prodMk hm_zc)
      exact measurable_const.prodMk (hm_A.prodMk (hm_a.prodMk
        (((measurable_of_finite Fin.val).comp (measurable_fst.comp hzk)).prodMk
          ((measurable_snd.comp hzk).prodMk ((hm_app hMk hm_E).prodMk (hm_app hMk hm_Y))))))
    have hm_fa : Measurable fa := by
      have hzk := ha.1.comp (hm_A.prodMk hm_za)
      have hMk := ha.2.comp (hm_A.prodMk hm_za)
      exact measurable_const.prodMk (hm_A.prodMk (hm_a.prodMk
        (((measurable_of_finite Fin.val).comp (measurable_fst.comp hzk)).prodMk
          ((measurable_snd.comp hzk).prodMk ((hm_app hMk hm_E).prodMk (hm_app hMk hm_Y))))))
    have heq : (fun ω => ((X ω).shiftDate k).encode) =
        fun ω => if (X ω).label.schedule.isAlternating = true then fa ω else fc ω := by
      funext ω
      rw [shiftDate_encode]
      dsimp only [fc, fa, zc, za]
      rcases hX_val : (X ω) with ⟨⟨sch, hvalid, sc, hsc, mu, hmu⟩, ⟨⟨idx, hidx⟩, qp⟩, E₀, Y₀, hbr⟩
      rcases hvalid with rfl | rfl
      · have hi0 : idx = 0 := by simp [SineSchedule.period] at hidx; omega
        subst hi0; simp [dc, SineSchedule.isAlternating]
      · have himod : idx % 2 = idx := Nat.mod_eq_of_lt (by simpa [SineSchedule.period] using hidx)
        simp [da, SineSchedule.isAlternating, himod]
    rw [heq]
    exact Measurable.ite (hm_b (MeasurableSingletonClass.measurableSet_singleton true)) hm_fa hm_fc
  intro S hS
  have hpre : (fun ω => ((X ω).shiftDate (K ω)).encode) ⁻¹' S =
      ⋃ k : ℤ, { ω | K ω = k } ∩ ((fun ω => ((X ω).shiftDate k).encode) ⁻¹' S) := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨K ω, rfl, h⟩, fun ⟨k, hk, h⟩ => hk.symm ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k =>
    (hK (MeasurableSingletonClass.measurableSet_singleton k)).inter (hfixed k hS)

end SmallParameterStandardMap.TwoPeak.R18
