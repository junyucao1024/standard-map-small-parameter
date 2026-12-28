module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2b2c_ArmDispConv

@[expose] public section

/-!
# `R18` Step 7b1b4b3c: Date-Shift Regularity, Contracting-Line Uniqueness & Canonical Pullback (`R07` L132–136)

Exports:
1. `shiftDate_neg_cancel`: `(X.shiftDate (-k)).shiftDate k = X`.
2. `isScheduleRegular_shiftDate`: `IsScheduleRegular` is invariant under `LabeledCrossing.shiftDate k`.
3. `contracting_vec_unique_of_bracket`: forward contracting-line uniqueness from bracket equality and
   forward norm decay `norm2 (DF^n Y') → 0`.
4. `canon_deriv_transport`: `deriv (C.Γ n) τ = cocycleProdGen ... n • deriv (C.Γ 0) τ`.
5. `shiftDate_pullback_canon`: pulling a `LabeledCrossing` at `C.Γ k τ` back by `shiftDate (-k)` lands
   at `(X.point.1, radianLiftProj (C.Γ 0 τ))` while preserving `X.label.multiplier * det2 E (deriv (C.Γ ·) τ) = 1`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma norm2_smul_sr (c : ℝ) (u : ℝ × ℝ) : norm2 (c • u) = |c| * norm2 u := by
  unfold norm2 normSq2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma scheduleMap_scheduleInvMap (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleMap A d (scheduleInvMap A d x) = x := by
  obtain ⟨idx, q, p⟩ := x
  obtain ⟨q₀, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨p₀, rfl⟩ := QuotientAddGroup.mk_surjective p
  unfold scheduleInvMap scheduleMap scheduleRev
  have hlt := idx.isLt
  have hidx : ((idx.val + d.period - 1) % d.period + 1) % d.period = idx.val := by
    cases d with
    | constant => simp [SineSchedule.period] at hlt ⊢; omega
    | alternating γ => simp only [SineSchedule.period] at hlt ⊢; omega
  have hidx2 : ((((idx.val + d.period - 1) % d.period + 1) % d.period + d.period - 1) % d.period + 1) % d.period = idx.val := by
    rw [hidx]; exact hidx
  refine Prod.ext (Fin.ext (by simpa using hidx2)) (Prod.ext ?_ ?_)
  · simp only [hidx]
    have hsin : ∀ t : ℝ, sineRad (t : RadianCircle) = Real.sin t := fun _ => rfl
    simp only [hsin, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
    congr 1; ring
  · rfl

private lemma scheduleInvMap_scheduleMap (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleInvMap A d (scheduleMap A d x) = x := by
  have hrev_inv : ∀ w : Fin d.period × RadianTorus, scheduleRev d (scheduleRev d w) = w := fun w => by
    unfold scheduleRev; refine Prod.ext (Fin.ext ?_) (Prod.ext rfl rfl)
    have hlt := w.1.isLt
    cases d with
    | constant => simp [SineSchedule.period] at hlt ⊢
    | alternating γ => simp only [SineSchedule.period] at hlt ⊢; omega
  have h1 := congrArg (scheduleRev d) (scheduleMap_scheduleInvMap A d (scheduleRev d x))
  simpa only [scheduleInvMap, hrev_inv] using h1

private lemma stepFwd_stepBwd {γ : ℝ} (X : LabeledCrossing γ) : X.stepBwd.stepFwd = X := by
  cases X with | mk lbl pt E Y hbr =>
  simp only [LabeledCrossing.stepFwd, LabeledCrossing.stepBwd, scheduleMap_scheduleInvMap, scheduleInvDerivMat]
  have hdet : (scheduleDerivMat lbl.scale lbl.schedule (scheduleInvMap lbl.scale lbl.schedule pt)).det = 1 :=
    scheduleDerivMat_det _ _ _
  have hmul : scheduleDerivMat lbl.scale lbl.schedule (scheduleInvMap lbl.scale lbl.schedule pt) *
      (scheduleDerivMat lbl.scale lbl.schedule (scheduleInvMap lbl.scale lbl.schedule pt))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num))
  have hm : ∀ v : ℝ × ℝ, matApp (scheduleDerivMat lbl.scale lbl.schedule (scheduleInvMap lbl.scale lbl.schedule pt))
      (matApp (scheduleDerivMat lbl.scale lbl.schedule (scheduleInvMap lbl.scale lbl.schedule pt))⁻¹ v) = v := fun v => by
    change sl2MatApp _ (sl2MatApp _ v) = v; rw [← sl2MatApp_mul, hmul, sl2MatApp_one]
  simp only [hm]

private lemma stepBwd_stepFwd {γ : ℝ} (X : LabeledCrossing γ) : X.stepFwd.stepBwd = X := by
  cases X with | mk lbl pt E Y hbr =>
  simp only [LabeledCrossing.stepFwd, LabeledCrossing.stepBwd, scheduleInvMap_scheduleMap, scheduleInvDerivMat]
  have hdet : (scheduleDerivMat lbl.scale lbl.schedule pt).det = 1 := scheduleDerivMat_det _ _ _
  have hmul : (scheduleDerivMat lbl.scale lbl.schedule pt)⁻¹ * scheduleDerivMat lbl.scale lbl.schedule pt = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num))
  have hm : ∀ v : ℝ × ℝ, matApp (scheduleDerivMat lbl.scale lbl.schedule pt)⁻¹
      (matApp (scheduleDerivMat lbl.scale lbl.schedule pt) v) = v := fun v => by
    change sl2MatApp _ (sl2MatApp _ v) = v; rw [← sl2MatApp_mul, hmul, sl2MatApp_one]
  simp only [hm]

lemma shiftDate_neg_cancel {γ : ℝ} (k : ℤ) (X : LabeledCrossing γ) :
    (X.shiftDate (-k)).shiftDate k = X := by
  have hfb : ∀ (m : ℕ) (W : LabeledCrossing γ), LabeledCrossing.stepFwd^[m] (LabeledCrossing.stepBwd^[m] W) = W := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ r ih => intro W; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, stepFwd_stepBwd]
  have hbf : ∀ (m : ℕ) (W : LabeledCrossing γ), LabeledCrossing.stepBwd^[m] (LabeledCrossing.stepFwd^[m] W) = W := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ r ih => intro W; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, stepBwd_stepFwd]
  cases k with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ r => exact hfb (r + 1) X
  | negSucc m => exact hbf (m + 1) X

private lemma tendsto_div_shift_one {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => f (n + 1) / (n : ℝ)) atTop (𝓝 L) ∧
    Tendsto (fun n : ℕ => f (n - 1) / (n : ℝ)) atTop (𝓝 L) := by
  have hrat1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n hn => ?_)
    have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn); push_cast; field_simp [hnp]
  have hrat2 : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n hn => ?_)
    dsimp only
    have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]; field_simp [hnp]
  refine ⟨?_, ?_⟩
  · have h1 := (hf.comp (tendsto_add_atTop_nat 1)).mul hrat1; rw [mul_one] at h1
    refine h1.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n _ => ?_)
    dsimp only [Function.comp_apply]
    have hnp : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hnp]
  · have hsub : Tendsto (fun n : ℕ => n - 1) atTop atTop := tendsto_atTop_atTop.mpr fun K => ⟨K + 1, fun n hn => by omega⟩
    have h1 := (hf.comp hsub).mul hrat2; rw [mul_one] at h1
    refine h1.congr' ((eventually_gt_atTop (1 : ℕ)).mono fun n hn => ?_)
    dsimp only [Function.comp_apply]
    have hnp : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_div_comm, mul_comm (f (n - 1)), mul_div_mul_left _ _ hnp]

private lemma isScheduleRegular_stepFwd {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    IsScheduleRegular X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point X.stepFwd.E X.stepFwd.Y χ := by
  let A := X.label.scale; let d := X.label.schedule; let z := X.point
  have hdet : (scheduleDerivMat A d z).det = 1 := scheduleDerivMat_det A d z
  have hfwd_c : ∀ (n : ℕ) (v : ℝ × ℝ),
      matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleMap A d z) n)
        (matApp (scheduleDerivMat A d z) v) =
      matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z (n + 1)) v := fun n v => by
    have hcoc : cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleMap A d z) n *
        scheduleDerivMat A d z = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z (n + 1) := by
      induction n with
      | zero => simp [cocycleProdGen]
      | succ r ih =>
        calc cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleMap A d z) (r + 1) * scheduleDerivMat A d z
            = scheduleDerivMat A d ((scheduleMap A d)^[r] (scheduleMap A d z)) *
                (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleMap A d z) r * scheduleDerivMat A d z) := by
              rw [cocycleProdGen, Matrix.mul_assoc]
          _ = scheduleDerivMat A d ((scheduleMap A d)^[r + 1] z) *
                cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z (r + 1) := by
              rw [ih, ← Function.iterate_succ_apply (scheduleMap A d) r z]
          _ = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z (r + 2) := rfl
    change sl2MatApp _ (sl2MatApp _ v) = _; rw [← sl2MatApp_mul, hcoc]; rfl
  have hbwd_c : ∀ (n : ℕ) (v : ℝ × ℝ), 1 ≤ n →
      matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleMap A d z) n)
        (matApp (scheduleDerivMat A d z) v) =
      matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z (n - 1)) v := fun n v hn => by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    clear hn
    have hcoc : cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleMap A d z) (r + 1) *
        scheduleDerivMat A d z = cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z r := by
      induction r with
      | zero =>
        simp only [cocycleProdGen, Function.iterate_zero_apply, Matrix.mul_one, scheduleInvDerivMat, scheduleInvMap_scheduleMap]
        exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num))
      | succ s ih =>
        calc cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleMap A d z) (s + 2) * scheduleDerivMat A d z
            = scheduleInvDerivMat A d ((scheduleInvMap A d)^[s + 1] (scheduleMap A d z)) *
                (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleMap A d z) (s + 1) *
                  scheduleDerivMat A d z) := by rw [cocycleProdGen, Matrix.mul_assoc]
          _ = scheduleInvDerivMat A d ((scheduleInvMap A d)^[s] z) *
                cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z s := by
              rw [ih, Function.iterate_succ_apply, scheduleInvMap_scheduleMap]
          _ = cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z (s + 1) := rfl
    change sl2MatApp _ (sl2MatApp _ v) = _; rw [← sl2MatApp_mul, hcoc]; simp only [add_tsub_cancel_right]; rfl
  refine ⟨hreg.1, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [LabeledCrossing.stepFwd]; rw [show det2 (matApp (scheduleDerivMat A d z) X.E)
      (matApp (scheduleDerivMat A d z) X.Y) = (scheduleDerivMat A d z).det * det2 X.E X.Y by
        simp [det2, matApp, Matrix.det_fin_two]; ring, hdet, one_mul]; exact hreg.2.1
  · exact ((tendsto_div_shift_one hreg.2.2.1).1).congr fun n => by dsimp only [LabeledCrossing.stepFwd]; rw [hfwd_c]
  · exact ((tendsto_div_shift_one hreg.2.2.2.1).1).congr fun n => by dsimp only [LabeledCrossing.stepFwd]; rw [hfwd_c]
  · exact ((tendsto_div_shift_one hreg.2.2.2.2.1).2).congr'
      ((eventually_ge_atTop 1).mono fun n hn => by dsimp only [LabeledCrossing.stepFwd]; rw [hbwd_c n _ hn])
  · exact ((tendsto_div_shift_one hreg.2.2.2.2.2).2).congr'
      ((eventually_ge_atTop 1).mono fun n hn => by dsimp only [LabeledCrossing.stepFwd]; rw [hbwd_c n _ hn])

private lemma isScheduleRegular_stepBwd {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    IsScheduleRegular X.stepBwd.label.scale X.stepBwd.label.schedule X.stepBwd.point X.stepBwd.E X.stepBwd.Y χ := by
  let A := X.label.scale; let d := X.label.schedule; let z := X.point
  have hdet : (scheduleInvDerivMat A d z).det = 1 := scheduleInvDerivMat_det A d z
  have hinv_d : scheduleDerivMat A d (scheduleInvMap A d z) * scheduleInvDerivMat A d z = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [scheduleDerivMat_det]; norm_num))
  have hfwd_c : ∀ (n : ℕ) (v : ℝ × ℝ), 1 ≤ n →
      matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleInvMap A d z) n)
        (matApp (scheduleInvDerivMat A d z) v) =
      matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z (n - 1)) v := fun n v hn => by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    clear hn
    have hcoc : cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleInvMap A d z) (r + 1) *
        scheduleInvDerivMat A d z = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z r := by
      induction r with
      | zero => simpa only [cocycleProdGen, Function.iterate_zero_apply, Matrix.mul_one] using hinv_d
      | succ s ih =>
        calc cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleInvMap A d z) (s + 2) * scheduleInvDerivMat A d z
            = scheduleDerivMat A d ((scheduleMap A d)^[s + 1] (scheduleInvMap A d z)) *
                (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) (scheduleInvMap A d z) (s + 1) *
                  scheduleInvDerivMat A d z) := by rw [cocycleProdGen, Matrix.mul_assoc]
          _ = scheduleDerivMat A d ((scheduleMap A d)^[s] z) *
                cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z s := by
              rw [ih, Function.iterate_succ_apply, scheduleMap_scheduleInvMap]
          _ = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z (s + 1) := rfl
    change sl2MatApp _ (sl2MatApp _ v) = _; rw [← sl2MatApp_mul, hcoc]; simp only [add_tsub_cancel_right]; rfl
  have hbwd_c : ∀ (n : ℕ) (v : ℝ × ℝ),
      matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleInvMap A d z) n)
        (matApp (scheduleInvDerivMat A d z) v) =
      matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z (n + 1)) v := fun n v => by
    have hcoc : cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleInvMap A d z) n *
        scheduleInvDerivMat A d z = cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z (n + 1) := by
      induction n with
      | zero => simp [cocycleProdGen]
      | succ r ih =>
        calc cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleInvMap A d z) (r + 1) *
              scheduleInvDerivMat A d z
            = scheduleInvDerivMat A d ((scheduleInvMap A d)^[r] (scheduleInvMap A d z)) *
                (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) (scheduleInvMap A d z) r *
                  scheduleInvDerivMat A d z) := by rw [cocycleProdGen, Matrix.mul_assoc]
          _ = scheduleInvDerivMat A d ((scheduleInvMap A d)^[r + 1] z) *
                cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z (r + 1) := by
              rw [ih, ← Function.iterate_succ_apply (scheduleInvMap A d) r z]
          _ = cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z (r + 2) := rfl
    change sl2MatApp _ (sl2MatApp _ v) = _; rw [← sl2MatApp_mul, hcoc]; rfl
  refine ⟨hreg.1, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [LabeledCrossing.stepBwd]; rw [show det2 (matApp (scheduleInvDerivMat A d z) X.E)
      (matApp (scheduleInvDerivMat A d z) X.Y) = (scheduleInvDerivMat A d z).det * det2 X.E X.Y by
        simp [det2, matApp, Matrix.det_fin_two]; ring, hdet, one_mul]; exact hreg.2.1
  · exact ((tendsto_div_shift_one hreg.2.2.1).2).congr'
      ((eventually_ge_atTop 1).mono fun n hn => by dsimp only [LabeledCrossing.stepBwd]; rw [hfwd_c n _ hn])
  · exact ((tendsto_div_shift_one hreg.2.2.2.1).2).congr'
      ((eventually_ge_atTop 1).mono fun n hn => by dsimp only [LabeledCrossing.stepBwd]; rw [hfwd_c n _ hn])
  · exact ((tendsto_div_shift_one hreg.2.2.2.2.1).1).congr fun n => by dsimp only [LabeledCrossing.stepBwd]; rw [hbwd_c]
  · exact ((tendsto_div_shift_one hreg.2.2.2.2.2).1).congr fun n => by dsimp only [LabeledCrossing.stepBwd]; rw [hbwd_c]

lemma isScheduleRegular_shiftDate {γ : ℝ} (k : ℤ) {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    IsScheduleRegular (X.shiftDate k).label.scale (X.shiftDate k).label.schedule
      (X.shiftDate k).point (X.shiftDate k).E (X.shiftDate k).Y χ := by
  cases k with
  | ofNat m =>
    induction m generalizing X with
    | zero => exact hreg
    | succ r ih =>
      change IsScheduleRegular (LabeledCrossing.stepFwd^[r + 1] X).label.scale _ _ _ _ χ
      rw [Function.iterate_succ_apply]; exact ih (isScheduleRegular_stepFwd hreg)
  | negSucc m =>
    have hb : ∀ n : ℕ, ∀ W : LabeledCrossing γ,
        IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ →
        IsScheduleRegular (LabeledCrossing.stepBwd^[n] W).label.scale (LabeledCrossing.stepBwd^[n] W).label.schedule
          (LabeledCrossing.stepBwd^[n] W).point (LabeledCrossing.stepBwd^[n] W).E (LabeledCrossing.stepBwd^[n] W).Y χ := by
      intro n; induction n with
      | zero => intro W hW; exact hW
      | succ r ih => intro W hW; rw [Function.iterate_succ_apply]; exact ih _ (isScheduleRegular_stepBwd hW)
    exact hb (m + 1) X hreg

lemma contracting_vec_unique_of_bracket {A d₀ χ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y Y' : ℝ × ℝ}
    (hreg : IsScheduleRegular A d z E Y χ)
    (hb : d₀ * det2 E Y = 1) (hb' : d₀ * det2 E Y' = 1)
    (hdec : Tendsto (fun n : ℕ => norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n) Y'))
      atTop (𝓝 0)) :
    Y' = Y := by
  have hd₀ : d₀ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hb; norm_num at hb
  have hdet_eq : det2 E Y' = det2 E Y := mul_left_cancel₀ hd₀ (hb'.trans hb.symm)
  have hEY : det2 E Y ≠ 0 := hreg.2.1
  let c₁ : ℝ := det2 Y' Y / det2 E Y
  have hY'_eq : Y' = Y + c₁ • E := by
    dsimp only [det2] at hdet_eq hEY; ext
    · apply mul_right_cancel₀ hEY
      dsimp only [c₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2]
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hEY]; linear_combination Y.1 * hdet_eq
    · apply mul_right_cancel₀ hEY
      dsimp only [c₁, Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2]
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hEY]; linear_combination Y.2 * hdet_eq
  by_contra hne
  have hc₁ : c₁ ≠ 0 := fun h0 => hne (by rw [hY'_eq, h0, zero_smul, add_zero])
  have hχ : 0 < χ := hreg.1
  let Mn (n : ℕ) := cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n
  have hE_gr : ∀ᶠ n : ℕ in atTop, Real.exp ((χ / 2) * (n : ℝ)) < norm2 (matApp (Mn n) E) := by
    filter_upwards [hreg.2.2.1.eventually (Ioi_mem_nhds (by linarith : χ / 2 < χ)), eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hlog : (χ / 2) * (n : ℝ) < Real.log (norm2 (matApp (Mn n) E)) := (lt_div_iff₀ hnpos).mp hn
    have hpos : 0 < norm2 (matApp (Mn n) E) := by
      by_contra hle; have h0 : norm2 (matApp (Mn n) E) = 0 := le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
      rw [h0, Real.log_zero] at hlog; linarith [mul_pos (half_pos hχ) hnpos]
    calc Real.exp ((χ / 2) * (n : ℝ)) < Real.exp (Real.log (norm2 (matApp (Mn n) E))) := Real.exp_lt_exp.mpr hlog
      _ = norm2 (matApp (Mn n) E) := Real.exp_log hpos
  have hY_dec : ∀ᶠ n : ℕ in atTop, norm2 (matApp (Mn n) Y) < 1 := by
    filter_upwards [hreg.2.2.2.1.eventually (Iio_mem_nhds (by linarith : -χ < 0)), eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hlog : Real.log (norm2 (matApp (Mn n) Y)) < 0 := by have := (div_lt_iff₀ hnpos).mp hn; linarith
    by_cases h0 : norm2 (matApp (Mn n) Y) = 0
    · rw [h0]; exact zero_lt_one
    · have hpos : 0 < norm2 (matApp (Mn n) Y) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      simpa only [Real.exp_zero] using (Real.log_lt_iff_lt_exp hpos).mp hlog
  have hY'_dec : ∀ᶠ n : ℕ in atTop, norm2 (matApp (Mn n) Y') < 1 := hdec.eventually (Iio_mem_nhds zero_lt_one)
  have hbig : ∀ᶠ n : ℕ in atTop, (2 / |c₁|) < Real.exp ((χ / 2) * (n : ℝ)) :=
    (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (half_pos hχ) tendsto_natCast_atTop_atTop)).eventually
      (Ioi_mem_atTop (2 / |c₁|))
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hE_gr.and (hY_dec.and (hY'_dec.and hbig))).exists
  have hlin : c₁ • matApp (Mn n) E = matApp (Mn n) Y' - matApp (Mn n) Y := by
    have h1 : matApp (Mn n) Y' = matApp (Mn n) Y + c₁ • matApp (Mn n) E := by rw [hY'_eq]; ext <;> (simp [matApp]; ring)
    rw [h1]; ext <;> simp
  have hsub_le : norm2 (matApp (Mn n) Y' - matApp (Mn n) Y) ≤ norm2 (matApp (Mn n) Y') + norm2 (matApp (Mn n) Y) := by
    change Real.sqrt _ ≤ Real.sqrt _ + Real.sqrt _
    have hu := Real.sqrt_nonneg (normSq2 (matApp (Mn n) Y')); have hv := Real.sqrt_nonneg (normSq2 (matApp (Mn n) Y))
    rw [← Real.sqrt_sq (add_nonneg hu hv)]; apply Real.sqrt_le_sqrt
    have hcs : -((matApp (Mn n) Y').1 * (matApp (Mn n) Y).1 + (matApp (Mn n) Y').2 * (matApp (Mn n) Y).2) ≤
        norm2 (matApp (Mn n) Y') * norm2 (matApp (Mn n) Y) := by
      have hsq : ((matApp (Mn n) Y').1 * (matApp (Mn n) Y).1 + (matApp (Mn n) Y').2 * (matApp (Mn n) Y).2) ^ 2 ≤
          normSq2 (matApp (Mn n) Y') * normSq2 (matApp (Mn n) Y) := by
        unfold normSq2; nlinarith [sq_nonneg ((matApp (Mn n) Y').1 * (matApp (Mn n) Y).2 - (matApp (Mn n) Y').2 * (matApp (Mn n) Y).1)]
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1; exact (neg_le_abs _).trans h1
    have hsu : norm2 (matApp (Mn n) Y') ^ 2 = normSq2 (matApp (Mn n) Y') := Real.sq_sqrt (by unfold normSq2; positivity)
    have hsv : norm2 (matApp (Mn n) Y) ^ 2 = normSq2 (matApp (Mn n) Y) := Real.sq_sqrt (by unfold normSq2; positivity)
    unfold norm2 at hcs hsu hsv; unfold normSq2 at hcs hsu hsv ⊢; dsimp only [Prod.fst_sub, Prod.snd_sub]; nlinarith
  have hle : |c₁| * norm2 (matApp (Mn n) E) < 2 := by rw [← norm2_smul_sr c₁ _, hlin]; linarith
  have hge : 2 < |c₁| * norm2 (matApp (Mn n) E) := by have := (div_lt_iff₀ (abs_pos.mpr hc₁)).mp (lt_trans hn4 hn1); linarith
  linarith

private lemma scheduleMap_canon_step {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E Y d₀) (τ : ℝ) (j : ℤ) :
    scheduleMap A d (⟨(i₀ + j).natAbs % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj (C.Γ j τ)) =
      (⟨(i₀ + (j + 1)).natAbs % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj (C.Γ (j + 1) τ)) := by
  rw [C.transport j τ]; unfold scheduleMap scheduleLift radianLiftProj
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ rfl)
  · cases d with | constant => simp [SineSchedule.period, Nat.mod_one] | alternating γ => simp only [SineSchedule.period]; omega
  · dsimp only
    have hsin : sineRad ((C.Γ j τ).1 : RadianCircle) = Real.sin (C.Γ j τ).1 := rfl
    have hper : d.entry ((i₀ + j).natAbs % d.period) = d.entry (i₀ + j).natAbs := by
      cases d with | constant => rfl | alternating γ => simp [SineSchedule.entry, SineSchedule.period]
    rw [hsin, hper]; simp only [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]; congr 1; ring

private lemma scheduleDeriv_canon_step {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E Y d₀) (τ : ℝ) (j : ℤ) :
    matApp (scheduleDerivMat A d (⟨(i₀ + j).natAbs % d.period, Nat.mod_lt _ d.period_pos⟩,
      radianLiftProj (C.Γ j τ))) (deriv (C.Γ j) τ) = deriv (C.Γ (j + 1)) τ := by
  have htr : C.Γ (j + 1) = fun t => scheduleLift A d (i₀ + j) (C.Γ j t) := funext fun t => C.transport j t
  rw [htr]
  have hd_j : HasDerivAt (C.Γ j) (deriv (C.Γ j) τ) τ := ((C.analytic j τ (mem_univ _)).differentiableAt).hasDerivAt
  have hd1 : HasDerivAt (fun t => (C.Γ j t).1) (deriv (C.Γ j) τ).1 τ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hd_j
  have hd2 : HasDerivAt (fun t => (C.Γ j t).2) (deriv (C.Γ j) τ).2 τ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hd_j
  have hcomp : HasDerivAt (fun t => scheduleLift A d (i₀ + j) (C.Γ j t))
      (matApp (scheduleLiftDeriv A d (i₀ + j) (C.Γ j τ)) (deriv (C.Γ j) τ)) τ := by
    unfold scheduleLift scheduleLiftDeriv matApp
    have hfst := ((hd1.const_mul 2).add ((hd1.sin.const_mul (A * d.entry (i₀ + j).natAbs)))).sub hd2
    refine (hfst.congr_deriv ?_).prodMk (hd1.congr_deriv ?_)
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [hcomp.deriv]
  have hmat_eq : scheduleLiftDeriv A d (i₀ + j) (C.Γ j τ) =
      scheduleDerivMat A d (⟨(i₀ + j).natAbs % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj (C.Γ j τ)) := by
    unfold scheduleLiftDeriv scheduleDerivMat radianLiftProj
    have hcos : cosRad ((C.Γ j τ).1 : RadianCircle) = Real.cos (C.Γ j τ).1 := rfl
    have hper : d.entry ((i₀ + j).natAbs % d.period) = d.entry (i₀ + j).natAbs := by
      cases d with | constant => rfl | alternating γ => simp [SineSchedule.entry, SineSchedule.period]
    rw [hcos, hper]
  rw [hmat_eq]

lemma canon_deriv_transport {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E Y d₀) (τ : ℝ) (n : ℕ) :
    deriv (C.Γ (n : ℤ)) τ =
      matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
        (⟨i₀.natAbs % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj (C.Γ 0 τ)) n)
        (deriv (C.Γ 0) τ) := by
  have hpt : ∀ m : ℕ, (scheduleMap A d)^[m] (⟨i₀.natAbs % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj (C.Γ 0 τ)) =
      (⟨(i₀ + (m : ℤ)).natAbs % d.period, Nat.mod_lt _ d.period_pos⟩, radianLiftProj (C.Γ (m : ℤ) τ)) := fun m => by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl]
      exact scheduleMap_canon_step C τ (r : ℤ)
  induction n with
  | zero => simp [cocycleProdGen, matApp]
  | succ r ih =>
    rw [cocycleProdGen, hpt r]
    have hmul : ∀ M N v, matApp (M * N) v = matApp M (matApp N v) := sl2MatApp_mul
    rw [hmul, ← ih, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl]
    exact (scheduleDeriv_canon_step C τ (r : ℤ)).symm

private lemma det2_matApp_sr (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp M u) (matApp M v) = M.det * det2 u v := by
  simp [det2, matApp, Matrix.det_fin_two]; ring

lemma shiftDate_pullback_canon {γ : ℝ} {X : LabeledCrossing γ} {z₀ : ℝ × ℝ}
    (C_curv : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z₀ X.E X.Y X.label.multiplier)
    (τ : ℝ) (k : ℤ) (W : LabeledCrossing γ) (hWlbl : W.label = X.label)
    (hWpt1 : W.point.1.val = ((X.point.1.val : ℤ) + k).natAbs % X.label.schedule.period)
    (hWpt2 : W.point.2 = radianLiftProj (C_curv.Γ k τ))
    (hWbr : X.label.multiplier * det2 W.E (deriv (C_curv.Γ k) τ) = 1) :
    (W.shiftDate (-k)).label = X.label ∧
    (W.shiftDate (-k)).point.1.val = X.point.1.val ∧
    (W.shiftDate (-k)).point.2 = radianLiftProj (C_curv.Γ 0 τ) ∧
    X.label.multiplier * det2 (W.shiftDate (-k)).E (deriv (C_curv.Γ 0) τ) = 1 := by
  have hstep_bwd1 : ∀ (j : ℤ) (U : LabeledCrossing γ), U.label = X.label →
      U.point.1.val = ((X.point.1.val : ℤ) + (j + 1)).natAbs % X.label.schedule.period →
      U.point.2 = radianLiftProj (C_curv.Γ (j + 1) τ) →
      X.label.multiplier * det2 U.E (deriv (C_curv.Γ (j + 1)) τ) = 1 →
      U.stepBwd.label = X.label ∧
      U.stepBwd.point.1.val = ((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period ∧
      U.stepBwd.point.2 = radianLiftProj (C_curv.Γ j τ) ∧
      X.label.multiplier * det2 U.stepBwd.E (deriv (C_curv.Γ j) τ) = 1 := by
    intro j U hUl hUp1 hUp2 hUbr; cases U with | mk lbl pt E Y hbr =>
    dsimp only at hUl hUp1 hUp2 hUbr; subst hUl
    have hpt_eq : pt = (⟨((X.point.1.val : ℤ) + (j + 1)).natAbs % X.label.schedule.period,
        Nat.mod_lt _ X.label.schedule.period_pos⟩, radianLiftProj (C_curv.Γ (j + 1) τ)) :=
      Prod.ext (Fin.ext hUp1) hUp2
    subst hpt_eq
    have hpt_b : scheduleInvMap X.label.scale X.label.schedule
        (⟨((X.point.1.val : ℤ) + (j + 1)).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
          radianLiftProj (C_curv.Γ (j + 1) τ)) =
        (⟨((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
          radianLiftProj (C_curv.Γ j τ)) := by
      rw [← scheduleMap_canon_step C_curv τ j, scheduleInvMap_scheduleMap]
    refine ⟨rfl, by dsimp only [LabeledCrossing.stepBwd]; rw [hpt_b], by dsimp only [LabeledCrossing.stepBwd]; rw [hpt_b], ?_⟩
    dsimp only [LabeledCrossing.stepBwd]
    have h1 : matApp (scheduleInvDerivMat X.label.scale X.label.schedule
        (⟨((X.point.1.val : ℤ) + (j + 1)).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩,
          radianLiftProj (C_curv.Γ (j + 1) τ))) (deriv (C_curv.Γ (j + 1)) τ) = deriv (C_curv.Γ j) τ := by
      rw [← scheduleDeriv_canon_step C_curv τ j, scheduleInvDerivMat, hpt_b]
      change sl2MatApp _ (sl2MatApp _ _) = _
      rw [← sl2MatApp_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [scheduleDerivMat_det]; norm_num)), sl2MatApp_one]
    rw [← h1, det2_matApp_sr, scheduleInvDerivMat_det, one_mul]; exact hUbr
  have hstep_fwd1 : ∀ (j : ℤ) (U : LabeledCrossing γ), U.label = X.label →
      U.point.1.val = ((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period →
      U.point.2 = radianLiftProj (C_curv.Γ j τ) →
      X.label.multiplier * det2 U.E (deriv (C_curv.Γ j) τ) = 1 →
      U.stepFwd.label = X.label ∧
      U.stepFwd.point.1.val = ((X.point.1.val : ℤ) + (j + 1)).natAbs % X.label.schedule.period ∧
      U.stepFwd.point.2 = radianLiftProj (C_curv.Γ (j + 1) τ) ∧
      X.label.multiplier * det2 U.stepFwd.E (deriv (C_curv.Γ (j + 1)) τ) = 1 := by
    intro j U hUl hUp1 hUp2 hUbr; cases U with | mk lbl pt E Y hbr =>
    dsimp only at hUl hUp1 hUp2 hUbr; subst hUl
    have hpt_eq : pt = (⟨((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period,
        Nat.mod_lt _ X.label.schedule.period_pos⟩, radianLiftProj (C_curv.Γ j τ)) :=
      Prod.ext (Fin.ext hUp1) hUp2
    subst hpt_eq
    have hpt_f := scheduleMap_canon_step C_curv τ j
    refine ⟨rfl, by dsimp only [LabeledCrossing.stepFwd]; rw [hpt_f], by dsimp only [LabeledCrossing.stepFwd]; rw [hpt_f], ?_⟩
    dsimp only [LabeledCrossing.stepFwd]
    rw [← scheduleDeriv_canon_step C_curv τ j, det2_matApp_sr, scheduleDerivMat_det, one_mul]; exact hUbr
  have h0_mod : ((X.point.1.val : ℤ) + 0).natAbs % X.label.schedule.period = X.point.1.val := by
    simp [Nat.mod_eq_of_lt X.point.1.isLt]
  cases k with
  | ofNat m =>
    have hnb : ∀ (n : ℕ) (U : LabeledCrossing γ), U.label = X.label →
        U.point.1.val = ((X.point.1.val : ℤ) + (n : ℤ)).natAbs % X.label.schedule.period →
        U.point.2 = radianLiftProj (C_curv.Γ (n : ℤ) τ) →
        X.label.multiplier * det2 U.E (deriv (C_curv.Γ (n : ℤ)) τ) = 1 →
        (LabeledCrossing.stepBwd^[n] U).label = X.label ∧
        (LabeledCrossing.stepBwd^[n] U).point.1.val = X.point.1.val ∧
        (LabeledCrossing.stepBwd^[n] U).point.2 = radianLiftProj (C_curv.Γ 0 τ) ∧
        X.label.multiplier * det2 (LabeledCrossing.stepBwd^[n] U).E (deriv (C_curv.Γ 0) τ) = 1 := by
      intro n; induction n with
      | zero => intro U hUl hUp1 hUp2 hUbr; simp only [Nat.cast_zero] at hUp1 hUp2 hUbr; rw [h0_mod] at hUp1; exact ⟨hUl, hUp1, hUp2, hUbr⟩
      | succ r ih =>
        intro U hUl hUp1 hUp2 hUbr; rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl] at hUp1 hUp2 hUbr
        obtain ⟨hl1, hp1, hp2, hb1⟩ := hstep_bwd1 (r : ℤ) U hUl hUp1 hUp2 hUbr
        rw [Function.iterate_succ_apply]; exact ih U.stepBwd hl1 hp1 hp2 hb1
    cases m with
    | zero => exact hnb 0 W hWlbl hWpt1 hWpt2 hWbr
    | succ r => exact hnb (r + 1) W hWlbl hWpt1 hWpt2 hWbr
  | negSucc m =>
    have hnf : ∀ (n : ℕ) (U : LabeledCrossing γ), U.label = X.label →
        U.point.1.val = ((X.point.1.val : ℤ) + -(n : ℤ)).natAbs % X.label.schedule.period →
        U.point.2 = radianLiftProj (C_curv.Γ (-(n : ℤ)) τ) →
        X.label.multiplier * det2 U.E (deriv (C_curv.Γ (-(n : ℤ))) τ) = 1 →
        (LabeledCrossing.stepFwd^[n] U).label = X.label ∧
        (LabeledCrossing.stepFwd^[n] U).point.1.val = X.point.1.val ∧
        (LabeledCrossing.stepFwd^[n] U).point.2 = radianLiftProj (C_curv.Γ 0 τ) ∧
        X.label.multiplier * det2 (LabeledCrossing.stepFwd^[n] U).E (deriv (C_curv.Γ 0) τ) = 1 := by
      intro n; induction n with
      | zero => intro U hUl hUp1 hUp2 hUbr; simp only [Nat.cast_zero, neg_zero] at hUp1 hUp2 hUbr; rw [h0_mod] at hUp1; exact ⟨hUl, hUp1, hUp2, hUbr⟩
      | succ r ih =>
        intro U hUl hUp1 hUp2 hUbr
        have hrew : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by push_cast; ring
        obtain ⟨hl1, hp1, hp2, hb1⟩ := hstep_fwd1 (-((r + 1 : ℕ) : ℤ)) U hUl hUp1 hUp2 hUbr
        rw [hrew] at hp1 hp2 hb1; rw [Function.iterate_succ_apply]; exact ih U.stepFwd hl1 hp1 hp2 hb1
    have hneg : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hneg] at hWpt1 hWpt2 hWbr
    change (LabeledCrossing.stepFwd^[m + 1] W).label = X.label ∧ _
    exact hnf (m + 1) W hWlbl hWpt1 hWpt2 hWbr

end

end SmallParameterStandardMap.TwoPeak.R18
