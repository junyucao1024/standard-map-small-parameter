module

public import SmallParameterStandardMap.Convergence.R27.Step8a2b1_MarkedProfileCov
public import SmallParameterStandardMap.Convergence.R27.Step6b_MagnificationInvariance

@[expose] public section

/-!
# R27 Step 8a2d (`R27` `borelRecenter` Measurability, Date-Shift Invariance & `stable_inv` Lift)

Cleanly lifts a.e.-`t` simultaneous `borelRecenterCode` invariance of the section pair law
`μ_pair = law(toLastGeOneSection X, toLastGeOneSection Z)` back to `CrossingMatchLaw.stable_inv`
on `(X, Z)`:
1. `borelRecenterRawFor_encode`: clean evaluation of `borelRecenterRawFor` on `W.encode`.
2. `measurable_borelRecenter_encode`: `MeasurableCrossingRV X → MeasurableCrossingRV (fun ω => borelRecenter (X ω) t)`.
3. `borelRecenter_stepFwd_eq` & `borelRecenter_shiftDate_eq`: `borelRecenter (X.shiftDate m) t = borelRecenter X t`.
4. `ae_stable_inv_of_section_inv`: Fubini on `BorelGoodCurve` + `borelRecenter_shiftDate_eq`
   upgrades section-level `S_t`-invariance to `CrossingMatchLaw.stable_inv`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6

/-! ## 1. `borelRecenterRawFor` on `W.encode` & measurability of `borelRecenter` -/

lemma borelRecenterRawFor_encode {γ : ℝ} (W : LabeledCrossing γ) (t : ℝ) :
    (if W.encode.1 then borelRecenterRawFor (.alternating γ) W.encode t
     else borelRecenterRawFor .constant W.encode t) =
      (W.label.schedule.isAlternating, W.label.scale, W.label.multiplier, W.point.1.val,
        radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val
          (canonicalRadianLift W.point.2) W.Y 0 t),
        borelExpandingE (diagFrameMat W.label.multiplier) W.label.scale W.label.schedule
          (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val
            (canonicalRadianLift W.point.2) W.Y 0 t))
          (borelGammaDeriv W.label.scale W.label.schedule W.point.1.val
            (canonicalRadianLift W.point.2) W.Y 0 t),
        borelGammaDeriv W.label.scale W.label.schedule W.point.1.val
          (canonicalRadianLift W.point.2) W.Y 0 t) := by
  cases W with | mk lab pt E Y br =>
  cases lab with | mk sched hval scale hsp mul hmn =>
  rcases hval with rfl | rfl
  · have hmod : pt.1.val % SineSchedule.constant.period = pt.1.val := Nat.mod_eq_of_lt pt.1.isLt
    simp only [LabeledCrossing.encode, SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte,
      borelRecenterRawFor, hmod]
  · have hmod : pt.1.val % (SineSchedule.alternating γ).period = pt.1.val := Nat.mod_eq_of_lt pt.1.isLt
    simp only [LabeledCrossing.encode, SineSchedule.isAlternating, ↓reduceIte,
      borelRecenterRawFor, hmod]

private lemma measurable_if_bool {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {p : α → Bool} {f g : α → β} (hp : Measurable p) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => if p a then f a else g a) := by
  have hm : Measurable (fun a => @ite β (p a = true) (Classical.propDecidable _) (f a) (g a)) :=
    @Measurable.ite α β f g _ _ (fun a => p a = true) (fun a => Classical.propDecidable _)
      (hp (MeasurableSet.singleton true)) hf hg
  have heq : (fun a => if p a then f a else g a) =
      (fun a => @ite β (p a = true) (Classical.propDecidable _) (f a) (g a)) :=
    funext fun a => by split_ifs <;> rfl
  rw [heq]; exact hm

private lemma measurable_if_eq_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {u : α → ℝ} {r : ℝ} {f g : α → β}
    (hu : Measurable u) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => if u a = r then f a else g a) := by
  have hm : Measurable (fun a => @ite β (u a = r) (Classical.propDecidable _) (f a) (g a)) :=
    @Measurable.ite α β f g _ _ (fun a => u a = r) (fun a => Classical.propDecidable _)
      (measurableSet_eq_fun hu measurable_const) hf hg
  have heq : (fun a => if u a = r then f a else g a) =
      (fun a => @ite β (u a = r) (Classical.propDecidable _) (f a) (g a)) :=
    funext fun a => by split_ifs <;> rfl
  rw [heq]; exact hm

lemma measurable_borelRecenter_encode {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {X : Ω → LabeledCrossing γ} (hX : MeasurableCrossingRV X) (t : ℝ) :
    MeasurableCrossingRV (fun ω => borelRecenter (X ω) t) := by
  let rawCode : CrossingCode → CrossingCode := fun c =>
    if c.1 then borelRecenterRawFor (.alternating γ) c t else borelRecenterRawFor .constant c t
  have hraw_m : Measurable rawCode :=
    measurable_if_bool measurable_fst
      (measurable_borelRecenterRawFor (.alternating γ)).of_uncurry_right
      (measurable_borelRecenterRawFor .constant).of_uncurry_right
  let brCode : CrossingCode → ℝ := fun c =>
    (rawCode c).2.2.1 * det2 (rawCode c).2.2.2.2.2.1 (rawCode c).2.2.2.2.2.2
  have hbr_m : Measurable brCode := by
    have ha := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hraw_m))
    have hE := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp hraw_m)))))
    have hY := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp hraw_m)))))
    exact ha.mul (((measurable_fst.comp hE).mul (measurable_snd.comp hY)).sub
      ((measurable_snd.comp hE).mul (measurable_fst.comp hY)))
  let F_enc : CrossingCode → CrossingCode := fun c =>
    if brCode c = 1 then borelRecenterCode γ c t else toLastGeOneSectionCode γ c
  have hrec_m : Measurable (fun c => borelRecenterCode γ c t) :=
    (measurable_borelRecenterCode γ).of_uncurry_right
  have hF_m : Measurable F_enc :=
    measurable_if_eq_const hbr_m hrec_m (measurable_toLastGeOneSectionCode γ)
  have hpt : ∀ W : LabeledCrossing γ, (borelRecenter W t).encode = F_enc W.encode := by
    intro W
    have hraw := borelRecenterRawFor_encode W t
    set z_t : Fin W.label.schedule.period × RadianTorus :=
      (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val
        (canonicalRadianLift W.point.2) W.Y 0 t))
    set Y_t : ℝ × ℝ :=
      borelGammaDeriv W.label.scale W.label.schedule W.point.1.val
        (canonicalRadianLift W.point.2) W.Y 0 t
    set E_t : ℝ × ℝ :=
      borelExpandingE (diagFrameMat W.label.multiplier) W.label.scale W.label.schedule z_t Y_t
    have hbr_eq : brCode W.encode = W.label.multiplier * det2 E_t Y_t := by
      dsimp only [brCode, rawCode]; rw [hraw]
    dsimp only [borelRecenter, F_enc]
    by_cases hbr : W.label.multiplier * det2 E_t Y_t = 1
    · rw [dite_eq_left_of_eq_true (eq_true hbr), ite_eq_left_of_eq_true _ _ (eq_true (hbr_eq.trans hbr))]
      let W_t : LabeledCrossing γ :=
        { label := W.label, point := z_t, E := E_t, Y := Y_t, bracket_one := hbr }
      change (toLastGeOneSection W_t).encode = borelRecenterCode γ W.encode t
      rw [← toLastGeOneSectionCode_encode W_t, borelRecenterCode]
      exact congrArg (toLastGeOneSectionCode γ) hraw.symm
    · rw [dite_eq_right_of_eq_false (eq_false hbr), ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbr_eq]; exact hbr))]
      exact (toLastGeOneSectionCode_encode W).symm
  unfold MeasurableCrossingRV
  have heq : (fun ω => (borelRecenter (X ω) t).encode) = F_enc ∘ fun ω => (X ω).encode :=
    funext fun ω => hpt (X ω)
  rw [heq]; exact hF_m.comp hX

/-! ## 2. Date-shift invariance of `borelRecenter` -/

private lemma exists_stepFwd_curve_can {γ : ℝ} (hR23 : RegularProfilesProp)
    {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (canonicalRadianLift X.point.2) X.E X.Y X.label.multiplier) :
    ∃ C_f : CanonicalStableCurve X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
        (canonicalRadianLift X.stepFwd.point.2) X.stepFwd.E X.stepFwd.Y X.stepFwd.label.multiplier,
      ∀ t : ℝ,
        (X.stepFwd.point.1, radianLiftProj (C_f.Γ 0 t)) =
          scheduleMap X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t)) ∧
        deriv (C_f.Γ 0) t =
          matApp (scheduleDerivMat X.label.scale X.label.schedule
            (X.point.1, radianLiftProj (C.Γ 0 t))) (deriv (C.Γ 0) t) := by
  have hBdet : (diagFrameMat X.label.multiplier).det = X.label.multiplier := diagFrameMat_det _
  have hBne : (diagFrameMat X.label.multiplier).det ≠ 0 := by rw [hBdet]; exact X.label.multiplier_ne_zero
  have hreg_f : IsScheduleRegular X.stepFwd.label.scale X.stepFwd.label.schedule
      X.stepFwd.point X.stepFwd.E X.stepFwd.Y χ := isScheduleRegular_stepFwd hreg
  obtain ⟨⟨C_f_raw, _, _⟩, hCf_uniq, _, _⟩ :=
    (hR23.1 X.stepFwd.label.schedule X.stepFwd.label.scale (diagFrameMat X.label.multiplier)
      X.label.scale_pos hBne).1 X.stepFwd.point (canonicalRadianLift X.stepFwd.point.2)
      X.stepFwd.E X.stepFwd.Y χ (radianLiftProj_canonicalRadianLift _) hreg_f
      (by rw [hBdet]; exact X.stepFwd.bracket_one)
  have hbase1 : C.Γ 1 0 = scheduleLift X.label.scale X.label.schedule X.point.1.val (canonicalRadianLift X.point.2) := by
    simpa [C.base] using C.transport 0 0
  have hproj1 : radianLiftProj (C.Γ 1 0) = radianLiftProj (canonicalRadianLift X.stepFwd.point.2) := by
    rw [radianLiftProj_canonicalRadianLift, hbase1]
    have h1 := scheduleMap_iterate_lift X.label.scale X.label.schedule X.point.1 (canonicalRadianLift X.point.2) 1
    simp only [Function.iterate_one, scheduleLiftIter, Nat.cast_zero, add_zero,
      radianLiftProj_canonicalRadianLift] at h1
    exact (congrArg Prod.snd h1).symm
  have hM0 : scheduleLiftDeriv X.label.scale X.label.schedule X.point.1.val (canonicalRadianLift X.point.2) =
      scheduleDerivMat X.label.scale X.label.schedule X.point := by
    simp only [scheduleLiftDeriv, scheduleDerivMat, cosRad, Int.natAbs_natCast]
    have h1 : ((canonicalRadianLift X.point.2).1 : RadianCircle) = X.point.2.1 :=
      congrArg Prod.fst (radianLiftProj_canonicalRadianLift X.point.2)
    rw [← h1, Real.cos_periodic.lift_coe]
  have hmod_succ : ∀ k : ℤ,
      ((((X.point.1.val + 1) % X.label.schedule.period : ℕ) : ℤ) + k) % (X.label.schedule.period : ℤ) =
        (((X.point.1.val : ℤ) + 1) + k) % (X.label.schedule.period : ℤ) := fun k => by
    rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hent_mod : ∀ a b : ℤ, a % (X.label.schedule.period : ℤ) = b % (X.label.schedule.period : ℤ) →
      X.label.schedule.entry a.natAbs = X.label.schedule.entry b.natAbs := fun a b hab => by
    cases hd : X.label.schedule with
    | constant => rfl
    | alternating γ' =>
        rw [hd] at hab; simp only [SineSchedule.period] at hab
        simp only [SineSchedule.entry]
        have hna : a.natAbs % 2 = 0 ↔ b.natAbs % 2 = 0 := by
          rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb <;> omega
        simp only [hna]
  have hiter_succ : ∀ n : ℕ,
      scheduleLiftIter X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
        n (C.Γ 1 0) = scheduleLiftIter X.label.scale X.label.schedule X.point.1.val (n + 1) (canonicalRadianLift X.point.2) := by
    intro n; induction n with
    | zero => exact hbase1
    | succ n ih =>
        rw [scheduleLiftIter, scheduleLiftIter, ih]; unfold scheduleLift
        have hent : X.label.schedule.entry ((((X.point.1.val + 1) % X.label.schedule.period : ℕ) : ℤ) + (n : ℤ)).natAbs =
            X.label.schedule.entry ((X.point.1.val : ℤ) + ((n + 1 : ℕ) : ℤ)).natAbs :=
          hent_mod _ _ (by rw [hmod_succ (n : ℤ)]; congr 1; push_cast; ring)
        change (2 * _ + X.label.scale * X.label.schedule.entry
            ((((X.point.1.val + 1) % X.label.schedule.period : ℕ) : ℤ) + (n : ℤ)).natAbs * Real.sin _ - _, _) = _
        rw [hent]
  have hditer_succ : ∀ n : ℕ,
      scheduleLiftDerivIter X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
        n (C.Γ 1 0) * scheduleLiftDeriv X.label.scale X.label.schedule X.point.1.val (canonicalRadianLift X.point.2) =
        scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val (n + 1) (canonicalRadianLift X.point.2) := by
    intro n; induction n with
    | zero => simp [scheduleLiftDerivIter, scheduleLiftIter]
    | succ n ih =>
        rw [scheduleLiftDerivIter, scheduleLiftDerivIter, Matrix.mul_assoc, ih, hiter_succ n]; congr 1
        unfold scheduleLiftDeriv
        have hent : X.label.schedule.entry ((((X.point.1.val + 1) % X.label.schedule.period : ℕ) : ℤ) + (n : ℤ)).natAbs =
            X.label.schedule.entry ((X.point.1.val : ℤ) + ((n + 1 : ℕ) : ℤ)).natAbs :=
          hent_mod _ _ (by rw [hmod_succ (n : ℤ)]; congr 1; push_cast; ring)
        change !![2 + X.label.scale * X.label.schedule.entry
            ((((X.point.1.val + 1) % X.label.schedule.period : ℕ) : ℤ) + (n : ℤ)).natAbs * Real.cos _, -1; 1, 0] = _
        rw [hent]
  have hderiv1 : ∀ s : ℝ, deriv (C.Γ 1) s =
      matApp (scheduleLiftDeriv X.label.scale X.label.schedule X.point.1.val (C.Γ 0 s)) (deriv (C.Γ 0) s) := by
    intro s
    have htr : C.Γ 1 = fun u => scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 u) :=
      funext fun u => by simpa using C.transport 0 u
    have hg := (C.analytic 0 s trivial).differentiableAt.hasDerivAt
    have hg1 : HasDerivAt (fun u => (C.Γ 0 u).1) (deriv (C.Γ 0) s).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hg
    have hg2 : HasDerivAt (fun u => (C.Γ 0 u).2) (deriv (C.Γ 0) s).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hg
    have h1 : HasDerivAt (fun u => (scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 u)).1)
        ((2 + X.label.scale * X.label.schedule.entry X.point.1.val * Real.cos (C.Γ 0 s).1) * (deriv (C.Γ 0) s).1 +
          (-1) * (deriv (C.Γ 0) s).2) s := by
      have ha := ((hg1.const_mul 2).add (hg1.sin.const_mul (X.label.scale * X.label.schedule.entry X.point.1.val))).sub hg2
      have hfun : (fun u => (scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 u)).1) =
          (((fun y => 2 * (C.Γ 0 y).1) + fun y => X.label.scale * X.label.schedule.entry X.point.1.val * Real.sin (C.Γ 0 y).1) -
            fun u => (C.Γ 0 u).2) := by
        funext u; simp [scheduleLift]
      have hval : (2 + X.label.scale * X.label.schedule.entry X.point.1.val * Real.cos (C.Γ 0 s).1) * (deriv (C.Γ 0) s).1 +
          (-1) * (deriv (C.Γ 0) s).2 =
          2 * (deriv (C.Γ 0) s).1 + X.label.scale * X.label.schedule.entry X.point.1.val *
            (Real.cos (C.Γ 0 s).1 * (deriv (C.Γ 0) s).1) - (deriv (C.Γ 0) s).2 := by ring
      rwa [hfun, hval]
    have hpair : (fun u => scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 u)) =
        fun u => ((scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 u)).1, (C.Γ 0 u).1) :=
      funext fun u => by simp [scheduleLift]
    rw [htr, hpair, (h1.prodMk hg1).deriv]; simp [scheduleLiftDeriv, matApp]
  let C_1 : CanonicalStableCurve X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
      (C.Γ 1 0) X.stepFwd.E X.stepFwd.Y (diagFrameMat X.label.multiplier).det :=
    { Γ := fun j s => C.Γ (j + 1) s
      analytic := fun j => C.analytic (j + 1)
      base := rfl
      vel0 := by
        change deriv (C.Γ 1) 0 = X.stepFwd.Y
        rw [hderiv1 0, C.base, C.vel0, hM0]; rfl
      transport := fun j s => by
        rw [C.transport (j + 1) s]; unfold scheduleLift
        change _ = (2 * _ + X.label.scale * X.label.schedule.entry
            ((((X.point.1.val + 1) % X.label.schedule.period : ℕ) : ℤ) + j).natAbs * Real.sin _ - _, _)
        rw [hent_mod _ _ (by rw [hmod_succ j]; congr 1; ring)]
      decay := fun s => by
        obtain ⟨c, hc, K, hK⟩ := C.decay s
        refine ⟨c, hc, K * Real.exp (-c), fun n => ?_⟩
        rw [hiter_succ n]
        calc norm2 (C.Γ ((n : ℤ) + 1) s - scheduleLiftIter X.label.scale X.label.schedule X.point.1.val (n + 1) (canonicalRadianLift X.point.2))
            ≤ K * Real.exp (-c * ((n + 1 : ℕ) : ℝ)) := by exact_mod_cast hK (n + 1)
          _ = K * Real.exp (-c) * Real.exp (-c * (n : ℝ)) := by
              push_cast; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      normalization := fun s => by
        refine ((C.normalization s).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
        change X.label.multiplier * det2 (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule
            X.point.1.val (n + 1) (canonicalRadianLift X.point.2)) X.E) _ =
          (diagFrameMat X.label.multiplier).det * det2 _ _
        rw [hBdet, hiter_succ n, ← hditer_succ n, matApp_mul_eq, hM0]; rfl }
  let C_sh := canonicalStableCurve_shift_two_pi C_1 hproj1
  have hsh := canonicalStableCurve_shift_two_pi_props C_1 hproj1
  have hCf_eq : C_f_raw.Γ 0 = C_sh.Γ 0 := funext fun s => hCf_uniq C_f_raw C_sh 0 s
  let C_f : CanonicalStableCurve X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
      (canonicalRadianLift X.stepFwd.point.2) X.stepFwd.E X.stepFwd.Y X.stepFwd.label.multiplier :=
    { Γ := C_f_raw.Γ, analytic := C_f_raw.analytic, base := C_f_raw.base, vel0 := C_f_raw.vel0,
      transport := C_f_raw.transport, decay := C_f_raw.decay,
      normalization := fun s => (C_f_raw.normalization s).congr fun n =>
        congrArg (· * _) hBdet }
  refine ⟨C_f, fun t => ⟨?_, ?_⟩⟩
  · change (X.stepFwd.point.1, radianLiftProj (C_f_raw.Γ 0 t)) = _
    rw [hCf_eq, hsh.1 t]
    have h1 := scheduleMap_iterate_lift X.label.scale X.label.schedule X.point.1 (C.Γ 0 t) 1
    simp only [Function.iterate_one, scheduleLiftIter, Nat.cast_zero, add_zero] at h1
    have htr : C_1.Γ 0 t = scheduleLift X.label.scale X.label.schedule X.point.1.val (C.Γ 0 t) := by
      simpa [C_1] using C.transport 0 t
    rw [htr, h1]; rfl
  · change deriv (C_f_raw.Γ 0) t = _
    rw [hCf_eq, hsh.2.1 0 t]
    change deriv (C.Γ 1) t = _
    rw [hderiv1 t]
    have hMt : scheduleLiftDeriv X.label.scale X.label.schedule X.point.1.val (C.Γ 0 t) =
        scheduleDerivMat X.label.scale X.label.schedule (X.point.1, radianLiftProj (C.Γ 0 t)) := by
      simp only [scheduleLiftDeriv, scheduleDerivMat, radianLiftProj, cosRad,
        Real.cos_periodic.lift_coe, Int.natAbs_natCast]
    rw [hMt]

lemma borelRecenter_stepFwd_eq {γ : ℝ} (hR23 : RegularProfilesProp)
    {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {t : ℝ} (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (canonicalRadianLift X.point.2) X.E X.Y X.label.multiplier)
    {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : X.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1)
    (hreg_t : IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t) :
    borelRecenter X.stepFwd t = borelRecenter X t ∧
    ∃ (C_f : CanonicalStableCurve X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
        (canonicalRadianLift X.stepFwd.point.2) X.stepFwd.E X.stepFwd.Y X.stepFwd.label.multiplier)
      (E_tf : ℝ × ℝ),
      X.stepFwd.label.multiplier * det2 E_tf (deriv (C_f.Γ 0) t) = 1 ∧
      IsScheduleRegular X.stepFwd.label.scale X.stepFwd.label.schedule
        (X.stepFwd.point.1, radianLiftProj (C_f.Γ 0 t)) E_tf (deriv (C_f.Γ 0) t) χ_t := by
  let W_t : LabeledCrossing γ :=
    { label := X.label
      point := (X.point.1, radianLiftProj (C.Γ 0 t))
      E := E_t
      Y := deriv (C.Γ 0) t
      bracket_one := hbr_t }
  have hspecX := borelRecenter_spec hR23 hreg C hbr_t hreg_t
  obtain ⟨C_f, hCf⟩ := exists_stepFwd_curve_can hR23 hreg C
  have hrad_t : (X.stepFwd.point.1, radianLiftProj (C_f.Γ 0 t)) = W_t.stepFwd.point := (hCf t).1
  have hY_t : deriv (C_f.Γ 0) t = W_t.stepFwd.Y := (hCf t).2
  have hbr_tf : X.stepFwd.label.multiplier * det2 W_t.stepFwd.E (deriv (C_f.Γ 0) t) = 1 := by
    rw [hY_t]; exact W_t.stepFwd.bracket_one
  have hreg_tf : IsScheduleRegular X.stepFwd.label.scale X.stepFwd.label.schedule
      (X.stepFwd.point.1, radianLiftProj (C_f.Γ 0 t)) W_t.stepFwd.E (deriv (C_f.Γ 0) t) χ_t := by
    rw [hrad_t, hY_t]; exact isScheduleRegular_stepFwd (X := W_t) hreg_t
  have hspecF := borelRecenter_spec hR23 (isScheduleRegular_stepFwd hreg) C_f hbr_tf hreg_tf
  refine ⟨?_, C_f, W_t.stepFwd.E, hbr_tf, hreg_tf⟩
  rw [hspecF.1, hspecX.1]
  let Wf : LabeledCrossing γ :=
    { label := X.stepFwd.label
      point := (X.stepFwd.point.1, radianLiftProj (C_f.Γ 0 t))
      E := W_t.stepFwd.E
      Y := deriv (C_f.Γ 0) t
      bracket_one := hbr_tf }
  have hWf_eq : Wf = W_t.stepFwd := by
    have heq_fields : ∀ {W₁ W₂ : LabeledCrossing γ},
        W₁.label = W₂.label → HEq W₁.point W₂.point → W₁.E = W₂.E → W₁.Y = W₂.Y → W₁ = W₂ := by
      intro W₁ W₂ hl hp hE hY
      cases W₁; cases W₂; dsimp only at hl hp hE hY
      subst hl; cases hp; subst hE; subst hY; rfl
    exact heq_fields rfl (heq_of_eq hrad_t) rfl hY_t
  change toLastGeOneSection Wf = toLastGeOneSection W_t
  have h1 : W_t.stepFwd = W_t.shiftDate 1 := by
    simpa [shiftDate_zero] using (shiftDate_succ W_t 0).symm
  rw [hWf_eq, h1]
  exact toLastGeOneSection_shiftDate hreg_t 1

lemma borelRecenter_shiftDate_eq {γ : ℝ} (hR23 : RegularProfilesProp)
    {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (m : ℤ) {t : ℝ}
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (canonicalRadianLift X.point.2) X.E X.Y X.label.multiplier)
    {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : X.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1)
    (hreg_t : IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t)
    (C_m : CanonicalStableCurve (X.shiftDate m).label.scale (X.shiftDate m).label.schedule
      (X.shiftDate m).point.1.val (canonicalRadianLift (X.shiftDate m).point.2)
      (X.shiftDate m).E (X.shiftDate m).Y (X.shiftDate m).label.multiplier)
    {E_tm : ℝ × ℝ} {χ_tm : ℝ}
    (hbr_tm : (X.shiftDate m).label.multiplier * det2 E_tm (deriv (C_m.Γ 0) t) = 1)
    (hreg_tm : IsScheduleRegular (X.shiftDate m).label.scale (X.shiftDate m).label.schedule
      ((X.shiftDate m).point.1, radianLiftProj (C_m.Γ 0 t)) E_tm (deriv (C_m.Γ 0) t) χ_tm) :
    borelRecenter (X.shiftDate m) t = borelRecenter X t := by
  have hnat : ∀ (n : ℕ) (U : LabeledCrossing γ) (χU : ℝ),
      IsScheduleRegular U.label.scale U.label.schedule U.point U.E U.Y χU →
      ∀ (CU : CanonicalStableCurve U.label.scale U.label.schedule U.point.1.val
          (canonicalRadianLift U.point.2) U.E U.Y U.label.multiplier)
        (EU : ℝ × ℝ) (χUt : ℝ),
        U.label.multiplier * det2 EU (deriv (CU.Γ 0) t) = 1 →
        IsScheduleRegular U.label.scale U.label.schedule
          (U.point.1, radianLiftProj (CU.Γ 0 t)) EU (deriv (CU.Γ 0) t) χUt →
        borelRecenter (U.shiftDate (n : ℤ)) t = borelRecenter U t := by
    intro n; induction n with
    | zero => intro U _ _ _ _ _ _ _; simp [shiftDate_zero]
    | succ k ih =>
        intro U χU hregU CU EU χUt hbrU hregUt
        obtain ⟨h1, Cf, Ef, hbrf, hregf⟩ := borelRecenter_stepFwd_eq hR23 hregU CU hbrU hregUt
        have hsh : U.shiftDate ((k + 1 : ℕ) : ℤ) = U.stepFwd.shiftDate (k : ℤ) := by
          rw [show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by omega, ← shiftDate_add]; rfl
        rw [hsh, ih U.stepFwd χU (isScheduleRegular_stepFwd hregU) Cf Ef χUt hbrf hregf, h1]
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact hnat n X χ hreg C E_t χ_t hbr_t hreg_t
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    have hback : (X.shiftDate m).shiftDate (n : ℤ) = X := by
      rw [shiftDate_add, ← hn, add_neg_cancel, shiftDate_zero]
    have h1 := hnat n (X.shiftDate m) χ (isScheduleRegular_shiftDate hreg m) C_m E_tm χ_tm hbr_tm hreg_tm
    rw [hback] at h1
    exact h1.symm

/-! ## 3. Lifting section-level `S_t`-invariance to `CrossingMatchLaw.stable_inv` -/

private lemma rawRecenter_mem_regular_of_bg {γ : ℝ} (hR23 : RegularProfilesProp)
    {W : LabeledCrossing γ} {χ : ℝ}
    (hregW : IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ)
    (hbgW : BorelGoodCurve (diagFrameMat W.label.multiplier) W.label.scale W.label.schedule W.point W.Y) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (if W.encode.1 then borelRecenterRawFor (.alternating γ) W.encode t
       else borelRecenterRawFor .constant W.encode t) ∈ RegularCodeSet γ := by
  have hBdet : (diagFrameMat W.label.multiplier).det = W.label.multiplier := diagFrameMat_det _
  have hBne : (diagFrameMat W.label.multiplier).det ≠ 0 := by rw [hBdet]; exact W.label.multiplier_ne_zero
  obtain ⟨⟨C_W, _, _⟩, _, _, _⟩ :=
    (hR23.1 W.label.schedule W.label.scale (diagFrameMat W.label.multiplier) W.label.scale_pos hBne).1
      W.point (canonicalRadianLift W.point.2) W.E W.Y χ
      (radianLiftProj_canonicalRadianLift _) hregW (by rw [hBdet]; exact W.bracket_one)
  have hΓ := (borelGamma_eq_of_regular hR23 W.label.scale_pos hBne
    (by rw [hBdet]; exact W.bracket_one) (by rwa [radianLiftProj_canonicalRadianLift])).2 C_W 0
  have hY := (borelShearSeries_eq_of_regular hR23 W.label.scale_pos hBne
    (by rw [hBdet]; exact W.bracket_one) (by rwa [radianLiftProj_canonicalRadianLift]) C_W).1 0
  filter_upwards [hbgW.2.1] with t ⟨hbr_t, χ_t, hreg_t⟩
  rw [hY t] at hbr_t
  rw [hΓ t, hY t] at hreg_t
  have hE_eq : borelExpandingE (diagFrameMat W.label.multiplier) W.label.scale W.label.schedule
      (W.point.1, radianLiftProj (C_W.Γ 0 t)) (deriv (C_W.Γ 0) t) =
      borelCurveE (diagFrameMat W.label.multiplier) W.label.scale W.label.schedule
        W.point.1 (canonicalRadianLift W.point.2) W.Y t :=
    (borelExpandingE_eq_of_regular hBne hreg_t hbr_t).2.2
  let W_t : LabeledCrossing γ :=
    { label := W.label
      point := (W.point.1, radianLiftProj (C_W.Γ 0 t))
      E := borelCurveE (diagFrameMat W.label.multiplier) W.label.scale W.label.schedule
        W.point.1 (canonicalRadianLift W.point.2) W.Y t
      Y := deriv (C_W.Γ 0) t
      bracket_one := (congrArg (· * _) hBdet.symm).trans hbr_t }
  have hraw := borelRecenterRawFor_encode W t
  rw [hraw, hΓ t, hY t, hE_eq]
  exact encode_mem_regularCodeSet (X := W_t) hreg_t

private lemma unpack_rawRecenter_regular {γ : ℝ} (hR23 : RegularProfilesProp)
    {W : LabeledCrossing γ} {χ t : ℝ}
    (hregW : IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ)
    (hmem : (if W.encode.1 then borelRecenterRawFor (.alternating γ) W.encode t
             else borelRecenterRawFor .constant W.encode t) ∈ RegularCodeSet γ) :
    ∃ (C : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val
        (canonicalRadianLift W.point.2) W.E W.Y W.label.multiplier)
      (E_t : ℝ × ℝ) (χ_t : ℝ),
      W.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
      IsScheduleRegular W.label.scale W.label.schedule
        (W.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t := by
  have hBdet : (diagFrameMat W.label.multiplier).det = W.label.multiplier := diagFrameMat_det _
  have hBne : (diagFrameMat W.label.multiplier).det ≠ 0 := by rw [hBdet]; exact W.label.multiplier_ne_zero
  obtain ⟨⟨C_raw, _, _⟩, _, _, _⟩ :=
    (hR23.1 W.label.schedule W.label.scale (diagFrameMat W.label.multiplier) W.label.scale_pos hBne).1
      W.point (canonicalRadianLift W.point.2) W.E W.Y χ
      (radianLiftProj_canonicalRadianLift _) hregW (by rw [hBdet]; exact W.bracket_one)
  let C : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val
      (canonicalRadianLift W.point.2) W.E W.Y W.label.multiplier :=
    { Γ := C_raw.Γ, analytic := C_raw.analytic, base := C_raw.base, vel0 := C_raw.vel0,
      transport := C_raw.transport, decay := C_raw.decay,
      normalization := fun s => (C_raw.normalization s).congr fun n =>
        congrArg (· * _) hBdet }
  have hΓ := (borelGamma_eq_of_regular hR23 W.label.scale_pos hBne
    (by rw [hBdet]; exact W.bracket_one) (by rwa [radianLiftProj_canonicalRadianLift])).2 C_raw 0 t
  have hY := (borelShearSeries_eq_of_regular hR23 W.label.scale_pos hBne
    (by rw [hBdet]; exact W.bracket_one) (by rwa [radianLiftProj_canonicalRadianLift]) C_raw).1 0 t
  set E_t := borelExpandingE (diagFrameMat W.label.multiplier) W.label.scale W.label.schedule
    (W.point.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t)
  rw [borelRecenterRawFor_encode W t, hΓ, hY] at hmem
  have hbr_t : W.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1 := hmem.2.2.2.1
  let W_t : LabeledCrossing γ :=
    { label := W.label, point := (W.point.1, radianLiftProj (C.Γ 0 t)),
      E := E_t, Y := deriv (C.Γ 0) t, bracket_one := hbr_t }
  obtain ⟨χ_t, hreg_t⟩ := exists_regular_of_encode_mem_regularCodeSet (X := W_t) hmem
  exact ⟨C, E_t, χ_t, hbr_t, hreg_t⟩

/-- Lifts a.e.-`t` simultaneous `borelRecenterCode` invariance of the section pair law
`μ_pair = law(toLastGeOneSection X, toLastGeOneSection Z)` to `CrossingMatchLaw.stable_inv`. -/
theorem ae_stable_inv_of_section_inv {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    (π : Measure Ω) [IsProbabilityMeasure π]
    (hR23 : RegularProfilesProp)
    {X Z : Ω → LabeledCrossing γ}
    (hX_m : MeasurableCrossingRV X) (hZ_m : MeasurableCrossingRV Z)
    (hae_bg : ∀ᵐ ω ∂π,
      (∃ χX, IsScheduleRegular (X ω).label.scale (X ω).label.schedule (X ω).point (X ω).E (X ω).Y χX) ∧
      (∃ χZ, IsScheduleRegular (Z ω).label.scale (Z ω).label.schedule (Z ω).point (Z ω).E (Z ω).Y χZ) ∧
      ∀ m : ℤ,
        let Xm := (X ω).shiftDate m
        let Zm := (Z ω).shiftDate m
        BorelGoodCurve (diagFrameMat Xm.label.multiplier) Xm.label.scale Xm.label.schedule Xm.point Xm.Y ∧
        BorelGoodCurve (diagFrameMat Zm.label.multiplier) Zm.label.scale Zm.label.schedule Zm.point Zm.Y)
    (hstab_sec : ∀ᵐ t ∂(volume : Measure ℝ),
      let μ_pair := π.map (fun ω => ((toLastGeOneSection (X ω)).encode, (toLastGeOneSection (Z ω)).encode))
      μ_pair.map (fun p => (borelRecenterCode γ p.1 t, borelRecenterCode γ p.2 t)) = μ_pair) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      ∃ X₁_t X₂_t : Ω → LabeledCrossing γ,
        MeasurableCrossingRV X₁_t ∧ MeasurableCrossingRV X₂_t ∧
        (∀ᵐ ω ∂π, IsCanonicalRecentering (X ω) (X₁_t ω) t ∧
          IsCanonicalRecentering (Z ω) (X₂_t ω) t) ∧
        ∀ S : Set (CrossingCode × CrossingCode),
          MeasurableSet S → IsDateInvariantPairSet γ S →
          π { ω | ((X₁_t ω).encode, (X₂_t ω).encode) ∈ S } =
            π { ω | ((X ω).encode, (Z ω).encode) ∈ S } := by
  let secPairMap : Ω → CrossingCode × CrossingCode :=
    fun ω => ((toLastGeOneSection (X ω)).encode, (toLastGeOneSection (Z ω)).encode)
  have hsecPair_m : Measurable secPairMap := by
    have h1 : secPairMap = fun ω =>
        (toLastGeOneSectionCode γ (X ω).encode, toLastGeOneSectionCode γ (Z ω).encode) :=
      funext fun ω => by simp [secPairMap, toLastGeOneSectionCode_encode]
    rw [h1]
    exact ((measurable_toLastGeOneSectionCode γ).comp hX_m).prodMk
      ((measurable_toLastGeOneSectionCode γ).comp hZ_m)
  let rawCode : CrossingCode × ℝ → CrossingCode := fun p =>
    if p.1.1 then borelRecenterRawFor (.alternating γ) p.1 p.2 else borelRecenterRawFor .constant p.1 p.2
  have hraw_m : Measurable rawCode :=
    measurable_if_bool (measurable_fst.comp measurable_fst)
      (measurable_borelRecenterRawFor (.alternating γ)) (measurable_borelRecenterRawFor .constant)
  let RegAt (W_rv : Ω → LabeledCrossing γ) : Set (Ω × ℝ) :=
    { p | rawCode ((W_rv p.1).encode, p.2) ∈ RegularCodeSet γ }
  have hRegAt_m : ∀ (W_rv : Ω → LabeledCrossing γ), MeasurableCrossingRV W_rv →
      MeasurableSet (RegAt W_rv) := fun W_rv hW_m =>
    (hraw_m.comp ((hW_m.comp measurable_fst).prodMk measurable_snd)) (measurableSet_regularCodeSet γ)
  have hsecX_m : MeasurableCrossingRV (fun ω => toLastGeOneSection (X ω)) := by
    unfold MeasurableCrossingRV
    have h1 : (fun ω => (toLastGeOneSection (X ω)).encode) = fun ω => toLastGeOneSectionCode γ (X ω).encode :=
      funext fun ω => (toLastGeOneSectionCode_encode (X ω)).symm
    rw [h1]; exact (measurable_toLastGeOneSectionCode γ).comp hX_m
  have hsecZ_m : MeasurableCrossingRV (fun ω => toLastGeOneSection (Z ω)) := by
    unfold MeasurableCrossingRV
    have h1 : (fun ω => (toLastGeOneSection (Z ω)).encode) = fun ω => toLastGeOneSectionCode γ (Z ω).encode :=
      funext fun ω => (toLastGeOneSectionCode_encode (Z ω)).symm
    rw [h1]; exact (measurable_toLastGeOneSectionCode γ).comp hZ_m
  let AllReg : Set (Ω × ℝ) :=
    RegAt X ∩ RegAt Z ∩ RegAt (fun ω => toLastGeOneSection (X ω)) ∩
      RegAt (fun ω => toLastGeOneSection (Z ω))
  have hAllReg_m : MeasurableSet AllReg :=
    (((hRegAt_m X hX_m).inter (hRegAt_m Z hZ_m)).inter (hRegAt_m _ hsecX_m)).inter (hRegAt_m _ hsecZ_m)
  have hae_ωt : ∀ᵐ ω ∂π, ∀ᵐ t ∂(volume : Measure ℝ), (ω, t) ∈ AllReg := by
    filter_upwards [hae_bg] with ω ⟨⟨χX, hregX⟩, ⟨χZ, hregZ⟩, hbg⟩
    have h1 := rawRecenter_mem_regular_of_bg hR23 hregX (hbg 0).1
    have h2 := rawRecenter_mem_regular_of_bg hR23 hregZ (hbg 0).2
    have h3 := rawRecenter_mem_regular_of_bg hR23
      (isScheduleRegular_shiftDate hregX (lastGeOneDateCode γ (X ω).encode))
      (hbg (lastGeOneDateCode γ (X ω).encode)).1
    have h4 := rawRecenter_mem_regular_of_bg hR23
      (isScheduleRegular_shiftDate hregZ (lastGeOneDateCode γ (Z ω).encode))
      (hbg (lastGeOneDateCode γ (Z ω).encode)).2
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
    exact ⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩
  have hae_tω : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ ω ∂π, (ω, t) ∈ AllReg :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ((Measure.ae_prod_iff_ae_ae hAllReg_m).mpr hae_ωt))
  filter_upwards [hstab_sec, hae_tω] with t hinv_t ht
  have hrec_t : ∀ᵐ ω ∂π,
      IsCanonicalRecentering (X ω) (borelRecenter (X ω) t) t ∧
      IsCanonicalRecentering (Z ω) (borelRecenter (Z ω) t) t ∧
      (borelRecenter (X ω) t).encode = borelRecenterCode γ (toLastGeOneSection (X ω)).encode t ∧
      (borelRecenter (Z ω) t).encode = borelRecenterCode γ (toLastGeOneSection (Z ω)).encode t := by
    filter_upwards [hae_bg, ht] with ω ⟨⟨χX, hregX⟩, ⟨χZ, hregZ⟩, _⟩ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    obtain ⟨CX, EX, χXt, hbrX, hregXt⟩ := unpack_rawRecenter_regular hR23 hregX h1
    obtain ⟨CZ, EZ, χZt, hbrZ, hregZt⟩ := unpack_rawRecenter_regular hR23 hregZ h2
    obtain ⟨CXs, EXs, χXst, hbrXs, hregXst⟩ :=
      unpack_rawRecenter_regular hR23 (isScheduleRegular_shiftDate hregX (lastGeOneDateCode γ (X ω).encode)) h3
    obtain ⟨CZs, EZs, χZst, hbrZs, hregZst⟩ :=
      unpack_rawRecenter_regular hR23 (isScheduleRegular_shiftDate hregZ (lastGeOneDateCode γ (Z ω).encode)) h4
    have hspX := borelRecenter_spec hR23 hregX CX hbrX hregXt
    have hspZ := borelRecenter_spec hR23 hregZ CZ hbrZ hregZt
    have hspXs := borelRecenter_spec hR23 (isScheduleRegular_shiftDate hregX _) CXs hbrXs hregXst
    have hspZs := borelRecenter_spec hR23 (isScheduleRegular_shiftDate hregZ _) CZs hbrZs hregZst
    have hshX := borelRecenter_shiftDate_eq hR23 hregX (lastGeOneDateCode γ (X ω).encode)
      CX hbrX hregXt CXs hbrXs hregXst
    have hshZ := borelRecenter_shiftDate_eq hR23 hregZ (lastGeOneDateCode γ (Z ω).encode)
      CZ hbrZ hregZt CZs hbrZs hregZst
    exact ⟨hspX.2.2, hspZ.2.2,
      by rw [← hshX]; exact hspXs.2.1,
      by rw [← hshZ]; exact hspZs.2.1⟩
  refine ⟨fun ω => borelRecenter (X ω) t, fun ω => borelRecenter (Z ω) t,
    measurable_borelRecenter_encode hX_m t, measurable_borelRecenter_encode hZ_m t,
    hrec_t.mono fun _ h => ⟨h.1, h.2.1⟩, fun S hS hS_inv => ?_⟩
  have hrec_m : Measurable (fun c => borelRecenterCode γ c t) :=
    (measurable_borelRecenterCode γ).of_uncurry_right
  have hm_pair : Measurable (fun p : CrossingCode × CrossingCode =>
      (borelRecenterCode γ p.1 t, borelRecenterCode γ p.2 t)) :=
    (hrec_m.comp measurable_fst).prodMk (hrec_m.comp measurable_snd)
  have hmap_rec : π { ω | ((borelRecenter (X ω) t).encode, (borelRecenter (Z ω) t).encode) ∈ S } =
      ((π.map secPairMap).map (fun p => (borelRecenterCode γ p.1 t, borelRecenterCode γ p.2 t))) S := by
    rw [Measure.map_map hm_pair hsecPair_m, Measure.map_apply (hm_pair.comp hsecPair_m) hS]
    refine measure_congr ?_
    filter_upwards [hrec_t] with ω h
    simp only [Set.mem_preimage, Function.comp_def, secPairMap, h.2.2.1, h.2.2.2]
  rw [hmap_rec, hinv_t, Measure.map_apply hsecPair_m hS]
  refine congrArg π ?_
  ext ω
  simp only [Set.mem_preimage, secPairMap, Set.mem_ofPred_eq]
  exact hS_inv (X ω) (Z ω) (lastGeOneDateCode γ (X ω).encode) (lastGeOneDateCode γ (Z ω).encode)

end SmallParameterStandardMap.R27.Step8
