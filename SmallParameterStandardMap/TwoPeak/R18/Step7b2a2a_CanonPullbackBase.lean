module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b3d_EndRecentering

@[expose] public section

/-!
# `R18` Step 7b2a2a: Measurable Cauchy Limits, `unstableFromStable` & Forward Curve Bootstrap

Exports:
1. `cauchyLim` / `cauchyLim2`: general measurable pointwise Cauchy-limit combinators.
2. `radianTorusLift`: canonical measurable section `RadianTorus → ℝ × ℝ` of `radianLiftProj`.
3. `unstableApprox` & `unstableFromStable`: backward cocycle projection recovering the unique
   expanding vector `E` from `(A, d, d₀, z, Y)` at any regular point.
4. `scheduleLiftInv`, `scheduleLiftInvIter`, `canonPointApprox`, `scheduleLiftInv_step_err`, and
   `canonCurve_forward_sharp_bounds`: Pesin rate bootstrap giving sharp exponential bounds on
   `w_n = C.Γ n t - z_n`, `a_n = d₀ det2 w_n Y_n`, and `b_n - t = d₀ det2 E_n w_n - t`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Measurable Pointwise Cauchy Limit & Canonical Radian Lift -/

/-- Measurable pointwise limit of a sequence of real functions, defaulting to `0` where non-Cauchy. -/
def cauchyLim {α : Type*} (f : ℕ → α → ℝ) (x : α) : ℝ :=
  open Classical in
  if CauchySeq (fun n => f n x) then limUnder atTop (fun n => f n x) else 0

lemma cauchyLim_eq_of_tendsto {α : Type*} {f : ℕ → α → ℝ} {x : α} {L : ℝ}
    (h : Tendsto (fun n => f n x) atTop (𝓝 L)) : cauchyLim f x = L := by
  classical
  dsimp only [cauchyLim]
  simp only [h.cauchySeq, ↓reduceIte]
  exact h.limUnder_eq

lemma measurable_cauchyLim {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ n, Measurable (f n)) : Measurable (cauchyLim f) := by
  classical
  have hset : MeasurableSet { x : α | CauchySeq (fun n => f n x) } := by
    have heq : { x : α | CauchySeq (fun n => f n x) } =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, ⋂ m ≥ N,
          { x : α | |f n x - f m x| ≤ ((k + 1 : ℕ) : ℝ)⁻¹ } := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      constructor
      · intro hc k
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity)
        exact ⟨N, fun n hn m hm => by simpa [Real.dist_eq] using (hN n hn m hm).le⟩
      · intro h; refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun n hn m hm => by rw [Real.dist_eq]; exact (hN n hn m hm).trans_lt (by simpa [one_div] using hk)⟩
    rw [heq]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
          measurableSet_le ((hf n).sub (hf m)).abs measurable_const
  let g (n : ℕ) (x : α) : ℝ := if CauchySeq (fun k => f k x) then f n x else 0
  have hg_m : ∀ n, Measurable (g n) := fun n => Measurable.ite hset (hf n) measurable_const
  refine measurable_of_tendsto_metrizable hg_m (tendsto_pi_nhds.mpr fun x => ?_)
  dsimp only [g, cauchyLim]
  split_ifs with hc
  · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    rwa [hL.limUnder_eq]
  · exact tendsto_const_nhds

/-- Measurable pointwise limit of a sequence of `ℝ × ℝ`-valued functions. -/
def cauchyLim2 {α : Type*} (f : ℕ → α → ℝ × ℝ) (x : α) : ℝ × ℝ :=
  (cauchyLim (fun n a => (f n a).1) x, cauchyLim (fun n a => (f n a).2) x)

lemma cauchyLim2_eq_of_tendsto {α : Type*} {f : ℕ → α → ℝ × ℝ} {x : α} {L : ℝ × ℝ}
    (h : Tendsto (fun n => f n x) atTop (𝓝 L)) : cauchyLim2 f x = L := by
  have h1 : Tendsto (fun n => (f n x).1) atTop (𝓝 L.1) := (continuous_fst.tendsto L).comp h
  have h2 : Tendsto (fun n => (f n x).2) atTop (𝓝 L.2) := (continuous_snd.tendsto L).comp h
  exact Prod.ext (cauchyLim_eq_of_tendsto (f := fun n a => (f n a).1) h1)
    (cauchyLim_eq_of_tendsto (f := fun n a => (f n a).2) h2)

lemma measurable_cauchyLim2 {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ × ℝ}
    (hf : ∀ n, Measurable (f n)) : Measurable (cauchyLim2 f) :=
  (measurable_cauchyLim fun n => measurable_fst.comp (hf n)).prodMk
    (measurable_cauchyLim fun n => measurable_snd.comp (hf n))

/-- Canonical measurable lift `RadianTorus → ℝ × ℝ`. -/
def radianTorusLift (p : RadianTorus) : ℝ × ℝ :=
  ((AddCircle.equivIco (2 * Real.pi) 0 p.1).val, (AddCircle.equivIco (2 * Real.pi) 0 p.2).val)

lemma measurable_radianTorusLift : Measurable radianTorusLift :=
  (measurable_subtypeVal.comp ((AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable.comp measurable_fst)).prodMk
    (measurable_subtypeVal.comp ((AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable.comp measurable_snd))

lemma radianLiftProj_radianTorusLift (p : RadianTorus) : radianLiftProj (radianTorusLift p) = p := by
  ext <;> simp [radianLiftProj, radianTorusLift, AddCircle.coe_equivIco]

/-! ## 2. Backward Cocycle Recovery of the Unique Expanding Vector `E` -/

def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Finite-`n` backward approximation to the unique expanding vector `E` with `d₀ * det2 E Y = 1`. -/
def unstableApprox (A : ℝ) (d : SineSchedule) (d₀ : ℝ)
    (z : Fin d.period × RadianTorus) (Y : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  let u : ℝ × ℝ := (d₀ * normSq2 Y)⁻¹ • (Y.2, -Y.1)
  let Mn := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n
  let Mu := matApp Mn u
  let MY := matApp Mn Y
  u - (dot2 Mu MY / normSq2 MY) • Y

/-- Measurable recovery of `E` from `(A, d, d₀, z, Y)`. -/
def unstableFromStable (A : ℝ) (d : SineSchedule) (d₀ : ℝ)
    (z : Fin d.period × RadianTorus) (Y : ℝ × ℝ) : ℝ × ℝ :=
  cauchyLim2 (fun n (_ : Unit) => unstableApprox A d d₀ z Y n) ()

lemma tendsto_unstableApprox_of_regular {A d₀ χ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1) :
    Tendsto (unstableApprox A d d₀ z Y) atTop (𝓝 E) := by
  have hd₀ : d₀ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hbr; norm_num at hbr
  have hEY : det2 E Y ≠ 0 := hreg.2.1
  have hY_sq : 0 < normSq2 Y := by
    by_contra hle; push Not at hle
    have h1 : Y.1 = 0 ∧ Y.2 = 0 := by unfold normSq2 at hle; constructor <;> nlinarith [sq_nonneg Y.1, sq_nonneg Y.2]
    exact hEY (by simp [det2, h1.1, h1.2])
  let u : ℝ × ℝ := (d₀ * normSq2 Y)⁻¹ • (Y.2, -Y.1)
  have hu_det : det2 u Y = det2 E Y := by
    apply mul_left_cancel₀ hd₀
    rw [hbr]
    have hdu : det2 u Y = (d₀ * normSq2 Y)⁻¹ * normSq2 Y := by
      dsimp only [u, det2, normSq2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hdu]; field_simp [hd₀, hY_sq.ne']
  let c : ℝ := det2 E u / det2 E Y
  have hu_eq : u = E + c • Y := by
    dsimp only [det2] at hu_det hEY; ext
    · apply mul_right_cancel₀ hEY
      dsimp only [c, Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2]
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hEY]; linear_combination E.1 * hu_det
    · apply mul_right_cancel₀ hEY
      dsimp only [c, Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2]
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hEY]; linear_combination E.2 * hu_det
  have hχ : 0 < χ := hreg.1
  let Mn (n : ℕ) := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n
  have hE_dec : ∀ᶠ n : ℕ in atTop, norm2 (matApp (Mn n) E) < Real.exp (-(χ / 2) * (n : ℝ)) := by
    filter_upwards [hreg.2.2.2.2.1.eventually (Iio_mem_nhds (by linarith : -χ < -(χ / 2))),
      eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hlog : Real.log (norm2 (matApp (Mn n) E)) < -(χ / 2) * (n : ℝ) := by
      have := (div_lt_iff₀ hnpos).mp hn; linarith
    by_cases h0 : norm2 (matApp (Mn n) E) = 0
    · rw [h0]; exact Real.exp_pos _
    · have hpos : 0 < norm2 (matApp (Mn n) E) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      exact (Real.log_lt_iff_lt_exp hpos).mp hlog
  have hY_gr : ∀ᶠ n : ℕ in atTop, Real.exp ((χ / 2) * (n : ℝ)) < norm2 (matApp (Mn n) Y) := by
    filter_upwards [hreg.2.2.2.2.2.eventually (Ioi_mem_nhds (by linarith : χ / 2 < χ)),
      eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hlog : (χ / 2) * (n : ℝ) < Real.log (norm2 (matApp (Mn n) Y)) := (lt_div_iff₀ hnpos).mp hn
    have hpos : 0 < norm2 (matApp (Mn n) Y) := by
      by_contra hle; have h0 : norm2 (matApp (Mn n) Y) = 0 := le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
      rw [h0, Real.log_zero] at hlog; linarith [mul_pos (half_pos hχ) hnpos]
    calc Real.exp ((χ / 2) * (n : ℝ)) < Real.exp (Real.log (norm2 (matApp (Mn n) Y))) := Real.exp_lt_exp.mpr hlog
      _ = norm2 (matApp (Mn n) Y) := Real.exp_log hpos
  have hcoeff_lim : Tendsto (fun n : ℕ => dot2 (matApp (Mn n) u) (matApp (Mn n) Y) / normSq2 (matApp (Mn n) Y))
      atTop (𝓝 c) := by
    have hdiff_ev : ∀ᶠ n : ℕ in atTop,
        |dot2 (matApp (Mn n) u) (matApp (Mn n) Y) / normSq2 (matApp (Mn n) Y) - c| ≤ Real.exp (-χ * (n : ℝ)) := by
      filter_upwards [hE_dec, hY_gr] with n hEn hYn
      have hYpos : 0 < norm2 (matApp (Mn n) Y) := (Real.exp_pos _).trans hYn
      have hYsq : normSq2 (matApp (Mn n) Y) = norm2 (matApp (Mn n) Y) ^ 2 :=
        (Real.sq_sqrt (by unfold normSq2; positivity)).symm
      have hYsq_pos : 0 < normSq2 (matApp (Mn n) Y) := by rw [hYsq]; positivity
      have hlin : matApp (Mn n) u = matApp (Mn n) E + c • matApp (Mn n) Y := by
        rw [hu_eq]; ext <;> (simp [matApp]; ring)
      have hdot : dot2 (matApp (Mn n) u) (matApp (Mn n) Y) =
          dot2 (matApp (Mn n) E) (matApp (Mn n) Y) + c * normSq2 (matApp (Mn n) Y) := by
        rw [hlin]; dsimp only [dot2, normSq2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hdot, add_div, mul_div_cancel_right₀ _ hYsq_pos.ne', add_sub_cancel_right, abs_div, abs_of_pos hYsq_pos]
      have hcs : |dot2 (matApp (Mn n) E) (matApp (Mn n) Y)| ≤ norm2 (matApp (Mn n) E) * norm2 (matApp (Mn n) Y) := by
        have hsq : (dot2 (matApp (Mn n) E) (matApp (Mn n) Y)) ^ 2 ≤
            normSq2 (matApp (Mn n) E) * normSq2 (matApp (Mn n) Y) := by
          unfold dot2 normSq2; nlinarith [sq_nonneg ((matApp (Mn n) E).1 * (matApp (Mn n) Y).2 - (matApp (Mn n) E).2 * (matApp (Mn n) Y).1)]
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1
      calc |dot2 (matApp (Mn n) E) (matApp (Mn n) Y)| / normSq2 (matApp (Mn n) Y)
          ≤ (norm2 (matApp (Mn n) E) * norm2 (matApp (Mn n) Y)) / (norm2 (matApp (Mn n) Y) ^ 2) := by rw [hYsq]; gcongr
        _ = norm2 (matApp (Mn n) E) / norm2 (matApp (Mn n) Y) := by field_simp [hYpos.ne']
        _ ≤ Real.exp (-(χ / 2) * (n : ℝ)) / Real.exp ((χ / 2) * (n : ℝ)) :=
            div_le_div₀ (Real.exp_pos _).le hEn.le (Real.exp_pos _) hYn.le
        _ = Real.exp (-χ * (n : ℝ)) := by rw [← Real.exp_sub]; congr 1; ring
    have h0 : Tendsto (fun n : ℕ => Real.exp (-χ * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (Real.exp (-χ)) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      exact h1.congr fun n => by rw [← Real.exp_natCast_mul]; congr 1; ring
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hdiff_ev.mono fun n hn => by simpa [Real.norm_eq_abs] using hn) h0)
  have hsub : Tendsto (fun n => u - (dot2 (matApp (Mn n) u) (matApp (Mn n) Y) / normSq2 (matApp (Mn n) Y)) • Y)
      atTop (𝓝 (u - c • Y)) := tendsto_const_nhds.sub (hcoeff_lim.smul_const Y)
  rw [show u - c • Y = E by rw [hu_eq, add_sub_cancel_right]] at hsub
  exact hsub

lemma unstableFromStable_eq_of_regular {A d₀ χ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E Y : ℝ × ℝ}
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1) :
    unstableFromStable A d d₀ z Y = E :=
  cauchyLim2_eq_of_tendsto (tendsto_unstableApprox_of_regular hreg hbr)

/-! ## 3. Inverse Lift & Sharp Forward Curve Bootstrap -/

/-- Exact inverse of `scheduleLift A d j`. -/
def scheduleLiftInv (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, 2 * w.2 + A * d.entry j.natAbs * Real.sin w.2 - w.1)

lemma scheduleLiftInv_scheduleLift (A : ℝ) (d : SineSchedule) (j : ℤ) (w : ℝ × ℝ) :
    scheduleLiftInv A d j (scheduleLift A d j w) = w := by
  ext <;> simp [scheduleLiftInv, scheduleLift]

/-- `n`-step backward lift iterate inverting `scheduleLiftIter A d i₀ n`. -/
def scheduleLiftInvIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, w => w
  | n + 1, w => scheduleLiftInvIter A d i₀ n (scheduleLiftInv A d (i₀ + (n : ℤ)) w)

lemma continuous_scheduleLiftInvIter (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (n : ℕ) :
    Continuous (scheduleLiftInvIter A d i₀ n) := by
  induction n with
  | zero => exact continuous_id
  | succ r ih =>
    have hstep : Continuous (scheduleLiftInv A d (i₀ + (r : ℤ))) :=
      continuous_snd.prodMk ((((continuous_const.mul continuous_snd).add
        (continuous_const.mul (Real.continuous_sin.comp continuous_snd))).sub continuous_fst))
    exact ih.comp hstep

lemma scheduleLiftInvIter_add (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (k r : ℕ) (w : ℝ × ℝ) :
    scheduleLiftInvIter A d i₀ (k + r) w =
      scheduleLiftInvIter A d i₀ k (scheduleLiftInvIter A d (i₀ + (k : ℤ)) r w) := by
  induction r generalizing w with
  | zero => rfl
  | succ m ih =>
    change scheduleLiftInvIter A d i₀ (k + m) (scheduleLiftInv A d (i₀ + ((k + m : ℕ) : ℤ)) w) = _
    rw [ih, show i₀ + ((k + m : ℕ) : ℤ) = (i₀ + (k : ℤ)) + (m : ℤ) by push_cast; ring]; rfl

lemma scheduleLiftInvIter_canon {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z₀ E Y : ℝ × ℝ} {d₀ : ℝ}
    (C : CanonicalStableCurve A d i₀ z₀ E Y d₀) (t : ℝ) (n : ℕ) :
    scheduleLiftInvIter A d i₀ n (C.Γ (n : ℤ) t) = C.Γ 0 t := by
  induction n with
  | zero => rfl
  | succ r ih =>
    change scheduleLiftInvIter A d i₀ r (scheduleLiftInv A d (i₀ + (r : ℤ)) (C.Γ ((r + 1 : ℕ) : ℤ) t)) = _
    rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, C.transport (r : ℤ) t,
      scheduleLiftInv_scheduleLift, ih]

/-- Finite-`n` pullback approximation to `C.Γ 0 t`. -/
def canonPointApprox (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (z₀ Y : ℝ × ℝ) (t : ℝ) (n : ℕ) : ℝ × ℝ :=
  scheduleLiftInvIter A d i₀ n (scheduleLiftIter A d i₀ n z₀ + t • matApp (scheduleLiftDerivIter A d i₀ n z₀) Y)

lemma norm2_add_le_cm (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  change Real.sqrt _ ≤ Real.sqrt _ + Real.sqrt _
  have hu := Real.sqrt_nonneg (normSq2 u); have hv := Real.sqrt_nonneg (normSq2 v)
  rw [← Real.sqrt_sq (add_nonneg hu hv)]; apply Real.sqrt_le_sqrt
  have hcs : u.1 * v.1 + u.2 * v.2 ≤ norm2 u * norm2 v := by
    have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ normSq2 u * normSq2 v := by
      unfold normSq2; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1; exact (le_abs_self _).trans h1
  have hsu : norm2 u ^ 2 = normSq2 u := Real.sq_sqrt (by unfold normSq2; positivity)
  have hsv : norm2 v ^ 2 = normSq2 v := Real.sq_sqrt (by unfold normSq2; positivity)
  unfold norm2 at hcs hsu hsv; unfold normSq2 at hcs hsu hsv ⊢; dsimp only [Prod.fst_add, Prod.snd_add]; nlinarith

lemma norm2_smul_cm (c : ℝ) (v : ℝ × ℝ) : norm2 (c • v) = |c| * norm2 v := by
  unfold norm2 normSq2
  rw [show (c • v).1 ^ 2 + (c • v).2 ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by dsimp; ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma abs_det2_le_cm (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1

private lemma abs_sin_taylor_le (x h : ℝ) : |Real.sin (x + h) - Real.sin x - Real.cos x * h| ≤ h ^ 2 := by
  let g : ℝ → ℝ := fun s => Real.sin (x + s) - Real.sin x - Real.cos x * s
  have hg_diff : ∀ s : ℝ, HasDerivAt g (Real.cos (x + s) - Real.cos x) s := fun s => by
    have h1 : HasDerivAt (fun u => Real.sin (x + u)) (Real.cos (x + s) * 1) s :=
      (Real.hasDerivAt_sin (x + s)).comp s ((hasDerivAt_id s).const_add x)
    have h2 : HasDerivAt (fun u => Real.cos x * u) (Real.cos x * 1) s := (hasDerivAt_id s).const_mul (Real.cos x)
    exact ((h1.sub (hasDerivAt_const s (Real.sin x))).sub h2).congr_deriv (by ring)
  have hS : Convex ℝ (closedBall (0 : ℝ) |h|) := convex_closedBall 0 |h|
  have h0_mem : (0 : ℝ) ∈ closedBall (0 : ℝ) |h| := mem_closedBall_self (abs_nonneg _)
  have hh_mem : h ∈ closedBall (0 : ℝ) |h| := by simp [mem_closedBall, dist_zero_right]
  have hbd := Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall (0 : ℝ) |h|) (f := g) (C := |h|)
    (fun s _ => (hg_diff s).differentiableAt)
    (fun s hs => by
      rw [(hg_diff s).deriv, Real.norm_eq_abs]
      have hs' : |s| ≤ |h| := by simpa [mem_closedBall, dist_zero_right] using hs
      exact (Real.abs_cos_sub_cos_le (x + s) x).trans (by simpa [add_sub_cancel_left] using hs'))
    hS h0_mem hh_mem
  simp only [g, add_zero, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at hbd
  calc |Real.sin (x + h) - Real.sin x - Real.cos x * h| ≤ |h| * |h| := hbd
    _ = h ^ 2 := by rw [← sq, sq_abs]

private lemma abs_schedule_entry_le (d : SineSchedule) (k : ℕ) :
    |d.entry k| ≤ max 1 (|d.entry 0| + |d.entry 1|) := by
  cases d with
  | constant => simp [SineSchedule.entry]
  | alternating γ =>
    have h0 : |((SineSchedule.alternating γ).entry 0)| = 1 := by simp [SineSchedule.entry]
    have h1 : |((SineSchedule.alternating γ).entry 1)| = |γ| := by simp [SineSchedule.entry]
    rw [h0, h1]; dsimp only [SineSchedule.entry]
    split_ifs
    · simp
    · exact (by linarith : |γ| ≤ 1 + |γ|).trans (le_max_right _ _)

lemma scheduleLiftDerivIter_eq_cocycle {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z₀ : ℝ × ℝ} (hz₀ : radianLiftProj z₀ = z.2) (n : ℕ) :
    (scheduleMap A d)^[n] z =
      (⟨((z.1.val : ℤ) + (n : ℤ)).natAbs % d.period, Nat.mod_lt _ d.period_pos⟩,
        radianLiftProj (scheduleLiftIter A d z.1.val n z₀)) ∧
    scheduleLiftDerivIter A d z.1.val n z₀ = cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n := by
  induction n with
  | zero => refine ⟨Prod.ext (Fin.ext (by simp [Nat.mod_eq_of_lt z.1.isLt])) hz₀.symm, rfl⟩
  | succ r ih =>
    have hper : d.entry (((z.1.val : ℤ) + (r : ℤ)).natAbs % d.period) = d.entry ((z.1.val : ℤ) + (r : ℤ)).natAbs := by
      cases d with | constant => rfl | alternating γ => simp [SineSchedule.entry, SineSchedule.period]
    have hstep_pt : scheduleMap A d ((scheduleMap A d)^[r] z) =
        (⟨((z.1.val : ℤ) + ((r + 1 : ℕ) : ℤ)).natAbs % d.period, Nat.mod_lt _ d.period_pos⟩,
          radianLiftProj (scheduleLiftIter A d z.1.val (r + 1) z₀)) := by
      rw [ih.1, scheduleLiftIter]; unfold scheduleMap scheduleLift radianLiftProj
      dsimp only
      refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ rfl)
      · cases d with | constant => simp [SineSchedule.period, Nat.mod_one] | alternating γ => simp only [SineSchedule.period]; omega
      · have hsin : sineRad ((scheduleLiftIter A d z.1.val r z₀).1 : RadianCircle) =
            Real.sin (scheduleLiftIter A d z.1.val r z₀).1 := rfl
        rw [hsin, hper]; simp only [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]; congr 1; ring
    have hstep_d : scheduleLiftDeriv A d ((z.1.val : ℤ) + (r : ℤ)) (scheduleLiftIter A d z.1.val r z₀) =
        scheduleDerivMat A d ((scheduleMap A d)^[r] z) := by
      rw [ih.1]; unfold scheduleLiftDeriv scheduleDerivMat radianLiftProj
      have hcos : cosRad ((scheduleLiftIter A d z.1.val r z₀).1 : RadianCircle) =
          Real.cos (scheduleLiftIter A d z.1.val r z₀).1 := rfl
      rw [hcos, hper]
    refine ⟨by rw [Function.iterate_succ_apply']; exact hstep_pt, ?_⟩
    rw [scheduleLiftDerivIter, cocycleProdGen, ih.2, hstep_d]

private lemma scheduleLift_quad_err (A : ℝ) (d : SineSchedule) (j : ℤ) (u v : ℝ × ℝ) :
    norm2 (scheduleLift A d j (u + v) - scheduleLift A d j u - matApp (scheduleLiftDeriv A d j u) v) ≤
      (|A| * max 1 (|d.entry 0| + |d.entry 1|)) * norm2 v ^ 2 := by
  have h2 : (scheduleLift A d j (u + v) - scheduleLift A d j u - matApp (scheduleLiftDeriv A d j u) v).2 = 0 := by
    simp [scheduleLift, scheduleLiftDeriv, matApp]
  have h1 : (scheduleLift A d j (u + v) - scheduleLift A d j u - matApp (scheduleLiftDeriv A d j u) v).1 =
      A * d.entry j.natAbs * (Real.sin (u.1 + v.1) - Real.sin u.1 - Real.cos u.1 * v.1) := by
    simp [scheduleLift, scheduleLiftDeriv, matApp]; ring
  have hd_le := abs_schedule_entry_le d j.natAbs
  have hv1 : v.1 ^ 2 ≤ norm2 v ^ 2 := by
    rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2; nlinarith [sq_nonneg v.2]
  rw [norm2, normSq2, h1, h2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_mul, abs_mul]
  calc |A| * |d.entry j.natAbs| * |Real.sin (u.1 + v.1) - Real.sin u.1 - Real.cos u.1 * v.1|
      ≤ |A| * max 1 (|d.entry 0| + |d.entry 1|) * v.1 ^ 2 := by gcongr; exact abs_sin_taylor_le u.1 v.1
    _ ≤ |A| * max 1 (|d.entry 0| + |d.entry 1|) * norm2 v ^ 2 := by gcongr

lemma scheduleLiftInv_step_err (A : ℝ) (d : SineSchedule) (j : ℤ) (z_j u_next δ : ℝ × ℝ) :
    let u_cur := scheduleLiftInv A d j u_next
    let Dinv := (scheduleLiftDeriv A d j z_j)⁻¹
    norm2 ((scheduleLiftInv A d j (u_next + δ) - u_cur) - matApp Dinv δ) ≤
      (|A| * max 1 (|d.entry 0| + |d.entry 1|)) * (norm2 (u_cur - z_j) * norm2 δ + norm2 δ ^ 2) := by
  intro u_cur Dinv
  have hDinv_eq : Dinv = !![0, 1; -1, 2 + A * d.entry j.natAbs * Real.cos z_j.1] := by
    dsimp only [Dinv]; apply Matrix.inv_eq_right_inv
    ext p q; fin_cases p <;> fin_cases q <;> simp [scheduleLiftDeriv, Matrix.mul_apply, Fin.sum_univ_two]
  have hfst : ((scheduleLiftInv A d j (u_next + δ) - u_cur) - matApp Dinv δ).1 = 0 := by
    rw [hDinv_eq]; simp [scheduleLiftInv, u_cur, matApp]
  have hsnd : ((scheduleLiftInv A d j (u_next + δ) - u_cur) - matApp Dinv δ).2 =
      A * d.entry j.natAbs * ((Real.sin (u_cur.1 + δ.2) - Real.sin u_cur.1 - Real.cos u_cur.1 * δ.2) +
        (Real.cos u_cur.1 - Real.cos z_j.1) * δ.2) := by
    rw [hDinv_eq]; simp [scheduleLiftInv, u_cur, matApp]; ring
  have hd_le := abs_schedule_entry_le d j.natAbs
  have hδ2 : |δ.2| ≤ norm2 δ := by
    change |δ.2| ≤ Real.sqrt (normSq2 δ)
    have : δ.2 ^ 2 ≤ normSq2 δ := by unfold normSq2; nlinarith [sq_nonneg δ.1]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
  have hδ2_sq : δ.2 ^ 2 ≤ norm2 δ ^ 2 := by
    rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity)]; unfold normSq2; nlinarith [sq_nonneg δ.1]
  have hu1 : |u_cur.1 - z_j.1| ≤ norm2 (u_cur - z_j) := by
    change |u_cur.1 - z_j.1| ≤ Real.sqrt (normSq2 (u_cur - z_j))
    have : (u_cur.1 - z_j.1) ^ 2 ≤ normSq2 (u_cur - z_j) := by unfold normSq2; dsimp; nlinarith [sq_nonneg (u_cur.2 - z_j.2)]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
  have hinner : |(Real.sin (u_cur.1 + δ.2) - Real.sin u_cur.1 - Real.cos u_cur.1 * δ.2) +
      (Real.cos u_cur.1 - Real.cos z_j.1) * δ.2| ≤ norm2 (u_cur - z_j) * norm2 δ + norm2 δ ^ 2 := by
    have h1 := abs_sin_taylor_le u_cur.1 δ.2
    have h2 : |(Real.cos u_cur.1 - Real.cos z_j.1) * δ.2| ≤ norm2 (u_cur - z_j) * norm2 δ := by
      rw [abs_mul]; exact mul_le_mul ((Real.abs_cos_sub_cos_le _ _).trans hu1) hδ2 (abs_nonneg _) (Real.sqrt_nonneg _)
    exact (abs_add_le _ _).trans (by linarith)
  rw [norm2, normSq2, hfst, hsnd, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_mul, abs_mul]
  calc |A| * |d.entry j.natAbs| * |_|
      ≤ |A| * max 1 (|d.entry 0| + |d.entry 1|) * (norm2 (u_cur - z_j) * norm2 δ + norm2 δ ^ 2) := by gcongr

/-- Sharp forward Pesin bootstrap bounds along a `CanonicalStableCurve C`. -/
theorem canonCurve_forward_sharp_bounds {A d₀ χ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z₀ E Y : ℝ × ℝ}
    (hz₀ : radianLiftProj z₀ = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : d₀ * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z₀ E Y d₀) (t : ℝ) :
    ∃ (η C_EY C_w C_a C_b : ℝ),
      0 < η ∧ η ≤ χ / 20 ∧ 1 ≤ C_EY ∧ 0 ≤ C_w ∧ 0 ≤ C_a ∧ 0 ≤ C_b ∧
      ∀ n : ℕ,
        let E_n := matApp (scheduleLiftDerivIter A d z.1.val n z₀) E
        let Y_n := matApp (scheduleLiftDerivIter A d z.1.val n z₀) Y
        let w_n := C.Γ (n : ℤ) t - scheduleLiftIter A d z.1.val n z₀
        norm2 E_n ≤ C_EY * Real.exp ((χ + η) * (n : ℝ)) ∧
        norm2 Y_n ≤ C_EY * Real.exp (-(χ - η) * (n : ℝ)) ∧
        norm2 w_n ≤ C_w * Real.exp (-(χ - η) * (n : ℝ)) ∧
        |d₀ * det2 w_n Y_n| ≤ C_a * Real.exp (-(3 * χ - 3 * η) * (n : ℝ)) ∧
        |d₀ * det2 E_n w_n - t| ≤ C_b * Real.exp (-(χ - 3 * η) * (n : ℝ)) := by
  let i₀ : ℤ := z.1.val
  let z_n (n : ℕ) : ℝ × ℝ := scheduleLiftIter A d i₀ n z₀
  let DF (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := scheduleLiftDerivIter A d i₀ n z₀
  let E_n (n : ℕ) : ℝ × ℝ := matApp (DF n) E
  let Y_n (n : ℕ) : ℝ × ℝ := matApp (DF n) Y
  let w_n (n : ℕ) : ℝ × ℝ := C.Γ (n : ℤ) t - z_n n
  have hχ : 0 < χ := hreg.1
  have hdet_step : ∀ j u, (scheduleLiftDeriv A d j u).det = 1 := fun j u => by simp [scheduleLiftDeriv, Matrix.det_fin_two]
  have hDF_det : ∀ n, (DF n).det = 1 := fun n => by
    induction n with
    | zero => simp [DF, scheduleLiftDerivIter]
    | succ r ih => dsimp only [DF]; rw [scheduleLiftDerivIter, Matrix.det_mul, hdet_step, ih, mul_one]
  have hbr_n : ∀ n, d₀ * det2 (E_n n) (Y_n n) = 1 := fun n => by
    have h : det2 (E_n n) (Y_n n) = (DF n).det * det2 E Y := by simp [E_n, Y_n, det2, matApp, Matrix.det_fin_two]; ring
    rw [h, hDF_det n, one_mul]; exact hbr
  have hdecomp : ∀ (n : ℕ) (v : ℝ × ℝ), v = (d₀ * det2 v (Y_n n)) • E_n n + (d₀ * det2 (E_n n) v) • Y_n n := fun n v => by
    have hb := hbr_n n; dsimp only [det2] at hb; ext
    · dsimp only [det2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination -v.1 * hb
    · dsimp only [det2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination -v.2 * hb
  obtain ⟨c_dec, hc_pos, C_dec0, hC_dec0⟩ := C.decay t
  let η : ℝ := min (χ / 20) (c_dec / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_χ : η ≤ χ / 20 := min_le_left _ _
  have hη_c : 4 * η ≤ c_dec := by have := min_le_right (χ / 20) (c_dec / 4); linarith
  have hEY_bd : ∃ C_EY : ℝ, 1 ≤ C_EY ∧ ∀ n : ℕ,
      norm2 (E_n n) ≤ C_EY * Real.exp ((χ + η) * (n : ℝ)) ∧
      norm2 (Y_n n) ≤ C_EY * Real.exp (-(χ - η) * (n : ℝ)) := by
    have hE_ev : ∀ᶠ n : ℕ in atTop, norm2 (E_n n) ≤ Real.exp ((χ + η) * (n : ℝ)) := by
      filter_upwards [hreg.2.2.1.eventually (Iio_mem_nhds (by linarith : χ < χ + η)), eventually_gt_atTop (0 : ℕ)] with n hn hn0
      rw [← (scheduleLiftDerivIter_eq_cocycle hz₀ n).2] at hn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
      have hlog : Real.log (norm2 (E_n n)) < (χ + η) * (n : ℝ) := (div_lt_iff₀ hnpos).mp hn
      by_cases h0 : norm2 (E_n n) = 0
      · rw [h0]; exact (Real.exp_pos _).le
      · exact ((Real.log_lt_iff_lt_exp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0))).mp hlog).le
    have hY_ev : ∀ᶠ n : ℕ in atTop, norm2 (Y_n n) ≤ Real.exp (-(χ - η) * (n : ℝ)) := by
      filter_upwards [hreg.2.2.2.1.eventually (Iio_mem_nhds (by linarith : -χ < -(χ - η))), eventually_gt_atTop (0 : ℕ)] with n hn hn0
      rw [← (scheduleLiftDerivIter_eq_cocycle hz₀ n).2] at hn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
      have hlog : Real.log (norm2 (Y_n n)) < -(χ - η) * (n : ℝ) := (div_lt_iff₀ hnpos).mp hn
      by_cases h0 : norm2 (Y_n n) = 0
      · rw [h0]; exact (Real.exp_pos _).le
      · exact ((Real.log_lt_iff_lt_exp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0))).mp hlog).le
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hE_ev.and hY_ev)
    let C_EY : ℝ := max (1 : ℝ) (Finset.sup' (Finset.range (N₁ + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun n => max (norm2 (E_n n) * Real.exp (-((χ + η) * (n : ℝ)))) (norm2 (Y_n n) * Real.exp ((χ - η) * (n : ℝ)))))
    refine ⟨C_EY, le_max_left _ _, fun n => ?_⟩
    by_cases hn : N₁ ≤ n
    · obtain ⟨h1, h2⟩ := hN₁ n hn
      exact ⟨h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)),
        h2.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))⟩
    · have hmem : n ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (by omega)
      have hsup : max (norm2 (E_n n) * Real.exp (-((χ + η) * (n : ℝ)))) (norm2 (Y_n n) * Real.exp ((χ - η) * (n : ℝ))) ≤ C_EY :=
        (Finset.le_sup' (f := fun n => max (norm2 (E_n n) * Real.exp (-((χ + η) * (n : ℝ))))
          (norm2 (Y_n n) * Real.exp ((χ - η) * (n : ℝ)))) hmem).trans (le_max_right (1 : ℝ) _)
      constructor
      · have h1 := (le_max_left _ _).trans hsup
        calc norm2 (E_n n) = (norm2 (E_n n) * Real.exp (-((χ + η) * (n : ℝ)))) * Real.exp ((χ + η) * (n : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ C_EY * Real.exp ((χ + η) * (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      · have h2 := (le_max_right _ _).trans hsup
        calc norm2 (Y_n n) = (norm2 (Y_n n) * Real.exp ((χ - η) * (n : ℝ))) * Real.exp (-(χ - η) * (n : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add, show (χ - η) * (n : ℝ) + -(χ - η) * (n : ℝ) = 0 by ring, Real.exp_zero, mul_one]
          _ ≤ C_EY * Real.exp (-(χ - η) * (n : ℝ)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  obtain ⟨C_EY, hCEY_ge1, hEY_n⟩ := hEY_bd
  let K_A : ℝ := |A| * max 1 (|d.entry 0| + |d.entry 1|)
  have hKA_nn : 0 ≤ K_A := by positivity
  let a_n (n : ℕ) : ℝ := d₀ * det2 (w_n n) (Y_n n)
  let b_n (n : ℕ) : ℝ := d₀ * det2 (E_n n) (w_n n)
  have hb_bd : ∃ B_b : ℝ, 0 ≤ B_b ∧ ∀ n : ℕ, |b_n n| ≤ B_b := by
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((C.normalization t).eventually (Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)))
    let B_b : ℝ := max (|t| + 1) (Finset.sup' (Finset.range (N₂ + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun n => |b_n n|))
    refine ⟨B_b, by positivity, fun n => ?_⟩
    by_cases hn : N₂ ≤ n
    · have h1 := hN₂ n hn; have habs : |b_n n| ≤ |t| + 1 := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, le_abs_self t, neg_le_abs t]
      exact habs.trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun n => |b_n n|) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨B_b, hBb_nn, hbn_le⟩ := hb_bd
  have hstep_ab : ∀ n : ℕ,
      |a_n (n + 1) - a_n n| ≤ |d₀| * K_A * C_EY * Real.exp (-(χ - η) * ((n + 1 : ℕ) : ℝ)) * norm2 (w_n n) ^ 2 ∧
      |b_n (n + 1) - b_n n| ≤ |d₀| * K_A * C_EY * Real.exp ((χ + η) * ((n + 1 : ℕ) : ℝ)) * norm2 (w_n n) ^ 2 := fun n => by
    let R_n : ℝ × ℝ := w_n (n + 1) - matApp (scheduleLiftDeriv A d (i₀ + (n : ℤ)) (z_n n)) (w_n n)
    have hRn_eq : R_n = scheduleLift A d (i₀ + (n : ℤ)) (z_n n + w_n n) -
        scheduleLift A d (i₀ + (n : ℤ)) (z_n n) - matApp (scheduleLiftDeriv A d (i₀ + (n : ℤ)) (z_n n)) (w_n n) := by
      dsimp only [R_n, w_n, z_n]
      rw [add_sub_cancel, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl, C.transport (n : ℤ) t]; rfl
    have hRn_le : norm2 R_n ≤ K_A * norm2 (w_n n) ^ 2 := by rw [hRn_eq]; exact scheduleLift_quad_err A d _ _ _
    have hE_s : E_n (n + 1) = matApp (scheduleLiftDeriv A d (i₀ + (n : ℤ)) (z_n n)) (E_n n) := by
      dsimp only [E_n, DF]; rw [scheduleLiftDerivIter]; exact sl2MatApp_mul _ _ _
    have hY_s : Y_n (n + 1) = matApp (scheduleLiftDeriv A d (i₀ + (n : ℤ)) (z_n n)) (Y_n n) := by
      dsimp only [Y_n, DF]; rw [scheduleLiftDerivIter]; exact sl2MatApp_mul _ _ _
    have ha_diff : a_n (n + 1) - a_n n = d₀ * det2 R_n (Y_n (n + 1)) := by
      have h1 : det2 (matApp (scheduleLiftDeriv A d (i₀ + (n : ℤ)) (z_n n)) (w_n n)) (Y_n (n + 1)) = det2 (w_n n) (Y_n n) := by
        rw [hY_s, show det2 (matApp _ (w_n n)) (matApp _ (Y_n n)) = (scheduleLiftDeriv _ _ _ _).det * det2 (w_n n) (Y_n n) by
          simp [det2, matApp, Matrix.det_fin_two]; ring, hdet_step, one_mul]
      dsimp only [a_n]; rw [← h1]; dsimp only [R_n, det2, Prod.fst_sub, Prod.snd_sub]; ring
    have hb_diff : b_n (n + 1) - b_n n = d₀ * det2 (E_n (n + 1)) R_n := by
      have h1 : det2 (E_n (n + 1)) (matApp (scheduleLiftDeriv A d (i₀ + (n : ℤ)) (z_n n)) (w_n n)) = det2 (E_n n) (w_n n) := by
        rw [hE_s, show det2 (matApp _ (E_n n)) (matApp _ (w_n n)) = (scheduleLiftDeriv _ _ _ _).det * det2 (E_n n) (w_n n) by
          simp [det2, matApp, Matrix.det_fin_two]; ring, hdet_step, one_mul]
      dsimp only [b_n]; rw [← h1]; dsimp only [R_n, det2, Prod.fst_sub, Prod.snd_sub]; ring
    constructor
    · rw [ha_diff, abs_mul]
      calc |d₀| * |det2 R_n (Y_n (n + 1))| ≤ |d₀| * (norm2 R_n * norm2 (Y_n (n + 1))) :=
            mul_le_mul_of_nonneg_left (abs_det2_le_cm _ _) (abs_nonneg _)
        _ ≤ |d₀| * ((K_A * norm2 (w_n n) ^ 2) * (C_EY * Real.exp (-(χ - η) * ((n + 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hRn_le (hEY_n (n + 1)).2 (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _)
        _ = _ := by ring
    · rw [hb_diff, abs_mul]
      calc |d₀| * |det2 (E_n (n + 1)) R_n| ≤ |d₀| * (norm2 (E_n (n + 1)) * norm2 R_n) :=
            mul_le_mul_of_nonneg_left (abs_det2_le_cm _ _) (abs_nonneg _)
        _ ≤ |d₀| * ((C_EY * Real.exp ((χ + η) * ((n + 1 : ℕ) : ℝ))) * (K_A * norm2 (w_n n) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hEY_n (n + 1)).1 hRn_le (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _)
        _ = _ := by ring
  have htele : ∀ (u : ℕ → ℝ) (L M r : ℝ), 0 ≤ M → 0 < r → Tendsto u atTop (𝓝 L) →
      (∀ k, |u (k + 1) - u k| ≤ M * Real.exp (-r * (k : ℝ))) →
      ∀ n, |u n - L| ≤ (M / (1 - Real.exp (-r))) * Real.exp (-r * (n : ℝ)) := fun u L M r hM hr hu hdiff n => by
    have hq1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hbound_N : ∀ m : ℕ, |u n - u (n + m)| ≤ (M / (1 - Real.exp (-r))) * Real.exp (-r * (n : ℝ)) := fun m => by
      have htri : |u n - u (n + m)| ≤ ∑ j ∈ Finset.range m, |u (n + j + 1) - u (n + j)| := by
        induction m with
        | zero => simp
        | succ m' ih =>
          rw [Finset.sum_range_succ, show n + (m' + 1) = n + m' + 1 by omega]
          have h1 := abs_sub_le (u n) (u (n + m')) (u (n + m' + 1))
          rw [abs_sub_comm (u (n + m'))] at h1; linarith
      refine htri.trans ?_
      calc ∑ j ∈ Finset.range m, |u (n + j + 1) - u (n + j)|
          ≤ ∑ j ∈ Finset.range m, (M * Real.exp (-r * (n : ℝ))) * (Real.exp (-r)) ^ j := Finset.sum_le_sum fun j _ => by
            refine (hdiff (n + j)).trans_eq ?_
            rw [Nat.cast_add, mul_add, Real.exp_add, ← Real.exp_natCast_mul, mul_assoc]; congr 2; congr 1; ring
        _ = (M * Real.exp (-r * (n : ℝ))) * ∑ j ∈ Finset.range m, (Real.exp (-r)) ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ (M * Real.exp (-r * (n : ℝ))) * (1 - Real.exp (-r))⁻¹ := by
            gcongr; rw [geom_sum_eq hq1.ne]
            have h1q : 0 < 1 - Real.exp (-r) := sub_pos.mpr hq1
            rw [show (Real.exp (-r) ^ m - 1) / (Real.exp (-r) - 1) = (1 - Real.exp (-r) ^ m) / (1 - Real.exp (-r)) by
              field_simp [sub_ne_zero.mpr hq1.ne, h1q.ne']; ring, div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_nonneg.mpr h1q.le) (by linarith [pow_nonneg (Real.exp_pos (-r)).le m])
        _ = (M / (1 - Real.exp (-r))) * Real.exp (-r * (n : ℝ)) := by ring
    have hlim : Tendsto (fun m : ℕ => |u n - u (n + m)|) atTop (𝓝 |u n - L|) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub (hu.comp ((tendsto_add_atTop_nat n).congr fun m => add_comm m n)))
    exact le_of_tendsto hlim (Eventually.of_forall hbound_N)
  have ha_lim0 : Tendsto a_n atTop (𝓝 0) := by
    have hbd : ∀ n, |a_n n| ≤ (|d₀| * max 0 C_dec0 * C_EY) * Real.exp (-(c_dec + (χ - η)) * (n : ℝ)) := fun n => by
      dsimp only [a_n]; rw [abs_mul]
      have hw0 : norm2 (w_n n) ≤ max 0 C_dec0 * Real.exp (-c_dec * (n : ℝ)) :=
        (hC_dec0 n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      calc |d₀| * |det2 (w_n n) (Y_n n)| ≤ |d₀| * (norm2 (w_n n) * norm2 (Y_n n)) :=
            mul_le_mul_of_nonneg_left (abs_det2_le_cm _ _) (abs_nonneg _)
        _ ≤ |d₀| * ((max 0 C_dec0 * Real.exp (-c_dec * (n : ℝ))) * (C_EY * Real.exp (-(χ - η) * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hw0 (hEY_n n).2 (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _)
        _ = (|d₀| * max 0 C_dec0 * C_EY) * Real.exp (-(c_dec + (χ - η)) * (n : ℝ)) := by
            rw [show -(c_dec + (χ - η)) * (n : ℝ) = -c_dec * (n : ℝ) + -(χ - η) * (n : ℝ) by ring, Real.exp_add]; ring
    have h0 : Tendsto (fun n : ℕ => (|d₀| * max 0 C_dec0 * C_EY) * Real.exp (-(c_dec + (χ - η)) * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (Real.exp (-(c_dec + (χ - η)))) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      simpa [mul_zero] using (h1.congr fun n => by rw [← Real.exp_natCast_mul]; congr 1; ring).const_mul (|d₀| * max 0 C_dec0 * C_EY)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hbd n) h0)
  have hboot_step : ∀ (α C_α : ℝ), 4 * η ≤ α → α ≤ χ - η → 0 ≤ C_α →
      (∀ n, norm2 (w_n n) ≤ C_α * Real.exp (-α * (n : ℝ))) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n, norm2 (w_n n) ≤ C' * Real.exp (-min (χ - η) (α + 2 * η) * (n : ℝ)) := by
    intro α C_α hα4 hαhi hCα hw_α
    have hha : ∀ k, |a_n (k + 1) - a_n k| ≤ (|d₀| * K_A * C_EY * C_α ^ 2) * Real.exp (-(2 * α + (χ - η)) * (k : ℝ)) := fun k => by
      have h1 := (hstep_ab k).1
      have h2 : Real.exp (-(χ - η) * ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-(χ - η) * (k : ℝ)) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      calc |a_n (k + 1) - a_n k|
          ≤ |d₀| * K_A * C_EY * Real.exp (-(χ - η) * (k : ℝ)) * (C_α * Real.exp (-α * (k : ℝ))) ^ 2 :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity))
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hw_α k) 2) (sq_nonneg _) (by positivity))
        _ = (|d₀| * K_A * C_EY * C_α ^ 2) * Real.exp (-(2 * α + (χ - η)) * (k : ℝ)) := by
            rw [mul_pow, ← Real.exp_natCast_mul, show -(2 * α + (χ - η)) * (k : ℝ) = -(χ - η) * (k : ℝ) + ((2 : ℕ) : ℝ) * (-α * (k : ℝ)) by push_cast; ring,
              Real.exp_add]; ring
    have ha_bd := htele a_n 0 (|d₀| * K_A * C_EY * C_α ^ 2) (2 * α + (χ - η)) (by positivity) (by linarith) ha_lim0 hha
    let M_a : ℝ := (|d₀| * K_A * C_EY * C_α ^ 2) / (1 - Real.exp (-(2 * α + (χ - η))))
    have hMa_nn : 0 ≤ M_a := div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    refine ⟨M_a * C_EY + B_b * C_EY, by positivity, fun n => ?_⟩
    rw [hdecomp n (w_n n)]
    refine (norm2_add_le_cm _ _).trans ?_
    rw [norm2_smul_cm, norm2_smul_cm]
    have hE_term : |a_n n| * norm2 (E_n n) ≤ (M_a * C_EY) * Real.exp (-min (χ - η) (α + 2 * η) * (n : ℝ)) := by
      have ha_n := ha_bd n; rw [sub_zero] at ha_n
      calc |a_n n| * norm2 (E_n n)
          ≤ (M_a * Real.exp (-(2 * α + (χ - η)) * (n : ℝ))) * (C_EY * Real.exp ((χ + η) * (n : ℝ))) :=
            mul_le_mul ha_n (hEY_n n).1 (Real.sqrt_nonneg _) (by positivity)
        _ = (M_a * C_EY) * Real.exp (-(2 * α - 2 * η) * (n : ℝ)) := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ (M_a * C_EY) * Real.exp (-min (χ - η) (α + 2 * η) * (n : ℝ)) := by
            gcongr; have : min (χ - η) (α + 2 * η) ≤ 2 * α - 2 * η := (min_le_right _ _).trans (by linarith)
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hY_term : |b_n n| * norm2 (Y_n n) ≤ (B_b * C_EY) * Real.exp (-min (χ - η) (α + 2 * η) * (n : ℝ)) := by
      calc |b_n n| * norm2 (Y_n n)
          ≤ B_b * (C_EY * Real.exp (-(χ - η) * (n : ℝ))) := mul_le_mul (hbn_le n) (hEY_n n).2 (Real.sqrt_nonneg _) hBb_nn
        _ = (B_b * C_EY) * Real.exp (-(χ - η) * (n : ℝ)) := by ring
        _ ≤ (B_b * C_EY) * Real.exp (-min (χ - η) (α + 2 * η) * (n : ℝ)) := by gcongr; exact min_le_left _ _
    linarith
  have hw_opt : ∃ C_w : ℝ, 0 ≤ C_w ∧ ∀ n, norm2 (w_n n) ≤ C_w * Real.exp (-(χ - η) * (n : ℝ)) := by
    have hstep_k : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ n, norm2 (w_n n) ≤
        C_k * Real.exp (-min (χ - η) (min (χ - η) c_dec + 2 * (k : ℝ) * η) * (n : ℝ)) := fun k => by
      induction k with
      | zero =>
        refine ⟨max 0 C_dec0, le_max_left _ _, fun n => ?_⟩
        calc norm2 (w_n n) ≤ max 0 C_dec0 * Real.exp (-c_dec * (n : ℝ)) :=
              (hC_dec0 n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          _ ≤ max 0 C_dec0 * Real.exp (-min (χ - η) (min (χ - η) c_dec + 2 * (0 : ℕ) * η) * (n : ℝ)) := by gcongr; simp
      | succ k ih =>
        obtain ⟨C_k, hCk_nn, hCk⟩ := ih
        let α := min (χ - η) (min (χ - η) c_dec + 2 * (k : ℝ) * η)
        have hα4 : 4 * η ≤ α := le_min (by linarith) (by have : 4 * η ≤ min (χ - η) c_dec := le_min (by linarith) hη_c; nlinarith)
        obtain ⟨C', hC'_nn, hC'⟩ := hboot_step α C_k hα4 (min_le_left _ _) hCk_nn hCk
        refine ⟨C', hC'_nn, fun n => (hC' n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC'_nn)⟩
        have hmin_eq : min (χ - η) (min (χ - η) c_dec + 2 * ((k + 1 : ℕ) : ℝ) * η) ≤ min (χ - η) (α + 2 * η) := by
          dsimp only [α]; push_cast
          by_cases hle : min (χ - η) c_dec + 2 * (k : ℝ) * η ≤ χ - η
          · rw [min_eq_right hle]; exact le_min (min_le_left _ _) (by linarith [min_le_right (χ - η) (min (χ - η) c_dec + 2 * ((k : ℝ) + 1) * η)])
          · rw [min_eq_left (le_of_not_ge hle)]; exact le_min (min_le_left _ _) (by linarith [min_le_left (χ - η) (min (χ - η) c_dec + 2 * ((k : ℝ) + 1) * η)])
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨k, hk⟩ := exists_nat_gt ((χ - η) / (2 * η))
    obtain ⟨C_k, hCk_nn, hCk⟩ := hstep_k k
    have hge : χ - η ≤ min (χ - η) c_dec + 2 * (k : ℝ) * η := by
      have h1 : χ - η < 2 * (k : ℝ) * η := by have := (div_lt_iff₀ (by linarith : 0 < 2 * η)).mp hk; linarith
      have h2 : 0 ≤ min (χ - η) c_dec := le_min (by linarith) hc_pos.le
      linarith
    refine ⟨C_k, hCk_nn, fun n => ?_⟩
    simpa only [min_eq_left hge] using hCk n
  obtain ⟨C_w, hCw_nn, hwn_le⟩ := hw_opt
  have ha_sharp : ∃ C_a : ℝ, 0 ≤ C_a ∧ ∀ n, |a_n n| ≤ C_a * Real.exp (-(3 * χ - 3 * η) * (n : ℝ)) := by
    have hha : ∀ k, |a_n (k + 1) - a_n k| ≤ (|d₀| * K_A * C_EY * C_w ^ 2) * Real.exp (-(3 * χ - 3 * η) * (k : ℝ)) := fun k => by
      have h1 := (hstep_ab k).1
      have h2 : Real.exp (-(χ - η) * ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-(χ - η) * (k : ℝ)) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      calc |a_n (k + 1) - a_n k|
          ≤ |d₀| * K_A * C_EY * Real.exp (-(χ - η) * (k : ℝ)) * (C_w * Real.exp (-(χ - η) * (k : ℝ))) ^ 2 :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity))
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hwn_le k) 2) (sq_nonneg _) (by positivity))
        _ = (|d₀| * K_A * C_EY * C_w ^ 2) * Real.exp (-(3 * χ - 3 * η) * (k : ℝ)) := by
            rw [mul_pow, ← Real.exp_natCast_mul, show -(3 * χ - 3 * η) * (k : ℝ) = -(χ - η) * (k : ℝ) + ((2 : ℕ) : ℝ) * (-(χ - η) * (k : ℝ)) by push_cast; ring,
              Real.exp_add]; ring
    have hbd := htele a_n 0 (|d₀| * K_A * C_EY * C_w ^ 2) (3 * χ - 3 * η) (by positivity) (by linarith) ha_lim0 hha
    refine ⟨(|d₀| * K_A * C_EY * C_w ^ 2) / (1 - Real.exp (-(3 * χ - 3 * η))),
      div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))), fun n => by simpa [sub_zero] using hbd n⟩
  have hb_sharp : ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ n, |b_n n - t| ≤ C_b * Real.exp (-(χ - 3 * η) * (n : ℝ)) := by
    have hhb : ∀ k, |b_n (k + 1) - b_n k| ≤
        (|d₀| * K_A * C_EY * Real.exp (χ + η) * C_w ^ 2) * Real.exp (-(χ - 3 * η) * (k : ℝ)) := fun k => by
      have h1 := (hstep_ab k).2
      have hexp_comb : Real.exp ((χ + η) * ((k + 1 : ℕ) : ℝ)) * (Real.exp (-(χ - η) * (k : ℝ))) ^ 2 =
          Real.exp (χ + η) * Real.exp (-(χ - 3 * η) * (k : ℝ)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      calc |b_n (k + 1) - b_n k|
          ≤ |d₀| * K_A * C_EY * Real.exp ((χ + η) * ((k + 1 : ℕ) : ℝ)) * (C_w * Real.exp (-(χ - η) * (k : ℝ))) ^ 2 :=
            h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hwn_le k) 2) (by positivity))
        _ = (|d₀| * K_A * C_EY * C_w ^ 2) * (Real.exp ((χ + η) * ((k + 1 : ℕ) : ℝ)) * (Real.exp (-(χ - η) * (k : ℝ))) ^ 2) := by
            rw [mul_pow]; ring
        _ = (|d₀| * K_A * C_EY * Real.exp (χ + η) * C_w ^ 2) * Real.exp (-(χ - 3 * η) * (k : ℝ)) := by
            rw [hexp_comb]; ring
    have hbd := htele b_n t (|d₀| * K_A * C_EY * Real.exp (χ + η) * C_w ^ 2) (χ - 3 * η) (by positivity) (by linarith) (C.normalization t) hhb
    exact ⟨_, div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))), hbd⟩
  obtain ⟨C_a, hCa_nn, ha_le⟩ := ha_sharp
  obtain ⟨C_b, hCb_nn, hb_le⟩ := hb_sharp
  exact ⟨η, C_EY, C_w, C_a, C_b, hη_pos, hη_χ, hCEY_ge1, hCw_nn, hCa_nn, hCb_nn,
    fun n => ⟨(hEY_n n).1, (hEY_n n).2, hwn_le n, ha_le n, hb_le n⟩⟩

end

end SmallParameterStandardMap.TwoPeak.R18
