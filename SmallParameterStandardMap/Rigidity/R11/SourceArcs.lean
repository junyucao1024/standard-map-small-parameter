/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.SourceArcs.Interface
public import SmallParameterStandardMap.Rigidity.R11.Step2c1c2b2_OuterAndInnerBins

@[expose] public section

/-!
# A countable cover by projected source disks

The centers are points of the lifted plane. The regularity test uses the projection
to the torus, but both the forward bounds and the second jet use the given lift.
On a fixed projection chart the first jet is normalized by a change of speed.
The projective parameter cancels the selected coordinate of the second jet.

The proof uses the two source estimates from Stage 2c on the normalized frame.
The original real parameter is recovered by uniqueness of the canonical curve.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.SourceArcs

open Set Metric
open scoped Classical
open SmallParameterStandardMap.Rigidity.CanonicalCurve SmallParameterStandardMap.Rigidity.R23

variable {A a : ℝ} {d : SineSchedule} {i : Fin d.period}
variable {E Y : ℝ × ℝ → ℝ × ℝ} {c : ℝ × ℝ → ℝ}

/-! ## Measurability on the lifted plane -/

/-- Encode just enough information to apply the Borel regularity test.
The sheet and schedule in the code are constant throughout the plane. -/
private lemma measurable_regular (i : Fin d.period) (hA : 0 < A) (ha : a ≠ 0)
    (hE : Measurable E) (hY : Measurable Y) :
    MeasurableSet {z | (∃ χ, IsScheduleRegular A d (i, radianLiftProj z) (E z) (Y z) χ) ∧
      a * det2 (E z) (Y z) = 1} := by
  let code : ℝ × ℝ → CrossingCode := fun z =>
    (d.isAlternating, A, a, i.val, radianLiftProj z, E z, Y z)
  have hproj : Continuous radianLiftProj :=
    ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_snd)
  have hm : Measurable code :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk (hproj.measurable.prodMk (hE.prodMk hY)))))
  obtain ⟨g, hg⟩ : ∃ g : ℝ, ∀ x : CrossingCode, x.1 = d.isAlternating →
      (IsRegCode g x ↔ IsRegCodeAt d x) := by
    cases d with
    | constant =>
      exact ⟨0, fun x hx => by simp only [IsRegCode, hx, SineSchedule.isAlternating,
        Bool.false_eq_true, ↓reduceIte]⟩
    | alternating g =>
      exact ⟨g, fun x hx => by simp only [IsRegCode, hx, SineSchedule.isAlternating, ↓reduceIte]⟩
  have heq : {z | (∃ χ, IsScheduleRegular A d (i, radianLiftProj z) (E z) (Y z) χ) ∧
      a * det2 (E z) (Y z) = 1} = code ⁻¹' {x | IsRegCode g x} := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, hg (code z) rfl]
    constructor
    · rintro ⟨⟨χ, hr⟩, hb⟩
      exact ⟨hA, ha, hb, i.isLt, χ, hr⟩
    · rintro ⟨_, _, hb, _, χ, hr⟩
      exact ⟨⟨χ, hr⟩, hb⟩
  rw [heq]
  exact (measurableSet_isRegCode g).preimage hm

/-- A Borel evaluator for the quadratic coefficient of a scalar analytic trace.
No regularity of the trace is needed to define the evaluator. -/
private def quadratic (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * limMetric (fun n : ℕ => fwdDiffAt 2 f (1 / ((n : ℝ) + 1)) 0)

private lemma measurable_quadratic {f : ℝ × ℝ → ℝ → ℝ}
    (h : ∀ t, Measurable (fun z => f z t)) :
    Measurable (fun z => quadratic (f z)) :=
  measurable_const.mul (measurable_limMetric fun n =>
    measurable_fwdDiffAt 2 h (1 / ((n : ℝ) + 1)) 0)

private lemma quadratic_eq {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f univ) :
    quadratic f = (1 / 2 : ℝ) * iteratedDeriv 2 f 0 := by
  rw [quadratic, limMetric_eq_of_tendsto (tendsto_fwdDiffAt_iteratedDeriv 2 h)]

/-- Use the velocity and the actual lift in the raw evaluation of the two components. -/
private def rawJet (A : ℝ) (d : SineSchedule) (i : Fin d.period) (z y : ℝ × ℝ) : ℝ × ℝ :=
  let f := curve0Raw (scheduleKickSeq A d i.val) z y
  (quadratic (fun t => (f t).1), quadratic (fun t => (f t).2))

private lemma measurable_rawJet (A : ℝ) (i : Fin d.period) (hY : Measurable Y) :
    Measurable (fun z => rawJet A d i z (Y z)) := by
  have hf (t : ℝ) : Measurable (fun z => curve0Raw (scheduleKickSeq A d i.val) z (Y z) t) := by
    have hp : Measurable (fun z => (A, z, Y z, t)) :=
      measurable_const.prodMk (measurable_id.prodMk (hY.prodMk measurable_const))
    convert (measurable_curve0Raw_1d2 d i).comp hp using 1
    funext z
    rfl
  exact (measurable_quadratic (fun t => (hf t).fst)).prodMk
    (measurable_quadratic (fun t => (hf t).snd))

private def jet {j : ℤ} {z e y : ℝ × ℝ} (C : CanonicalStableCurve A d j z e y a) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * iteratedDeriv 2 (fun t => (C.Γ 0 t).1) 0,
   (1 / 2 : ℝ) * iteratedDeriv 2 (fun t => (C.Γ 0 t).2) 0)

private lemma rawJet_eq {z e y : ℝ × ℝ} {χ : ℝ} (hA : 0 < A) (ha : a ≠ 0)
    (hr : IsScheduleRegular A d (i, radianLiftProj z) e y χ) (hb : a * det2 e y = 1)
    (C : CanonicalStableCurve A d i.val z e y a) :
    rawJet A d i z y = jet C := by
  let D := mkRegularOrbitData hA ha rfl hr hb
  have heq : curve0Raw (scheduleKickSeq A d i.val) z y = C.Γ 0 := by
    funext t
    exact (curve0Raw_eq_Γ D t).trans
      (canonicalCurve_unique hA ha rfl hr hb (mkCanonicalCurve hA ha rfl hr hb) C 0 t)
  have hf : AnalyticOnNhd ℝ (fun t => (C.Γ 0 t).1) univ :=
    fun t ht => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 t ht)
  have hg : AnalyticOnNhd ℝ (fun t => (C.Γ 0 t).2) univ :=
    fun t ht => ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (C.analytic 0 t ht)
  unfold rawJet
  rw [heq]
  exact Prod.ext (quadratic_eq hf) (quadratic_eq hg)

/-! ## Change of speed and the first jet -/

private lemma scaled_bracket {e y : ℝ × ℝ} {u : ℝ} (hu : u ≠ 0)
    (hb : a * det2 e y = 1) :
    (B_orth a).det * det2 (u⁻¹ • e) (u • y) = 1 := by
  have heq : det2 (u⁻¹ • e) (u • y) = (u⁻¹ * u) * det2 e y := by
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [det_B_orth, heq, inv_mul_cancel₀ hu, one_mul, hb]

/-- Equality with every original curve for an arbitrary nonzero change of speed.
The two determinant parameters may be given by different expressions. -/
lemma scaled_trace {z e y : ℝ × ℝ} {χ u a' : ℝ} (hA : 0 < A) (ha : a ≠ 0)
    (heq : a' = a) (hu : u ≠ 0)
    (hr : IsScheduleRegular A d (i, radianLiftProj z) (u⁻¹ • e) (u • y) χ)
    (hb : a' * det2 (u⁻¹ • e) (u • y) = 1)
    (C' : CanonicalStableCurve A d i.val z (u⁻¹ • e) (u • y) a')
    (C : CanonicalStableCurve A d i.val z e y a) (t : ℝ) :
    C'.Γ 0 t = C.Γ 0 (u * t) := by
  subst a'
  obtain ⟨C₀, h₀⟩ := canonicalCurve_scale C hu
  exact (canonicalCurve_unique hA ha rfl hr hb C' C₀ 0 t).trans (h₀ 0 t)

private lemma deriv_projected (D : RegularOrbitData) (b : ℝ) :
    deriv (fun ζ => D.Γ_C 0 (projParam b ζ)) 0 = toC2 D.Y := by
  have hp : HasDerivAt (projParam b) 1 0 := by
    simpa using hasDerivAt_projParam (b := b) (w := 0) (by simp)
  have hv := D.toC2_deriv_Γ 0 0
  rw [D.deriv_Γ_zero, Complex.ofReal_zero] at hv
  have hd : HasDerivAt (D.Γ_C 0) (toC2 D.Y) (projParam b 0) := by
    rw [hv, show projParam b 0 = 0 by simp [projParam]]
    exact (D.differentiable_Γ_C 0 0).hasDerivAt
  simpa only [one_smul, Function.comp_def] using (hd.scomp 0 hp).deriv

private lemma lip_constant {L : ℝ} (hL : 0 ≤ L) (z : ℝ × ℝ) :
    L * norm2 z ≤ (2 * L + 1) * ‖z‖ := by
  have h : norm2 z ≤ 2 * ‖z‖ := by
    simpa only [norm2, normSq2, eucNorm2, Prod.norm_def, toC2, Complex.norm_real] using
      eucNorm2_le_two_mul_norm_toC2 z
  calc
    L * norm2 z ≤ L * (2 * ‖z‖) := mul_le_mul_of_nonneg_left h hL
    _ ≤ (2 * L + 1) * ‖z‖ := by linarith [norm_nonneg z]

/-! ## Uniform disk on a fixed chart and forward exponential bin -/

/-- All centers use the same projected coordinate and forward growth bounds.
The scalar function changing the speed may depend measurably on the center. -/
lemma piece_of_bin {S : Set (ℝ × ℝ)} (i : Fin d.period) (k : Fin 4) {q K : ℝ}
    (hA : 0 < A) (ha : a ≠ 0) (hq : 0 < q) (hK : 1 ≤ K)
    (hS : MeasurableSet S) (hY : Measurable Y) (hc : Measurable c)
    (hne : ∀ z ∈ S, c z ≠ 0)
    (hr : ∀ z ∈ S, ∃ χ, IsScheduleRegular A d (i, radianLiftProj z) (E z) (Y z) χ)
    (hb : ∀ z ∈ S, a * det2 (E z) (Y z) = 1)
    (hproj : ∀ z ∈ S, projCoord k (c z • Y z) = 1)
    (hf : ∀ z ∈ S, FwdExpWide A d i q K z ((c z)⁻¹ • E z) (c z • Y z)) :
    ∃ P : Piece A d i a E Y, P.S = S ∧ P.c = c := by
  let E' := fun z => (c z)⁻¹ • E z
  let Y' := fun z => c z • Y z
  let χ (z) (hz : z ∈ S) := (hr z hz).choose
  have hreg (z) (hz : z ∈ S) :
      IsScheduleRegular A d (i, radianLiftProj z) (E' z) (Y' z) (χ z hz) :=
    isScheduleRegular_smul_b2 (hr z hz).choose_spec (inv_ne_zero (hne z hz)) (hne z hz)
  have hbr (z) (hz : z ∈ S) : (B_orth a).det * det2 (E' z) (Y' z) = 1 :=
    scaled_bracket (hne z hz) (hb z hz)
  have hdet : (B_orth a).det ≠ 0 := by rwa [det_B_orth]
  let C (z) (hz : z ∈ S) := mkCanonicalCurve hA hdet rfl (hreg z hz) (hbr z hz)
  let D (z) (hz : z ∈ S) := mkRegularOrbitData hA hdet rfl (hreg z hz) (hbr z hz)
  let b := fun z => -projCoord k (rawJet A d i z (Y' z))
  have hm : Measurable b :=
    ((continuous_projCoord k).measurable.comp (measurable_rawJet A i (hc.smul hY))).neg
  have hjet (z) (hz : z ∈ S) : b z = -projCoord k (jet (C z hz)) :=
    congrArg (fun w => -projCoord k w)
      (rawJet_eq hA hdet (hreg z hz) (hbr z hz) (C z hz))

  -- Use the same quadratic coefficient in both the real and the complex estimates.
  obtain ⟨B, CY, CW, hB, hCY, hCW, hsrc⟩ :=
    source_proj_vel_and_w2_lip_of_bin (A_hi := max 1 A) i k hA (le_max_right _ _)
      (le_max_left _ _) ha hq hK
  have hbound (z) (hz : z ∈ S) : |b z| ≤ B := by
    rw [hjet z hz]
    exact (hsrc z (E' z) (Y' z) (χ z hz) (hreg z hz) (hbr z hz) (hproj z hz)
      (C z hz) (hf z hz)).1
  have hpair (z) (hz : z ∈ S) (w) (hw : w ∈ S) :
      norm2 (Y' z - Y' w) ≤ CY * norm2 (z - w) ∧
      norm2 ((jet (C z hz) + (b z - b w) • Y' z) - jet (C w hw)) ≤ CW * norm2 (z - w) := by
    rw [hjet z hz, hjet w hw]
    exact (hsrc w (E' w) (Y' w) (χ w hw) (hreg w hw) (hbr w hw) (hproj w hw)
      (C w hw) (hf w hw)).2 z (E' z) (Y' z) (χ z hz) (hreg z hz) (hbr z hz)
        (hproj z hz) (C z hz) (hf z hz)
  obtain ⟨r, _, _, L, _, hrpos, _, hsmall, _, _, hL, _, hsingle, hdouble⟩ :=
    proj_curve_and_shear_holo_lip (A_hi := max 1 A) i hA (le_max_right _ _) (le_max_left _ _)
      ha hq hK hB hCY hCW

  let γ : ℝ × ℝ → ℂ → ℂ × ℂ := fun z =>
    if hz : z ∈ S then fun ζ => (D z hz).Γ_C 0 (projParam (b z) ζ) else 0
  have hγ (z) (hz : z ∈ S) :
      γ z = fun ζ => (D z hz).Γ_C 0 (projParam (b z) ζ) := dite_eq_left hz
  have hhol (z) (hz : z ∈ S) :
      DifferentiableOn ℂ (γ z) (ball 0 r) ∧
      ∀ s : ℝ, |s| < r → γ z s = toC2 ((C z hz).Γ 0 (projParamR (b z) s)) := by
    have h := hsingle z (E' z) (Y' z) (χ z hz) (hreg z hz) (hbr z hz)
      (C z hz) (hf z hz) (b z) (hbound z hz)
    rw [hγ z hz]
    exact ⟨h.1, fun s hs => (h.2.2.2 s (abs_lt.mp hs)).1⟩
  have hlip (z) (hz : z ∈ S) (w) (hw : w ∈ S) (t) (ht : t ∈ ball (0 : ℂ) r) :
      ‖γ z t - γ w t‖ ≤ (2 * L + 1) * ‖z - w‖ := by
    by_cases hzw : z = w
    · simp [hzw]
    have hΔ := norm2_pos_of_ne_zero (sub_ne_zero.mpr hzw)
    obtain ⟨hy, hw₂⟩ := hpair z hz w hw
    have h := hdouble w (E' w) (Y' w) (χ w hw) (hreg w hw) (hbr w hw)
      (C w hw) (hf w hw) (b w) (hbound w hw)
      z (E' z) (Y' z) (χ z hz) (hreg z hz) (hbr z hz)
      (C z hz) (hf z hz) (b z) (hbound z hz)
      (norm2 (z - w)) hΔ le_rfl hy hw₂ t ht
    rw [hγ z hz, hγ w hw]
    exact h.1.trans (lip_constant hL _)

  refine ⟨{
    S := S
    measurable := hS
    r := r
    L := 2 * L + 1
    r_pos := hrpos
    L_pos := by positivity
    b := b
    c := c
    b_meas := hm
    c_meas := hc
    c_ne := hne
    small := ?_
    regular := hr
    bracket := hb
    γ := γ
    diff := fun z hz => (hhol z hz).1
    zero := ?_
    deriv := ?_
    real := ?_
    lip := hlip
    eq_real := ?_
  }, rfl, rfl⟩
  · intro z hz
    have h := mul_le_mul_of_nonneg_right (hbound z hz) hrpos.le
    linarith only [h, hsmall, hrpos]
  · intro z hz
    have h := (hhol z hz).2 0 (by simpa using hrpos)
    simpa only [Complex.ofReal_zero, projParamR, mul_zero, sub_zero, zero_div,
      (C z hz).base] using h
  · intro z hz
    rw [hγ z hz]
    exact deriv_projected (D z hz) (b z)
  · intro z hz s hs
    rw [(hhol z hz).2 s hs, re2_toC2]
  · intro z hz C₀ s hs
    rw [(hhol z hz).2 s hs]
    exact congrArg toC2 (scaled_trace hA ha (det_B_orth a) (hne z hz) (hreg z hz)
      (hbr z hz) (C z hz) C₀ _)

/-! ## Countably many measurable pieces -/

/-- A chart, a positive rational approximation to the Lyapunov exponent, and
a natural number giving a common prefactor for both forward bounds. -/
private abbrev Bin := Fin 4 × {q : ℚ // 0 < q} × ℕ

private def centers (A : ℝ) (d : SineSchedule) (i : Fin d.period) (a : ℝ)
    (E Y : ℝ × ℝ → ℝ × ℝ) (c : ℝ × ℝ → ℝ) (j : Bin) : Set (ℝ × ℝ) :=
  {z | ((∃ χ, IsScheduleRegular A d (i, radianLiftProj z) (E z) (Y z) χ) ∧
          a * det2 (E z) (Y z) = 1) ∧
       c z ≠ 0 ∧ projCoord j.1 (c z • Y z) = 1 ∧
       FwdExpTight A d i (j.2.1.1 : ℝ) ((j.2.2 : ℝ) + 1) z ((c z)⁻¹ • E z) (c z • Y z)}

private lemma measurable_centers (i : Fin d.period) (hA : 0 < A) (ha : a ≠ 0)
    (hE : Measurable E) (hY : Measurable Y) (hc : Measurable c) (j : Bin) :
    MeasurableSet (centers A d i a E Y c j) := by
  have hne : MeasurableSet {z | c z ≠ 0} := (hc (measurableSet_singleton 0)).compl
  have hp : MeasurableSet {z | projCoord j.1 (c z • Y z) = 1} :=
    ((continuous_projCoord j.1).measurable.comp (hc.smul hY)) (measurableSet_singleton 1)
  have hf := measurableSet_fwdExpBin A d i ((j.2.2 : ℝ) + 1) (j.2.1.1 : ℝ)
    measurable_id (hc.inv.smul hE) (hc.smul hY)
  exact (measurable_regular i hA ha hE hY).inter (hne.inter (hp.inter hf))

private lemma piece_of_index (i : Fin d.period) (hA : 0 < A) (ha : a ≠ 0)
    (hE : Measurable E) (hY : Measurable Y) (hc : Measurable c) (j : Bin) :
    ∃ P : Piece A d i a E Y, P.S = centers A d i a E Y c j ∧ P.c = c := by
  have hq : (0 : ℝ) < (j.2.1.1 : ℝ) := Rat.cast_pos.mpr j.2.1.2
  have hK : (1 : ℝ) ≤ (j.2.2 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact piece_of_bin i j.1 hA ha hq hK (measurable_centers i hA ha hE hY hc j) hY hc
    (fun _ hz => hz.2.1) (fun _ hz => hz.1.1) (fun _ hz => hz.1.2)
    (fun _ hz => hz.2.2.1) (fun _ hz => fwdExpWide_of_tight hq hK hz.2.2.2)

/-- A prescribed measurable speed works wherever it normalizes a signed coordinate.
It is the same speed on all pieces, including overlapping pieces. -/
theorem cover_with_scale (i : Fin d.period) (hA : 0 < A) (ha : a ≠ 0)
    (hE : Measurable E) (hY : Measurable Y) (hc : Measurable c) :
    ∃ P : ℕ → Piece A d i a E Y, (∀ n, (P n).c = c) ∧ ∀ z χ,
      IsScheduleRegular A d (i, radianLiftProj z) (E z) (Y z) χ →
      a * det2 (E z) (Y z) = 1 → c z ≠ 0 →
      (∃ k, projCoord k (c z • Y z) = 1) → ∃ n, z ∈ (P n).S := by
  let : Nonempty Bin := ⟨0, ⟨1, zero_lt_one⟩, 0⟩
  obtain ⟨index, hindex⟩ := exists_surjective_nat Bin
  choose Q hQ using piece_of_index i hA ha hE hY hc
  refine ⟨fun n => Q (index n), fun n => (hQ (index n)).2, ?_⟩
  rintro z χ hr hb hne ⟨k, hk⟩
  have hr' := isScheduleRegular_smul_b2 hr (inv_ne_zero hne) hne
  obtain ⟨q, m, hf⟩ := exists_tight_forward_exp_bin_of_regular hr'
  obtain ⟨n, hn⟩ := hindex (k, q, m)
  refine ⟨n, ?_⟩
  rw [(hQ (index n)).1, hn]
  exact ⟨⟨⟨χ, hr⟩, hb⟩, hne, hk, hf⟩

/-- Normalizing by the maximum norm makes the dominant signed coordinate one.
Use speed one at zero so the speed is positive on the entire plane. -/
private def speed (v : ℝ × ℝ) : ℝ := if v = 0 then 1 else ‖v‖⁻¹

private lemma measurable_speed : Measurable speed :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id.norm.inv

private lemma speed_pos (v : ℝ × ℝ) : 0 < speed v := by
  unfold speed
  split
  · exact zero_lt_one
  · exact inv_pos.mpr (norm_pos_iff.mpr ‹v ≠ 0›)

private lemma projected_speed {v : ℝ × ℝ} (hv : v ≠ 0) :
    projCoord (projChart v) (speed v • v) = 1 := by
  have hcoord : projCoord (projChart v) v = ‖v‖ := by
    rw [projCoord_projChart_eq_max, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [projCoord_smul, hcoord, speed, ite_eq_right hv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- One everywhere positive speed suffices for the whole cover. -/
theorem cover_positive (i : Fin d.period) (hA : 0 < A) (ha : a ≠ 0)
    (hE : Measurable E) (hY : Measurable Y) :
    ∃ P : ℕ → Piece A d i a E Y, (∀ n z, 0 < (P n).c z) ∧ ∀ z χ,
      IsScheduleRegular A d (i, radianLiftProj z) (E z) (Y z) χ →
      a * det2 (E z) (Y z) = 1 → ∃ n, z ∈ (P n).S := by
  obtain ⟨P, hc, hcov⟩ := cover_with_scale i hA ha hE hY (measurable_speed.comp hY)
  refine ⟨P, ?_, ?_⟩
  · intro n z
    rw [hc n]
    exact speed_pos _
  · intro z χ hr hb
    have hy : Y z ≠ 0 := by
      intro h
      apply hr.2.1
      simp [h, det2]
    exact hcov z χ hr hb (speed_pos _).ne' ⟨projChart (Y z), projected_speed hy⟩

/-- Countably many measurable pieces cover all lifted regular bracket-one centers. -/
theorem cover : Cover := by
  intro A d a E Y i hA ha hE hY
  obtain ⟨P, _, hcov⟩ := cover_positive i hA ha hE hY
  exact ⟨P, hcov⟩

/-! ## Joint dependence of a disk on its center and its parameter -/

/-- Uniform control in the center combines with continuity in the disk variable.
This applies to any piece, independently of how its curves were chosen off the set. -/
theorem Piece.continuousOn_eval (P : Piece A d i a E Y) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℂ => P.γ p.1 p.2) (P.S ×ˢ ball 0 P.r) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hcon⟩ := Metric.continuousWithinAt_iff.mp
    ((P.diff z hz).continuousOn t ht) (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2 / P.L) δ, lt_min (div_pos (half_pos hε) P.L_pos) hδ, ?_⟩
  rintro ⟨w, s⟩ ⟨hw, hs⟩ hd
  rw [Prod.dist_eq, lt_min_iff, max_lt_iff, max_lt_iff] at hd
  have h1 : dist (P.γ w s) (P.γ z s) < ε / 2 := by
    have hwz : dist w z * P.L < ε / 2 := (lt_div_iff₀ P.L_pos).mp hd.1.1
    rw [dist_eq_norm, mul_comm] at hwz
    rw [dist_eq_norm]
    exact (P.lip w hw z hz s hs).trans_lt hwz
  have h2 : dist (P.γ z s) (P.γ z t) < ε / 2 := hcon hs hd.2.2
  exact (dist_triangle _ (P.γ z s) _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- Evaluation on a piece, extended by zero outside its domain, is jointly Borel. -/
theorem Piece.measurable_eval (P : Piece A d i a E Y) :
    Measurable ((P.S ×ˢ ball (0 : ℂ) P.r).piecewise
      (fun p => P.γ p.1 p.2) (fun _ => 0)) :=
  P.continuousOn_eval.measurable_piecewise continuousOn_const
    (P.measurable.prod measurableSet_ball)

end SmallParameterStandardMap.Rigidity.R11.SourceArcs
