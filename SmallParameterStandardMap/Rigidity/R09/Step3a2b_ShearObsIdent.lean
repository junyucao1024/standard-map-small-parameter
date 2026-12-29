module

public import SmallParameterStandardMap.Rigidity.R09.Step3a2a_CurveJetIdent
public import SmallParameterStandardMap.Rigidity.R23.Step5_RecurrenceAssembly

@[expose] public section

/-!
# Track 5 (`R09`, Stage 3a2b): Algebraic Shear Observable `shearObs` & Exact Identification

Builds on `Step3a2a_CurveJetIdent`:
1. `shearJet2` & `shearObs B A d z`: algebraic 2-jet formula for `curveShearStep B C 0`.
2. `measurable_shearObs`: Borel measurability of `shearObs B A d`.
3. `shearJet2_neg_c2`: parity invariance under `(v, Q, R) ↦ (-v, Q, -R)`.
4. `shearObs_eq_half_secondDeriv`: exact speed-independent identification
   `shearObs B A d z = iteratedDeriv 2 (curveShearStep B C 0) 0 / 2` for every canonical curve `C`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.TwoPeak.R18
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-- Exact 2-jet of `curveShearStep B C 0` at `t = 0` from `(K, q, v, Q, R)`. -/
def shearJet2 (B : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) (q : RadianCircle) (v Q R : ℝ × ℝ) : Jet2 :=
  let m : Jet2 := Jet2.add (Jet2.const 2) (Jet2.smul K
    ⟨cosRad q, -sineRad q * v.1, -sineRad q * Q.1 - (1 / 2 : ℝ) * cosRad q * v.1 ^ 2⟩)
  let dy0_1 : Jet2 := ⟨v.1, 2 * Q.1, 3 * R.1⟩
  let dy0_2 : Jet2 := ⟨v.2, 2 * Q.2, 3 * R.2⟩
  let dy1_1 : Jet2 := Jet2.sub (Jet2.mul m dy0_1) dy0_2
  let dy1_2 : Jet2 := dy0_1
  let w0_1 : Jet2 := Jet2.add (Jet2.smul (B 0 0) dy0_1) (Jet2.smul (B 0 1) dy0_2)
  let w0_2 : Jet2 := Jet2.add (Jet2.smul (B 1 0) dy0_1) (Jet2.smul (B 1 1) dy0_2)
  let w1_1 : Jet2 := Jet2.add (Jet2.smul (B 0 0) dy1_1) (Jet2.smul (B 0 1) dy1_2)
  let w1_2 : Jet2 := Jet2.add (Jet2.smul (B 1 0) dy1_1) (Jet2.smul (B 1 1) dy1_2)
  let e0_1 := Jet2.smul (-1) w0_2
  let e0_2 := w0_1
  let e1_1 := Jet2.smul (-1) w1_2
  let e1_2 := w1_1
  let Bi := B⁻¹
  let u0_1 := Jet2.add (Jet2.smul (Bi 0 0) e0_1) (Jet2.smul (Bi 0 1) e0_2)
  let u0_2 := Jet2.add (Jet2.smul (Bi 1 0) e0_1) (Jet2.smul (Bi 1 1) e0_2)
  let v0_1 := Jet2.sub (Jet2.mul m u0_1) u0_2
  let v0_2 := u0_1
  let z0_1 := Jet2.add (Jet2.smul (B 0 0) v0_1) (Jet2.smul (B 0 1) v0_2)
  let z0_2 := Jet2.add (Jet2.smul (B 1 0) v0_1) (Jet2.smul (B 1 1) v0_2)
  let num := Jet2.sub (Jet2.mul e1_1 z0_2) (Jet2.mul e1_2 z0_1)
  let den := Jet2.mul (Jet2.add (Jet2.mul w1_1 w1_1) (Jet2.mul w1_2 w1_2))
    (Jet2.add (Jet2.mul w0_1 w0_1) (Jet2.mul w0_2 w0_2))
  Jet2.div num den

/-- Speed-independent Borel-measurable shear observable `P(z) = U_0''(0) / 2` (`R09` L110). -/
def shearObs (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) : ℝ :=
  if z ∈ scheduleRegSet A d then
    (shearJet2 B (A * d.entry z.1.val) z.2.1 (scheduleYSel A d z)
      (jetQuadCoeff A d z (scheduleYSel A d z))
      (jetCubCoeff A d z (scheduleYSel A d z))).c2
  else 0

private lemma measurable_jet2_add {α : Type*} [MeasurableSpace α] {a b : α → Jet2}
    (ha : Measurable (fun x => (a x).c0) ∧ Measurable (fun x => (a x).c1) ∧ Measurable (fun x => (a x).c2))
    (hb : Measurable (fun x => (b x).c0) ∧ Measurable (fun x => (b x).c1) ∧ Measurable (fun x => (b x).c2)) :
    Measurable (fun x => (Jet2.add (a x) (b x)).c0) ∧
    Measurable (fun x => (Jet2.add (a x) (b x)).c1) ∧
    Measurable (fun x => (Jet2.add (a x) (b x)).c2) :=
  ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, ha.2.2.add hb.2.2⟩

private lemma measurable_jet2_sub {α : Type*} [MeasurableSpace α] {a b : α → Jet2}
    (ha : Measurable (fun x => (a x).c0) ∧ Measurable (fun x => (a x).c1) ∧ Measurable (fun x => (a x).c2))
    (hb : Measurable (fun x => (b x).c0) ∧ Measurable (fun x => (b x).c1) ∧ Measurable (fun x => (b x).c2)) :
    Measurable (fun x => (Jet2.sub (a x) (b x)).c0) ∧
    Measurable (fun x => (Jet2.sub (a x) (b x)).c1) ∧
    Measurable (fun x => (Jet2.sub (a x) (b x)).c2) :=
  ⟨ha.1.sub hb.1, ha.2.1.sub hb.2.1, ha.2.2.sub hb.2.2⟩

private lemma measurable_jet2_smul {α : Type*} [MeasurableSpace α] {c : α → ℝ} (hc : Measurable c) {a : α → Jet2}
    (ha : Measurable (fun x => (a x).c0) ∧ Measurable (fun x => (a x).c1) ∧ Measurable (fun x => (a x).c2)) :
    Measurable (fun x => (Jet2.smul (c x) (a x)).c0) ∧
    Measurable (fun x => (Jet2.smul (c x) (a x)).c1) ∧
    Measurable (fun x => (Jet2.smul (c x) (a x)).c2) :=
  ⟨hc.mul ha.1, hc.mul ha.2.1, hc.mul ha.2.2⟩

private lemma measurable_jet2_mul {α : Type*} [MeasurableSpace α] {a b : α → Jet2}
    (ha : Measurable (fun x => (a x).c0) ∧ Measurable (fun x => (a x).c1) ∧ Measurable (fun x => (a x).c2))
    (hb : Measurable (fun x => (b x).c0) ∧ Measurable (fun x => (b x).c1) ∧ Measurable (fun x => (b x).c2)) :
    Measurable (fun x => (Jet2.mul (a x) (b x)).c0) ∧
    Measurable (fun x => (Jet2.mul (a x) (b x)).c1) ∧
    Measurable (fun x => (Jet2.mul (a x) (b x)).c2) :=
  ⟨ha.1.mul hb.1, (ha.2.1.mul hb.1).add (ha.1.mul hb.2.1),
   ((ha.2.2.mul hb.1).add (ha.2.1.mul hb.2.1)).add (ha.1.mul hb.2.2)⟩

lemma measurable_shearObs (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule) :
    Measurable (shearObs B A d) := by
  let Qr := fun z => if z ∈ scheduleRegSet A d then jetQuadCoeff A d z (scheduleYSel A d z) else (0, 0)
  let Rr := fun z => if z ∈ scheduleRegSet A d then jetCubCoeff A d z (scheduleYSel A d z) else (0, 0)
  have hQ : Measurable Qr := measurable_jetQuadCoeff_reg A d
  have hR : Measurable Rr := measurable_jetCubCoeff_reg A d
  have hY : Measurable (scheduleYSel A d) := measurable_scheduleYSel A d
  have hK : Measurable (fun z : Fin d.period × RadianTorus => A * d.entry z.1.val) :=
    measurable_const.mul ((measurable_of_finite (fun i : Fin d.period => d.entry i.val)).comp measurable_fst)
  have hcos : Measurable (fun z : Fin d.period × RadianTorus => cosRad z.2.1) :=
    measurable_cosRad.comp (measurable_fst.comp measurable_snd)
  have hsin : Measurable (fun z : Fin d.period × RadianTorus => sineRad z.2.1) :=
    measurable_sineRad.comp (measurable_fst.comp measurable_snd)
  have hm := measurable_jet2_add (a := fun _ => Jet2.const 2)
    ⟨measurable_const, measurable_const, measurable_const⟩
    (measurable_jet2_smul hK (a := fun z => ⟨cosRad z.2.1, -sineRad z.2.1 * (scheduleYSel A d z).1,
        -sineRad z.2.1 * (Qr z).1 - (1 / 2 : ℝ) * cosRad z.2.1 * (scheduleYSel A d z).1 ^ 2⟩)
      ⟨hcos, hsin.neg.mul hY.fst,
        (hsin.neg.mul hQ.fst).sub ((measurable_const.mul hcos).mul (hY.fst.pow_const 2))⟩)
  have hdy0_1 : Measurable (fun z => (⟨(scheduleYSel A d z).1, 2 * (Qr z).1, 3 * (Rr z).1⟩ : Jet2).c0) ∧
      Measurable (fun z => (⟨(scheduleYSel A d z).1, 2 * (Qr z).1, 3 * (Rr z).1⟩ : Jet2).c1) ∧
      Measurable (fun z => (⟨(scheduleYSel A d z).1, 2 * (Qr z).1, 3 * (Rr z).1⟩ : Jet2).c2) :=
    ⟨hY.fst, measurable_const.mul hQ.fst, measurable_const.mul hR.fst⟩
  have hdy0_2 : Measurable (fun z => (⟨(scheduleYSel A d z).2, 2 * (Qr z).2, 3 * (Rr z).2⟩ : Jet2).c0) ∧
      Measurable (fun z => (⟨(scheduleYSel A d z).2, 2 * (Qr z).2, 3 * (Rr z).2⟩ : Jet2).c1) ∧
      Measurable (fun z => (⟨(scheduleYSel A d z).2, 2 * (Qr z).2, 3 * (Rr z).2⟩ : Jet2).c2) :=
    ⟨hY.snd, measurable_const.mul hQ.snd, measurable_const.mul hR.snd⟩
  have hdy1_1 := measurable_jet2_sub (measurable_jet2_mul hm hdy0_1) hdy0_2
  have hw0_1 := measurable_jet2_add (measurable_jet2_smul (c := fun _ => B 0 0) measurable_const hdy0_1)
    (measurable_jet2_smul (c := fun _ => B 0 1) measurable_const hdy0_2)
  have hw0_2 := measurable_jet2_add (measurable_jet2_smul (c := fun _ => B 1 0) measurable_const hdy0_1)
    (measurable_jet2_smul (c := fun _ => B 1 1) measurable_const hdy0_2)
  have hw1_1 := measurable_jet2_add (measurable_jet2_smul (c := fun _ => B 0 0) measurable_const hdy1_1)
    (measurable_jet2_smul (c := fun _ => B 0 1) measurable_const hdy0_1)
  have hw1_2 := measurable_jet2_add (measurable_jet2_smul (c := fun _ => B 1 0) measurable_const hdy1_1)
    (measurable_jet2_smul (c := fun _ => B 1 1) measurable_const hdy0_1)
  have he0_1 := measurable_jet2_smul (c := fun _ => (-1 : ℝ)) measurable_const hw0_2
  have he1_1 := measurable_jet2_smul (c := fun _ => (-1 : ℝ)) measurable_const hw1_2
  have hu0_1 := measurable_jet2_add (measurable_jet2_smul (c := fun _ => B⁻¹ 0 0) measurable_const he0_1)
    (measurable_jet2_smul (c := fun _ => B⁻¹ 0 1) measurable_const hw0_1)
  have hu0_2 := measurable_jet2_add (measurable_jet2_smul (c := fun _ => B⁻¹ 1 0) measurable_const he0_1)
    (measurable_jet2_smul (c := fun _ => B⁻¹ 1 1) measurable_const hw0_1)
  have hv0_1 := measurable_jet2_sub (measurable_jet2_mul hm hu0_1) hu0_2
  have hz0_1 := measurable_jet2_add (measurable_jet2_smul (c := fun _ => B 0 0) measurable_const hv0_1)
    (measurable_jet2_smul (c := fun _ => B 0 1) measurable_const hu0_1)
  have hz0_2 := measurable_jet2_add (measurable_jet2_smul (c := fun _ => B 1 0) measurable_const hv0_1)
    (measurable_jet2_smul (c := fun _ => B 1 1) measurable_const hu0_1)
  have hnum := measurable_jet2_sub (measurable_jet2_mul he1_1 hz0_2) (measurable_jet2_mul hw1_1 hz0_1)
  have hden := measurable_jet2_mul (measurable_jet2_add (measurable_jet2_mul hw1_1 hw1_1) (measurable_jet2_mul hw1_2 hw1_2))
    (measurable_jet2_add (measurable_jet2_mul hw0_1 hw0_1) (measurable_jet2_mul hw0_2 hw0_2))
  have hdiv_c2 : Measurable (fun z => (shearJet2 B (A * d.entry z.1.val) z.2.1 (scheduleYSel A d z) (Qr z) (Rr z)).c2) := by
    unfold shearJet2 Jet2.div; dsimp only
    exact (((hnum.2.2.mul (hden.1.pow_const 2)).sub ((hnum.2.1.mul hden.1).mul hden.2.1)).add
      (hnum.1.mul ((hden.2.1.pow_const 2).sub (hden.1.mul hden.2.2)))).div (hden.1.pow_const 3)
  have heq : shearObs B A d = fun z => if z ∈ scheduleRegSet A d then
      (shearJet2 B (A * d.entry z.1.val) z.2.1 (scheduleYSel A d z) (Qr z) (Rr z)).c2 else 0 :=
    funext fun z => by by_cases hz : z ∈ scheduleRegSet A d <;> simp [shearObs, Qr, Rr, hz]
  rw [heq]; exact Measurable.ite (measurableSet_scheduleRegSet A d) hdiv_c2 measurable_const

/-- Parity invariance: negating `v` and `R` (while keeping `Q`) leaves `(shearJet2 ...).c2` unchanged. -/
lemma shearJet2_neg_c2 (B : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) (q : RadianCircle) (v Q R : ℝ × ℝ) :
    (shearJet2 B K q (-v) Q (-R)).c2 = (shearJet2 B K q v Q R).c2 := by
  let flip : Jet2 → Jet2 := fun a => ⟨a.c0, -a.c1, a.c2⟩
  let negFlip : Jet2 → Jet2 := fun a => ⟨-a.c0, a.c1, -a.c2⟩
  have hnf_add : ∀ a b, Jet2.add (negFlip a) (negFlip b) = negFlip (Jet2.add a b) := fun a b => by
    simp [negFlip, Jet2.add]; constructor <;> ring
  have hnf_sub : ∀ a b, Jet2.sub (negFlip a) (negFlip b) = negFlip (Jet2.sub a b) := fun a b => by
    simp [negFlip, Jet2.sub]; constructor <;> ring
  have hnf_smul : ∀ c a, Jet2.smul c (negFlip a) = negFlip (Jet2.smul c a) := fun c a => by
    simp [negFlip, Jet2.smul]
  have hfl_mul_nf : ∀ a b, Jet2.mul (flip a) (negFlip b) = negFlip (Jet2.mul a b) := fun a b => by
    simp [flip, negFlip, Jet2.mul]; ring
  have hnf_mul_nf : ∀ a b, Jet2.mul (negFlip a) (negFlip b) = flip (Jet2.mul a b) := fun a b => by
    simp [flip, negFlip, Jet2.mul]; ring
  have hfl_add : ∀ a b, Jet2.add (flip a) (flip b) = flip (Jet2.add a b) := fun a b => by
    simp [flip, Jet2.add]; ring
  have hfl_sub : ∀ a b, Jet2.sub (flip a) (flip b) = flip (Jet2.sub a b) := fun a b => by
    simp [flip, Jet2.sub]; ring
  have hfl_mul : ∀ a b, Jet2.mul (flip a) (flip b) = flip (Jet2.mul a b) := fun a b => by
    simp [flip, Jet2.mul]; ring
  have hfl_div_c2 : ∀ a b, (Jet2.div (flip a) (flip b)).c2 = (Jet2.div a b).c2 := fun a b => by
    simp [flip, Jet2.div]
  unfold shearJet2; dsimp only
  have hm_eq : Jet2.add (Jet2.const 2) (Jet2.smul K ⟨cosRad q, -sineRad q * (-v).1, -sineRad q * Q.1 - 1 / 2 * cosRad q * (-v).1 ^ 2⟩) =
      flip (Jet2.add (Jet2.const 2) (Jet2.smul K ⟨cosRad q, -sineRad q * v.1, -sineRad q * Q.1 - 1 / 2 * cosRad q * v.1 ^ 2⟩)) := by
    simp [flip, Jet2.add, Jet2.const, Jet2.smul]
  have hd1 : (⟨(-v).1, 2 * Q.1, 3 * (-R).1⟩ : Jet2) = negFlip ⟨v.1, 2 * Q.1, 3 * R.1⟩ := by
    simp [negFlip]
  have hd2 : (⟨(-v).2, 2 * Q.2, 3 * (-R).2⟩ : Jet2) = negFlip ⟨v.2, 2 * Q.2, 3 * R.2⟩ := by
    simp [negFlip]
  rw [hm_eq, hd1, hd2]
  simp only [hfl_mul_nf, hnf_sub, hnf_smul, hnf_add, hnf_mul_nf, hfl_add, hfl_sub, hfl_mul, hfl_div_c2]

/-- Exact identification: `shearObs B A d z = iteratedDeriv 2 (curveShearStep B C 0) 0 / 2` for
ANY canonical stable curve `C` at `z` (completely independent of speed and lift). -/
lemma shearObs_eq_half_secondDeriv {A : ℝ} {d : SineSchedule} (hA : 0 < A)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    (hz : radianLiftProj z_lift = z.2) (hreg : IsScheduleRegular A d z E Y χ)
    (hbr : B.det * det2 E Y = 1) (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det) :
    shearObs B A d z = iteratedDeriv 2 (curveShearStep B C 0) 0 / 2 := by
  have hjet_any : ∀ {z_l E' Y' : ℝ × ℝ} {χ' : ℝ}
      (hz' : radianLiftProj z_l = z.2) (hreg' : IsScheduleRegular A d z E' Y' χ')
      (hbr' : B.det * det2 E' Y' = 1) (C' : CanonicalStableCurve A d z.1.val z_l E' Y' B.det),
      HasJet2 (curveShearStep B C' 0)
        (shearJet2 B (A * d.entry z.1.val) z.2.1 Y' (jetQuadCoeff A d z Y') (jetCubCoeff A d z Y')) := by
    intro z_l E' Y' χ' hz' hreg' hbr' C'
    obtain ⟨hQ_eq, hR_eq⟩ := canonicalCurve_jetQuad_and_jetCub_eq hA hB hz' hreg' hbr' C'
    set K := A * d.entry z.1.val
    let f0_1 := fun t => (C'.Γ 0 t).1; let f0_2 := fun t => (C'.Γ 0 t).2
    have ha0_1 : AnalyticOnNhd ℝ f0_1 univ := fun t _ => (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (C'.analytic 0 t trivial)
    have ha0_2 : AnalyticOnNhd ℝ f0_2 univ := fun t _ => (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (C'.analytic 0 t trivial)
    have hY_eq : (deriv f0_1 0, deriv f0_2 0) = Y' := by
      have hd0 : HasDerivAt (C'.Γ 0) Y' 0 := by simpa only [C'.vel0] using (C'.analytic 0 0 trivial).differentiableAt.hasDerivAt
      exact Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0).deriv
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0).deriv
    have hq0 : cosRad z.2.1 = Real.cos (f0_1 0) ∧ sineRad z.2.1 = Real.sin (f0_1 0) := by
      dsimp only [f0_1]; rw [C'.base, ← hz']; exact ⟨rfl, rfl⟩
    have hJ_x : HasJet2 f0_1 ⟨f0_1 0, Y'.1, (jetQuadCoeff A d z Y').1⟩ := by
      have h := analytic_hasJet2 ha0_1
      exact ⟨h.1, h.2.1, rfl, by rw [← hY_eq], by rw [← hQ_eq]⟩
    have hJ_m : HasJet2 (fun t => 2 + K * Real.cos (f0_1 t))
        (Jet2.add (Jet2.const 2) (Jet2.smul K ⟨cosRad z.2.1, -sineRad z.2.1 * Y'.1,
          -sineRad z.2.1 * (jetQuadCoeff A d z Y').1 - (1 / 2 : ℝ) * cosRad z.2.1 * Y'.1 ^ 2⟩)) := by
      have h := hasJet2_add (hasJet2_const 2) (hasJet2_smul K (hasJet2_cosComp hJ_x))
      simpa only [Jet2.cosComp, hq0.1, hq0.2] using h
    have hJ_dy0_1 : HasJet2 (deriv f0_1) ⟨Y'.1, 2 * (jetQuadCoeff A d z Y').1, 3 * (jetCubCoeff A d z Y').1⟩ := by
      have h := analytic_hasJet2 (fun t _ => (ha0_1 t trivial).deriv)
      refine ⟨h.1, h.2.1, by rw [← hY_eq], ?_, ?_⟩
      · have : deriv (deriv f0_1) 0 = iteratedDeriv 2 f0_1 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [this, ← hQ_eq]; dsimp only; ring
      · have : iteratedDeriv 2 (deriv f0_1) 0 = iteratedDeriv 3 f0_1 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
        rw [this, ← hR_eq]; dsimp only; ring
    have hJ_dy0_2 : HasJet2 (deriv f0_2) ⟨Y'.2, 2 * (jetQuadCoeff A d z Y').2, 3 * (jetCubCoeff A d z Y').2⟩ := by
      have h := analytic_hasJet2 (fun t _ => (ha0_2 t trivial).deriv)
      refine ⟨h.1, h.2.1, by rw [← hY_eq], ?_, ?_⟩
      · have : deriv (deriv f0_2) 0 = iteratedDeriv 2 f0_2 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [this, ← hQ_eq]; dsimp only; ring
      · have : iteratedDeriv 2 (deriv f0_2) 0 = iteratedDeriv 3 f0_2 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
        rw [this, ← hR_eq]; dsimp only; ring
    have hJ_dy1_1 := hasJet2_sub (hasJet2_mul hJ_m hJ_dy0_1) hJ_dy0_2
    have hJ_w0_1 := hasJet2_add (hasJet2_smul (B 0 0) hJ_dy0_1) (hasJet2_smul (B 0 1) hJ_dy0_2)
    have hJ_w0_2 := hasJet2_add (hasJet2_smul (B 1 0) hJ_dy0_1) (hasJet2_smul (B 1 1) hJ_dy0_2)
    have hJ_w1_1 := hasJet2_add (hasJet2_smul (B 0 0) hJ_dy1_1) (hasJet2_smul (B 0 1) hJ_dy0_1)
    have hJ_w1_2 := hasJet2_add (hasJet2_smul (B 1 0) hJ_dy1_1) (hasJet2_smul (B 1 1) hJ_dy0_1)
    have hJ_e0_1 := hasJet2_smul (-1) hJ_w0_2
    have hJ_e1_1 := hasJet2_smul (-1) hJ_w1_2
    have hJ_u0_1 := hasJet2_add (hasJet2_smul (B⁻¹ 0 0) hJ_e0_1) (hasJet2_smul (B⁻¹ 0 1) hJ_w0_1)
    have hJ_u0_2 := hasJet2_add (hasJet2_smul (B⁻¹ 1 0) hJ_e0_1) (hasJet2_smul (B⁻¹ 1 1) hJ_w0_1)
    have hJ_v0_1 := hasJet2_sub (hasJet2_mul hJ_m hJ_u0_1) hJ_u0_2
    have hJ_z0_1 := hasJet2_add (hasJet2_smul (B 0 0) hJ_v0_1) (hasJet2_smul (B 0 1) hJ_u0_1)
    have hJ_z0_2 := hasJet2_add (hasJet2_smul (B 1 0) hJ_v0_1) (hasJet2_smul (B 1 1) hJ_u0_1)
    have hJ_num := hasJet2_sub (hasJet2_mul hJ_e1_1 hJ_z0_2) (hasJet2_mul hJ_w1_1 hJ_z0_1)
    have hJ_den := hasJet2_mul (hasJet2_add (hasJet2_mul hJ_w1_1 hJ_w1_1) (hasJet2_mul hJ_w1_2 hJ_w1_2))
      (hasJet2_add (hasJet2_mul hJ_w0_1 hJ_w0_1) (hasJet2_mul hJ_w0_2 hJ_w0_2))
    have hY'_ne : Y' ≠ 0 := fun h0 => by rw [h0] at hbr'; simp [det2] at hbr'
    have hBY_ne : matApp B Y' ≠ 0 := fun h0 => hY'_ne (by rw [← matApp_inv_matApp hB Y', h0]; simp [matApp])
    have hM0_det : (scheduleDerivMat A d z).det = 1 := by simp [scheduleDerivMat, Matrix.det_fin_two]
    have hMY_ne : matApp (scheduleDerivMat A d z) Y' ≠ 0 := fun h0 => hY'_ne (by
      have h1 := det2_matApp (scheduleDerivMat A d z) E' Y'; rw [h0, hM0_det, one_mul] at h1
      have h2 : det2 E' Y' = 0 := by rw [← h1]; simp [det2]
      rw [h2, mul_zero] at hbr'; norm_num at hbr')
    have hBMY_ne : matApp B (matApp (scheduleDerivMat A d z) Y') ≠ 0 := fun h0 =>
      hMY_ne (by rw [← matApp_inv_matApp hB (matApp (scheduleDerivMat A d z) Y'), h0]; simp [matApp])
    have hJ_div := hasJet2_div hJ_num hJ_den (by
      have h0_pos : 0 < normSq2 (matApp B Y') := normSq2_pos_of_ne_zero hBY_ne
      have h1_pos : 0 < normSq2 (matApp B (matApp (scheduleDerivMat A d z) Y')) := normSq2_pos_of_ne_zero hBMY_ne
      have hne : normSq2 (matApp B (matApp (scheduleDerivMat A d z) Y')) * normSq2 (matApp B Y') ≠ 0 :=
        (mul_pos h1_pos h0_pos).ne'
      convert hne using 1
      simp [Jet2.mul, Jet2.add, Jet2.sub, Jet2.smul, Jet2.const, normSq2, matApp, scheduleDerivMat, K, pow_two, sub_eq_add_neg])
    have hfun_eq : curveShearStep B C' 0 = fun t =>
        ((-1 * (B 1 0 * ((2 + K * Real.cos (f0_1 t)) * deriv f0_1 t - deriv f0_2 t) + B 1 1 * deriv f0_1 t)) *
          (B 1 0 * ((2 + K * Real.cos (f0_1 t)) * (B⁻¹ 0 0 * (-1 * (B 1 0 * deriv f0_1 t + B 1 1 * deriv f0_2 t)) +
            B⁻¹ 0 1 * (B 0 0 * deriv f0_1 t + B 0 1 * deriv f0_2 t)) -
            (B⁻¹ 1 0 * (-1 * (B 1 0 * deriv f0_1 t + B 1 1 * deriv f0_2 t)) +
            B⁻¹ 1 1 * (B 0 0 * deriv f0_1 t + B 0 1 * deriv f0_2 t))) +
          B 1 1 * (B⁻¹ 0 0 * (-1 * (B 1 0 * deriv f0_1 t + B 1 1 * deriv f0_2 t)) +
            B⁻¹ 0 1 * (B 0 0 * deriv f0_1 t + B 0 1 * deriv f0_2 t))) -
        (B 0 0 * ((2 + K * Real.cos (f0_1 t)) * deriv f0_1 t - deriv f0_2 t) + B 0 1 * deriv f0_1 t) *
          (B 0 0 * ((2 + K * Real.cos (f0_1 t)) * (B⁻¹ 0 0 * (-1 * (B 1 0 * deriv f0_1 t + B 1 1 * deriv f0_2 t)) +
            B⁻¹ 0 1 * (B 0 0 * deriv f0_1 t + B 0 1 * deriv f0_2 t)) -
            (B⁻¹ 1 0 * (-1 * (B 1 0 * deriv f0_1 t + B 1 1 * deriv f0_2 t)) +
            B⁻¹ 1 1 * (B 0 0 * deriv f0_1 t + B 0 1 * deriv f0_2 t))) +
          B 0 1 * (B⁻¹ 0 0 * (-1 * (B 1 0 * deriv f0_1 t + B 1 1 * deriv f0_2 t)) +
            B⁻¹ 0 1 * (B 0 0 * deriv f0_1 t + B 0 1 * deriv f0_2 t)))) /
        (((B 0 0 * ((2 + K * Real.cos (f0_1 t)) * deriv f0_1 t - deriv f0_2 t) + B 0 1 * deriv f0_1 t) *
          (B 0 0 * ((2 + K * Real.cos (f0_1 t)) * deriv f0_1 t - deriv f0_2 t) + B 0 1 * deriv f0_1 t) +
          (B 1 0 * ((2 + K * Real.cos (f0_1 t)) * deriv f0_1 t - deriv f0_2 t) + B 1 1 * deriv f0_1 t) *
          (B 1 0 * ((2 + K * Real.cos (f0_1 t)) * deriv f0_1 t - deriv f0_2 t) + B 1 1 * deriv f0_1 t)) *
         ((B 0 0 * deriv f0_1 t + B 0 1 * deriv f0_2 t) * (B 0 0 * deriv f0_1 t + B 0 1 * deriv f0_2 t) +
          (B 1 0 * deriv f0_1 t + B 1 1 * deriv f0_2 t) * (B 1 0 * deriv f0_1 t + B 1 1 * deriv f0_2 t))) := by
      funext t
      have hd0 : deriv (C'.Γ 0) t = (deriv f0_1 t, deriv f0_2 t) := by
        have hdt := (C'.analytic 0 t trivial).differentiableAt.hasDerivAt
        exact Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdt).deriv.symm
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdt).deriv.symm
      have hd1 : deriv (C'.Γ 1) t = ((2 + K * Real.cos (f0_1 t)) * deriv f0_1 t - deriv f0_2 t, deriv f0_1 t) := by
        have htr : C'.Γ 1 = fun s => scheduleLift A d z.1.val (C'.Γ 0 s) := funext fun s => by simpa using C'.transport 0 s
        rw [htr]
        have h1 := (ha0_1 t trivial).differentiableAt.hasDerivAt
        have h2 := (ha0_2 t trivial).differentiableAt.hasDerivAt
        have hfst : HasDerivAt (fun s => 2 * f0_1 s + K * Real.sin (f0_1 s) - f0_2 s)
            ((2 + K * Real.cos (f0_1 t)) * deriv f0_1 t - deriv f0_2 t) t := by
          convert (((h1.const_mul 2).add (h1.sin.const_mul K)).sub h2) using 1; ring
        exact (hfst.prodMk h1).deriv
      unfold curveShearStep curveCompSeq frameComp
      simp only [Nat.cast_zero, zero_add, add_zero]
      rw [hd0, hd1]
      set v0 := (deriv f0_1 t, deriv f0_2 t)
      set v1 := ((2 + K * Real.cos (f0_1 t)) * deriv f0_1 t - deriv f0_2 t, deriv f0_1 t)
      set M_t := scheduleLiftDeriv A d z.1.val (C'.Γ 0 t)
      have hdet_B : B.det * det2 (matApp B⁻¹ (eucComp (matApp B v1)))
          (matApp M_t (matApp B⁻¹ (eucComp (matApp B v0)))) =
          det2 (eucComp (matApp B v1)) (matApp B (matApp M_t (matApp B⁻¹ (eucComp (matApp B v0))))) := by
        have h1 := det2_matApp B⁻¹ (eucComp (matApp B v1)) (matApp B (matApp M_t (matApp B⁻¹ (eucComp (matApp B v0)))))
        rw [matApp_inv_matApp hB, det_inv_of_det_ne_zero hB] at h1
        rw [h1, ← mul_assoc, mul_inv_cancel₀ hB, one_mul]
      rw [hdet_B]
      -- Use the same signed perpendicular as in the jet numerator.
      -- The two minus signs cancel by bilinearity, before any coordinates expand.
      have heuc (w : ℝ × ℝ) : eucComp w = (-(normSq2 w)⁻¹) • (-1 * w.2, w.1) := by
        unfold eucComp; apply Prod.ext <;> simp [div_eq_inv_mul]
      have hdet_smul (a b : ℝ) (x y : ℝ × ℝ) :
          det2 ((-a⁻¹) • x) ((-b⁻¹) • y) = det2 x y / (a * b) := by
        unfold det2; simp [div_eq_mul_inv]; ring
      rw [heuc (matApp B v1), heuc (matApp B v0), matApp_smul, matApp_smul, matApp_smul, hdet_smul]
      simp [M_t, scheduleLiftDeriv, det2, matApp, normSq2, v0, v1, f0_1, K, pow_two, sub_eq_add_neg]
    rw [hfun_eq]
    simpa only [shearJet2, K] using hJ_div
  have hz_reg : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
  have hsel := scheduleSel_spec_of_regular hreg
  obtain ⟨hbr_sel, hreg_sel, _⟩ := hsel.2.2.2.2.2.2 B.det hB
  let C_sel := mkCanonicalCurve hA hB (radianLiftProj_torusCanonLift z.2) hreg_sel hbr_sel
  obtain ⟨b, hb_ne, _, hΓ_sc, _⟩ := radianLiftProj_canonicalCurve_eq_scale hA
    hB (radianLiftProj_torusCanonLift z.2) hreg_sel hbr_sel C_sel
    hB hz hreg hbr C
  have hU_sc : curveShearStep B C 0 = fun t => b⁻¹ ^ 2 * curveShearStep B C_sel 0 (b * t) := funext fun t => by
    have hΓ0 : C.Γ 0 = fun s => z_lift + (C_sel.Γ 0 (b * s) - torusCanonLift z.2) := funext hΓ_sc
    have hcos_eq : Real.cos (C.Γ 0 t).1 = Real.cos (C_sel.Γ 0 (b * t)).1 := by
      have hp1 : ((z_lift).1 : RadianCircle) = ((torusCanonLift z.2).1 : RadianCircle) :=
        congrArg Prod.fst (hz.trans (radianLiftProj_torusCanonLift z.2).symm)
      have hc1 : ((C.Γ 0 t).1 : RadianCircle) = ((C_sel.Γ 0 (b * t)).1 : RadianCircle) := by
        rw [hΓ_sc t, Prod.fst_add, Prod.fst_sub, radianCircle_coe_add, radianCircle_coe_sub, hp1]; abel
      rw [← R10.cosRad_coe, ← R10.cosRad_coe, hc1]
    have hΓ1_sc : ∀ s, C.Γ 1 s = scheduleLift A d z.1.val z_lift +
        (C_sel.Γ 1 (b * s) - scheduleLift A d z.1.val (torusCanonLift z.2)) := fun s => by
      have hp1 : ((z_lift).1 : RadianCircle) = ((torusCanonLift z.2).1 : RadianCircle) :=
        congrArg Prod.fst (hz.trans (radianLiftProj_torusCanonLift z.2).symm)
      have hsin_eq : Real.sin (C.Γ 0 s).1 = Real.sin (C_sel.Γ 0 (b * s)).1 := by
        have hc1 : ((C.Γ 0 s).1 : RadianCircle) = ((C_sel.Γ 0 (b * s)).1 : RadianCircle) := by
          rw [hΓ_sc s, Prod.fst_add, Prod.fst_sub, radianCircle_coe_add, radianCircle_coe_sub, hp1]; abel
        rw [← R23.sineRad_coe, ← R23.sineRad_coe, hc1]
      have hsin_0 : Real.sin z_lift.1 = Real.sin (torusCanonLift z.2).1 := by
        rw [← R23.sineRad_coe, ← R23.sineRad_coe, hp1]
      have ht1 : C.Γ 1 s = scheduleLift A d z.1.val (C.Γ 0 s) := by simpa using C.transport 0 s
      have ht2 : C_sel.Γ 1 (b * s) = scheduleLift A d z.1.val (C_sel.Γ 0 (b * s)) := by simpa using C_sel.transport 0 (b * s)
      rw [ht1, ht2]; unfold scheduleLift; rw [hsin_eq, hsin_0, hΓ_sc s]
      apply Prod.ext
      · simp; ring
      · simp
    have hd0 : deriv (C.Γ 0) t = b • deriv (C_sel.Γ 0) (b * t) := by
      have h1 := ((C_sel.analytic 0 (b * t) trivial).differentiableAt.hasDerivAt.scomp t
        (by simpa using (hasDerivAt_id t).const_mul b : HasDerivAt (fun s => b * s) b t)).sub_const (torusCanonLift z.2) |>.const_add z_lift
      rw [hΓ0]; exact h1.deriv
    have hd1 : deriv (C.Γ 1) t = b • deriv (C_sel.Γ 1) (b * t) := by
      have h1 := (((C_sel.analytic 1 (b * t) trivial).differentiableAt.hasDerivAt.scomp t
        (by simpa using (hasDerivAt_id t).const_mul b : HasDerivAt (fun s => b * s) b t)).sub_const
          (scheduleLift A d z.1.val (torusCanonLift z.2))).const_add (scheduleLift A d z.1.val z_lift)
      rw [funext hΓ1_sc]; exact h1.deriv
    have hfc_smul : ∀ y : ℝ × ℝ, frameComp B (b • y) = b⁻¹ • frameComp B y := fun y => by
      unfold frameComp eucComp; rw [matApp_smul]
      have hnsq : normSq2 (b • matApp B y) = b ^ 2 * normSq2 (matApp B y) := by unfold normSq2; simp; ring
      rw [hnsq]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have heq : ((b * (matApp B y).2) / (b ^ 2 * normSq2 (matApp B y)),
          -(b * (matApp B y).1) / (b ^ 2 * normSq2 (matApp B y))) =
          b⁻¹ • ((matApp B y).2 / normSq2 (matApp B y), -(matApp B y).1 / normSq2 (matApp B y)) := by
        apply Prod.ext <;> simp <;> field_simp [hb_ne]
      rw [heq, matApp_smul]
    unfold curveShearStep curveCompSeq
    simp only [Nat.cast_zero, zero_add, add_zero]
    rw [hd0, hd1, hfc_smul, hfc_smul, matApp_smul]
    have hM_eq : scheduleLiftDeriv A d z.1.val (C.Γ 0 t) = scheduleLiftDeriv A d z.1.val (C_sel.Γ 0 (b * t)) := by
      unfold scheduleLiftDeriv; rw [hcos_eq]
    rw [hM_eq]; unfold det2; simp; ring
  have hJ_sel := hjet_any (radianLiftProj_torusCanonLift z.2) hreg_sel hbr_sel C_sel
  have hderiv2_sc : iteratedDeriv 2 (curveShearStep B C 0) 0 / 2 = iteratedDeriv 2 (curveShearStep B C_sel 0) 0 / 2 := by
    rw [hU_sc]
    have hd_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (curveShearStep B C_sel 0) s := hJ_sel.1
    have hd1_ev : deriv (fun t => b⁻¹ ^ 2 * curveShearStep B C_sel 0 (b * t)) =ᶠ[𝓝 0]
        fun t => b⁻¹ * deriv (curveShearStep B C_sel 0) (b * t) := by
      have hcont : ContinuousAt (fun t => b * t) 0 := (continuous_const.mul continuous_id).continuousAt
      have hev_b : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (curveShearStep B C_sel 0) (b * t) :=
        hcont.tendsto.eventually (by simpa only [mul_zero] using hd_ev)
      filter_upwards [hev_b] with t ht
      have h1 : HasDerivAt (fun s => b⁻¹ ^ 2 * curveShearStep B C_sel 0 (b * s))
          (b⁻¹ ^ 2 * (deriv (curveShearStep B C_sel 0) (b * t) * b)) t :=
        (ht.hasDerivAt.comp t (by simpa using (hasDerivAt_id t).const_mul b : HasDerivAt (fun s => b * s) b t)).const_mul (b⁻¹ ^ 2)
      rw [h1.deriv]; field_simp [hb_ne]
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq]
    have hdd : DifferentiableAt ℝ (deriv (curveShearStep B C_sel 0)) (b * 0) := by
      simpa only [mul_zero] using hJ_sel.2.1
    have h2 : HasDerivAt (fun s => b⁻¹ * deriv (curveShearStep B C_sel 0) (b * s))
        (b⁻¹ * (deriv (deriv (curveShearStep B C_sel 0)) (b * 0) * b)) 0 :=
      (hdd.hasDerivAt.comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul b : HasDerivAt (fun s => b * s) b 0)).const_mul b⁻¹
    rw [h2.deriv, mul_zero]; field_simp [hb_ne]
  rw [hderiv2_sc, hJ_sel.2.2.2.2]
  simp only [shearObs, hz_reg, ↓reduceIte]

end SmallParameterStandardMap.Rigidity.R09
