module

public import SmallParameterStandardMap.Convergence.R27.Step8a1b1c_TwoCurveChartLip
public import SmallParameterStandardMap.Convergence.R27.Step0_VariationCore
public import SmallParameterStandardMap.Convergence.R27.Step8a1a_FrameIndep

@[expose] public section

/-!
# R27 Step 8a1b2a: Marked Chart Definitions & Borel Measurability

Defines the marked chart components (`markGoodMark`, `markGoodEval`, `markChartIdx`, `markRChart`,
`markLChart`, `markJet`, `markPhiC`, `markCCoeff`, `markMCut`, `markLPast`, `markWForm`,
`markFrameDetLip`) on `ℕ × CrossingCode`, together with their Borel measurability lemmas and the
Cauchy/MVT & real-axis extension helpers used by `Step8a1b2b_MarkedChartSystem`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory Filter Set Metric Topology
open scoped BigOperators
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4

/-! ## 1. Mark-space projections & fiberwise Borel measurability -/

abbrev MarkCode := ℕ × CrossingCode

/-- Schedule determined by the boolean flag `isAlt`. -/
def markSched (γ : ℝ) (isAlt : Bool) : SineSchedule :=
  if isAlt then .alternating γ else .constant

lemma markSched_valid (γ : ℝ) (isAlt : Bool) :
    markSched γ isAlt = .constant ∨ markSched γ isAlt = .alternating γ := by
  cases isAlt <;> simp [markSched]

def markFIdx (u : MarkCode) : ℕ := u.1
def markIsAlt (u : MarkCode) : Bool := u.2.1
def markA (u : MarkCode) : ℝ := u.2.2.1
def markMul (u : MarkCode) : ℝ := u.2.2.2.1
def markPhase (u : MarkCode) : ℕ := u.2.2.2.2.1
def markQP (u : MarkCode) : RadianTorus := u.2.2.2.2.2.1
def markE (u : MarkCode) : ℝ × ℝ := u.2.2.2.2.2.2.1
def markY (u : MarkCode) : ℝ × ℝ := u.2.2.2.2.2.2.2

lemma measurable_markFIdx : Measurable markFIdx := measurable_fst
lemma measurable_markIsAlt : Measurable markIsAlt := measurable_fst.comp measurable_snd
lemma measurable_markA : Measurable markA := measurable_fst.comp (measurable_snd.comp measurable_snd)
lemma measurable_markMul : Measurable markMul :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
lemma measurable_markPhase : Measurable markPhase :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
lemma measurable_markQP : Measurable markQP :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))))
lemma measurable_markE : Measurable markE :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
lemma measurable_markY : Measurable markY :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

lemma measurableSet_markFiber (fIdx : ℕ) (isAlt : Bool) (ph : ℕ) :
    MeasurableSet { u : MarkCode | markFIdx u = fIdx ∧ markIsAlt u = isAlt ∧ markPhase u = ph } :=
  (measurableSet_eq_fun measurable_markFIdx measurable_const).inter
    ((measurableSet_eq_fun measurable_markIsAlt measurable_const).inter
      (measurableSet_eq_fun measurable_markPhase measurable_const))

/-- A function on `MarkCode` is measurable if it agrees with a measurable function on every
discrete fiber `(fIdx, isAlt, ph) ∈ ℕ × Bool × ℕ`. -/
lemma measurable_of_mark_fiber {β : Type*} [MeasurableSpace β] {f : MarkCode → β}
    (hf : ∀ (fIdx : ℕ) (isAlt : Bool) (ph : ℕ),
      ∃ g : MarkCode → β, Measurable g ∧
        ∀ u, markFIdx u = fIdx → markIsAlt u = isAlt → markPhase u = ph → f u = g u) :
    Measurable f := by
  intro s hs
  choose g hg_meas hg_eq using hf
  have hrew : f ⁻¹' s = ⋃ fIdx : ℕ, ⋃ isAlt : Bool, ⋃ ph : ℕ,
      ({ u : MarkCode | markFIdx u = fIdx ∧ markIsAlt u = isAlt ∧ markPhase u = ph } ∩
        g fIdx isAlt ph ⁻¹' s) := by
    ext u; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hu
      refine ⟨markFIdx u, markIsAlt u, markPhase u, ⟨rfl, rfl, rfl⟩, ?_⟩
      rwa [← hg_eq (markFIdx u) (markIsAlt u) (markPhase u) u rfl rfl rfl]
    · rintro ⟨fIdx, isAlt, ph, ⟨h1, h2, h3⟩, hu⟩
      rwa [hg_eq fIdx isAlt ph u h1 h2 h3]
  rw [hrew]
  refine MeasurableSet.iUnion fun fIdx => MeasurableSet.iUnion fun isAlt =>
    MeasurableSet.iUnion fun ph =>
      (measurableSet_markFiber fIdx isAlt ph).inter (hg_meas fIdx isAlt ph hs)

/-- Product-space version of `measurable_of_mark_fiber` on `MarkCode × ℝ`. -/
lemma measurable_of_mark_fiber_prod {β : Type*} [MeasurableSpace β] {f : MarkCode × ℝ → β}
    (hf : ∀ (fIdx : ℕ) (isAlt : Bool) (ph : ℕ),
      ∃ g : MarkCode × ℝ → β, Measurable g ∧
        ∀ p : MarkCode × ℝ, markFIdx p.1 = fIdx → markIsAlt p.1 = isAlt → markPhase p.1 = ph →
          f p = g p) :
    Measurable f := by
  intro s hs
  choose g hg_meas hg_eq using hf
  have hrew : f ⁻¹' s = ⋃ fIdx : ℕ, ⋃ isAlt : Bool, ⋃ ph : ℕ,
      (((Prod.fst : MarkCode × ℝ → MarkCode) ⁻¹'
        { u : MarkCode | markFIdx u = fIdx ∧ markIsAlt u = isAlt ∧ markPhase u = ph }) ∩
        g fIdx isAlt ph ⁻¹' s) := by
    ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hp
      refine ⟨markFIdx p.1, markIsAlt p.1, markPhase p.1, ⟨rfl, rfl, rfl⟩, ?_⟩
      rwa [← hg_eq (markFIdx p.1) (markIsAlt p.1) (markPhase p.1) p rfl rfl rfl]
    · rintro ⟨fIdx, isAlt, ph, ⟨h1, h2, h3⟩, hp⟩
      rwa [hg_eq fIdx isAlt ph p h1 h2 h3]
  rw [hrew]
  refine MeasurableSet.iUnion fun fIdx => MeasurableSet.iUnion fun isAlt =>
    MeasurableSet.iUnion fun ph =>
      (measurable_fst (measurableSet_markFiber fIdx isAlt ph)).inter (hg_meas fIdx isAlt ph hs)

lemma measurableSet_of_mark_fiber {S : Set MarkCode}
    (hS : ∀ (fIdx : ℕ) (isAlt : Bool) (ph : ℕ),
      ∃ T : Set MarkCode, MeasurableSet T ∧
        ∀ u, markFIdx u = fIdx → markIsAlt u = isAlt → markPhase u = ph → (u ∈ S ↔ u ∈ T)) :
    MeasurableSet S := by
  choose T hT_meas hT_eq using hS
  have hrew : S = ⋃ fIdx : ℕ, ⋃ isAlt : Bool, ⋃ ph : ℕ,
      ({ u : MarkCode | markFIdx u = fIdx ∧ markIsAlt u = isAlt ∧ markPhase u = ph } ∩
        T fIdx isAlt ph) := by
    ext u; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hu
      exact ⟨markFIdx u, markIsAlt u, markPhase u, ⟨rfl, rfl, rfl⟩,
        (hT_eq _ _ _ u rfl rfl rfl).mp hu⟩
    · rintro ⟨fIdx, isAlt, ph, ⟨h1, h2, h3⟩, hu⟩
      exact (hT_eq fIdx isAlt ph u h1 h2 h3).mpr hu
  rw [hrew]
  exact MeasurableSet.iUnion fun fIdx => MeasurableSet.iUnion fun isAlt =>
    MeasurableSet.iUnion fun ph =>
      (measurableSet_markFiber fIdx isAlt ph).inter (hT_meas fIdx isAlt ph)

lemma measurableSet_of_mark_fiber_prod {S : Set (MarkCode × ℝ)}
    (hS : ∀ (fIdx : ℕ) (isAlt : Bool) (ph : ℕ),
      ∃ T : Set (MarkCode × ℝ), MeasurableSet T ∧
        ∀ p : MarkCode × ℝ, markFIdx p.1 = fIdx → markIsAlt p.1 = isAlt → markPhase p.1 = ph →
          (p ∈ S ↔ p ∈ T)) :
    MeasurableSet S := by
  choose T hT_meas hT_eq using hS
  have hrew : S = ⋃ fIdx : ℕ, ⋃ isAlt : Bool, ⋃ ph : ℕ,
      (((Prod.fst : MarkCode × ℝ → MarkCode) ⁻¹'
        { u : MarkCode | markFIdx u = fIdx ∧ markIsAlt u = isAlt ∧ markPhase u = ph }) ∩
        T fIdx isAlt ph) := by
    ext p; simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · intro hp
      exact ⟨markFIdx p.1, markIsAlt p.1, markPhase p.1, ⟨rfl, rfl, rfl⟩,
        (hT_eq _ _ _ p rfl rfl rfl).mp hp⟩
    · rintro ⟨fIdx, isAlt, ph, ⟨h1, h2, h3⟩, hp⟩
      exact (hT_eq fIdx isAlt ph p h1 h2 h3).mpr hp
  rw [hrew]
  exact MeasurableSet.iUnion fun fIdx => MeasurableSet.iUnion fun isAlt =>
    MeasurableSet.iUnion fun ph =>
      (measurable_fst (measurableSet_markFiber fIdx isAlt ph)).inter (hT_meas fIdx isAlt ph)

lemma norm2_canonicalRadianLift_le_ten (qp : RadianTorus) :
    norm2 (canonicalRadianLift qp) ≤ 10 := by
  have h1 := radianRep_mem qp.1
  have h2 := radianRep_mem qp.2
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : normSq2 (canonicalRadianLift qp) ≤ 100 := by
    dsimp [normSq2, canonicalRadianLift]
    have ha : radianRep qp.1 ≤ 2 * 3.15 := by linarith [h1.2]
    have hb : radianRep qp.2 ≤ 2 * 3.15 := by linarith [h2.2]
    nlinarith [h1.1, h2.1]
  calc norm2 (canonicalRadianLift qp) = Real.sqrt (normSq2 (canonicalRadianLift qp)) := rfl
    _ ≤ Real.sqrt 100 := Real.sqrt_le_sqrt hsq
    _ = 10 := by norm_num

/-! ## 2. Continuity of `scheduleSecantTerm` and measurability of `borelSignedSecant` -/

lemma continuous_scheduleVarPast_joint (d : SineSchedule) (i₀ : ℤ) (V₀ : ℝ × ℝ) (a : ℝ) (k : ℕ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => scheduleVarPast p.1 d i₀ p.2 V₀ a k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hzj := continuous_scheduleLiftPast_joint d i₀ (k + 1)
    have hq := continuous_fst.comp hzj
    have hc : Continuous (fun _ : ℝ × (ℝ × ℝ) => d.entry (i₀ + Int.negSucc k).natAbs) :=
      continuous_const
    have hb1 : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        a * p.1 * d.entry (i₀ + Int.negSucc k).natAbs * Real.sin (scheduleLiftPast p.1 d i₀ (k + 1) p.2).1) :=
      ((continuous_const.mul continuous_fst).mul hc).mul (Real.continuous_sin.comp hq)
    have hu1 := (continuous_fst.comp ih).sub hb1
    have hu2 := continuous_snd.comp ih
    have htr : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        2 + p.1 * d.entry (i₀ + Int.negSucc k).natAbs * Real.cos (scheduleLiftPast p.1 d i₀ (k + 1) p.2).1) :=
      continuous_const.add ((continuous_fst.mul hc).mul (Real.continuous_cos.comp hq))
    refine (hu2.prodMk (hu1.neg.add (htr.mul hu2))).congr fun p => ?_
    dsimp only [scheduleVarPast]
    have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
    rw [hneg, scheduleLiftDeriv_inv_eq_sl2Inv]
    simp [sl2Inv, scheduleLiftDeriv, matApp, scheduleTwoSidedOrb]

lemma measurable_borelSignedSecant {α : Type*} [MeasurableSpace α]
    {fA : α → ℝ} {fz fe : α → ℝ × ℝ}
    (hA : Measurable fA) (hz : Measurable fz) (he : Measurable fe)
    (d : SineSchedule) (i₀ : ℤ) (V₀ : ℝ × ℝ) (a : ℝ) :
    Measurable (fun x => borelSignedSecant (fA x) d i₀ (fz x) (fe x) V₀ a) := by
  refine measurable_limUnder_complete fun M => ?_
  refine Finset.measurable_sum (Finset.range M) fun k _ => ?_
  have hcont : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
      scheduleSecantTerm p.1 d i₀ p.2.1 p.2.2 V₀ a k) := by
    let pz : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (p.1, p.2.1)
    have hpz : Continuous pz := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hzj := (continuous_scheduleLiftPast_joint d i₀ (k + 1)).comp hpz
    have hq := continuous_fst.comp hzj
    have hej := continuous_scheduleVecPast_joint d i₀ (k + 1)
    have hej_n := continuous_scheduleVecPast_joint d i₀ k
    have hVj := (continuous_scheduleVarPast_joint d i₀ V₀ a (k + 1)).comp hpz
    have hc : Continuous (fun _ : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => d.entry (i₀ + Int.negSucc k).natAbs) :=
      continuous_const
    have hd2_1 : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        -(p.1 * d.entry (i₀ + Int.negSucc k).natAbs *
          Real.sin (scheduleLiftPast p.1 d i₀ (k + 1) p.2.1).1 *
          (scheduleVarPast p.1 d i₀ p.2.1 V₀ a (k + 1)).1 *
          (scheduleVecPast p.1 d i₀ p.2.1 p.2.2 (k + 1)).1)) :=
      (((((continuous_fst.mul hc).mul (Real.continuous_sin.comp hq)).mul
        (continuous_fst.comp hVj)).mul (continuous_fst.comp hej))).neg
    have hdA_1 : Continuous (fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        a * p.1 * d.entry (i₀ + Int.negSucc k).natAbs *
          Real.cos (scheduleLiftPast p.1 d i₀ (k + 1) p.2.1).1 *
          (scheduleVecPast p.1 d i₀ p.2.1 p.2.2 (k + 1)).1) :=
      ((((continuous_const.mul continuous_fst).mul hc).mul (Real.continuous_cos.comp hq)).mul
        (continuous_fst.comp hej))
    refine ((continuous_snd.comp hej_n).neg.mul (hd2_1.add hdA_1)).congr fun p => ?_
    have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
    dsimp only [scheduleSecantTerm, scheduleLiftDeriv2, det2]
    rw [hneg]; simp [scheduleTwoSidedOrb]
  exact hcont.measurable.comp (hA.prodMk (hz.prodMk he))

/-! ## 3. Marked chart system definitions & measurability -/

section MarkedChartDefs

variable (γ R : ℝ) (D_24 : Set ℝ)
variable (frameFamily : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
variable (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
variable (hB_det : ∀ (k : ℕ) (A : ℝ), 0 < A → (frameFamily k A).det ≠ 0)

/-- Good marks on `MarkCode = ℕ × CrossingCode`: positive allowed scale `A ∉ D_24`, valid phase
for `markSched γ isAlt`, frame determinant matching `markMul`, expanding vector matching
`borelExpandingE`, and `BorelGoodCurve` holding in frame `frameFamily fIdx A`. -/
def markGoodMark : Set MarkCode :=
  { u : MarkCode |
    0 < markA u ∧ markA u ∉ D_24 ∧
    ∃ hph : markPhase u < (markSched γ (markIsAlt u)).period,
      (frameFamily (markFIdx u) (markA u)).det = markMul u ∧
      markE u = borelExpandingE (frameFamily (markFIdx u) (markA u)) (markA u)
        (markSched γ (markIsAlt u)) (⟨markPhase u, hph⟩, markQP u) (markY u) ∧
      BorelGoodCurve (frameFamily (markFIdx u) (markA u)) (markA u)
        (markSched γ (markIsAlt u)) (⟨markPhase u, hph⟩, markQP u) (markY u) }

/-- Good evaluation pairs `(u, x) ∈ MarkCode × ℝ`: `u ∈ markGoodMark` and the point `Γ_0(x)` is
schedule-regular with `(B_u.det * det2 e_x y_x = 1)`. -/
def markGoodEval : Set (MarkCode × ℝ) :=
  { p : MarkCode × ℝ |
    p.1 ∈ markGoodMark γ D_24 frameFamily ∧
    ∃ hph : markPhase p.1 < (markSched γ (markIsAlt p.1)).period,
      let d := markSched γ (markIsAlt p.1)
      let B := frameFamily (markFIdx p.1) (markA p.1)
      let i₀ : Fin d.period := ⟨markPhase p.1, hph⟩
      let z₀ := canonicalRadianLift (markQP p.1)
      let e_x := borelCurveE B (markA p.1) d i₀ z₀ (markY p.1) p.2
      let y_x := borelGammaDeriv (markA p.1) d i₀.val z₀ (markY p.1) 0 p.2
      B.det * det2 e_x y_x = 1 ∧
      ∃ χ_x : ℝ, IsScheduleRegular (markA p.1) d
        (i₀, radianLiftProj (borelGamma (markA p.1) d i₀.val z₀ (markY p.1) 0 p.2)) e_x y_x χ_x }

/-- Composite chart index pairing `(isAlt, phase, fIdx, R23.chartIdxOf)`. -/
noncomputable def markChartIdx (u : MarkCode) : ℕ :=
  let d := markSched γ (markIsAlt u)
  if hph : markPhase u < d.period then
    let i₀ : Fin d.period := ⟨markPhase u, hph⟩
    let cIdx := chartIdxOf d R (hB_ana (markFIdx u)) (hB_det (markFIdx u))
      (markA u, i₀, canonicalRadianLift (markQP u), markE u, markY u)
    Nat.pair (Nat.pair (if markIsAlt u then 1 else 0) (markPhase u)) (Nat.pair (markFIdx u) cIdx)
  else 0

/-- Decode `(isAlt, fIdx, cIdx)` from a composite chart index `k`. -/
def decodeChartIsAlt (k : ℕ) : Bool := decide ((Nat.unpair (Nat.unpair k).1).1 = 1)
def decodeChartFIdx (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).2).1
def decodeChartCIdx (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).2).2

/-- Complex box radius `r_chart k > 0`. -/
noncomputable def markRChart (k : ℕ) : ℝ :=
  chartBoxRad (markSched γ (decodeChartIsAlt k)) R
    (hB_ana (decodeChartFIdx k)) (hB_det (decodeChartFIdx k)) (decodeChartCIdx k)

/-- Complex box bound & Lipschitz constant `L_chart k := 7 * chartBoxLip ...`. -/
noncomputable def markLChart (k : ℕ) : ℝ :=
  7 * chartBoxLip (markSched γ (decodeChartIsAlt k)) R
    (hB_ana (decodeChartFIdx k)) (hB_det (decodeChartFIdx k)) (decodeChartCIdx k)

/-- Frame determinant Lipschitz constant on chart `k` (for `R26SamplingBridge`). -/
noncomputable def markFrameDetLip (k : ℕ) : ℝ :=
  match decodeChartCIdx k with
  | 0 => 1
  | idx + 1 =>
    let code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
    binKBOf (hB_ana (decodeChartFIdx k)) (hB_det (decodeChartFIdx k)) code.1

/-- 7-component Borel real jet `(A, z₀.1, z₀.2, Y.1, Y.2, Γ''(0).1, Γ''(0).2)`. -/
noncomputable def markJet (u : MarkCode) : Fin 7 → ℝ :=
  let d := markSched γ (markIsAlt u)
  let z₀ := canonicalRadianLift (markQP u)
  let q₂ := if markPhase u < d.period then
    borelGammaDeriv2 (markA u) d (markPhase u : ℤ) z₀ (markY u) else (0, 0)
  ![markA u, z₀.1, z₀.2, (markY u).1, (markY u).2, q₂.1, q₂.2]

/-- Borel expanding coefficient `c_coeff u x`. -/
noncomputable def markCCoeff (u : MarkCode) (x : ℝ) : ℝ :=
  let d := markSched γ (markIsAlt u)
  if hph : markPhase u < d.period then
    borelCurveCoeffC (safeBFam (frameFamily (markFIdx u)) (markA u))
      (markA u) d ⟨markPhase u, hph⟩ (canonicalRadianLift (markQP u)) (markY u) x
  else 0

/-- Borel past regularity cutoff `m_cut u x`. -/
noncomputable def markMCut (u : MarkCode) (x : ℝ) : ℕ :=
  let d := markSched γ (markIsAlt u)
  if hph : markPhase u < d.period then
    mCutOf d R (hB_ana (markFIdx u)) (hB_det (markFIdx u))
      ((markA u, ⟨markPhase u, hph⟩, canonicalRadianLift (markQP u), markE u, markY u), x)
  else 0

/-- Past Lipschitz constant `L_past k M := 7 * max (pastLipOf ... k M) 0`. -/
noncomputable def markLPast (k M : ℕ) : ℝ :=
  7 * max (pastLipOf (markSched γ (decodeChartIsAlt k)) R
    (hB_ana (decodeChartFIdx k)) (hB_det (decodeChartFIdx k)) (decodeChartCIdx k) M) 0

/-- Signed secant linear functional `W_form u x : (ℝ × ℝ) × ℝ →ₗ[ℝ] ℝ` built from the 3 basis
values of `borelSignedSecant`. -/
noncomputable def markWBasis (u : MarkCode) (x : ℝ) (V₀ : ℝ × ℝ) (a : ℝ) : ℝ :=
  let d := markSched γ (markIsAlt u)
  if hph : markPhase u < d.period then
    let i₀ : Fin d.period := ⟨markPhase u, hph⟩
    let z₀ := canonicalRadianLift (markQP u)
    let B := safeBFam (frameFamily (markFIdx u)) (markA u)
    borelSignedSecant (markA u) d i₀.val
      (borelGamma (markA u) d i₀.val z₀ (markY u) 0 x)
      (borelCurveE B (markA u) d i₀ z₀ (markY u) x) V₀ a
  else 0

noncomputable def markWForm (u : MarkCode) (x : ℝ) : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun va := va.1.1 * markWBasis γ frameFamily u x (1, 0) 0 +
    va.1.2 * markWBasis γ frameFamily u x (0, 1) 0 +
    va.2 * markWBasis γ frameFamily u x (0, 0) 1
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- Complex holomorphic extension `Φ_C u w` defined via `curvePhiC` on `GoodMark × openComplexBox`
and `0` elsewhere. -/
noncomputable def markPhiC (u : MarkCode) (w : ℂ) : Fin 5 → ℂ := by
  classical
  exact if hu : u ∈ markGoodMark γ D_24 frameFamily then
    if _hw : w ∈ openComplexBox R (markRChart γ R frameFamily hB_ana hB_det
        (markChartIdx γ R frameFamily hB_ana hB_det u)) then
      let hA := hu.1
      let hph := hu.2.2.choose
      let hgood := hu.2.2.choose_spec.2.2
      let hE_eq := hu.2.2.choose_spec.2.1
      let hreg0 := hgood.1.2.choose_spec
      let hbr0 := hgood.1.1
      let d := markSched γ (markIsAlt u)
      let i₀ : Fin d.period := ⟨markPhase u, hph⟩
      let z₀ := canonicalRadianLift (markQP u)
      let χ₀ : ℝ := hgood.1.2.choose
      have hreg : IsScheduleRegular (markA u) d (i₀, radianLiftProj z₀) (markE u) (markY u) χ₀ := by
        rw [radianLiftProj_canonicalRadianLift]
        exact (congrArg (fun e => IsScheduleRegular (markA u) d (i₀, markQP u) e (markY u) χ₀)
          hE_eq).mpr hreg0
      have hbr : (frameFamily (markFIdx u) (markA u)).det * det2 (markE u) (markY u) = 1 :=
        (congrArg (fun e => (frameFamily (markFIdx u) (markA u)).det * det2 e (markY u) = 1)
          hE_eq).mpr hbr0
      let D := SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA (hB_det (markFIdx u) (markA u) hA)
        (z := (i₀, radianLiftProj z₀)) rfl hreg hbr
      curvePhiC (frameFamily (markFIdx u) (markA u)) D w
    else 0
  else 0

/-! ### Measurability of all defined objects -/

lemma measurableSet_markGoodMark
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (hD24 : D_24.Countable) :
    MeasurableSet (markGoodMark γ D_24 frameFamily) := by
  refine measurableSet_of_mark_fiber fun fIdx isAlt ph => ?_
  set d := markSched γ isAlt
  by_cases hph : ph < d.period
  · set i₀ : Fin d.period := ⟨ph, hph⟩
    let fB : MarkCode → Matrix (Fin 2) (Fin 2) ℝ := fun u => safeBFam (frameFamily fIdx) (markA u)
    have hfB : ∀ a b : Fin 2, Measurable (fun u => fB u a b) :=
      fun a b => (measurable_safeBFam_entry (hB_ana fIdx) a b).comp measurable_markA
    have hfB_det : Measurable (fun u => (fB u).det) := by
      have hrew : (fun u => (fB u).det) = (fun u => fB u 0 0 * fB u 1 1 - fB u 0 1 * fB u 1 0) :=
        funext fun u => Matrix.det_fin_two (fB u)
      rw [hrew]; exact ((hfB 0 0).mul (hfB 1 1)).sub ((hfB 0 1).mul (hfB 1 0))
    refine ⟨{ u : MarkCode | 0 < markA u ∧ markA u ∉ D_24 ∧
        (fB u).det = markMul u ∧
        markE u = borelExpandingE (fB u) (markA u) d (i₀, markQP u) (markY u) ∧
        BorelGoodCurve (fB u) (markA u) d (i₀, markQP u) (markY u) }, ?_, ?_⟩
    · refine (measurableSet_lt measurable_const measurable_markA).inter
        ((measurable_markA hD24.measurableSet.compl).inter
          ((measurableSet_eq_fun hfB_det measurable_markMul).inter
            ((measurableSet_eq_fun measurable_markE
              (measurable_borelExpandingE hfB measurable_markA
                (measurable_const.prodMk measurable_markQP) measurable_markY)).inter
              (measurableSet_borelGoodCurve_sheet i₀ hfB measurable_markA measurable_markQP
                measurable_markY))))
    · rintro ⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩ hf1 hf2 hf3
      dsimp only [markFIdx, markIsAlt, markPhase] at hf1 hf2 hf3
      subst hf1; subst hf2; subst hf3
      change (0 < A' ∧ A' ∉ D_24 ∧ ∃ h : ph' < d.period,
          (frameFamily fIdx' A').det = a' ∧
          E' = borelExpandingE (frameFamily fIdx' A') A' d (⟨ph', h⟩, qp') Y' ∧
          BorelGoodCurve (frameFamily fIdx' A') A' d (⟨ph', h⟩, qp') Y') ↔
        (0 < A' ∧ A' ∉ D_24 ∧ (safeBFam (frameFamily fIdx') A').det = a' ∧
          E' = borelExpandingE (safeBFam (frameFamily fIdx') A') A' d (i₀, qp') Y' ∧
          BorelGoodCurve (safeBFam (frameFamily fIdx') A') A' d (i₀, qp') Y')
      constructor
      · rintro ⟨hA, hD, _, hm, hE, hG⟩
        have hsf : safeBFam (frameFamily fIdx') A' = frameFamily fIdx' A' := by
          dsimp [safeBFam]; simp [hA]
        rw [hsf]; exact ⟨hA, hD, hm, hE, hG⟩
      · rintro ⟨hA, hD, hm, hE, hG⟩
        have hsf : safeBFam (frameFamily fIdx') A' = frameFamily fIdx' A' := by
          dsimp [safeBFam]; simp [hA]
        rw [hsf] at hm hE hG
        exact ⟨hA, hD, hph, hm, hE, hG⟩
  · refine ⟨∅, MeasurableSet.empty, ?_⟩
    rintro ⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩ hf1 hf2 hf3
    dsimp only [markFIdx, markIsAlt, markPhase] at hf1 hf2 hf3
    subst hf1; subst hf2; subst hf3
    simp only [markGoodMark, markPhase, markIsAlt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, _, h, _⟩; exact hph h

lemma measurableSet_markGoodEval
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (hD24 : D_24.Countable) :
    MeasurableSet (markGoodEval γ D_24 frameFamily) := by
  refine measurableSet_of_mark_fiber_prod fun fIdx isAlt ph => ?_
  set d := markSched γ isAlt
  by_cases hph : ph < d.period
  · set i₀ : Fin d.period := ⟨ph, hph⟩
    let fB : MarkCode × ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun p => safeBFam (frameFamily fIdx) (markA p.1)
    have hfB : ∀ a b : Fin 2, Measurable (fun p : MarkCode × ℝ => fB p a b) :=
      fun a b => (measurable_safeBFam_entry (hB_ana fIdx) a b).comp (measurable_markA.comp measurable_fst)
    have hfB_det : Measurable (fun p : MarkCode × ℝ => (fB p).det) := by
      have hrew : (fun p : MarkCode × ℝ => (fB p).det) =
          (fun p => fB p 0 0 * fB p 1 1 - fB p 0 1 * fB p 1 0) :=
        funext fun p => Matrix.det_fin_two (fB p)
      rw [hrew]; exact ((hfB 0 0).mul (hfB 1 1)).sub ((hfB 0 1).mul (hfB 1 0))
    have hA_p : Measurable (fun p : MarkCode × ℝ => markA p.1) := measurable_markA.comp measurable_fst
    have hz0_p : Measurable (fun p : MarkCode × ℝ => canonicalRadianLift (markQP p.1)) :=
      measurable_canonicalRadianLift.comp (measurable_markQP.comp measurable_fst)
    have hY_p : Measurable (fun p : MarkCode × ℝ => markY p.1) := measurable_markY.comp measurable_fst
    have hΓ_p := measurable_borelGamma hA_p hz0_p hY_p measurable_snd d i₀.val 0
    have hy_p := measurable_borelGammaDeriv hA_p hz0_p hY_p measurable_snd d i₀.val 0
    have he_p := measurable_borelCurveE hfB hA_p hz0_p hY_p measurable_snd i₀
    have hzc_p : Measurable (fun p : MarkCode × ℝ =>
        (i₀, radianLiftProj (borelGamma (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1))
          (markY p.1) 0 p.2))) :=
      measurable_const.prodMk (measurable_radianLiftProj.comp hΓ_p)
    refine ⟨{ p : MarkCode × ℝ | p.1 ∈ markGoodMark γ D_24 frameFamily ∧
        (fB p).det * det2 (borelCurveE (fB p) (markA p.1) d i₀ (canonicalRadianLift (markQP p.1))
          (markY p.1) p.2)
          (borelGammaDeriv (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2) = 1 ∧
        ∃ χ_x : ℝ, IsScheduleRegular (markA p.1) d
          (i₀, radianLiftProj (borelGamma (markA p.1) d i₀.val
            (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2))
          (borelCurveE (fB p) (markA p.1) d i₀ (canonicalRadianLift (markQP p.1)) (markY p.1) p.2)
          (borelGammaDeriv (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2)
          χ_x }, ?_, ?_⟩
    · exact (measurable_fst (measurableSet_markGoodMark γ D_24 frameFamily hB_ana hD24)).inter
        ((measurableSet_eq_fun (hfB_det.mul ((he_p.fst.mul hy_p.snd).sub (he_p.snd.mul hy_p.fst)))
          measurable_const).inter
          (measurableSet_exists_isScheduleRegular hA_p hzc_p he_p hy_p))
    · rintro ⟨⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩, x⟩ hf1 hf2 hf3
      dsimp only [markFIdx, markIsAlt, markPhase] at hf1 hf2 hf3
      subst hf1; subst hf2; subst hf3
      let u : MarkCode := (fIdx', isAlt', A', a', ph', qp', E', Y')
      change (u ∈ markGoodMark γ D_24 frameFamily ∧
          ∃ h : ph' < d.period,
            (frameFamily fIdx' A').det * det2
              (borelCurveE (frameFamily fIdx' A') A' d ⟨ph', h⟩ (canonicalRadianLift qp') Y' x)
              (borelGammaDeriv A' d ph' (canonicalRadianLift qp') Y' 0 x) = 1 ∧
            ∃ χ_x : ℝ, IsScheduleRegular A' d
              (⟨ph', h⟩, radianLiftProj (borelGamma A' d ph' (canonicalRadianLift qp') Y' 0 x))
              (borelCurveE (frameFamily fIdx' A') A' d ⟨ph', h⟩ (canonicalRadianLift qp') Y' x)
              (borelGammaDeriv A' d ph' (canonicalRadianLift qp') Y' 0 x) χ_x) ↔
        (u ∈ markGoodMark γ D_24 frameFamily ∧
          (safeBFam (frameFamily fIdx') A').det * det2
            (borelCurveE (safeBFam (frameFamily fIdx') A') A' d i₀ (canonicalRadianLift qp') Y' x)
            (borelGammaDeriv A' d i₀.val (canonicalRadianLift qp') Y' 0 x) = 1 ∧
          ∃ χ_x : ℝ, IsScheduleRegular A' d
            (i₀, radianLiftProj (borelGamma A' d i₀.val (canonicalRadianLift qp') Y' 0 x))
            (borelCurveE (safeBFam (frameFamily fIdx') A') A' d i₀ (canonicalRadianLift qp') Y' x)
            (borelGammaDeriv A' d i₀.val (canonicalRadianLift qp') Y' 0 x) χ_x)
      constructor
      · rintro ⟨hu, _, hbr, hreg⟩
        have hsf : safeBFam (frameFamily fIdx') A' = frameFamily fIdx' A' := by
          dsimp [safeBFam]; split_ifs with h
          · rfl
          · exact (h hu.1).elim
        rw [hsf]; exact ⟨hu, hbr, hreg⟩
      · rintro ⟨hu, hbr, hreg⟩
        have hsf : safeBFam (frameFamily fIdx') A' = frameFamily fIdx' A' := by
          dsimp [safeBFam]; split_ifs with h
          · rfl
          · exact (h hu.1).elim
        rw [hsf] at hbr hreg
        exact ⟨hu, hph, hbr, hreg⟩
  · refine ⟨∅, MeasurableSet.empty, ?_⟩
    rintro ⟨⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩, x⟩ hf1 hf2 hf3
    dsimp only [markFIdx, markIsAlt, markPhase] at hf1 hf2 hf3
    subst hf1; subst hf2; subst hf3
    simp only [markGoodEval, markPhase, markIsAlt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, h, _⟩; exact hph h

lemma measurable_markChartIdx :
    Measurable (markChartIdx γ R frameFamily hB_ana hB_det) := by
  refine measurable_of_mark_fiber fun fIdx isAlt ph => ?_
  set d := markSched γ isAlt
  by_cases hph : ph < d.period
  · set i₀ : Fin d.period := ⟨ph, hph⟩
    let g : MarkCode → ℕ := fun u =>
      Nat.pair (Nat.pair (if isAlt then 1 else 0) ph)
        (Nat.pair fIdx (chartIdxOf d R (hB_ana fIdx) (hB_det fIdx)
          (markA u, i₀, canonicalRadianLift (markQP u), markE u, markY u)))
    refine ⟨g, ?_, ?_⟩
    · have hst : Measurable (fun u : MarkCode =>
          ((markA u, i₀, canonicalRadianLift (markQP u), markE u, markY u) : ChartState d)) :=
        measurable_markA.prodMk ((measurable_const : Measurable fun _ : MarkCode => i₀).prodMk
          ((measurable_canonicalRadianLift.comp measurable_markQP).prodMk
            (measurable_markE.prodMk measurable_markY)))
      have hc := (measurable_chartIdxOf d R (hB_ana fIdx) (hB_det fIdx)).comp hst
      exact (measurable_from_top (f := fun c : ℕ =>
        Nat.pair (Nat.pair (if isAlt then 1 else 0) ph) (Nat.pair fIdx c))).comp hc
    · rintro ⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩ h1 h2 h3
      dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
      subst h1; subst h2; subst h3
      simp only [markChartIdx, g, d, i₀, hph, markFIdx, markIsAlt, markPhase, ↓reduceDIte]
      rfl
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    rintro ⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩ h1 h2 h3
    dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
    subst h1; subst h2; subst h3
    simp [markChartIdx, d, hph, markIsAlt, markPhase]

lemma measurable_markJet : Measurable (markJet γ) := by
  refine measurable_of_mark_fiber fun fIdx isAlt ph => ?_
  set d := markSched γ isAlt
  let g : MarkCode → (Fin 7 → ℝ) := fun u =>
    let z₀ := canonicalRadianLift (markQP u)
    let q₂ := if ph < d.period then borelGammaDeriv2 (markA u) d (ph : ℤ) z₀ (markY u) else (0, 0)
    ![markA u, z₀.1, z₀.2, (markY u).1, (markY u).2, q₂.1, q₂.2]
  refine ⟨g, ?_, ?_⟩
  · have hz0 := measurable_canonicalRadianLift.comp measurable_markQP
    have hq2 : Measurable (fun u : MarkCode =>
        if ph < d.period then borelGammaDeriv2 (markA u) d (ph : ℤ) (canonicalRadianLift (markQP u)) (markY u)
        else (0, 0)) := by
      by_cases h : ph < d.period
      · simp only [h, ↓reduceIte]
        exact measurable_borelGammaDeriv2 measurable_markA hz0 measurable_markY d (ph : ℤ)
      · simp only [h, ↓reduceIte]; exact measurable_const
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_markA
    · exact hz0.fst
    · exact hz0.snd
    · exact measurable_markY.fst
    · exact measurable_markY.snd
    · exact hq2.fst
    · exact hq2.snd
  · rintro ⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩ h1 h2 h3
    dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
    subst h1; subst h2; subst h3
    rfl

lemma measurable_markCCoeff
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0)) :
    Measurable (fun p : MarkCode × ℝ => markCCoeff γ frameFamily p.1 p.2) := by
  refine measurable_of_mark_fiber_prod fun fIdx isAlt ph => ?_
  set d := markSched γ isAlt
  by_cases hph : ph < d.period
  · set i₀ : Fin d.period := ⟨ph, hph⟩
    let fB : MarkCode × ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun p => safeBFam (frameFamily fIdx) (markA p.1)
    have hfB : ∀ a b : Fin 2, Measurable (fun p : MarkCode × ℝ => fB p a b) :=
      fun a b => (measurable_safeBFam_entry (hB_ana fIdx) a b).comp (measurable_markA.comp measurable_fst)
    refine ⟨fun p => borelCurveCoeffC (fB p) (markA p.1) d i₀
      (canonicalRadianLift (markQP p.1)) (markY p.1) p.2,
      measurable_borelCurveCoeffC hfB (measurable_markA.comp measurable_fst)
        (measurable_canonicalRadianLift.comp (measurable_markQP.comp measurable_fst))
        (measurable_markY.comp measurable_fst) measurable_snd i₀, ?_⟩
    rintro ⟨⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩, x⟩ h1 h2 h3
    dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
    subst h1; subst h2; subst h3
    simp [markCCoeff, fB, d, i₀, hph, markFIdx, markIsAlt, markPhase]
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    rintro ⟨⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩, x⟩ h1 h2 h3
    dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
    subst h1; subst h2; subst h3
    simp [markCCoeff, d, hph, markIsAlt, markPhase]

lemma measurable_markMCut :
    Measurable (fun p : MarkCode × ℝ => markMCut γ R frameFamily hB_ana hB_det p.1 p.2) := by
  refine measurable_of_mark_fiber_prod fun fIdx isAlt ph => ?_
  set d := markSched γ isAlt
  by_cases hph : ph < d.period
  · set i₀ : Fin d.period := ⟨ph, hph⟩
    have hst : Measurable (fun p : MarkCode × ℝ =>
        (((markA p.1, i₀, canonicalRadianLift (markQP p.1), markE p.1, markY p.1) : ChartState d), p.2)) :=
      ((measurable_markA.comp measurable_fst).prodMk
        ((measurable_const : Measurable fun _ : MarkCode × ℝ => i₀).prodMk
          ((measurable_canonicalRadianLift.comp (measurable_markQP.comp measurable_fst)).prodMk
            ((measurable_markE.comp measurable_fst).prodMk (measurable_markY.comp measurable_fst))))).prodMk
        measurable_snd
    refine ⟨fun p => mCutOf d R (hB_ana fIdx) (hB_det fIdx)
        ((markA p.1, i₀, canonicalRadianLift (markQP p.1), markE p.1, markY p.1), p.2),
      (measurable_mCutOf d R (hB_ana fIdx) (hB_det fIdx)).comp hst, ?_⟩
    rintro ⟨⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩, x⟩ h1 h2 h3
    dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
    subst h1; subst h2; subst h3
    simp [markMCut, d, i₀, hph, markFIdx, markIsAlt, markPhase]
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    rintro ⟨⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩, x⟩ h1 h2 h3
    dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
    subst h1; subst h2; subst h3
    simp [markMCut, d, hph, markIsAlt, markPhase]

lemma measurable_markWBasis
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (V₀ : ℝ × ℝ) (a : ℝ) :
    Measurable (fun p : MarkCode × ℝ => markWBasis γ frameFamily p.1 p.2 V₀ a) := by
  refine measurable_of_mark_fiber_prod fun fIdx isAlt ph => ?_
  set d := markSched γ isAlt
  by_cases hph : ph < d.period
  · set i₀ : Fin d.period := ⟨ph, hph⟩
    let fB : MarkCode × ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun p => safeBFam (frameFamily fIdx) (markA p.1)
    have hfB : ∀ u v : Fin 2, Measurable (fun p : MarkCode × ℝ => fB p u v) :=
      fun u v => (measurable_safeBFam_entry (hB_ana fIdx) u v).comp (measurable_markA.comp measurable_fst)
    have hA_p : Measurable (fun p : MarkCode × ℝ => markA p.1) := measurable_markA.comp measurable_fst
    have hz0_p : Measurable (fun p : MarkCode × ℝ => canonicalRadianLift (markQP p.1)) :=
      measurable_canonicalRadianLift.comp (measurable_markQP.comp measurable_fst)
    have hY_p : Measurable (fun p : MarkCode × ℝ => markY p.1) := measurable_markY.comp measurable_fst
    have hΓ_p := measurable_borelGamma hA_p hz0_p hY_p measurable_snd d i₀.val 0
    have he_p := measurable_borelCurveE hfB hA_p hz0_p hY_p measurable_snd i₀
    refine ⟨fun p => borelSignedSecant (markA p.1) d i₀.val
        (borelGamma (markA p.1) d i₀.val (canonicalRadianLift (markQP p.1)) (markY p.1) 0 p.2)
        (borelCurveE (fB p) (markA p.1) d i₀ (canonicalRadianLift (markQP p.1)) (markY p.1) p.2) V₀ a,
      measurable_borelSignedSecant hA_p hΓ_p he_p d i₀.val V₀ a, ?_⟩
    rintro ⟨⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩, x⟩ h1 h2 h3
    dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
    subst h1; subst h2; subst h3
    simp [markWBasis, fB, d, i₀, hph, markFIdx, markIsAlt, markPhase]
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    rintro ⟨⟨fIdx', isAlt', A', a', ph', qp', E', Y'⟩, x⟩ h1 h2 h3
    dsimp only [markFIdx, markIsAlt, markPhase] at h1 h2 h3
    subst h1; subst h2; subst h3
    simp [markWBasis, d, hph, markIsAlt, markPhase]

lemma measurable_markWForm
    (hB_ana : ∀ (k : ℕ) (u v : Fin 2), AnalyticOnNhd ℝ (fun A => frameFamily k A u v) (Ioi 0))
    (v : ℝ × ℝ) (a : ℝ) :
    Measurable (fun p : MarkCode × ℝ => markWForm γ frameFamily p.1 p.2 (v, a)) := by
  have h1 := measurable_markWBasis γ frameFamily hB_ana (1, 0) 0
  have h2 := measurable_markWBasis γ frameFamily hB_ana (0, 1) 0
  have h3 := measurable_markWBasis γ frameFamily hB_ana (0, 0) 1
  exact ((measurable_const.mul h1).add (measurable_const.mul h2)).add (measurable_const.mul h3)

end MarkedChartDefs

end SmallParameterStandardMap.R27.Step8
