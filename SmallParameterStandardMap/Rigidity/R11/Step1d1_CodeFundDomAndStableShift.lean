module

public import SmallParameterStandardMap.Rigidity.R11.Step1c1_FundDomAndDateLift
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1d1): Jointly Measurable `CrossingCode` Fundamental Domain & `limMetric`

Builds the jointly measurable `CrossingCode`-level machinery needed to disintegrate `CrossingMatchLaw`
over `(label₁, label₂)`:
1. `limMetric`, `limMetric_eq_of_tendsto`, `measurable_limMetric` (measurable pointwise limit on
   complete second-countable metric spaces via `measurableSet_exists_tendsto`).
2. `codeShiftFwd γ`, `codeShiftBwd γ`, `codeShift γ`, `fundDomCode γ`, `codeToFund γ`,
   `codeHeightShift r`: jointly measurable on `CrossingCode`, exact date-shift invariance on ALL
   `LabeledCrossing γ` (yielding `IsDateInvariantPairSet γ` pullbacks for every measurable set),
   and exact compatibility with `coordToCode L` and `toFundDom L`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Measurable pointwise limit on complete metrizable spaces -/

/-- Pointwise limit along `atTop` in a metric space with default `0` when divergent. -/
def limMetric {E : Type*} [MetricSpace E] [Zero E] (u : ℕ → E) : E :=
  if h : ∃ y : E, Tendsto u atTop (𝓝 y) then Classical.choose h else 0

lemma limMetric_eq_of_tendsto {E : Type*} [MetricSpace E] [Zero E] {u : ℕ → E} {y : E}
    (h : Tendsto u atTop (𝓝 y)) : limMetric u = y := by
  unfold limMetric
  have hex : ∃ z : E, Tendsto u atTop (𝓝 z) := ⟨y, h⟩
  split_ifs
  exact tendsto_nhds_unique (Classical.choose_spec hex) h

lemma measurable_limMetric {α E : Type*} [MeasurableSpace α] [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Zero E]
    {f : ℕ → α → E} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => limMetric (fun n => f n x)) := by
  let S : Set α := { x | ∃ y : E, Tendsto (fun n => f n x) atTop (𝓝 y) }
  have hS : MeasurableSet S := measurableSet_exists_tendsto hf
  let g : ℕ → α → E := fun n x => if x ∈ S then f n x else 0
  have hg : ∀ n, Measurable (g n) := fun n => Measurable.ite hS (hf n) measurable_const
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases hx : x ∈ S
  · have heq : limMetric (fun n => f n x) = Classical.choose hx := by
      unfold limMetric
      split_ifs with h'
      · rfl
      · exact (h' hx).elim
    rw [heq]
    simpa [g, hx] using Classical.choose_spec hx
  · have heq : limMetric (fun n => f n x) = 0 := by
      unfold limMetric
      split_ifs with h'
      · exact (hx h').elim
      · rfl
    rw [heq]
    simp [g, hx]

/-! ### 2. Jointly measurable `CrossingCode` date shift and fundamental domain -/

/-- Schedule determined by boolean tag (`false ↦ constant`, `true ↦ alternating γ`). -/
def codeSchedule (γ : ℝ) (b : Bool) : SineSchedule :=
  if b then .alternating γ else .constant

lemma codeSchedule_eq_of_valid {γ : ℝ} {d : SineSchedule}
    (hv : d = .constant ∨ d = .alternating γ) :
    codeSchedule γ d.isAlternating = d := by
  rcases hv with rfl | rfl <;> rfl

/-- Fixed sentinel code returned by `codeToFund` on non-regular / malformed codes. -/
def sentinelCode : CrossingCode := (false, 0, 0, 0, (0, 0), (0, 0), (0, 0))

/-- Extract `(Fin (codeSchedule γ c.1).period × RadianTorus)` from `c : CrossingCode`. -/
def codePoint (γ : ℝ) (c : CrossingCode) : Fin (codeSchedule γ c.1).period × RadianTorus :=
  (⟨c.2.2.2.1 % (codeSchedule γ c.1).period, Nat.mod_lt _ (codeSchedule γ c.1).period_pos⟩,
    c.2.2.2.2.1)

/-- One-step forward date shift on `CrossingCode`. -/
def codeShiftFwd (γ : ℝ) (c : CrossingCode) : CrossingCode :=
  let d := codeSchedule γ c.1
  let A := c.2.1
  let z := codePoint γ c
  let z' := scheduleMap A d z
  let M := scheduleDerivMat A d z
  (c.1, A, c.2.2.1, z'.1.val, z'.2, matApp M c.2.2.2.2.2.1, matApp M c.2.2.2.2.2.2)

/-- One-step backward date shift on `CrossingCode`. -/
def codeShiftBwd (γ : ℝ) (c : CrossingCode) : CrossingCode :=
  let d := codeSchedule γ c.1
  let A := c.2.1
  let z := codePoint γ c
  let z' := scheduleInvMap A d z
  let M := scheduleInvDerivMat A d z
  (c.1, A, c.2.2.1, z'.1.val, z'.2, matApp M c.2.2.2.2.2.1, matApp M c.2.2.2.2.2.2)

/-- Integer date shift on `CrossingCode`. -/
def codeShift (γ : ℝ) : ℤ → CrossingCode → CrossingCode
  | Int.ofNat m, c => (codeShiftFwd γ)^[m] c
  | Int.negSucc m, c => (codeShiftBwd γ)^[m + 1] c

/-- Height shift `Φ_r` on `CrossingCode`. -/
def codeHeightShift (r : ℝ) (c : CrossingCode) : CrossingCode :=
  (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1,
    Real.exp (-r) • c.2.2.2.2.2.1, Real.exp r • c.2.2.2.2.2.2)

/-- Fundamental domain predicate on `CrossingCode`: last date with `norm2 E < 1`. -/
def fundDomCode (γ : ℝ) : Set CrossingCode :=
  { c | norm2 c.2.2.2.2.2.1 < 1 ∧ ∀ k : ℕ, 1 ≤ norm2 ((codeShiftFwd γ)^[k + 1] c).2.2.2.2.2.1 }

/-- Canonical date-invariant projection of `CrossingCode` into `fundDomCode γ` (or `sentinelCode`). -/
def codeToFund (γ : ℝ) (c : CrossingCode) : CrossingCode :=
  if h : ∃! n : ℤ, codeShift γ n c ∈ fundDomCode γ
  then codeShift γ (Classical.choose h.exists) c
  else sentinelCode

private lemma measurable_bool_split {β : Type*} [MeasurableSpace β]
    {f : CrossingCode → β}
    (hf0 : Measurable (fun c : CrossingCode => f (false, c.2)))
    (hf1 : Measurable (fun c : CrossingCode => f (true, c.2))) :
    Measurable f := by
  intro S hS
  have heq : f ⁻¹' S = ({ c : CrossingCode | c.1 = false } ∩ (fun c => f (false, c.2)) ⁻¹' S) ∪
      ({ c : CrossingCode | c.1 = true } ∩ (fun c => f (true, c.2)) ⁻¹' S) := by
    ext ⟨b, r⟩; cases b <;> simp
  rw [heq]
  exact ((measurable_fst (measurableSet_singleton false)).inter (hf0 hS)).union
    ((measurable_fst (measurableSet_singleton true)).inter (hf1 hS))

private lemma measurable_scheduleMap_joint (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleMap p.1 d p.2) := by
  have hi : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      (⟨(p.2.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
    (measurable_of_countable (fun k : Fin d.period =>
      (⟨(k.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp
      (measurable_fst.comp measurable_snd)
  have hsin_c : Continuous sineRad := Real.continuous_sin.quotient_liftOn' _
  have hsin : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => sineRad p.2.2.1) :=
    hsin_c.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hent : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
    (measurable_of_countable (fun k : Fin d.period => d.entry k.val)).comp (measurable_fst.comp measurable_snd)
  have hq : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => p.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hp : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hq' : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      p.2.2.1 + p.2.2.1 - p.2.2.2 + ((p.1 * d.entry p.2.1.val * sineRad p.2.2.1 : ℝ) : RadianCircle)) :=
    ((hq.add hq).sub hp).add ((QuotientAddGroup.continuous_mk.measurable).comp
      ((measurable_fst.mul hent).mul hsin))
  exact hi.prodMk (hq'.prodMk hq)

private lemma measurable_scheduleInvMap_joint (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvMap p.1 d p.2) := by
  have hrev : Measurable (scheduleRev d) :=
    ((measurable_of_countable (fun k : Fin d.period =>
      (⟨(k.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  exact hrev.comp ((measurable_scheduleMap_joint d).comp (measurable_fst.prodMk (hrev.comp measurable_snd)))

private lemma measurable_scheduleDerivMat_joint (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleDerivMat p.1 d p.2) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · have hcos_c : Continuous cosRad := Real.continuous_cos.quotient_liftOn' _
    have hcos : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => cosRad p.2.2.1) :=
      hcos_c.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hent : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
      (measurable_of_countable (fun k : Fin d.period => d.entry k.val)).comp (measurable_fst.comp measurable_snd)
    exact measurable_const.add ((measurable_fst.mul hent).mul hcos)
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

private lemma measurable_scheduleInvDerivMat_joint (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvDerivMat p.1 d p.2) := by
  have hM : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      scheduleDerivMat p.1 d (scheduleInvMap p.1 d p.2)) :=
    (measurable_scheduleDerivMat_joint d).comp (measurable_fst.prodMk (measurable_scheduleInvMap_joint d))
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have hent : ∀ p : ℝ × (Fin d.period × RadianTorus),
      scheduleInvDerivMat p.1 d p.2 i j = (scheduleDerivMat p.1 d (scheduleInvMap p.1 d p.2)).adjugate i j := fun p => by
    unfold scheduleInvDerivMat
    rw [Matrix.inv_def, scheduleDerivMat_det, Ring.inverse_one, one_smul]
  simp_rw [hent]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  · exact (measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)
  · exact ((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).neg
  · exact ((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).neg
  · exact (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)

private lemma measurable_matApp_joint {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {v : α → ℝ × ℝ}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun x => matApp (M x) (v x)) :=
  ((((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)).mul hv.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).mul hv.snd)).prodMk
  ((((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).mul hv.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)).mul hv.snd))

lemma measurable_codeShiftFwd (γ : ℝ) : Measurable (codeShiftFwd γ) := by
  have hfixed : ∀ b : Bool, Measurable (fun c : CrossingCode => codeShiftFwd γ (b, c.2)) := fun b => by
    unfold codeShiftFwd codePoint; dsimp only
    set d := codeSchedule γ b
    have hA : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp measurable_snd
    have ha : Measurable (fun c : CrossingCode => c.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hz : Measurable (fun c : CrossingCode =>
        ((⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period), c.2.2.2.2.1)) := by
      have hi : Measurable (fun c : CrossingCode =>
          (⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
        (measurable_of_countable (fun k : ℕ =>
          (⟨k % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have htor : Measurable (fun c : CrossingCode => c.2.2.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      exact hi.prodMk htor
    have hz' := (measurable_scheduleMap_joint d).comp (hA.prodMk hz)
    have hM := (measurable_scheduleDerivMat_joint d).comp (hA.prodMk hz)
    have hE : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hY : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    exact measurable_const.prodMk (hA.prodMk (ha.prodMk
      (((measurable_of_countable Fin.val).comp hz'.fst).prodMk (hz'.snd.prodMk
        ((measurable_matApp_joint hM hE).prodMk (measurable_matApp_joint hM hY))))))
  exact measurable_bool_split (hfixed false) (hfixed true)

lemma measurable_codeShiftBwd (γ : ℝ) : Measurable (codeShiftBwd γ) := by
  have hfixed : ∀ b : Bool, Measurable (fun c : CrossingCode => codeShiftBwd γ (b, c.2)) := fun b => by
    unfold codeShiftBwd codePoint; dsimp only
    set d := codeSchedule γ b
    have hA : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp measurable_snd
    have ha : Measurable (fun c : CrossingCode => c.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hz : Measurable (fun c : CrossingCode =>
        ((⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period), c.2.2.2.2.1)) := by
      have hi : Measurable (fun c : CrossingCode =>
          (⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
        (measurable_of_countable (fun k : ℕ =>
          (⟨k % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have htor : Measurable (fun c : CrossingCode => c.2.2.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      exact hi.prodMk htor
    have hz' := (measurable_scheduleInvMap_joint d).comp (hA.prodMk hz)
    have hM := (measurable_scheduleInvDerivMat_joint d).comp (hA.prodMk hz)
    have hE : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hY : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    exact measurable_const.prodMk (hA.prodMk (ha.prodMk
      (((measurable_of_countable Fin.val).comp hz'.fst).prodMk (hz'.snd.prodMk
        ((measurable_matApp_joint hM hE).prodMk (measurable_matApp_joint hM hY))))))
  exact measurable_bool_split (hfixed false) (hfixed true)

lemma measurable_codeShift (γ : ℝ) (n : ℤ) : Measurable (codeShift γ n) := by
  cases n with
  | ofNat m => exact (measurable_codeShiftFwd γ).iterate m
  | negSucc m => exact (measurable_codeShiftBwd γ).iterate (m + 1)

lemma measurable_codeHeightShift (r : ℝ) : Measurable (codeHeightShift r) := by
  have hE : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hY : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
    (((measurable_const (a := Real.exp (-r))).smul hE).prodMk ((measurable_const (a := Real.exp r)).smul hY))))))

lemma measurableSet_fundDomCode (γ : ℝ) : MeasurableSet (fundDomCode γ) := by
  have hnorm_m : Measurable norm2 :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hE : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have heq : fundDomCode γ =
      ((fun c : CrossingCode => norm2 c.2.2.2.2.2.1) ⁻¹' Iio 1) ∩
      (⋂ k : ℕ, (fun c : CrossingCode => norm2 ((codeShiftFwd γ)^[k + 1] c).2.2.2.2.2.1) ⁻¹' Ici 1) := by
    ext c; simp [fundDomCode]
  rw [heq]
  exact ((hnorm_m.comp hE) measurableSet_Iio).inter
    (MeasurableSet.iInter fun k => (hnorm_m.comp (hE.comp ((measurable_codeShiftFwd γ).iterate (k + 1)))) measurableSet_Ici)

lemma measurable_codeToFund (γ : ℝ) : Measurable (codeToFund γ) := by
  let U : ℤ → Set CrossingCode := fun n =>
    (codeShift γ n ⁻¹' fundDomCode γ) ∩ ⋂ m : ℤ, if m = n then univ else (codeShift γ m ⁻¹' fundDomCode γ)ᶜ
  have hU_m : ∀ n : ℤ, MeasurableSet (U n) := fun n =>
    (measurable_codeShift γ n (measurableSet_fundDomCode γ)).inter
      (MeasurableSet.iInter fun m => by
        by_cases hmn : m = n
        · simp [hmn]
        · simp only [hmn, ↓reduceIte]; exact (measurable_codeShift γ m (measurableSet_fundDomCode γ)).compl)
  have hU_iff : ∀ (n : ℤ) (c : CrossingCode),
      c ∈ U n ↔ (codeShift γ n c ∈ fundDomCode γ ∧ ∀ m : ℤ, codeShift γ m c ∈ fundDomCode γ → m = n) := fun n c => by
    simp only [U, mem_inter_iff, mem_preimage, mem_iInter]
    refine and_congr_right fun _ => ⟨fun h m hm => ?_, fun h m => ?_⟩
    · by_contra hne
      have := h m; simp only [hne, ↓reduceIte, mem_compl_iff, mem_preimage] at this
      exact this hm
    · by_cases hmn : m = n
      · simp [hmn]
      · simp only [hmn, ↓reduceIte, mem_compl_iff, mem_preimage]; exact fun hm => hmn (h m hm)
  intro S hS
  have heq : codeToFund γ ⁻¹' S =
      (⋃ n : ℤ, U n ∩ (codeShift γ n ⁻¹' S)) ∪
      ((⋃ n : ℤ, U n)ᶜ ∩ if sentinelCode ∈ S then univ else ∅) := by
    ext c; simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    by_cases huniq : ∃! n : ℤ, codeShift γ n c ∈ fundDomCode γ
    · obtain ⟨n₀, hn₀, huniq₀⟩ := huniq
      have hcU : c ∈ U n₀ := (hU_iff n₀ c).mpr ⟨hn₀, huniq₀⟩
      have hval : codeToFund γ c = codeShift γ n₀ c := by
        unfold codeToFund; split_ifs with h'
        · rw [huniq₀ _ (Classical.choose_spec h'.exists)]
        · exact (h' ⟨n₀, hn₀, huniq₀⟩).elim
      rw [hval]
      constructor
      · intro h; exact Or.inl ⟨n₀, hcU, h⟩
      · rintro (⟨n, hUn, hS_n⟩ | ⟨hno, _⟩)
        · have heq_n : n = n₀ := huniq₀ n ((hU_iff n c).mp hUn).1
          rwa [← heq_n]
        · exact (hno ⟨n₀, hcU⟩).elim
    · have hval : codeToFund γ c = sentinelCode := by
        unfold codeToFund; split_ifs; rfl
      rw [hval]
      have hnoU : ¬ ∃ n : ℤ, c ∈ U n := fun ⟨n, hUn⟩ => huniq ⟨n, (hU_iff n c).mp hUn⟩
      constructor
      · intro h; right; exact ⟨hnoU, by simp [h]⟩
      · rintro (⟨n, hUn, _⟩ | ⟨_, hsent⟩)
        · exact (hnoU ⟨n, hUn⟩).elim
        · by_cases hs : sentinelCode ∈ S; exact hs; simp [hs] at hsent
  rw [heq]
  refine (MeasurableSet.iUnion fun n => (hU_m n).inter (measurable_codeShift γ n hS)).union ?_
  refine (MeasurableSet.iUnion hU_m).compl.inter ?_
  split_ifs <;> simp

/-! ### 3. Compatibility of `codeShift` / `codeToFund` with `LabeledCrossing.shiftDate` -/

lemma stepBwd_stepFwd_crossing {γ : ℝ} (X : LabeledCrossing γ) : X.stepFwd.stepBwd = X := by
  cases X with | mk L z E Y hbr =>
  unfold LabeledCrossing.stepFwd LabeledCrossing.stepBwd; dsimp only
  have hz : scheduleInvMap L.scale L.schedule (scheduleMap L.scale L.schedule z) = z :=
    R08.scheduleInvMap_scheduleMap L.scale L.schedule z
  have hM : scheduleInvDerivMat L.scale L.schedule (scheduleMap L.scale L.schedule z) *
      scheduleDerivMat L.scale L.schedule z = 1 := by
    unfold scheduleInvDerivMat; rw [hz]
    exact Matrix.nonsing_inv_mul _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
  have hE : matApp (scheduleInvDerivMat L.scale L.schedule (scheduleMap L.scale L.schedule z))
      (matApp (scheduleDerivMat L.scale L.schedule z) E) = E := by
    rw [← matApp_mul, hM]; simp [matApp]
  have hY : matApp (scheduleInvDerivMat L.scale L.schedule (scheduleMap L.scale L.schedule z))
      (matApp (scheduleDerivMat L.scale L.schedule z) Y) = Y := by
    rw [← matApp_mul, hM]; simp [matApp]
  simp [hz, hE, hY]

lemma stepFwd_stepBwd_crossing {γ : ℝ} (X : LabeledCrossing γ) : X.stepBwd.stepFwd = X := by
  cases X with | mk L z E Y hbr =>
  unfold LabeledCrossing.stepFwd LabeledCrossing.stepBwd; dsimp only
  have hz : scheduleMap L.scale L.schedule (scheduleInvMap L.scale L.schedule z) = z :=
    R08.scheduleMap_scheduleInvMap L.scale L.schedule z
  have hM : scheduleDerivMat L.scale L.schedule (scheduleInvMap L.scale L.schedule z) *
      scheduleInvDerivMat L.scale L.schedule z = 1 := by
    unfold scheduleInvDerivMat
    exact Matrix.mul_nonsing_inv _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
  have hE : matApp (scheduleDerivMat L.scale L.schedule (scheduleInvMap L.scale L.schedule z))
      (matApp (scheduleInvDerivMat L.scale L.schedule z) E) = E := by
    rw [← matApp_mul, hM]; simp [matApp]
  have hY : matApp (scheduleDerivMat L.scale L.schedule (scheduleInvMap L.scale L.schedule z))
      (matApp (scheduleInvDerivMat L.scale L.schedule z) Y) = Y := by
    rw [← matApp_mul, hM]; simp [matApp]
  simp [hz, hE, hY]

lemma shiftDate_add_crossing {γ : ℝ} (X : LabeledCrossing γ) (m n : ℤ) :
    X.shiftDate (m + n) = (X.shiftDate n).shiftDate m := by
  have hstep1 : ∀ (k : ℤ) (W : LabeledCrossing γ),
      W.shiftDate (1 + k) = (W.shiftDate k).stepFwd := fun k W => by
    cases k with
    | ofNat r =>
      change LabeledCrossing.stepFwd^[1 + r] W = LabeledCrossing.stepFwd (LabeledCrossing.stepFwd^[r] W)
      rw [Nat.add_comm, Function.iterate_succ_apply']
    | negSucc r =>
      cases r with
      | zero => exact (stepFwd_stepBwd_crossing W).symm
      | succ r =>
        change LabeledCrossing.stepBwd^[r + 1] W = LabeledCrossing.stepFwd (LabeledCrossing.stepBwd^[r + 2] W)
        rw [Function.iterate_succ_apply' LabeledCrossing.stepBwd (r + 1) W, stepFwd_stepBwd_crossing]
  have hstepm1 : ∀ (k : ℤ) (W : LabeledCrossing γ),
      W.shiftDate (-1 + k) = (W.shiftDate k).stepBwd := fun k W => by
    have h1 := hstep1 (-1 + k) W
    rw [show 1 + (-1 + k) = k by omega] at h1
    have h2 := congrArg LabeledCrossing.stepBwd h1
    rw [stepBwd_stepFwd_crossing] at h2
    exact h2.symm
  induction m using Int.induction_on with
  | zero => simp [LabeledCrossing.shiftDate]
  | succ k ih =>
    rw [show ((k : ℤ) + 1) + n = 1 + ((k : ℤ) + n) by omega, hstep1, ih,
      show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, hstep1]
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) + n = -1 + (-(k : ℤ) + n) by omega, hstepm1, ih,
      show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, hstepm1]

lemma codeShiftFwd_encode {γ : ℝ} (X : LabeledCrossing γ) :
    codeShiftFwd γ X.encode = X.stepFwd.encode := by
  cases X with | mk L z E Y hbr =>
  unfold codeShiftFwd LabeledCrossing.stepFwd LabeledCrossing.encode codePoint
  rcases L.valid_schedule with h | h <;> cases L <;> dsimp only at h ⊢ <;> subst h
  · simp [codeSchedule, SineSchedule.isAlternating, Nat.mod_eq_of_lt z.1.isLt]
  · simp [codeSchedule, SineSchedule.isAlternating, Nat.mod_eq_of_lt z.1.isLt]

lemma codeShiftBwd_encode {γ : ℝ} (X : LabeledCrossing γ) :
    codeShiftBwd γ X.encode = X.stepBwd.encode := by
  cases X with | mk L z E Y hbr =>
  unfold codeShiftBwd LabeledCrossing.stepBwd LabeledCrossing.encode codePoint
  rcases L.valid_schedule with h | h <;> cases L <;> dsimp only at h ⊢ <;> subst h
  · simp [codeSchedule, SineSchedule.isAlternating, Nat.mod_eq_of_lt z.1.isLt]
  · simp [codeSchedule, SineSchedule.isAlternating, Nat.mod_eq_of_lt z.1.isLt]

lemma codeShift_encode {γ : ℝ} (X : LabeledCrossing γ) (n : ℤ) :
    codeShift γ n X.encode = (X.shiftDate n).encode := by
  cases n with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      change (codeShiftFwd γ)^[m] X.encode = (LabeledCrossing.stepFwd^[m] X).encode at ih
      change (codeShiftFwd γ)^[m + 1] X.encode = (LabeledCrossing.stepFwd^[m + 1] X).encode
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, codeShiftFwd_encode]
  | negSucc m =>
    induction m with
    | zero => exact codeShiftBwd_encode X
    | succ m ih =>
      change (codeShiftBwd γ)^[m + 1] X.encode = (LabeledCrossing.stepBwd^[m + 1] X).encode at ih
      change (codeShiftBwd γ)^[m + 2] X.encode = (LabeledCrossing.stepBwd^[m + 2] X).encode
      rw [Function.iterate_succ_apply' (codeShiftBwd γ) (m + 1),
        Function.iterate_succ_apply' LabeledCrossing.stepBwd (m + 1), ih, codeShiftBwd_encode]

lemma codeToFund_shiftDate {γ : ℝ} (X : LabeledCrossing γ) (m : ℤ) :
    codeToFund γ (X.shiftDate m).encode = codeToFund γ X.encode := by
  have hrel : ∀ n : ℤ, codeShift γ n (X.shiftDate m).encode = codeShift γ (n + m) X.encode := fun n => by
    rw [codeShift_encode, codeShift_encode, ← shiftDate_add_crossing]
  by_cases h : ∃! n : ℤ, codeShift γ n X.encode ∈ fundDomCode γ
  · obtain ⟨n₀, hn₀, huniq₀⟩ := h
    have h' : ∃! n : ℤ, codeShift γ n (X.shiftDate m).encode ∈ fundDomCode γ := by
      refine ⟨n₀ - m, ?_, fun k hk => ?_⟩
      · dsimp only; rw [hrel, sub_add_cancel]; exact hn₀
      · dsimp only at hk; rw [hrel] at hk; have := huniq₀ (k + m) hk; omega
    have h1 : codeToFund γ (X.shiftDate m).encode = codeShift γ (n₀ - m) (X.shiftDate m).encode := by
      unfold codeToFund; split_ifs
      rw [h'.unique (Classical.choose_spec h'.exists) (by rw [hrel, sub_add_cancel]; exact hn₀)]
    have h2 : codeToFund γ X.encode = codeShift γ n₀ X.encode := by
      have hex : ∃! n : ℤ, codeShift γ n X.encode ∈ fundDomCode γ := ⟨n₀, hn₀, huniq₀⟩
      unfold codeToFund; split_ifs
      rw [huniq₀ _ (Classical.choose_spec hex.exists)]
    rw [h1, h2, hrel, sub_add_cancel]
  · have h' : ¬ ∃! n : ℤ, codeShift γ n (X.shiftDate m).encode ∈ fundDomCode γ := by
      rintro ⟨n₁, hn₁, huniq₁⟩
      rw [hrel] at hn₁
      refine h ⟨n₁ + m, hn₁, fun k hk => ?_⟩
      have hk' : codeShift γ (k - m) (X.shiftDate m).encode ∈ fundDomCode γ := by
        rw [hrel, sub_add_cancel]; exact hk
      have := huniq₁ (k - m) hk'; omega
    have h1 : codeToFund γ (X.shiftDate m).encode = sentinelCode := by
      unfold codeToFund; split_ifs; rfl
    have h2 : codeToFund γ X.encode = sentinelCode := by
      unfold codeToFund; split_ifs; rfl
    rw [h1, h2]

lemma isDateInvariantPairSet_preimage_codeToFund (γ : ℝ) (T : Set (CrossingCode × CrossingCode)) :
    IsDateInvariantPairSet γ (Prod.map (codeToFund γ) (codeToFund γ) ⁻¹' T) := fun X₁ X₂ n₁ n₂ => by
  simp only [mem_preimage, Prod.map_apply, codeToFund_shiftDate]

private lemma coordY_dateStepCoord_1d {A : ℝ} {d : SineSchedule} {p : CrossingCoord d}
    (hreg : p.1.1 ∈ scheduleRegSet A d) :
    coordY A d (dateStepCoord A d p) = matApp (scheduleDerivMat A d p.1.1) (coordY A d p) := by
  obtain ⟨_, _, _, hreg_p⟩ := hreg
  have hsel := scheduleSel_spec_of_regular hreg_p
  have hreg_F := isScheduleRegular_scheduleMap hsel.2.2.2.2.1
  have hsel_F := scheduleSel_spec_of_regular hreg_F
  have hY_norm : normSq2 (scheduleYSel A d (scheduleMap A d p.1.1)) = 1 := normSq2_scheduleYSel A d _
  have hY_ne : scheduleYSel A d (scheduleMap A d p.1.1) ≠ 0 := fun h0 => by
    rw [h0] at hY_norm; simp [normSq2] at hY_norm
  obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hY_ne
    (show det2 (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1))
      (scheduleYSel A d (scheduleMap A d p.1.1)) = 0 by unfold det2 at hsel_F ⊢; linarith only [hsel_F.2.1])
  have hc_ne : c ≠ 0 := fun h0 => by
    have hM := scheduleDerivMat_det A d p.1.1
    have hd := det2_matApp (scheduleDerivMat A d p.1.1) (scheduleERaw A d p.1.1) (scheduleYSel A d p.1.1)
    rw [hc, h0, zero_smul, hM, one_mul, show det2 _ 0 = 0 by simp [det2]] at hd
    exact hsel.2.2.2.1 hd.symm
  have hnorm : norm2 (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1)) = |c| := by
    rw [hc, norm2_smul, show norm2 (scheduleYSel A d (scheduleMap A d p.1.1)) = 1 by
      unfold norm2; rw [hY_norm, Real.sqrt_one], mul_one]
  have hdot : (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1)).1 * (scheduleYSel A d (scheduleMap A d p.1.1)).1 +
      (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1)).2 * (scheduleYSel A d (scheduleMap A d p.1.1)).2 = c := by
    rw [hc]; unfold normSq2 at hY_norm; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination c * hY_norm
  unfold coordY dateStepCoord orientedBaseMap logDerivY orientFlip; dsimp only
  simp only [hnorm, hdot]
  rw [Real.exp_add, Real.exp_log (abs_pos.mpr hc_ne), matApp_smul, hc, smul_smul]
  apply congrArg (· • scheduleYSel A d (scheduleMap A d p.1.1))
  by_cases hpos : 0 ≤ c
  · cases p.1.2 <;> simp [orientSign, hpos, abs_of_nonneg hpos]
  · cases p.1.2 <;> simp [orientSign, hpos, abs_of_neg (lt_of_not_ge hpos)]

private lemma coord_bracket_one {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) :
    L.multiplier * det2 (coordE L.scale L.schedule L.multiplier p) (coordY L.scale L.schedule p) = 1 := by
  obtain ⟨_, _, _, hreg₀⟩ := hreg
  have hsel := scheduleSel_spec_of_regular hreg₀
  obtain ⟨hbr_sel, _, _⟩ := hsel.2.2.2.2.2.2 L.multiplier L.multiplier_ne_zero
  rw [coordE_eq_smul_scheduleESel]
  unfold coordY; unfold det2 at hbr_sel ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hsg : orientSign p.1.2 * orientSign p.1.2 = 1 := by cases p.1.2 <;> simp [orientSign]
  have hexp : Real.exp (-p.2) * Real.exp p.2 = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc L.multiplier *
        (orientSign p.1.2 * Real.exp (-p.2) * (scheduleESel L.scale L.schedule L.multiplier p.1.1).1 *
          (orientSign p.1.2 * Real.exp p.2 * (scheduleYSel L.scale L.schedule p.1.1).2) -
        orientSign p.1.2 * Real.exp (-p.2) * (scheduleESel L.scale L.schedule L.multiplier p.1.1).2 *
          (orientSign p.1.2 * Real.exp p.2 * (scheduleYSel L.scale L.schedule p.1.1).1))
      = (orientSign p.1.2 * orientSign p.1.2) * (Real.exp (-p.2) * Real.exp p.2) *
        (L.multiplier * ((scheduleESel L.scale L.schedule L.multiplier p.1.1).1 *
          (scheduleYSel L.scale L.schedule p.1.1).2 -
          (scheduleESel L.scale L.schedule L.multiplier p.1.1).2 *
          (scheduleYSel L.scale L.schedule p.1.1).1)) := by ring
    _ = 1 := by rw [hsg, hexp, one_mul, one_mul, hbr_sel]

lemma codeShiftFwd_coordToCode {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) :
    codeShiftFwd γ (coordToCode L p) = coordToCode L (dateStepCoord L.scale L.schedule p) := by
  let Xp : LabeledCrossing γ :=
    { label := L, point := p.1.1, E := coordE L.scale L.schedule L.multiplier p,
      Y := coordY L.scale L.schedule p, bracket_one := coord_bracket_one L hreg }
  have hY := coordY_dateStepCoord_1d hreg
  have hE := coordE_dateStepCoord L.multiplier_ne_zero hreg
  change codeShiftFwd γ Xp.encode = coordToCode L (dateStepCoord L.scale L.schedule p)
  rw [codeShiftFwd_encode]
  unfold LabeledCrossing.stepFwd LabeledCrossing.encode coordToCode; dsimp only [Xp]
  rw [← hE, ← hY]; rfl

lemma codeShiftBwd_coordToCode {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) :
    codeShiftBwd γ (coordToCode L p) = coordToCode L (dateStepInvCoord L.scale L.schedule p) := by
  have hreg_inv : (dateStepInvCoord L.scale L.schedule p).1.1 ∈ scheduleRegSet L.scale L.schedule :=
    dateShiftCoord_reg hreg (Int.negSucc 0)
  have hback : dateStepCoord L.scale L.schedule (dateStepInvCoord L.scale L.schedule p) = p :=
    dateStepCoord_dateStepInvCoord hreg
  have hfwd := codeShiftFwd_coordToCode L hreg_inv
  rw [hback] at hfwd
  set q := dateStepInvCoord L.scale L.schedule p
  let Xq : LabeledCrossing γ :=
    { label := L, point := q.1.1, E := coordE L.scale L.schedule L.multiplier q,
      Y := coordY L.scale L.schedule q, bracket_one := coord_bracket_one L hreg_inv }
  have hXq_enc : Xq.encode = coordToCode L q := rfl
  rw [← hfwd, ← hXq_enc, codeShiftFwd_encode, codeShiftBwd_encode, stepBwd_stepFwd_crossing]

lemma codeShift_coordToCode {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) (n : ℤ) :
    codeShift γ n (coordToCode L p) = coordToCode L (dateShiftCoord L.scale L.schedule n p) := by
  cases n with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      change (codeShiftFwd γ)^[m] (coordToCode L p) = coordToCode L ((dateStepCoord L.scale L.schedule)^[m] p) at ih
      change (codeShiftFwd γ)^[m + 1] (coordToCode L p) = coordToCode L ((dateStepCoord L.scale L.schedule)^[m + 1] p)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact codeShiftFwd_coordToCode L (dateShiftCoord_reg hreg m)
  | negSucc m =>
    induction m with
    | zero => exact codeShiftBwd_coordToCode L hreg
    | succ m ih =>
      change (codeShiftBwd γ)^[m + 1] (coordToCode L p) = coordToCode L ((dateStepInvCoord L.scale L.schedule)^[m + 1] p) at ih
      change (codeShiftBwd γ)^[m + 2] (coordToCode L p) = coordToCode L ((dateStepInvCoord L.scale L.schedule)^[m + 2] p)
      rw [Function.iterate_succ_apply' (codeShiftBwd γ) (m + 1),
        Function.iterate_succ_apply' (dateStepInvCoord L.scale L.schedule) (m + 1), ih]
      exact codeShiftBwd_coordToCode L (dateShiftCoord_reg hreg (Int.negSucc m))

lemma codeToFund_coordToCode {γ : ℝ} (L : RigidityLabel γ) {p : CrossingCoord L.schedule}
    (hreg : p.1.1 ∈ scheduleRegSet L.scale L.schedule) :
    codeToFund γ (coordToCode L p) = coordToCode L (toFundDom L p) := by
  have hmem_iff : ∀ n : ℤ, codeShift γ n (coordToCode L p) ∈ fundDomCode γ ↔
      dateShiftCoord L.scale L.schedule n p ∈ fundDomCoord L := fun n => by
    rw [codeShift_coordToCode L hreg n]
    have hq_reg : (dateShiftCoord L.scale L.schedule n p).1.1 ∈ scheduleRegSet L.scale L.schedule :=
      dateShiftCoord_reg hreg n
    constructor
    · intro h
      refine ⟨hq_reg, h.1, fun k => ?_⟩
      have hk := h.2 k
      have hiter : (codeShiftFwd γ)^[k + 1] (coordToCode L (dateShiftCoord L.scale L.schedule n p)) =
          coordToCode L (dateShiftCoord L.scale L.schedule ((k + 1 : ℕ) : ℤ) (dateShiftCoord L.scale L.schedule n p)) :=
        codeShift_coordToCode L hq_reg ((k + 1 : ℕ) : ℤ)
      rw [hiter] at hk
      have hE := coordE_dateShiftCoord_nat L.multiplier_ne_zero hq_reg (k + 1)
      dsimp only [coordToCode] at hk
      rwa [hE] at hk
    · intro h
      refine ⟨h.2.1, fun k => ?_⟩
      have hiter : (codeShiftFwd γ)^[k + 1] (coordToCode L (dateShiftCoord L.scale L.schedule n p)) =
          coordToCode L (dateShiftCoord L.scale L.schedule ((k + 1 : ℕ) : ℤ) (dateShiftCoord L.scale L.schedule n p)) :=
        codeShift_coordToCode L hq_reg ((k + 1 : ℕ) : ℤ)
      rw [hiter]
      have hE := coordE_dateShiftCoord_nat L.multiplier_ne_zero hq_reg (k + 1)
      dsimp only [coordToCode]
      rw [hE]; exact h.2.2 k
  obtain ⟨n₀, hn₀, huniq₀⟩ := existsUnique_dateShift_mem_fundDomCoord L hreg
  have huniq_c : ∃! n : ℤ, codeShift γ n (coordToCode L p) ∈ fundDomCode γ :=
    ⟨n₀, (hmem_iff n₀).mpr hn₀, fun m hm => huniq₀ m ((hmem_iff m).mp hm)⟩
  unfold codeToFund
  split_ifs
  have hEq : Classical.choose huniq_c.exists = n₀ :=
    huniq_c.unique (Classical.choose_spec huniq_c.exists) ((hmem_iff n₀).mpr hn₀)
  rw [hEq, codeShift_coordToCode L hreg n₀]
  unfold toFundDom; rw [fundDomDate_eq_of_mem L hn₀]

lemma codeHeightShift_coordToCode {γ : ℝ} (L : RigidityLabel γ) (r : ℝ) (p : CrossingCoord L.schedule) :
    codeHeightShift r (coordToCode L p) = coordToCode L (heightShiftCoord r p) := by
  have hY : Real.exp r • coordY L.scale L.schedule p = coordY L.scale L.schedule (heightShiftCoord r p) := by
    unfold coordY heightShiftCoord; dsimp only; rw [smul_smul, Real.exp_add]; congr 1; ring
  have hE : Real.exp (-r) • coordE L.scale L.schedule L.multiplier p =
      coordE L.scale L.schedule L.multiplier (heightShiftCoord r p) := by
    rw [coordE_eq_smul_scheduleESel, coordE_eq_smul_scheduleESel, smul_smul]
    unfold heightShiftCoord; dsimp only
    rw [neg_add, Real.exp_add]; congr 1; ring
  unfold codeHeightShift coordToCode; simp [heightShiftCoord, hE, hY]

end SmallParameterStandardMap.Rigidity.R11
