module

public import SmallParameterStandardMap.Convergence.R27.Step6b3b_SubseqIdentification
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# R27 Step 6b4a1 (`R26` Countable Lyapunov Bins, Regular Codes, & Polish Compacts)

Auxiliary Borel and Polish-space machinery for `Step6b4a_ProbComparisonCore` (`R26` L96–125):
1. `PolishSpace RadianCircle` / `PolishSpace CrossingCode` instances.
2. Countable Lyapunov bins `L_bin (m : ℤ) = exp ((10001 / 10000) ^ m)`, measurable Lyapunov
   exponent `lyapExpCode`, Borel regular sets `RegularCodeSet` / `RegularSecCodeSet`, and
   measurable bin events `IsInitRegularBin` / `IsSecRegularBin` with `mkMagOrbitBounds_of_bins`.
3. `exists_compact_eval_of_dominated`: Lusin compact-continuity restriction (`R26` L96) for
   `borelRecenterCode` under high-probability domination by `μ_sec × Leb[-R, R]`.
-/

namespace SmallParameterStandardMap.R27.Step6

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-! ## 1. `PolishSpace` instances for `RadianCircle` and `CrossingCode` -/

instance instSecondCountableTopologyRadianCircle : SecondCountableTopology RadianCircle := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact inferInstance

instance instPolishSpaceRadianCircle : PolishSpace RadianCircle := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have : CompactSpace RadianCircle := AddCircle.compactSpace (2 * Real.pi)
  have : CompleteSpace RadianCircle := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  exact inferInstance

instance instBorelSpaceRadianCircle : BorelSpace RadianCircle :=
  ⟨(AddCircle.continuous_mk' (2 * Real.pi)).map_eq_borel QuotientAddGroup.mk_surjective⟩

instance instBorelSpaceRadianTorus : BorelSpace RadianTorus :=
  @Prod.borelSpace RadianCircle RadianCircle _ _ _ _ _ _ _

instance instBorelSpaceCrossingCode : BorelSpace CrossingCode := by
  have : BorelSpace Bool := inferInstance
  have : BorelSpace ℝ := inferInstance
  have : BorelSpace ℕ := inferInstance
  have : BorelSpace (ℝ × ℝ) := inferInstance
  exact inferInstance

instance instPolishSpaceRadianTorus : PolishSpace RadianTorus :=
  inferInstanceAs (PolishSpace (RadianCircle × RadianCircle))

instance instPolishSpaceCrossingCode : PolishSpace CrossingCode :=
  inferInstanceAs (PolishSpace (Bool × ℝ × ℝ × ℕ × RadianTorus × (ℝ × ℝ) × (ℝ × ℝ)))

/-! ## 2. Countable Lyapunov bins, `RegularSecCodeSet`, and `MagOrbitBounds` construction -/

/-- Countable Lyapunov bin base `L_m = exp ((10001 / 10000) ^ m) > 1` (`R26` L110). -/
noncomputable def L_bin (m : ℤ) : ℝ := Real.exp ((10001 / 10000 : ℝ) ^ m)

lemma L_bin_gt_one (m : ℤ) : 1 < L_bin m :=
  Real.one_lt_exp_iff.mpr (zpow_pos (by norm_num : (0 : ℝ) < 10001 / 10000) m)

lemma log_L_bin (m : ℤ) : Real.log (L_bin m) = (10001 / 10000 : ℝ) ^ m :=
  Real.log_exp _

lemma log_L_bin_strictMono : StrictMono (fun m : ℤ => Real.log (L_bin m)) := by
  intro a b hab
  simp only [log_L_bin]
  exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 10001 / 10000) hab

lemma log_L_bin_add_one (m : ℤ) :
    Real.log (L_bin (m + 1)) = (10001 / 10000 : ℝ) * Real.log (L_bin m) := by
  simp only [log_L_bin, zpow_add_one₀ (by norm_num : (10001 / 10000 : ℝ) ≠ 0), mul_comm]

lemma exists_L_bin_of_pos {χ : ℝ} (hχ : 0 < χ) :
    ∃ m : ℤ, Real.log (L_bin m) ≤ χ ∧ χ < (10001 / 10000 : ℝ) * Real.log (L_bin m) := by
  let r : ℝ := 10001 / 10000
  have hr : 1 < r := by dsimp [r]; norm_num
  have hlogr : 0 < Real.log r := Real.log_pos hr
  let m : ℤ := ⌊Real.log χ / Real.log r⌋
  refine ⟨m, ?_, ?_⟩
  · rw [log_L_bin, ← Real.exp_log hχ, ← Real.rpow_intCast, Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (m : ℝ) ≤ Real.log χ / Real.log r := Int.floor_le _
    have h2 := (le_div_iff₀ hlogr).mp h1
    linarith
  · rw [← log_L_bin_add_one, log_L_bin, ← Real.exp_log hχ, ← Real.rpow_intCast,
      Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_lt_exp.mpr ?_
    have h1 : Real.log χ / Real.log r < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 := (div_lt_iff₀ hlogr).mp h1
    push_cast; linarith

/-- Measurable forward Lyapunov exponent `-lim (log ‖Y_j‖ / j)` on `CrossingCode`. -/
noncomputable def lyapExpCode (γ : ℝ) (c : CrossingCode) : ℝ :=
  limUnder atTop (fun j : ℕ => -Real.log (norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2) / (j : ℝ))

lemma measurable_norm2 : Measurable (fun v : ℝ × ℝ => norm2 v) :=
  (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable

lemma measurable_lyapExpCode (γ : ℝ) : Measurable (lyapExpCode γ) := by
  refine measurable_limUnder_complete fun j => ?_
  have hY : Measurable (fun c : CrossingCode => (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_codeShiftDate γ (j : ℤ)))))))
  exact (Real.measurable_log.comp (measurable_norm2.comp hY)).neg.div_const (j : ℝ)

lemma measurableSet_tendsto_seq {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} {L : α → ℝ} (hf : ∀ n, Measurable (f n)) (hL : Measurable L) :
    MeasurableSet { x : α | Tendsto (fun n => f n x) atTop (𝓝 (L x)) } := by
  have heq : { x : α | Tendsto (fun n => f n x) atTop (𝓝 (L x)) } =
      ⋂ q : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        { x : α | |f n x - L x| ≤ 1 / ((q : ℝ) + 1) } := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_nhds]
    constructor
    · intro hx q
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hx (1 / ((q : ℝ) + 1)) (by positivity))
      exact ⟨N, fun n hn => by rw [← Real.dist_eq]; exact (hN n hn).le⟩
    · intro hx ε hε
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hx q
      exact eventually_atTop.mpr ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn).trans_lt hq⟩
  rw [heq]
  exact MeasurableSet.iInter fun q => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (continuous_abs.measurable.comp ((hf n).sub hL)) measurable_const

/-- Helper: schedule and cocycle projections of `codeShiftDate` on `X.encode`. -/
lemma codeShiftDate_encode_E_Y_nat {γ : ℝ} (X : LabeledCrossing γ) (n : ℕ) :
    (codeShiftDate γ (n : ℤ) X.encode).2.2.2.2.2.1 =
      matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
        (scheduleDerivMat X.label.scale X.label.schedule) X.point n) X.E ∧
    (codeShiftDate γ (n : ℤ) X.encode).2.2.2.2.2.2 =
      matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
        (scheduleDerivMat X.label.scale X.label.schedule) X.point n) X.Y := by
  rw [codeShiftDate_encode]
  have h := shiftDate_point_and_Y_encode X (n : ℤ)
  exact ⟨h.2.2.1, h.2.2.2⟩

lemma codeShiftDate_encode_E_Y_neg {γ : ℝ} (X : LabeledCrossing γ) (n : ℕ) :
    (codeShiftDate γ (-(n : ℤ)) X.encode).2.2.2.2.2.1 =
      matApp (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
        (scheduleInvDerivMat X.label.scale X.label.schedule) X.point n) X.E ∧
    (codeShiftDate γ (-(n : ℤ)) X.encode).2.2.2.2.2.2 =
      matApp (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
        (scheduleInvDerivMat X.label.scale X.label.schedule) X.point n) X.Y := by
  rw [codeShiftDate_encode]
  cases n with
  | zero => simp [shiftDate_zero, cocycleProdGen, matApp_one_eq, LabeledCrossing.encode]
  | succ k =>
    have h := shiftDate_point_and_Y_encode X (Int.negSucc k)
    have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := by omega
    rw [hneg]
    exact ⟨h.2.2.1, h.2.2.2⟩

lemma lyapExpCode_eq_of_regular {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    lyapExpCode γ X.encode = χ := by
  have hY := hreg.2.2.2.1
  have hneg : Tendsto (fun j : ℕ => -Real.log (norm2 (codeShiftDate γ (j : ℤ) X.encode).2.2.2.2.2.2) / (j : ℝ))
      atTop (𝓝 χ) := by
    have h1 := hY.neg
    rw [neg_neg] at h1
    refine h1.congr fun j => ?_
    rw [(codeShiftDate_encode_E_Y_nat X j).2, neg_div]
  exact hneg.limUnder_eq

/-- Measurable set of valid regular `CrossingCode`s. -/
def RegularCodeSet (γ : ℝ) : Set CrossingCode :=
  { c | 0 < c.2.1 ∧ c.2.2.1 ≠ 0 ∧
    c.2.2.2.1 < (if c.1 then SineSchedule.alternating γ else .constant).period ∧
    c.2.2.1 * det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2 = 1 ∧
    0 < lyapExpCode γ c ∧
    Tendsto (fun n : ℕ => Real.log (norm2 (codeShiftDate γ (n : ℤ) c).2.2.2.2.2.1) / (n : ℝ))
      atTop (𝓝 (lyapExpCode γ c)) ∧
    Tendsto (fun n : ℕ => Real.log (norm2 (codeShiftDate γ (n : ℤ) c).2.2.2.2.2.2) / (n : ℝ))
      atTop (𝓝 (-lyapExpCode γ c)) ∧
    Tendsto (fun n : ℕ => Real.log (norm2 (codeShiftDate γ (-(n : ℤ)) c).2.2.2.2.2.1) / (n : ℝ))
      atTop (𝓝 (-lyapExpCode γ c)) ∧
    Tendsto (fun n : ℕ => Real.log (norm2 (codeShiftDate γ (-(n : ℤ)) c).2.2.2.2.2.2) / (n : ℝ))
      atTop (𝓝 (lyapExpCode γ c)) }

/-- Measurable set of valid regular section `CrossingCode`s (`isLastGeOneAt γ c 0`). -/
def RegularSecCodeSet (γ : ℝ) : Set CrossingCode :=
  RegularCodeSet γ ∩ { c | isLastGeOneAt γ c 0 }

lemma measurableSet_isLastGeOneAt_zero (γ : ℝ) :
    MeasurableSet { c : CrossingCode | isLastGeOneAt γ c 0 } := by
  have hY : ∀ j : ℤ, Measurable (fun c : CrossingCode => norm2 (codeShiftDate γ j c).2.2.2.2.2.2) := fun j =>
    measurable_norm2.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_codeShiftDate γ j)))))))
  have heq : { c : CrossingCode | isLastGeOneAt γ c 0 } =
      { c | (1 : ℝ) ≤ norm2 (codeShiftDate γ 0 c).2.2.2.2.2.2 } ∩
      ⋂ k : ℕ, { c | norm2 (codeShiftDate γ ((k + 1 : ℕ) : ℤ) c).2.2.2.2.2.2 < 1 } := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isLastGeOneAt]
    constructor
    · rintro ⟨h0, hlt⟩; exact ⟨h0, fun k => hlt ((k + 1 : ℕ) : ℤ) (by omega)⟩
    · rintro ⟨h0, hlt⟩
      refine ⟨h0, fun j hj => ?_⟩
      have hj' : j = (((j - 1).toNat + 1 : ℕ) : ℤ) := by omega
      rw [hj']; exact hlt (j - 1).toNat
  rw [heq]
  exact (measurableSet_le measurable_const (hY 0)).inter
    (MeasurableSet.iInter fun k => measurableSet_lt (hY ((k + 1 : ℕ) : ℤ)) measurable_const)

lemma measurableSet_regularCodeSet (γ : ℝ) : MeasurableSet (RegularCodeSet γ) := by
  have hA : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp measurable_snd
  have ha : Measurable (fun c : CrossingCode => c.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hi : Measurable (fun c : CrossingCode => c.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hE : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hY : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hper : Measurable (fun c : CrossingCode =>
      (if c.1 then SineSchedule.alternating γ else .constant).period) :=
    (Measurable.of_discrete (f := fun b : Bool => (if b then SineSchedule.alternating γ else .constant).period)).comp measurable_fst
  have hdet : Measurable (fun c : CrossingCode => c.2.2.1 * det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2) :=
    ha.mul ((hE.fst.mul hY.snd).sub (hE.snd.mul hY.fst))
  have hly : Measurable (lyapExpCode γ) := measurable_lyapExpCode γ
  have hEf : ∀ j : ℤ, Measurable (fun c : CrossingCode => Real.log (norm2 (codeShiftDate γ j c).2.2.2.2.2.1)) := fun j =>
    Real.measurable_log.comp (measurable_norm2.comp (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_codeShiftDate γ j))))))))
  have hYf : ∀ j : ℤ, Measurable (fun c : CrossingCode => Real.log (norm2 (codeShiftDate γ j c).2.2.2.2.2.2)) := fun j =>
    Real.measurable_log.comp (measurable_norm2.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_codeShiftDate γ j))))))))
  have hm1 : MeasurableSet { c : CrossingCode | 0 < c.2.1 } := measurableSet_lt measurable_const hA
  have hm2 : MeasurableSet { c : CrossingCode | c.2.2.1 ≠ 0 } := (measurableSet_eq_fun ha measurable_const).compl
  have hm3 : MeasurableSet { c : CrossingCode | c.2.2.2.1 < (if c.1 then SineSchedule.alternating γ else .constant).period } :=
    measurableSet_lt hi hper
  have hm4 : MeasurableSet { c : CrossingCode | c.2.2.1 * det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2 = 1 } :=
    measurableSet_eq_fun hdet measurable_const
  have hm5 : MeasurableSet { c : CrossingCode | 0 < lyapExpCode γ c } := measurableSet_lt measurable_const hly
  have hm6 := measurableSet_tendsto_seq (fun n => (hEf (n : ℤ)).div_const (n : ℝ)) hly
  have hm7 := measurableSet_tendsto_seq (fun n => (hYf (n : ℤ)).div_const (n : ℝ)) hly.neg
  have hm8 := measurableSet_tendsto_seq (fun n => (hEf (-(n : ℤ))).div_const (n : ℝ)) hly.neg
  have hm9 := measurableSet_tendsto_seq (fun n => (hYf (-(n : ℤ))).div_const (n : ℝ)) hly
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter (hm5.inter (hm6.inter (hm7.inter (hm8.inter hm9)))))))

lemma measurableSet_regularSecCodeSet (γ : ℝ) : MeasurableSet (RegularSecCodeSet γ) :=
  (measurableSet_regularCodeSet γ).inter (measurableSet_isLastGeOneAt_zero γ)

lemma encode_mem_regularCodeSet {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    X.encode ∈ RegularCodeSet γ := by
  have hd : (if X.encode.1 then SineSchedule.alternating γ else .constant) = X.label.schedule := by
    rcases X.label.valid_schedule with h | h <;> simp [LabeledCrossing.encode, h, SineSchedule.isAlternating]
  have hly : lyapExpCode γ X.encode = χ := lyapExpCode_eq_of_regular hreg
  refine ⟨X.label.scale_pos, X.label.multiplier_ne_zero, by rw [hd]; exact X.point.1.isLt,
    X.bracket_one, by rw [hly]; exact hreg.1, ?_, ?_, ?_, ?_⟩
  · rw [hly]; exact hreg.2.2.1.congr fun n => by rw [(codeShiftDate_encode_E_Y_nat X n).1]
  · rw [hly]; exact hreg.2.2.2.1.congr fun n => by rw [(codeShiftDate_encode_E_Y_nat X n).2]
  · rw [hly]; exact hreg.2.2.2.2.1.congr fun n => by rw [(codeShiftDate_encode_E_Y_neg X n).1]
  · rw [hly]; exact hreg.2.2.2.2.2.congr fun n => by rw [(codeShiftDate_encode_E_Y_neg X n).2]

lemma exists_crossing_of_mem_regularSecCodeSet {γ : ℝ} {c : CrossingCode}
    (hc : c ∈ RegularSecCodeSet γ) :
    ∃ (X : LabeledCrossing γ) (χ : ℝ), X.encode = c ∧ isLastGeOneAt γ X.encode 0 ∧
      IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ := by
  rcases hc with ⟨⟨hA, ha, hi, hbr, hly, hEf, hYf, hEb, hYb⟩, hsec⟩
  let d : SineSchedule := if c.1 then SineSchedule.alternating γ else .constant
  have hvalid : d = .constant ∨ d = .alternating γ := by
    dsimp [d]; cases c.1 <;> simp
  let X : LabeledCrossing γ :=
    { label := { schedule := d, valid_schedule := hvalid, scale := c.2.1, scale_pos := hA,
                 multiplier := c.2.2.1, multiplier_ne_zero := ha }
      point := (⟨c.2.2.2.1, hi⟩, c.2.2.2.2.1)
      E := c.2.2.2.2.2.1
      Y := c.2.2.2.2.2.2
      bracket_one := hbr }
  have henc : X.encode = c := by
    rcases c with ⟨b, A, a, i, z, E, Y⟩
    cases b <;> rfl
  have hdet_ne : det2 X.E X.Y ≠ 0 := fun h0 => by
    have h1 := X.bracket_one; rw [h0, mul_zero] at h1; norm_num at h1
  refine ⟨X, lyapExpCode γ c, henc, by rwa [henc], hly, hdet_ne, ?_, ?_, ?_, ?_⟩
  · exact hEf.congr fun n => by rw [← henc, (codeShiftDate_encode_E_Y_nat X n).1]
  · exact hYf.congr fun n => by rw [← henc, (codeShiftDate_encode_E_Y_nat X n).2]
  · exact hEb.congr fun n => by rw [← henc, (codeShiftDate_encode_E_Y_neg X n).1]
  · exact hYb.congr fun n => by rw [← henc, (codeShiftDate_encode_E_Y_neg X n).2]

/-- Exact countable Lyapunov bin predicate on `CrossingCode`. -/
def IsExactLyapBin (γ : ℝ) (m : ℤ) (c : CrossingCode) : Prop :=
  Real.log (L_bin m) ≤ lyapExpCode γ c ∧
  lyapExpCode γ c < (10001 / 10000 : ℝ) * Real.log (L_bin m)

lemma isExactLyapBin_unique {γ : ℝ} {m m' : ℤ} {c c' : CrossingCode}
    (heq : lyapExpCode γ c = lyapExpCode γ c')
    (hm : IsExactLyapBin γ m c) (hm' : IsExactLyapBin γ m' c') : m = m' := by
  have h1 : Real.log (L_bin m) < Real.log (L_bin (m' + 1)) := by
    rw [log_L_bin_add_one]; linarith [hm.1, hm'.2]
  have h2 : Real.log (L_bin m') < Real.log (L_bin (m + 1)) := by
    rw [log_L_bin_add_one]; linarith [hm'.1, hm.2]
  have h1' : m < m' + 1 := log_L_bin_strictMono.lt_iff_lt.mp h1
  have h2' : m' < m + 1 := log_L_bin_strictMono.lt_iff_lt.mp h2
  omega

/-- Measurable unscaled bin-regularity event on `CrossingCode` (`R26` L110–114). -/
def IsInitRegularBin (γ : ℝ) (m : ℤ) (C : ℕ) (c : CrossingCode) : Prop :=
  1 ≤ C ∧ IsExactLyapBin γ m c ∧
  |c.2.1| ≤ (C : ℝ) ∧ 1 / (C : ℝ) ≤ |c.2.2.1| ∧ |c.2.2.1| ≤ (C : ℝ) ∧
  1 / (C : ℝ) ≤ norm2 c.2.2.2.2.2.2 ∧ norm2 c.2.2.2.2.2.1 ≤ (C : ℝ) ∧ norm2 c.2.2.2.2.2.2 ≤ (C : ℝ) ∧
  (∀ r : ℕ, norm2 (codeShiftDate γ (-(r : ℤ)) c).2.2.2.2.2.1 ≤
    (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (r : ℝ))) ∧
  (∀ j : ℕ, norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2 ≤
    (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)))

/-- Measurable section bin-regularity event on `CrossingCode` (`R26` L110–114). -/
def IsSecRegularBin (γ : ℝ) (m : ℤ) (C : ℕ) (c : CrossingCode) : Prop :=
  1 ≤ C ∧ IsExactLyapBin γ m c ∧ isLastGeOneAt γ c 0 ∧
  (∀ j : ℕ, norm2 ((codeShiftDate γ (j : ℤ) c).2.2.1 • (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.1) ≤
    (C : ℝ) * (L_bin m) ^ ((1002 / 1000 : ℝ) * (j : ℝ))) ∧
  (∀ j : ℕ, norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2 ≤
    (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)))

lemma measurableSet_isInitRegularBin (γ : ℝ) (m : ℤ) (C : ℕ) :
    MeasurableSet { c : CrossingCode | IsInitRegularBin γ m C c } := by
  have hly := measurable_lyapExpCode γ
  have hA : Measurable (fun c : CrossingCode => |c.2.1|) := continuous_abs.measurable.comp (measurable_fst.comp measurable_snd)
  have ha : Measurable (fun c : CrossingCode => |c.2.2.1|) :=
    continuous_abs.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hE0 : Measurable (fun c : CrossingCode => norm2 c.2.2.2.2.2.1) :=
    measurable_norm2.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hY0 : Measurable (fun c : CrossingCode => norm2 c.2.2.2.2.2.2) :=
    measurable_norm2.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hEb : ∀ r : ℕ, Measurable (fun c : CrossingCode => norm2 (codeShiftDate γ (-(r : ℤ)) c).2.2.2.2.2.1) := fun r =>
    measurable_norm2.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_codeShiftDate γ (-(r : ℤ)))))))))
  have hYf : ∀ j : ℕ, Measurable (fun c : CrossingCode => norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2) := fun j =>
    measurable_norm2.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_codeShiftDate γ (j : ℤ))))))))
  have hmEb : MeasurableSet { c : CrossingCode | ∀ r : ℕ, norm2 (codeShiftDate γ (-(r : ℤ)) c).2.2.2.2.2.1 ≤
      (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (r : ℝ)) } := by
    have heq : { c : CrossingCode | ∀ r : ℕ, norm2 (codeShiftDate γ (-(r : ℤ)) c).2.2.2.2.2.1 ≤
        (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (r : ℝ)) } =
        ⋂ r : ℕ, { c | norm2 (codeShiftDate γ (-(r : ℤ)) c).2.2.2.2.2.1 ≤
          (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (r : ℝ)) } := by ext c; simp
    rw [heq]; exact MeasurableSet.iInter fun r => measurableSet_le (hEb r) measurable_const
  have hmYf : MeasurableSet { c : CrossingCode | ∀ j : ℕ, norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2 ≤
      (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)) } := by
    have heq : { c : CrossingCode | ∀ j : ℕ, norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2 ≤
        (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)) } =
        ⋂ j : ℕ, { c | norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2 ≤
          (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)) } := by ext c; simp
    rw [heq]; exact MeasurableSet.iInter fun j => measurableSet_le (hYf j) measurable_const
  exact (MeasurableSet.const (1 ≤ C)).inter
    (((measurableSet_le measurable_const hly).inter (measurableSet_lt hly measurable_const)).inter
    ((measurableSet_le hA measurable_const).inter
    ((measurableSet_le measurable_const ha).inter
    ((measurableSet_le ha measurable_const).inter
    ((measurableSet_le measurable_const hY0).inter
    ((measurableSet_le hE0 measurable_const).inter
    ((measurableSet_le hY0 measurable_const).inter (hmEb.inter hmYf))))))))

lemma measurableSet_isSecRegularBin (γ : ℝ) (m : ℤ) (C : ℕ) :
    MeasurableSet { c : CrossingCode | IsSecRegularBin γ m C c } := by
  have hly := measurable_lyapExpCode γ
  have hEf : ∀ j : ℕ, Measurable (fun c : CrossingCode =>
      norm2 ((codeShiftDate γ (j : ℤ) c).2.2.1 • (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.1)) := fun j => by
    have hs := measurable_codeShiftDate γ (j : ℤ)
    have ha := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hs))
    have hE := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hs)))))
    exact measurable_norm2.comp (ha.smul hE)
  have hYf : ∀ j : ℕ, Measurable (fun c : CrossingCode => norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2) := fun j =>
    measurable_norm2.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_codeShiftDate γ (j : ℤ))))))))
  have hmEf : MeasurableSet { c : CrossingCode | ∀ j : ℕ,
      norm2 ((codeShiftDate γ (j : ℤ) c).2.2.1 • (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.1) ≤
        (C : ℝ) * (L_bin m) ^ ((1002 / 1000 : ℝ) * (j : ℝ)) } := by
    have heq : { c : CrossingCode | ∀ j : ℕ,
        norm2 ((codeShiftDate γ (j : ℤ) c).2.2.1 • (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.1) ≤
          (C : ℝ) * (L_bin m) ^ ((1002 / 1000 : ℝ) * (j : ℝ)) } =
        ⋂ j : ℕ, { c | norm2 ((codeShiftDate γ (j : ℤ) c).2.2.1 • (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.1) ≤
          (C : ℝ) * (L_bin m) ^ ((1002 / 1000 : ℝ) * (j : ℝ)) } := by ext c; simp
    rw [heq]; exact MeasurableSet.iInter fun j => measurableSet_le (hEf j) measurable_const
  have hmYf : MeasurableSet { c : CrossingCode | ∀ j : ℕ, norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2 ≤
      (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)) } := by
    have heq : { c : CrossingCode | ∀ j : ℕ, norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2 ≤
        (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)) } =
        ⋂ j : ℕ, { c | norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.2 ≤
          (C : ℝ) * (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)) } := by ext c; simp
    rw [heq]; exact MeasurableSet.iInter fun j => measurableSet_le (hYf j) measurable_const
  exact (MeasurableSet.const (1 ≤ C)).inter
    (((measurableSet_le measurable_const hly).inter (measurableSet_lt hly measurable_const)).inter
    ((measurableSet_isLastGeOneAt_zero γ).inter (hmEf.inter hmYf)))

/-- Helper: a sequence `a_n ≥ 0` with `log a_n / n → ρ < β` satisfies `a_n ≤ C * exp (β * n)`. -/
private lemma exists_exp_bound_of_log_tendsto {a : ℕ → ℝ} {ρ β : ℝ}
    (hnn : ∀ n, 0 ≤ a n) (hlim : Tendsto (fun n : ℕ => Real.log (a n) / (n : ℝ)) atTop (𝓝 ρ))
    (hρβ : ρ < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, a n ≤ C * Real.exp (β * (n : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hlim.eventually (Iio_mem_nhds hρβ)).and (eventually_ge_atTop 1))
  let M' : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n => a n * Real.exp (-(β * (n : ℝ))))
  refine ⟨max 1 M', by positivity, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle : a n * Real.exp (-(β * (n : ℝ))) ≤ M' := Finset.le_sup' (f := fun n => a n * Real.exp (-(β * (n : ℝ)))) hmem
    have h1 := mul_le_mul_of_nonneg_right (hle.trans (le_max_right 1 M')) (Real.exp_pos (β * (n : ℝ))).le
    calc a n = (a n * Real.exp (-(β * (n : ℝ)))) * Real.exp (β * (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ max 1 M' * Real.exp (β * (n : ℝ)) := h1
  · obtain ⟨hlt, hn1⟩ := hN n (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog : Real.log (a n) < β * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlt
    have ha_le : a n ≤ Real.exp (β * (n : ℝ)) := by
      by_cases h0 : a n = 0
      · rw [h0]; exact (Real.exp_pos _).le
      · have hpos : 0 < a n := lt_of_le_of_ne (hnn n) (Ne.symm h0)
        rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hlog.le
    calc a n ≤ 1 * Real.exp (β * (n : ℝ)) := by simpa using ha_le
      _ ≤ max 1 M' * Real.exp (β * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left 1 M') (Real.exp_pos _).le

lemma regularCodeSet_subset_iUnion_initBin (γ : ℝ) :
    RegularCodeSet γ ⊆ ⋃ m : ℤ, ⋃ C : ℕ, { c | IsInitRegularBin γ m C c } := by
  intro c hc
  rcases hc with ⟨hA, ha, _, hbr, hly, _, hYf, hEb, _⟩
  obtain ⟨m, hm1, hm2⟩ := exists_L_bin_of_pos hly
  have hL : 1 < L_bin m := L_bin_gt_one m
  have hlogL : 0 < Real.log (L_bin m) := Real.log_pos hL
  have hlt1 : -lyapExpCode γ c < -(999 / 1000 : ℝ) * Real.log (L_bin m) := by linarith
  obtain ⟨C₁, _, hC₁⟩ := exists_exp_bound_of_log_tendsto (fun _ => norm2_nonneg _) hEb hlt1
  obtain ⟨C₂, _, hC₂⟩ := exists_exp_bound_of_log_tendsto (fun _ => norm2_nonneg _) hYf hlt1
  have hY0_pos : 0 < norm2 c.2.2.2.2.2.2 := by
    by_contra hle; push Not at hle
    have h0 : norm2 c.2.2.2.2.2.2 = 0 := le_antisymm hle (norm2_nonneg _)
    have hY0 : c.2.2.2.2.2.2 = (0, 0) := by
      unfold norm2 normSq2 at h0
      have hsq : c.2.2.2.2.2.2.1 ^ 2 + c.2.2.2.2.2.2.2 ^ 2 = 0 := by
        have hnn : 0 ≤ c.2.2.2.2.2.2.1 ^ 2 + c.2.2.2.2.2.2.2 ^ 2 := by positivity
        simpa [Real.sqrt_eq_zero hnn] using h0
      exact Prod.ext (by nlinarith) (by nlinarith)
    rw [hY0] at hbr; simp [det2] at hbr
  let R : ℝ := max 1 (max |c.2.1| (max (1 / |c.2.2.1|) (max |c.2.2.1|
    (max (1 / norm2 c.2.2.2.2.2.2) (max (norm2 c.2.2.2.2.2.1) (max (norm2 c.2.2.2.2.2.2) (max C₁ C₂)))))))
  obtain ⟨C, hCR⟩ := exists_nat_ge R
  have hC1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ (C : ℝ) := (le_max_left _ _).trans hCR
    exact_mod_cast this
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have h_rpow : ∀ r : ℕ, Real.exp (-(999 / 1000 : ℝ) * Real.log (L_bin m) * (r : ℝ)) =
      (L_bin m) ^ (-(999 / 1000 : ℝ) * (r : ℝ)) := fun r => by
    rw [Real.rpow_def_of_pos (by linarith : 0 < L_bin m)]; congr 1; ring
  refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨C, hC1, ⟨hm1, hm2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hCR
  · have h1 : 1 / |c.2.2.1| ≤ (C : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hCR
    have h2 : 0 < |c.2.2.1| := abs_pos.mpr ha
    exact (div_le_iff₀ hCpos).mpr (by have := (div_le_iff₀ h2).mp h1; linarith)
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hCR
  · have h1 : 1 / norm2 c.2.2.2.2.2.2 ≤ (C : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hCR
    exact (div_le_iff₀ hCpos).mpr (by have := (div_le_iff₀ hY0_pos).mp h1; linarith)
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hCR
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hCR
  · intro r
    have h1 : C₁ ≤ (C : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hCR
    exact (hC₁ r).trans (by rw [h_rpow]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos (by linarith) _).le)
  · intro j
    have h2 : C₂ ≤ (C : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hCR
    exact (hC₂ j).trans (by rw [h_rpow]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos (by linarith) _).le)

lemma regularSecCodeSet_subset_iUnion_secBin (γ : ℝ) :
    RegularSecCodeSet γ ⊆ ⋃ m : ℤ, ⋃ C : ℕ, { c | IsSecRegularBin γ m C c } := by
  intro c hc
  obtain ⟨X, _, hX_enc, _, _⟩ := exists_crossing_of_mem_regularSecCodeSet hc
  rcases hc with ⟨⟨_, _, _, _, hly, hEf, hYf, _, _⟩, hsec⟩
  obtain ⟨m, hm1, hm2⟩ := exists_L_bin_of_pos hly
  have hL : 1 < L_bin m := L_bin_gt_one m
  have hlogL : 0 < Real.log (L_bin m) := Real.log_pos hL
  have hltE : lyapExpCode γ c < (1002 / 1000 : ℝ) * Real.log (L_bin m) := by linarith
  have hltY : -lyapExpCode γ c < -(999 / 1000 : ℝ) * Real.log (L_bin m) := by linarith
  obtain ⟨C₁, _, hC₁⟩ := exists_exp_bound_of_log_tendsto (fun _ => norm2_nonneg _) hEf hltE
  obtain ⟨C₂, _, hC₂⟩ := exists_exp_bound_of_log_tendsto (fun _ => norm2_nonneg _) hYf hltY
  obtain ⟨C, hCR⟩ := exists_nat_ge (max 1 (max (|c.2.2.1| * C₁) C₂))
  have hC1 : 1 ≤ C := by exact_mod_cast ((le_max_left _ _).trans hCR)
  have h_rpowE : ∀ j : ℕ, Real.exp ((1002 / 1000 : ℝ) * Real.log (L_bin m) * (j : ℝ)) =
      (L_bin m) ^ ((1002 / 1000 : ℝ) * (j : ℝ)) := fun j => by
    rw [Real.rpow_def_of_pos (by linarith : 0 < L_bin m)]; congr 1; ring
  have h_rpowY : ∀ j : ℕ, Real.exp (-(999 / 1000 : ℝ) * Real.log (L_bin m) * (j : ℝ)) =
      (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)) := fun j => by
    rw [Real.rpow_def_of_pos (by linarith : 0 < L_bin m)]; congr 1; ring
  refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨C, hC1, ⟨hm1, hm2⟩, hsec, ?_, ?_⟩⟩
  · intro j
    have hmul_eq : (codeShiftDate γ (j : ℤ) c).2.2.1 = c.2.2.1 := by
      rw [← hX_enc, codeShiftDate_encode]; simp [LabeledCrossing.encode, shiftDate_label]
    rw [hmul_eq, norm2_smul]
    have h1 : |c.2.2.1| * C₁ ≤ (C : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hCR
    calc |c.2.2.1| * norm2 (codeShiftDate γ (j : ℤ) c).2.2.2.2.2.1
        ≤ |c.2.2.1| * (C₁ * Real.exp ((1002 / 1000 : ℝ) * Real.log (L_bin m) * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left (hC₁ j) (abs_nonneg _)
      _ = (|c.2.2.1| * C₁) * (L_bin m) ^ ((1002 / 1000 : ℝ) * (j : ℝ)) := by rw [h_rpowE]; ring
      _ ≤ (C : ℝ) * (L_bin m) ^ ((1002 / 1000 : ℝ) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos (by linarith) _).le
  · intro j
    have h2 : C₂ ≤ (C : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hCR
    exact (hC₂ j).trans (by rw [h_rpowY]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos (by linarith) _).le)

/-- From unscaled and section bin events on a regular crossing `X`, construct `MagOrbitBounds`
with `N₀ < n` (`R26` L108–125). -/
noncomputable def mkMagOrbitBounds_of_bins {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {δ : ℝ} (hδ : 0 < δ) {m m' : ℤ} {C_i C_s N₀ : ℕ}
    (hinit : IsInitRegularBin γ m C_i X.encode)
    (hsec : IsSecRegularBin γ m' C_s (toLastGeOneSection (X.heightShift (Real.log δ))).encode)
    (hδC : δ * (C_i : ℝ) < 1)
    (hpast : ∀ r : ℕ, r ≤ N₀ → δ * norm2 (codeShiftDate γ (-(r : ℤ)) X.encode).2.2.2.2.2.2 < 1) :
    let d := lastGeOneDateCode γ (X.heightShift (Real.log δ)).encode
    let n : ℕ := (-d).toNat
    PProd (N₀ < n ∧ m = m')
      (MagOrbitBounds X δ (L_bin m) ((max C_i C_s : ℕ) : ℝ) n) := by
  intro d n
  let X_h := X.heightShift (Real.log δ)
  let X_s := toLastGeOneSection X_h
  have hreg_h : IsScheduleRegular X_h.label.scale X_h.label.schedule X_h.point X_h.E X_h.Y χ :=
    isScheduleRegular_heightShift hreg (Real.log δ)
  have hreg_s : IsScheduleRegular X_s.label.scale X_s.label.schedule X_s.point X_s.E X_s.Y χ :=
    isScheduleRegular_shiftDate hreg_h d
  have hm_eq : m = m' :=
    isExactLyapBin_unique ((lyapExpCode_eq_of_regular hreg).trans (lyapExpCode_eq_of_regular hreg_s).symm)
      hinit.2.1 hsec.2.1
  have hd_at : isLastGeOneAt γ X_h.encode d := by
    obtain ⟨j₀, hj₀⟩ := exists_isLastGeOneAt_of_regular hreg_h
    have hex : ∃ j, isLastGeOneAt γ X_h.encode j := ⟨j₀, hj₀⟩
    have hspec := Classical.choose_spec hex
    simpa only [d, X_h, lastGeOneDateCode, hex, ↓reduceDIte] using hspec
  have hd_lt : d < -(N₀ : ℤ) := by
    by_contra hge; push Not at hge
    have h1 : (1 : ℝ) ≤ norm2 (X_h.shiftDate d).Y := by
      have := hd_at.1; rwa [codeShiftDate_encode] at this
    have hY_eq : norm2 (X_h.shiftDate d).Y = δ * norm2 (X.shiftDate d).Y := by
      have hmat_smul : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ),
          matApp M (c • v) = c • matApp M v := fun M c v => by ext <;> simp [matApp] <;> ring
      have hY_smul : (X_h.shiftDate d).Y = δ • (X.shiftDate d).Y := by
        have h1' := (shiftDate_point_and_Y_encode X_h d).2.2.2
        have h2' := (shiftDate_point_and_Y_encode X d).2.2.2
        calc (X_h.shiftDate d).Y
            = matApp (scheduleShiftMat X.label.scale X.label.schedule d X.point)
                (Real.exp (Real.log δ) • X.Y) := h1'
          _ = Real.exp (Real.log δ) • matApp (scheduleShiftMat X.label.scale X.label.schedule d X.point) X.Y :=
              hmat_smul _ _ _
          _ = δ • (X.shiftDate d).Y := by rw [Real.exp_log hδ, ← h2']
      rw [hY_smul, norm2_smul, abs_of_pos hδ]
    rw [hY_eq] at h1
    by_cases hd0 : 0 ≤ d
    · let j : ℕ := d.toNat
      have hj_eq : d = (j : ℤ) := by omega
      rw [hj_eq] at h1
      have hbd := hinit.2.2.2.2.2.2.2.2.2 j
      rw [codeShiftDate_encode] at hbd
      dsimp only [LabeledCrossing.encode] at hbd
      have hrpow_le : (L_bin m) ^ (-(999 / 1000 : ℝ) * (j : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (L_bin_gt_one m).le (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      have h2 : norm2 (X.shiftDate (j : ℤ)).Y ≤ (C_i : ℝ) :=
        hbd.trans (by simpa using mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg C_i))
      have h3 : δ * norm2 (X.shiftDate (j : ℤ)).Y ≤ δ * (C_i : ℝ) := mul_le_mul_of_nonneg_left h2 hδ.le
      linarith
    · push Not at hd0
      let r : ℕ := (-d).toNat
      have hr_eq : d = -(r : ℤ) := by omega
      have hr_le : r ≤ N₀ := by omega
      have h2 := hpast r hr_le
      rw [codeShiftDate_encode, ← hr_eq] at h2
      dsimp only [LabeledCrossing.encode] at h2
      linarith
  have hn_gt : N₀ < n := by dsimp [n]; omega
  have hd_eq : d = -(n : ℤ) := by dsimp [n]; omega
  have hCi_le : (C_i : ℝ) ≤ ((max C_i C_s : ℕ) : ℝ) := by exact_mod_cast le_max_left C_i C_s
  have hCs_le : (C_s : ℝ) ≤ ((max C_i C_s : ℕ) : ℝ) := by exact_mod_cast le_max_right C_i C_s
  have hC_ge1 : (1 : ℝ) ≤ ((max C_i C_s : ℕ) : ℝ) := by
    have : 1 ≤ max C_i C_s := hinit.1.trans (le_max_left C_i C_s)
    exact_mod_cast this
  have hCi_pos : (0 : ℝ) < (C_i : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hinit.1)
  have hCtot_pos : (0 : ℝ) < ((max C_i C_s : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hC_ge1
  exact ⟨⟨hn_gt, hm_eq⟩,
    { hδ := hδ
      hL := L_bin_gt_one m
      hC := hC_ge1
      X_sec := X_s
      hX_sec := by simp only [X_s, toLastGeOneSection]; exact congrArg (fun k => X_h.shiftDate k) hd_eq
      hsec_at := hsec.2.2.1
      hA_bd := hinit.2.2.1.trans hCi_le
      hd₀_lo := (one_div_le_one_div hCtot_pos hCi_pos).mpr hCi_le |>.trans hinit.2.2.2.1
      hd₀_hi := hinit.2.2.2.2.1.trans hCi_le
      hY0_lo := (one_div_le_one_div hCtot_pos hCi_pos).mpr hCi_le |>.trans hinit.2.2.2.2.2.1
      hE_bwd := fun r => by
        have h1 := hinit.2.2.2.2.2.2.2.2.1 r
        rw [codeShiftDate_encode] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hCi_le (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le)
      hE_sec_fwd := fun j => by
        have h1 := hsec.2.2.2.1 j
        rw [← hm_eq, codeShiftDate_encode] at h1
        have hcoc := cocycleProdGen_eq_scheduleLiftDerivIter X_s.label.scale X_s.label.schedule
          X_s.point.1 (canonicalRadianLift X_s.point.2) j
        have hpt_eq : (X_s.point.1, radianLiftProj (canonicalRadianLift X_s.point.2)) = X_s.point :=
          Prod.ext rfl (radianLiftProj_canonicalRadianLift _)
        rw [hpt_eq] at hcoc
        have hE_eq : (X_s.shiftDate (j : ℤ)).E =
            matApp (scheduleLiftDerivIter X_s.label.scale X_s.label.schedule
              X_s.point.1.val j (canonicalRadianLift X_s.point.2)) X_s.E := by
          have h2 := (shiftDate_point_and_Y_encode X_s (j : ℤ)).2.2.1
          change (X_s.shiftDate (j : ℤ)).E = matApp (cocycleProdGen _ _ X_s.point j) X_s.E at h2
          rw [h2, hcoc]
        have hsmul : matApp (scheduleLiftDerivIter X_s.label.scale X_s.label.schedule
              X_s.point.1.val j (canonicalRadianLift X_s.point.2)) (X_s.label.multiplier • X_s.E) =
            (X_s.shiftDate (j : ℤ)).label.multiplier • (X_s.shiftDate (j : ℤ)).E := by
          rw [shiftDate_label, hE_eq]; ext <;> simp [matApp] <;> ring
        rw [hsmul]
        exact h1.trans (mul_le_mul_of_nonneg_right hCs_le (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le)
      hY_sec_fwd := fun j => by
        have h1 := hsec.2.2.2.2 j
        rw [← hm_eq, codeShiftDate_encode] at h1
        have hcoc := cocycleProdGen_eq_scheduleLiftDerivIter X_s.label.scale X_s.label.schedule
          X_s.point.1 (canonicalRadianLift X_s.point.2) j
        have hpt_eq : (X_s.point.1, radianLiftProj (canonicalRadianLift X_s.point.2)) = X_s.point :=
          Prod.ext rfl (radianLiftProj_canonicalRadianLift _)
        rw [hpt_eq] at hcoc
        have hY_eq : (X_s.shiftDate (j : ℤ)).Y =
            matApp (scheduleLiftDerivIter X_s.label.scale X_s.label.schedule
              X_s.point.1.val j (canonicalRadianLift X_s.point.2)) X_s.Y := by
          have h2 := (shiftDate_point_and_Y_encode X_s (j : ℤ)).2.2.2
          change (X_s.shiftDate (j : ℤ)).Y = matApp (cocycleProdGen _ _ X_s.point j) X_s.Y at h2
          rw [h2, hcoc]
        rw [← hY_eq]
        exact h1.trans (mul_le_mul_of_nonneg_right hCs_le (Real.rpow_pos_of_pos (by linarith [L_bin_gt_one m]) _).le) }⟩

/-! ## 3. Compact continuity restriction from domination (`R26` L96) -/

/-- **Domination-to-Compact-Continuity Lemma (`R26` L96):**
If for every `η > 0`, the joint law of `(X_sec_δ, τ_δ)` (for small `δ > 0`) is dominated outside a
bad event of probability `< η` by a fixed finite multiple `M` of `μ_sec × Leb[-R, R]`, then for
every `η > 0` there is a compact set `K ⊆ CrossingCode × ℝ` on which `borelRecenterCode γ` is
continuous and `P_δ((X_sec_δ, τ_δ) ∉ K) < η` eventually as `δ → 0+`. -/
theorem exists_compact_eval_of_dominated {γ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) [∀ δ, IsProbabilityMeasure (P δ)]
    (μ_sec : Measure CrossingCode) [IsProbabilityMeasure μ_sec]
    (Y : ℝ → Ω → CrossingCode × ℝ)
    (hdom : ∀ η > 0, ∃ (R M : ℝ), 0 < R ∧ 0 < M ∧
      ∃ Bad : ℝ → Set Ω, (∀ δ, MeasurableSet (Bad δ)) ∧
        (∀ᶠ δ in 𝓝[>] 0, (P δ (Bad δ)).toReal < η) ∧
        (∀ᶠ δ in 𝓝[>] 0, ∀ s : Set (CrossingCode × ℝ), MeasurableSet s →
          (P δ ({ ω | ω ∉ Bad δ ∧ Y δ ω ∈ s })).toReal ≤
            M * (μ_sec.prod (volume.restrict (Icc (-R) R)) s).toReal)) :
    ∀ η > 0, ∃ K : Set (CrossingCode × ℝ), IsCompact K ∧
      ContinuousOn (fun p : CrossingCode × ℝ => borelRecenterCode γ p.1 p.2) K ∧
      ∀ᶠ δ in 𝓝[>] 0, (P δ { ω | Y δ ω ∉ K }).toReal < η := by
  intro η hη
  obtain ⟨R, M, hR, hM, Bad, hBad_m, hBad_lt, hM_dom⟩ := hdom (η / 2) (half_pos hη)
  let ν : Measure (CrossingCode × ℝ) := μ_sec.prod (volume.restrict (Icc (-R) R))
  have hvol_fin : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hν_fin : IsFiniteMeasure ν := inferInstance
  let ε_K : ℝ≥0∞ := ENNReal.ofReal (η / (2 * M))
  have hεK_ne : ε_K ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨K, _, hKc, hK_lt, hK_cont⟩ := exists_compact_continuousOn_of_measurable ν
    (measurable_borelRecenterCode γ) MeasurableSet.univ hεK_ne
  refine ⟨K, hKc, hK_cont, ?_⟩
  filter_upwards [hBad_lt, hM_dom] with δ hB hD
  have hsub : { ω | Y δ ω ∉ K } ⊆ Bad δ ∪ { ω | ω ∉ Bad δ ∧ Y δ ω ∈ Kᶜ } := fun ω hω => by
    by_cases hb : ω ∈ Bad δ
    · exact Or.inl hb
    · exact Or.inr ⟨hb, hω⟩
  have h1 : (P δ { ω | Y δ ω ∉ K }).toReal ≤
      (P δ (Bad δ)).toReal + (P δ { ω | ω ∉ Bad δ ∧ Y δ ω ∈ Kᶜ }).toReal := by
    have hle := (measure_mono (μ := P δ) hsub).trans (measure_union_le _ _)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have h2 := hD Kᶜ hKc.isClosed.measurableSet.compl
  have h3 : (ν Kᶜ).toReal < η / (2 * M) := by
    have hcompl : (Set.univ \ K : Set (CrossingCode × ℝ)) = Kᶜ := (Set.compl_eq_univ_sdiff K).symm
    rw [← hcompl]
    exact ENNReal.toReal_lt_of_lt_ofReal hK_lt
  have h4 : M * (ν Kᶜ).toReal < η / 2 := by
    calc M * (ν Kᶜ).toReal < M * (η / (2 * M)) := mul_lt_mul_of_pos_left h3 hM
      _ = η / 2 := by field_simp [hM.ne']
  linarith

end SmallParameterStandardMap.R27.Step6
