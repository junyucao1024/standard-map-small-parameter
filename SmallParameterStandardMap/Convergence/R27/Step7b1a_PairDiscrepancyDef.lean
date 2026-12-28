module

public import SmallParameterStandardMap.Convergence.R27.Step6a_SectionAndCovariance
public import SmallParameterStandardMap.Convergence.R27.Step6b2_CompactContinuityAndAlpha

@[expose] public section

/-!
# R27 Step 7b1a (`R26` Pair Discrepancy Functional `D(P, Q, β)` — Definition, Bounds & Measurability)

Core definitions, bounds, and joint measurability for `D(P, Q, β)` (`R26` L201–215):
1. `borelProfileCode`, `borelProfileCode_encode`, `measurable_borelProfileCode`.
2. `posRatAt`, `posRatAt_pos`, `exists_posRatAt_eq`.
3. `iterFwdDiff_add`, `gridDiffDiscrepancy`, `gridDiffDiscrepancy_eq_iterFwdDiff`.
4. `discrepancyWeight`, `pairDiscrepancyTerm`, `pairDiscrepancy`, bounds `0 ≤ D ≤ 1`.
5. `measurable_pairDiscrepancyTerm` and `measurable_pairDiscrepancy`.
-/

namespace SmallParameterStandardMap.R27.Step7

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6

/-! ## 1. Measurable code-level profile `borelProfileCode` -/

/-- Code-level canonical profile `F_c(t)` on `CrossingCode × ℝ`, using `diagFrameMat c.2.2.1`
(determinant equal to `c.2.2.1`). -/
noncomputable def borelProfileCode (γ : ℝ) (c : CrossingCode) (t : ℝ) : ℝ :=
  let d : SineSchedule := if c.1 then .alternating γ else .constant
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagFrameMat c.2.2.1
  let i₀ : Fin d.period := ⟨c.2.2.2.1 % d.period, Nat.mod_lt _ (by cases d <;> simp [SineSchedule.period])⟩
  borelProfile B c.2.1 d i₀ (canonicalRadianLift c.2.2.2.2.1) c.2.2.2.2.2.2 t

lemma borelProfileCode_encode {γ : ℝ} (X : LabeledCrossing γ) (t : ℝ) :
    borelProfileCode γ X.encode t =
      borelProfile (diagFrameMat X.label.multiplier) X.label.scale X.label.schedule
        X.point.1 (canonicalRadianLift X.point.2) X.Y t := by
  have hd : (if X.encode.1 then SineSchedule.alternating γ else .constant) = X.label.schedule := by
    rcases X.label.valid_schedule with h | h <;> simp [LabeledCrossing.encode, h, SineSchedule.isAlternating]
  unfold borelProfileCode
  dsimp only [LabeledCrossing.encode]
  have hgen : ∀ (d₁ d₂ : SineSchedule) (hd_eq : d₁ = d₂) (i : Fin d₂.period)
      (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (z₀ Y : ℝ × ℝ),
      borelProfile B A d₁ ⟨i.val % d₁.period, Nat.mod_lt _ (by cases d₁ <;> simp [SineSchedule.period])⟩ z₀ Y t =
        borelProfile B A d₂ i z₀ Y t := by
    intro d₁ d₂ hd_eq i B A z₀ Y
    subst hd_eq
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact hgen _ X.label.schedule hd X.point.1 (diagFrameMat X.label.multiplier)
    X.label.scale (canonicalRadianLift X.point.2) X.Y

lemma measurable_borelProfileCode (γ : ℝ) :
    Measurable (fun p : CrossingCode × ℝ => borelProfileCode γ p.1 p.2) := by
  have hB : ∀ r c : Fin 2, Measurable (fun p : CrossingCode × ℝ => diagFrameMat p.1.2.2.1 r c) := by
    intro r c
    fin_cases r <;> fin_cases c <;> simp [diagFrameMat]
    exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hA : Measurable (fun p : CrossingCode × ℝ => p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hz₀ : Measurable (fun p : CrossingCode × ℝ => canonicalRadianLift p.1.2.2.2.2.1) :=
    measurable_canonicalRadianLift.comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hY : Measurable (fun p : CrossingCode × ℝ => p.1.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hbranch : ∀ (d : SineSchedule) (i₀ : Fin d.period),
      Measurable (fun p : CrossingCode × ℝ =>
        borelProfile (diagFrameMat p.1.2.2.1) p.1.2.1 d i₀
          (canonicalRadianLift p.1.2.2.2.2.1) p.1.2.2.2.2.2.2 p.2) :=
    fun d i₀ => measurable_borelProfile hB hA hz₀ hY measurable_snd i₀
  have hi_m : Measurable (fun p : CrossingCode × ℝ => p.1.2.2.2.1 % 2) :=
    (Measurable.of_discrete (f := fun n : ℕ => n % 2)).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hEq : (fun p : CrossingCode × ℝ => borelProfileCode γ p.1 p.2) =
      fun p => if p.1.1 = true then
        if p.1.2.2.2.1 % 2 = 0 then
          borelProfile (diagFrameMat p.1.2.2.1) p.1.2.1 (.alternating γ) ⟨0, by simp [SineSchedule.period]⟩
            (canonicalRadianLift p.1.2.2.2.2.1) p.1.2.2.2.2.2.2 p.2
        else
          borelProfile (diagFrameMat p.1.2.2.1) p.1.2.1 (.alternating γ) ⟨1, by simp [SineSchedule.period]⟩
            (canonicalRadianLift p.1.2.2.2.2.1) p.1.2.2.2.2.2.2 p.2
      else
        borelProfile (diagFrameMat p.1.2.2.1) p.1.2.1 .constant ⟨0, by simp [SineSchedule.period]⟩
          (canonicalRadianLift p.1.2.2.2.2.1) p.1.2.2.2.2.2.2 p.2 := by
    funext ⟨⟨b, rest⟩, t⟩
    unfold borelProfileCode
    cases b
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : (⟨rest.2.2.1 % SineSchedule.constant.period,
          Nat.mod_lt _ (by simp [SineSchedule.period])⟩ : Fin SineSchedule.constant.period) =
          ⟨0, by simp [SineSchedule.period]⟩ := by
        ext; simp [SineSchedule.period, Nat.mod_one]
      exact congrArg (fun idx => borelProfile (diagFrameMat rest.2.1) rest.1 SineSchedule.constant idx
        (canonicalRadianLift rest.2.2.2.1) rest.2.2.2.2.2 t) h0
    · dsimp only
      simp only [↓reduceIte]
      by_cases hm : rest.2.2.1 % 2 = 0
      · simp only [hm, ↓reduceIte]
        have h0 : (⟨rest.2.2.1 % (SineSchedule.alternating γ).period,
            Nat.mod_lt _ (by simp [SineSchedule.period])⟩ : Fin (SineSchedule.alternating γ).period) =
            ⟨0, by simp [SineSchedule.period]⟩ := by
          ext; simpa [SineSchedule.period] using hm
        exact congrArg (fun idx => borelProfile (diagFrameMat rest.2.1) rest.1 (SineSchedule.alternating γ) idx
          (canonicalRadianLift rest.2.2.2.1) rest.2.2.2.2.2 t) h0
      · simp only [hm, ↓reduceIte]
        have h1 : (⟨rest.2.2.1 % (SineSchedule.alternating γ).period,
            Nat.mod_lt _ (by simp [SineSchedule.period])⟩ : Fin (SineSchedule.alternating γ).period) =
            ⟨1, by simp [SineSchedule.period]⟩ := by
          ext; simp only [SineSchedule.period]; omega
        exact congrArg (fun idx => borelProfile (diagFrameMat rest.2.1) rest.1 (SineSchedule.alternating γ) idx
          (canonicalRadianLift rest.2.2.2.1) rest.2.2.2.2.2 t) h1
  rw [hEq]
  refine Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton true)) ?_
    (hbranch .constant ⟨0, by simp [SineSchedule.period]⟩)
  exact Measurable.ite (hi_m (MeasurableSet.singleton 0))
    (hbranch (.alternating γ) ⟨0, by simp [SineSchedule.period]⟩)
    (hbranch (.alternating γ) ⟨1, by simp [SineSchedule.period]⟩)

lemma measurable_borelProfileCode_apply {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {fc : α → CrossingCode} {ft : α → ℝ} (hfc : Measurable fc) (hft : Measurable ft) :
    Measurable (fun a => borelProfileCode γ (fc a) (ft a)) := by
  have h : Measurable ((fun p : CrossingCode × ℝ => borelProfileCode γ p.1 p.2) ∘ fun a => (fc a, ft a)) :=
    (measurable_borelProfileCode γ).comp (hfc.prodMk hft)
  simpa only [Function.comp_def] using h

/-! ## 2. Positive-rational enumeration & pair discrepancy `D(P, Q, β)` (`R26` L201–215) -/

/-- Explicit surjection from `ℕ` onto positive rationals `ℚ_{> 0}`. -/
def posRatAt (k : ℕ) : ℚ :=
  ((k.unpair.1 + 1 : ℕ) : ℚ) / ((k.unpair.2 + 1 : ℕ) : ℚ)

lemma posRatAt_pos (k : ℕ) : (0 : ℝ) < (posRatAt k : ℝ) := by
  unfold posRatAt; push_cast; positivity

lemma exists_posRatAt_eq {q : ℚ} (hq : (0 : ℝ) < (q : ℝ)) : ∃ k : ℕ, posRatAt k = q := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
  have hden_pos : 0 < q.den := q.den_pos
  refine ⟨Nat.pair (q.num.natAbs - 1) (q.den - 1), ?_⟩
  unfold posRatAt
  rw [Nat.unpair_pair]
  have h1 : q.num.natAbs - 1 + 1 = q.num.natAbs := by omega
  have h2 : q.den - 1 + 1 = q.den := by omega
  rw [h1, h2]
  have hnum_eq : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  rw [hnum_eq, Rat.num_div_den]

lemma iterFwdDiff_add (h : ℝ) (f : ℝ → ℝ) :
    ∀ (m n : ℕ) (x : ℝ), iterFwdDiff h (m + n) f x = iterFwdDiff h m (iterFwdDiff h n f) x
  | 0, n, x => by simp [iterFwdDiff]
  | m + 1, n, x => by
      rw [Nat.succ_add]
      change iterFwdDiff h (m + n) f (x + h) - iterFwdDiff h (m + n) f x =
        iterFwdDiff h m (iterFwdDiff h n f) (x + h) - iterFwdDiff h m (iterFwdDiff h n f) x
      rw [iterFwdDiff_add h f m n (x + h), iterFwdDiff_add h f m n x]

/-- Mixed `m × m` grid discrepancy `𝒟_h(P, Q, β; u, v)` (`R26` L201). -/
noncomputable def gridDiffDiscrepancy (γ : ℝ) (m : ℕ) (h : ℝ)
    (P Q : CrossingCode) (β u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
    binomDiffWeight m i * binomDiffWeight m j *
      (borelProfileCode γ P ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
       borelProfileCode γ Q ((u + (i : ℝ) * h) + (v + (j : ℝ) * h)))

/-- Algebraic identity expressing `𝒟_h` via iterated forward differences (`R26` L218–221). -/
lemma gridDiffDiscrepancy_eq_iterFwdDiff (γ : ℝ) (m : ℕ) (h : ℝ)
    (P Q : CrossingCode) (β u v : ℝ) :
    gridDiffDiscrepancy γ m h P Q β u v =
      iterFwdDiff (β * h) m (iterFwdDiff h m (borelProfileCode γ P)) (v + β * u) -
        iterFwdDiff h (2 * m) (borelProfileCode γ Q) (u + v) := by
  unfold gridDiffDiscrepancy
  have hsplit : ∀ i j : ℕ,
      binomDiffWeight m i * binomDiffWeight m j *
        (borelProfileCode γ P ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
         borelProfileCode γ Q ((u + (i : ℝ) * h) + (v + (j : ℝ) * h))) =
      binomDiffWeight m i * (binomDiffWeight m j *
        borelProfileCode γ P ((v + β * u + (i : ℝ) * (β * h)) + (j : ℝ) * h)) -
      binomDiffWeight m i * (binomDiffWeight m j *
        borelProfileCode γ Q ((u + v + (i : ℝ) * h) + (j : ℝ) * h)) := fun i j => by
    have hp : (v + (j : ℝ) * h) + β * (u + (i : ℝ) * h) =
        (v + β * u + (i : ℝ) * (β * h)) + (j : ℝ) * h := by ring
    have hq : (u + (i : ℝ) * h) + (v + (j : ℝ) * h) =
        (u + v + (i : ℝ) * h) + (j : ℝ) * h := by ring
    rw [hp, hq]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  · rw [iterFwdDiff_eq_sum_binom (β * h) _ m (v + β * u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iterFwdDiff_eq_sum_binom h _ m (v + β * u + (i : ℝ) * (β * h))]
  · have h2m : iterFwdDiff h (2 * m) (borelProfileCode γ Q) (u + v) =
        iterFwdDiff h m (iterFwdDiff h m (borelProfileCode γ Q)) (u + v) := by
      rw [two_mul, iterFwdDiff_add]
    rw [h2m, iterFwdDiff_eq_sum_binom h _ m (u + v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iterFwdDiff_eq_sum_binom h _ m (u + v + (i : ℝ) * h)]

/-- Weight `w_{k, N} = 2^{-(k+1)} * 2^{-(N+1)}` summing to `1` on `ℕ × ℕ`. -/
noncomputable def discrepancyWeight (p : ℕ × ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1)

lemma discrepancyWeight_pos (p : ℕ × ℕ) : 0 < discrepancyWeight p := by
  unfold discrepancyWeight; positivity

lemma summable_discrepancyWeight : Summable discrepancyWeight := by
  have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
      |>.congr fun k => by rw [pow_succ']
  exact h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)

lemma tsum_discrepancyWeight : ∑' p : ℕ × ℕ, discrepancyWeight p = 1 := by
  have h1 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hm := hg.mul_left (1 / 2 : ℝ)
    convert hm using 1
    · funext k; rw [pow_succ']
    · norm_num
  have h2 := h1.mul h1 summable_discrepancyWeight
  simpa [discrepancyWeight] using h2.tsum_eq

/-- Single-`(k, N)` averaged bounded discrepancy term (`R26` L209). -/
noncomputable def pairDiscrepancyTerm (γ : ℝ) (m k N : ℕ)
    (P Q : CrossingCode) (β : ℝ) : ℝ :=
  let M : ℝ := (N + 1 : ℕ)
  (1 / (4 * M ^ 2)) *
    ∫ u in Icc (-M) M, ∫ v in Icc (-M) M,
      min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β u v|

/-- Full pair discrepancy functional `D(P, Q, β)` (`R26` L209). -/
noncomputable def pairDiscrepancy (γ : ℝ) (m : ℕ) (P Q : CrossingCode) (β : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, discrepancyWeight p * pairDiscrepancyTerm γ m p.1 p.2 P Q β

lemma pairDiscrepancyTerm_nonneg (γ : ℝ) (m k N : ℕ) (P Q : CrossingCode) (β : ℝ) :
    0 ≤ pairDiscrepancyTerm γ m k N P Q β := by
  unfold pairDiscrepancyTerm
  refine mul_nonneg (by positivity) ?_
  refine setIntegral_nonneg measurableSet_Icc fun u _ =>
    setIntegral_nonneg measurableSet_Icc fun v _ => le_min zero_le_one (abs_nonneg _)

lemma pairDiscrepancyTerm_le_one (γ : ℝ) (m k N : ℕ) (P Q : CrossingCode) (β : ℝ) :
    pairDiscrepancyTerm γ m k N P Q β ≤ 1 := by
  unfold pairDiscrepancyTerm
  set M : ℝ := ((N + 1 : ℕ) : ℝ)
  have hMpos : 0 < M := by positivity
  have hvol : (volume (Icc (-M) M)).toReal = 2 * M := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hinner : ∀ u : ℝ,
      ∫ v in Icc (-M) M, min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β u v| ≤ 2 * M := fun u => by
    have hint : IntegrableOn (fun v => min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β u v|)
        (Icc (-M) M) volume := by
      have hm : Measurable (fun v : ℝ => gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β u v) := by
        unfold gridDiffDiscrepancy
        refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
          measurable_const.mul ?_
        exact (measurable_borelProfileCode_apply γ (fc := fun _ => P) measurable_const
          ((measurable_id.add measurable_const).add measurable_const)).sub
          (measurable_borelProfileCode_apply γ (fc := fun _ => Q) measurable_const
            (measurable_const.add (measurable_id.add measurable_const)))
      refine (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
        ((measurable_const.min (continuous_abs.measurable.comp hm)).aestronglyMeasurable)
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _
    calc ∫ v in Icc (-M) M, min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β u v|
        ≤ ∫ _v in Icc (-M) M, (1 : ℝ) :=
          setIntegral_mono hint (integrableOn_const measure_Icc_lt_top.ne) fun _ => min_le_left _ _
      _ = 2 * M := by rw [setIntegral_const, Measure.real_def, hvol, smul_eq_mul, mul_one]
  have houter_int : IntegrableOn
      (fun u => ∫ v in Icc (-M) M, min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β u v|)
      (Icc (-M) M) volume := by
    have h2 : Measurable (fun p : ℝ × ℝ =>
        min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β p.1 p.2|) := by
      refine measurable_const.min (continuous_abs.measurable.comp ?_)
      unfold gridDiffDiscrepancy
      refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ?_
      exact (measurable_borelProfileCode_apply γ (fc := fun _ => P) measurable_const
        ((measurable_snd.add measurable_const).add
          (measurable_const.mul (measurable_fst.add measurable_const)))).sub
        (measurable_borelProfileCode_apply γ (fc := fun _ => Q) measurable_const
          ((measurable_fst.add measurable_const).add (measurable_snd.add measurable_const)))
    refine (integrableOn_const (C := 2 * M) measure_Icc_lt_top.ne).mono'
      (h2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ =>
      le_min zero_le_one (abs_nonneg _))]
    exact hinner u
  have houter : ∫ u in Icc (-M) M,
      ∫ v in Icc (-M) M, min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β u v| ≤ 4 * M ^ 2 := by
    calc _ ≤ ∫ _u in Icc (-M) M, (2 * M) :=
          setIntegral_mono houter_int (integrableOn_const measure_Icc_lt_top.ne) hinner
      _ = 4 * M ^ 2 := by rw [setIntegral_const, Measure.real_def, hvol, smul_eq_mul]; ring
  calc (1 / (4 * M ^ 2)) * _ ≤ (1 / (4 * M ^ 2)) * (4 * M ^ 2) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = 1 := by field_simp

lemma summable_pairDiscrepancy (γ : ℝ) (m : ℕ) (P Q : CrossingCode) (β : ℝ) :
    Summable (fun p : ℕ × ℕ => discrepancyWeight p * pairDiscrepancyTerm γ m p.1 p.2 P Q β) :=
  Summable.of_nonneg_of_le
    (fun p => mul_nonneg (discrepancyWeight_pos p).le (pairDiscrepancyTerm_nonneg γ m p.1 p.2 P Q β))
    (fun p => by
      simpa using mul_le_mul_of_nonneg_left (pairDiscrepancyTerm_le_one γ m p.1 p.2 P Q β)
        (discrepancyWeight_pos p).le)
    summable_discrepancyWeight

lemma pairDiscrepancy_nonneg (γ : ℝ) (m : ℕ) (P Q : CrossingCode) (β : ℝ) :
    0 ≤ pairDiscrepancy γ m P Q β :=
  tsum_nonneg fun p => mul_nonneg (discrepancyWeight_pos p).le
    (pairDiscrepancyTerm_nonneg γ m p.1 p.2 P Q β)

lemma pairDiscrepancy_le_one (γ : ℝ) (m : ℕ) (P Q : CrossingCode) (β : ℝ) :
    pairDiscrepancy γ m P Q β ≤ 1 := by
  calc pairDiscrepancy γ m P Q β
      ≤ ∑' p : ℕ × ℕ, discrepancyWeight p :=
        Summable.tsum_le_tsum
          (fun p => by
            simpa using mul_le_mul_of_nonneg_left
              (pairDiscrepancyTerm_le_one γ m p.1 p.2 P Q β) (discrepancyWeight_pos p).le)
          (summable_pairDiscrepancy γ m P Q β)
          summable_discrepancyWeight
    _ = 1 := tsum_discrepancyWeight

/-! ## 3. Joint measurability of `D(P, Q, β)` (`R26` L212) -/

lemma measurable_pairDiscrepancyTerm (γ : ℝ) (m k N : ℕ) :
    Measurable (fun x : (CrossingCode × CrossingCode) × ℝ =>
      pairDiscrepancyTerm γ m k N x.1.1 x.1.2 x.2) := by
  unfold pairDiscrepancyTerm
  have hgrid : Measurable (fun z : (((CrossingCode × CrossingCode) × ℝ) × ℝ) × ℝ =>
      min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2|) := by
    refine measurable_const.min (continuous_abs.measurable.comp ?_)
    unfold gridDiffDiscrepancy
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ?_
    have hP_arg : Measurable (fun z : (((CrossingCode × CrossingCode) × ℝ) × ℝ) × ℝ =>
        (z.2 + (j : ℝ) * (posRatAt k : ℝ)) + z.1.1.2 * (z.1.2 + (i : ℝ) * (posRatAt k : ℝ))) :=
      (measurable_snd.add measurable_const).add
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).mul
          ((measurable_snd.comp measurable_fst).add measurable_const))
    have hQ_arg : Measurable (fun z : (((CrossingCode × CrossingCode) × ℝ) × ℝ) × ℝ =>
        (z.1.2 + (i : ℝ) * (posRatAt k : ℝ)) + (z.2 + (j : ℝ) * (posRatAt k : ℝ))) :=
      ((measurable_snd.comp measurable_fst).add measurable_const).add
        (measurable_snd.add measurable_const)
    have hP := measurable_borelProfileCode_apply γ
      (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))) hP_arg
    have hQ := measurable_borelProfileCode_apply γ
      (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))) hQ_arg
    exact hP.sub hQ
  have h1 : Measurable (fun y : ((CrossingCode × CrossingCode) × ℝ) × ℝ =>
      ∫ v in Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
        min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) y.1.1.1 y.1.1.2 y.1.2 y.2 v|) :=
    hgrid.stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable (fun x : (CrossingCode × CrossingCode) × ℝ =>
      ∫ u in Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
        ∫ v in Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
          min 1 |gridDiffDiscrepancy γ m (posRatAt k : ℝ) x.1.1 x.1.2 x.2 u v|) :=
    h1.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.mul h2

lemma measurable_pairDiscrepancy (γ : ℝ) (m : ℕ) :
    Measurable (fun x : (CrossingCode × CrossingCode) × ℝ =>
      pairDiscrepancy γ m x.1.1 x.1.2 x.2) := by
  have heq : (fun x : (CrossingCode × CrossingCode) × ℝ => pairDiscrepancy γ m x.1.1 x.1.2 x.2) =
      fun x => limUnder atTop (fun K : ℕ =>
        ∑ n ∈ Finset.range K, discrepancyWeight (Nat.unpair n) *
          pairDiscrepancyTerm γ m (Nat.unpair n).1 (Nat.unpair n).2 x.1.1 x.1.2 x.2) := by
    funext x
    unfold pairDiscrepancy
    have hbij : ∑' p : ℕ × ℕ, discrepancyWeight p * pairDiscrepancyTerm γ m p.1 p.2 x.1.1 x.1.2 x.2 =
        ∑' n : ℕ, discrepancyWeight (Nat.unpair n) *
          pairDiscrepancyTerm γ m (Nat.unpair n).1 (Nat.unpair n).2 x.1.1 x.1.2 x.2 :=
      (Nat.pairEquiv.symm.tsum_eq _).symm
    have hsum : Summable (fun n : ℕ => discrepancyWeight (Nat.unpair n) *
        pairDiscrepancyTerm γ m (Nat.unpair n).1 (Nat.unpair n).2 x.1.1 x.1.2 x.2) :=
      (summable_pairDiscrepancy γ m x.1.1 x.1.2 x.2).comp_injective Nat.pairEquiv.symm.injective
    rw [hbij, hsum.hasSum.tendsto_sum_nat.limUnder_eq]
  rw [heq]
  exact measurable_limUnder_complete fun K => Finset.measurable_sum _ fun n _ =>
    measurable_const.mul (measurable_pairDiscrepancyTerm γ m (Nat.unpair n).1 (Nat.unpair n).2)

end SmallParameterStandardMap.R27.Step7
