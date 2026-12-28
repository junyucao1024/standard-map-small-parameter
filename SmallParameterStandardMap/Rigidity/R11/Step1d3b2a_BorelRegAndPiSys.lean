module

public import SmallParameterStandardMap.Rigidity.R11.Step1d3b1_FiberwiseAC
public import SmallParameterStandardMap.Rigidity.R11.Step1d3a2_AnalyticMatchEquiv

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1d3b2a): Countable π-System, Height-Date Commutativity, & Borel Regularity

Provides three clean building blocks for Stage 1d3b2b/c:
1. `exists_countable_piSystem_prob_ext`: countable determining π-system for probability measures
   on any uncountable `StandardBorelSpace`.
2. `shiftDate_heightShift`: exact commutativity `(X.shiftDate n).heightShift r = (X.heightShift r).shiftDate n`
   and `codeHeightShift_encode`.
3. `IsRegCode` & `measurableSet_isRegCode`: Borel measurability of two-sided hyperbolic regularity
   jointly in `(A, d, a, z, E, Y)` on `CrossingCode`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Countable determining π-system on uncountable standard Borel spaces -/

lemma exists_countable_piSystem_prob_ext {β : Type*} [MeasurableSpace β] [StandardBorelSpace β]
    (hnc : ¬ Countable β) :
    ∃ B : ℕ → Set β, (∀ k, MeasurableSet (B k)) ∧
      ∀ (μ₁ μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
        (∀ k, μ₁ (B k) = μ₂ (B k)) → μ₁ = μ₂ := by
  have hnc_R : ¬ Countable ℝ := fun hc => Cardinal.not_countable_real (Set.countable_univ_iff.mpr hc)
  let e : β ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hnc hnc_R
  let eqRat : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let B : ℕ → Set β := fun k => e ⁻¹' Iic ((eqRat k : ℚ) : ℝ)
  refine ⟨B, fun k => e.measurable measurableSet_Iic, fun μ₁ μ₂ _ _ heq => ?_⟩
  have hgen : (inferInstance : MeasurableSpace β) = MeasurableSpace.generateFrom (Set.range B) := by
    have h1 : (inferInstance : MeasurableSpace β) = MeasurableSpace.comap e inferInstance := by
      ext s; simp only [MeasurableSpace.measurableSet_comap]
      exact ⟨fun hs => ⟨e.symm ⁻¹' s, e.symm.measurable hs, by ext x; simp⟩,
        fun ⟨t, ht, hts⟩ => hts ▸ e.measurable ht⟩
    rw [h1, show (inferInstance : MeasurableSpace ℝ) = borel ℝ from BorelSpace.measurable_eq,
      Real.borel_eq_generateFrom_Iic_rat, MeasurableSpace.comap_generateFrom]
    congr 1; ext S; simp only [mem_image, mem_iUnion, mem_singleton_iff, mem_range, B]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨eqRat.symm q, by simp⟩
    · rintro ⟨k, rfl⟩; exact ⟨Iic ((eqRat k : ℚ) : ℝ), ⟨eqRat k, rfl⟩, rfl⟩
  have hpi : IsPiSystem (Set.range B) := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ _
    refine ⟨eqRat.symm (min (eqRat k₁) (eqRat k₂)), ?_⟩
    ext x; simp [B, eqRat.apply_symm_apply]
  refine ext_of_generate_finite (Set.range B) hgen hpi ?_ (by simp)
  rintro _ ⟨k, rfl⟩
  exact heq k

lemma not_countable_labelCode : ¬ Countable LabelCode := fun _ =>
  (fun hcR => Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcR))
    (Function.Injective.countable (f := fun x : ℝ => (false, x, (0 : ℝ)))
      (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1))

lemma not_countable_crossingCode : ¬ Countable CrossingCode := fun _ =>
  (fun hcR => Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcR))
    (Function.Injective.countable
      (f := fun x : ℝ => (false, x, (0 : ℝ), (0 : ℕ), ((0, 0) : RadianTorus), ((0, 0) : ℝ × ℝ), ((0, 0) : ℝ × ℝ)))
      (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1))

/-! ### 2. Commutativity of `heightShift` and `shiftDate` on `LabeledCrossing` -/

lemma stepFwd_heightShift {γ : ℝ} (r : ℝ) (X : LabeledCrossing γ) :
    (X.heightShift r).stepFwd = X.stepFwd.heightShift r := by
  cases X with | mk L pt E Y hbr =>
  unfold LabeledCrossing.heightShift LabeledCrossing.stepFwd; dsimp only
  congr 1 <;> (ext <;> simp [matApp] <;> ring)

lemma stepBwd_heightShift {γ : ℝ} (r : ℝ) (X : LabeledCrossing γ) :
    (X.heightShift r).stepBwd = X.stepBwd.heightShift r := by
  cases X with | mk L pt E Y hbr =>
  unfold LabeledCrossing.heightShift LabeledCrossing.stepBwd; dsimp only
  congr 1 <;> (ext <;> simp [matApp] <;> ring)

lemma shiftDate_heightShift {γ : ℝ} (r : ℝ) (n : ℤ) (X : LabeledCrossing γ) :
    (X.heightShift r).shiftDate n = (X.shiftDate n).heightShift r := by
  cases n with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      change (LabeledCrossing.stepFwd)^[m + 1] (X.heightShift r) = ((LabeledCrossing.stepFwd)^[m + 1] X).heightShift r
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change ((X.heightShift r).shiftDate (Int.ofNat m)).stepFwd = ((X.shiftDate (Int.ofNat m)).stepFwd).heightShift r
      rw [ih, stepFwd_heightShift]
  | negSucc m =>
    induction m with
    | zero => exact stepBwd_heightShift r X
    | succ m ih =>
      change (LabeledCrossing.stepBwd)^[m + 2] (X.heightShift r) = ((LabeledCrossing.stepBwd)^[m + 2] X).heightShift r
      rw [Function.iterate_succ_apply' LabeledCrossing.stepBwd (m + 1),
        Function.iterate_succ_apply' LabeledCrossing.stepBwd (m + 1)]
      change ((X.heightShift r).shiftDate (Int.negSucc m)).stepBwd = ((X.shiftDate (Int.negSucc m)).stepBwd).heightShift r
      rw [ih, stepBwd_heightShift]

lemma codeHeightShift_encode {γ : ℝ} (r : ℝ) (X : LabeledCrossing γ) :
    codeHeightShift r X.encode = (X.heightShift r).encode := rfl

lemma codeToFund_heightShift_codeToFund {γ : ℝ} (r : ℝ) {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    codeToFund γ (codeHeightShift r (codeToFund γ X.encode)) =
      codeToFund γ (X.heightShift r).encode := by
  obtain ⟨n, hn⟩ := exists_shiftDate_eq_codeToFund X hreg
  rw [hn, codeHeightShift_encode, ← shiftDate_heightShift, codeToFund_shiftDate]

/-! ### 3. Borel measurability of two-sided hyperbolic regularity on `CrossingCode` -/

/-- Valid, bracket-normalized, two-sided hyperbolic regular code in `CrossingCode`. -/
def IsRegCodeAt (d : SineSchedule) (c : CrossingCode) : Prop :=
  0 < c.2.1 ∧ c.2.2.1 ≠ 0 ∧ c.2.2.1 * det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2 = 1 ∧
  ∃ (hi : c.2.2.2.1 < d.period) (χ : ℝ),
    IsScheduleRegular c.2.1 d (⟨c.2.2.2.1, hi⟩, c.2.2.2.2.1) c.2.2.2.2.2.1 c.2.2.2.2.2.2 χ

def IsRegCode (γ : ℝ) (c : CrossingCode) : Prop :=
  if c.1 then IsRegCodeAt (.alternating γ) c else IsRegCodeAt .constant c

lemma isRegCode_of_regular {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    IsRegCode γ X.encode := by
  unfold IsRegCode IsRegCodeAt LabeledCrossing.encode
  cases X with | mk L pt E Y hbr =>
  cases L with | mk d hv A hAp a hane =>
  rcases hv with rfl | rfl
  · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hAp, hane, hbr, pt.1.isLt, χ, by simpa using hreg⟩
  · simp only [SineSchedule.isAlternating, ↓reduceIte]
    exact ⟨hAp, hane, hbr, pt.1.isLt, χ, by simpa using hreg⟩

private lemma measurable_matApp_b2a {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin 2) (Fin 2) ℝ} {v : α → ℝ × ℝ}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun x => matApp (M x) (v x)) :=
  ((((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)).mul hv.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).mul hv.snd)).prodMk
  ((((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).mul hv.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)).mul hv.snd))

private lemma measurable_matMul_b2a {α : Type*} [MeasurableSpace α]
    {M₁ M₂ : α → Matrix (Fin 2) (Fin 2) ℝ} (h₁ : Measurable M₁) (h₂ : Measurable M₂) :
    Measurable (fun x => M₁ x * M₂ x) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  change Measurable (fun x => ∑ k : Fin 2, M₁ x i k * M₂ x k j)
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp h₁)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp h₂))

private lemma measurable_fwdCocycle_b2a (d : SineSchedule) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      cocycleProdGen (scheduleMap p.1 d) (scheduleDerivMat p.1 d) p.2 n) := by
  have hmap : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleMap p.1 d p.2) := by
    have hi : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
        (⟨(p.2.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
      (measurable_of_countable (fun k : Fin d.period =>
        (⟨(k.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp (measurable_fst.comp measurable_snd)
    have hsin_c : Continuous sineRad := Real.continuous_sin.quotient_liftOn' _
    have hsin : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => sineRad p.2.2.1) :=
      hsin_c.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hent : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
      (measurable_of_countable (fun k : Fin d.period => d.entry k.val)).comp (measurable_fst.comp measurable_snd)
    have hq : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => p.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hp : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => p.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact hi.prodMk ((((hq.add hq).sub hp).add
      (QuotientAddGroup.continuous_mk.measurable.comp ((measurable_fst.mul hent).mul hsin))).prodMk hq)
  have hderiv : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleDerivMat p.1 d p.2) := by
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
  have hiter : ∀ k : ℕ, Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => (scheduleMap p.1 d)^[k] p.2) := fun k => by
    induction k with
    | zero => exact measurable_snd
    | succ k ih =>
      have heq : (fun p : ℝ × (Fin d.period × RadianTorus) => (scheduleMap p.1 d)^[k + 1] p.2) =
          (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleMap q.1 d q.2) ∘
            (fun p : ℝ × (Fin d.period × RadianTorus) => (p.1, (scheduleMap p.1 d)^[k] p.2)) :=
        funext fun p => Function.iterate_succ_apply' (scheduleMap p.1 d) k p.2
      rw [heq]; exact hmap.comp (measurable_fst.prodMk ih)
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hstep := hderiv.comp (measurable_fst.prodMk (hiter n))
    exact measurable_matMul_b2a hstep ih

private lemma measurable_bwdCocycle_b2a (d : SineSchedule) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      cocycleProdGen (scheduleInvMap p.1 d) (scheduleInvDerivMat p.1 d) p.2 n) := by
  have hmap : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleMap p.1 d p.2) := by
    have hi : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
        (⟨(p.2.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
      (measurable_of_countable (fun k : Fin d.period =>
        (⟨(k.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp (measurable_fst.comp measurable_snd)
    have hsin_c : Continuous sineRad := Real.continuous_sin.quotient_liftOn' _
    have hsin : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => sineRad p.2.2.1) :=
      hsin_c.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hent : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
      (measurable_of_countable (fun k : Fin d.period => d.entry k.val)).comp (measurable_fst.comp measurable_snd)
    have hq : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => p.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hp : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => p.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact hi.prodMk ((((hq.add hq).sub hp).add
      (QuotientAddGroup.continuous_mk.measurable.comp ((measurable_fst.mul hent).mul hsin))).prodMk hq)
  have hrev : Measurable (scheduleRev d) :=
    ((measurable_of_countable (fun k : Fin d.period =>
      (⟨(k.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hinv_map := hrev.comp (hmap.comp (measurable_fst.prodMk (hrev.comp measurable_snd)))
  have hderiv : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleDerivMat p.1 d p.2) := by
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
  have hinv_deriv : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvDerivMat p.1 d p.2) := by
    have hM := hderiv.comp (measurable_fst.prodMk hinv_map)
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have hent : ∀ p : ℝ × (Fin d.period × RadianTorus),
        scheduleInvDerivMat p.1 d p.2 i j = (scheduleDerivMat p.1 d (scheduleInvMap p.1 d p.2)).adjugate i j := fun p => by
      unfold scheduleInvDerivMat; rw [Matrix.inv_def, scheduleDerivMat_det, Ring.inverse_one, one_smul]
    simp_rw [hent]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact (measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)
    · exact ((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).neg
    · exact ((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).neg
    · exact (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)
  have hiter : ∀ k : ℕ, Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => (scheduleInvMap p.1 d)^[k] p.2) := fun k => by
    induction k with
    | zero => exact measurable_snd
    | succ k ih =>
      have heq : (fun p : ℝ × (Fin d.period × RadianTorus) => (scheduleInvMap p.1 d)^[k + 1] p.2) =
          (fun q : ℝ × (Fin d.period × RadianTorus) => scheduleInvMap q.1 d q.2) ∘
            (fun p : ℝ × (Fin d.period × RadianTorus) => (p.1, (scheduleInvMap p.1 d)^[k] p.2)) :=
        funext fun p => Function.iterate_succ_apply' (scheduleInvMap p.1 d) k p.2
      rw [heq]; exact hinv_map.comp (measurable_fst.prodMk ih)
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hstep := hinv_deriv.comp (measurable_fst.prodMk (hiter n))
    exact measurable_matMul_b2a hstep ih

private lemma measurableSet_tendsto_real {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} {L : α → ℝ} (hf : ∀ n, Measurable (f n)) (hL : Measurable L) :
    MeasurableSet { a : α | Tendsto (fun n => f n a) atTop (𝓝 (L a)) } := by
  have heq : { a : α | Tendsto (fun n => f n a) atTop (𝓝 (L a)) } =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        { a : α | |f n a - L a| ≤ ((k + 1 : ℕ) : ℝ)⁻¹ } := by
    ext a; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop, Real.dist_eq]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity)
      exact ⟨N, fun n hn => (hN n hn).le⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun n hn => lt_of_le_of_lt (hN n hn) ?_⟩
      have h1 : ε⁻¹ < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [← inv_inv ε]; exact inv_strictAnti₀ (by positivity) h1
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (continuous_abs.measurable.comp ((hf n).sub hL)) measurable_const

private lemma measurableSet_isRegCodeAt (d : SineSchedule) :
    MeasurableSet { c : CrossingCode | IsRegCodeAt d c } := by
  have hc1 : Measurable (fun c : CrossingCode => c.2) := measurable_snd
  have hA : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp hc1
  have hc2 : Measurable (fun c : CrossingCode => c.2.2) := measurable_snd.comp hc1
  have ha : Measurable (fun c : CrossingCode => c.2.2.1) := measurable_fst.comp hc2
  have hc3 : Measurable (fun c : CrossingCode => c.2.2.2) := measurable_snd.comp hc2
  have hidx : Measurable (fun c : CrossingCode => c.2.2.2.1) := measurable_fst.comp hc3
  have hc4 : Measurable (fun c : CrossingCode => c.2.2.2.2) := measurable_snd.comp hc3
  have htor : Measurable (fun c : CrossingCode => c.2.2.2.2.1) := measurable_fst.comp hc4
  have hc5 : Measurable (fun c : CrossingCode => c.2.2.2.2.2) := measurable_snd.comp hc4
  have hE : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) := measurable_fst.comp hc5
  have hY : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) := measurable_snd.comp hc5
  have hdet : Measurable (fun c : CrossingCode => det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2) :=
    (hE.fst.mul hY.snd).sub (hE.snd.mul hY.fst)
  have hbase : MeasurableSet { c : CrossingCode | 0 < c.2.1 ∧ c.2.2.1 ≠ 0 ∧
      c.2.2.1 * det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2 = 1 } :=
    (measurableSet_lt measurable_const hA).inter
      (((ha (measurableSet_singleton 0)).compl).inter ((ha.mul hdet) (measurableSet_singleton 1)))
  have hreg_i : ∀ i : Fin d.period, MeasurableSet
      { c : CrossingCode | c.2.2.2.1 = i.val ∧
        ∃ χ : ℝ, IsScheduleRegular c.2.1 d (i, c.2.2.2.2.1) c.2.2.2.2.2.1 c.2.2.2.2.2.2 χ } := fun i => by
    have hconst_i : Measurable (fun _ : CrossingCode => i) := measurable_const
    have hpt : Measurable (fun c : CrossingCode => (i, c.2.2.2.2.1)) := hconst_i.prodMk htor
    let f1 : ℕ → CrossingCode → ℝ := fun n c =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap c.2.1 d) (scheduleDerivMat c.2.1 d) (i, c.2.2.2.2.1) n) c.2.2.2.2.2.1)) / (n : ℝ)
    let f2 : ℕ → CrossingCode → ℝ := fun n c =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleMap c.2.1 d) (scheduleDerivMat c.2.1 d) (i, c.2.2.2.2.1) n) c.2.2.2.2.2.2)) / (n : ℝ)
    let f3 : ℕ → CrossingCode → ℝ := fun n c =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap c.2.1 d) (scheduleInvDerivMat c.2.1 d) (i, c.2.2.2.2.1) n) c.2.2.2.2.2.1)) / (n : ℝ)
    let f4 : ℕ → CrossingCode → ℝ := fun n c =>
      Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap c.2.1 d) (scheduleInvDerivMat c.2.1 d) (i, c.2.2.2.2.1) n) c.2.2.2.2.2.2)) / (n : ℝ)
    have hnorm_m : Measurable norm2 :=
      Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    have hf1 : ∀ n, Measurable (f1 n) := fun n =>
      (Real.measurable_log.comp (hnorm_m.comp (measurable_matApp_b2a ((measurable_fwdCocycle_b2a d n).comp (hA.prodMk hpt)) hE))).div_const _
    have hf2 : ∀ n, Measurable (f2 n) := fun n =>
      (Real.measurable_log.comp (hnorm_m.comp (measurable_matApp_b2a ((measurable_fwdCocycle_b2a d n).comp (hA.prodMk hpt)) hY))).div_const _
    have hf3 : ∀ n, Measurable (f3 n) := fun n =>
      (Real.measurable_log.comp (hnorm_m.comp (measurable_matApp_b2a ((measurable_bwdCocycle_b2a d n).comp (hA.prodMk hpt)) hE))).div_const _
    have hf4 : ∀ n, Measurable (f4 n) := fun n =>
      (Real.measurable_log.comp (hnorm_m.comp (measurable_matApp_b2a ((measurable_bwdCocycle_b2a d n).comp (hA.prodMk hpt)) hY))).div_const _
    let χcand : CrossingCode → ℝ := fun c => limMetric (fun n => f1 n c)
    have hχ_m : Measurable χcand := measurable_limMetric hf1
    have heq : { c : CrossingCode | c.2.2.2.1 = i.val ∧
          ∃ χ : ℝ, IsScheduleRegular c.2.1 d (i, c.2.2.2.2.1) c.2.2.2.2.2.1 c.2.2.2.2.2.2 χ } =
        { c : CrossingCode | c.2.2.2.1 = i.val } ∩
        { c : CrossingCode | det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2 ≠ 0 } ∩
        { c : CrossingCode | 0 < χcand c } ∩
        { c : CrossingCode | Tendsto (fun n => f1 n c) atTop (𝓝 (χcand c)) } ∩
        { c : CrossingCode | Tendsto (fun n => f2 n c) atTop (𝓝 (-χcand c)) } ∩
        { c : CrossingCode | Tendsto (fun n => f3 n c) atTop (𝓝 (-χcand c)) } ∩
        { c : CrossingCode | Tendsto (fun n => f4 n c) atTop (𝓝 (χcand c)) } := by
      ext c; simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨hi, χ, hχ_pos, hdet_ne, h1, h2, h3, h4⟩
        have hcand : χcand c = χ := limMetric_eq_of_tendsto h1
        rw [hcand]; exact ⟨⟨⟨⟨⟨⟨hi, hdet_ne⟩, hχ_pos⟩, h1⟩, h2⟩, h3⟩, h4⟩
      · rintro ⟨⟨⟨⟨⟨⟨hi, hdet_ne⟩, hχ_pos⟩, h1⟩, h2⟩, h3⟩, h4⟩
        exact ⟨hi, χcand c, hχ_pos, hdet_ne, h1, h2, h3, h4⟩
    rw [heq]
    exact ((((((hidx (measurableSet_singleton i.val)).inter (hdet (measurableSet_singleton 0)).compl).inter
      (measurableSet_lt measurable_const hχ_m)).inter
      (measurableSet_tendsto_real hf1 hχ_m)).inter
      (measurableSet_tendsto_real hf2 hχ_m.neg)).inter
      (measurableSet_tendsto_real hf3 hχ_m.neg)).inter
      (measurableSet_tendsto_real hf4 hχ_m)
  have heq_all : { c : CrossingCode | IsRegCodeAt d c } =
      { c : CrossingCode | 0 < c.2.1 ∧ c.2.2.1 ≠ 0 ∧ c.2.2.1 * det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2 = 1 } ∩
      ⋃ i : Fin d.period, { c : CrossingCode | c.2.2.2.1 = i.val ∧
        ∃ χ : ℝ, IsScheduleRegular c.2.1 d (i, c.2.2.2.2.1) c.2.2.2.2.2.1 c.2.2.2.2.2.2 χ } := by
    ext c; simp only [IsRegCodeAt, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hA0, ha0, hbr, hi, χ, hreg⟩
      exact ⟨⟨hA0, ha0, hbr⟩, ⟨c.2.2.2.1, hi⟩, rfl, χ, hreg⟩
    · rintro ⟨⟨hA0, ha0, hbr⟩, i, hi, χ, hreg⟩
      refine ⟨hA0, ha0, hbr, hi ▸ i.isLt, χ, ?_⟩
      have hfi : (⟨c.2.2.2.1, hi ▸ i.isLt⟩ : Fin d.period) = i := Fin.ext hi
      rwa [hfi]
  rw [heq_all]
  exact hbase.inter (MeasurableSet.iUnion hreg_i)

lemma measurableSet_isRegCode (γ : ℝ) : MeasurableSet { c : CrossingCode | IsRegCode γ c } := by
  have heq : { c : CrossingCode | IsRegCode γ c } =
      ({ c : CrossingCode | c.1 = true } ∩ { c : CrossingCode | IsRegCodeAt (.alternating γ) c }) ∪
      ({ c : CrossingCode | c.1 = false } ∩ { c : CrossingCode | IsRegCodeAt .constant c }) := by
    ext c; cases hc : c.1 <;> simp [IsRegCode, hc]
  rw [heq]
  exact ((measurable_fst (measurableSet_singleton true)).inter (measurableSet_isRegCodeAt (.alternating γ))).union
    ((measurable_fst (measurableSet_singleton false)).inter (measurableSet_isRegCodeAt .constant))

/-- Decode a regular `CrossingCode` with matching label `L` into a `LabeledCrossing γ` with regularity. -/
lemma regular_of_isRegCode_label {γ : ℝ} {L : RigidityLabel γ} {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hreg : IsRegCode γ c) :
    c.2.2.2.1 < L.schedule.period ∧
    (codeToCoord L c).1.1 ∈ scheduleRegSet L.scale L.schedule ∧
    coordToCode L (codeToCoord L c) = c ∧
    ∃ χ : ℝ, IsScheduleRegular L.scale L.schedule (codeToCoord L c).1.1
      (coordE L.scale L.schedule L.multiplier (codeToCoord L c))
      (coordY L.scale L.schedule (codeToCoord L c)) χ := by
  have hb : c.1 = L.schedule.isAlternating := (Prod.mk.inj hlbl).1
  have hA : c.2.1 = L.scale := (Prod.mk.inj (Prod.mk.inj hlbl).2).1
  have ha : c.2.2.1 = L.multiplier := (Prod.mk.inj (Prod.mk.inj hlbl).2).2
  have hAt : IsRegCodeAt L.schedule c := by
    unfold IsRegCode at hreg
    rcases L.valid_schedule with hs | hs
    · rw [hs] at hb ⊢; simp only [SineSchedule.isAlternating] at hb; simpa [hb] using hreg
    · rw [hs] at hb ⊢; simp only [SineSchedule.isAlternating] at hb; simpa [hb] using hreg
  obtain ⟨_, _, hbr, hi, χ, hr⟩ := hAt
  rw [hA] at hr; rw [ha] at hbr
  let X : LabeledCrossing γ :=
    { label := L, point := (⟨c.2.2.2.1, hi⟩, c.2.2.2.2.1),
      E := c.2.2.2.2.2.1, Y := c.2.2.2.2.2.2, bracket_one := hbr }
  have hX_enc : X.encode = c := by
    rcases c with ⟨cb, cA, ca, cidx, ctor, cE, cY⟩
    dsimp only at hb hA ha; subst hb hA ha; rfl
  have h1 := codeToCoord_encode_of_label (L := L) (X := X) rfl hr
  rw [hX_enc] at h1
  refine ⟨hi, h1.2.2, h1.1, χ, ?_⟩
  have hpt : (codeToCoord L c).1.1 = X.point := by
    unfold codeToCoord; dsimp only [X]; exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt hi)) rfl
  have hEY : coordE L.scale L.schedule L.multiplier (codeToCoord L c) = X.E ∧
      coordY L.scale L.schedule (codeToCoord L c) = X.Y := by
    have h := h1.1; rw [← hX_enc] at h
    unfold coordToCode LabeledCrossing.encode at h
    have hEY_pair := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2).2
    exact Prod.mk.inj hEY_pair
  rw [hpt, hEY.1, hEY.2]; exact hr

end SmallParameterStandardMap.Rigidity.R11
