module

public import SmallParameterStandardMap.Rigidity.R11.Step3b4a2_SingleSideEndpoint

@[expose] public section

/-!
# Track 5 (`R11`, Stage 3b4a3): Measurable Lyapunov Exponent Bins, Canonical-Curve Tail Exhaustion, and Date Bounds

Provides the measurable uniform Pesin + canonical-curve tail bins and deterministic date bounds
needed to close `R_t`-invariance (`Step3b4a4`):
1. `lyapExpRaw`, `lyapIdx`, `expBin`: measurable Lyapunov exponent and `(10001/10000)^k` bin index,
   strictly invariant under `codeHeightShift` and `codeShift` on regular codes.
2. `revCurveAt`, `revBaseAt`, `revVelAt`, `revLinVelAt`: measurable reverse-time canonical curve
   positions and velocities on `CrossingCode`, agreeing identically with `mkCurveB (revCrossing X)`.
3. `UnstableBin`, `InitBin`: measurable uniform Pesin + canonical-curve tail bins exhausting
   `IsRegCode γ ∩ fundDomCode γ` (via `norm_Z_lim_sub_linear_le`, `norm_deriv_Γ_C_sub_Y_le`, and
   `deriv_Γ_ne_zero` from `CanonicalCurve.lean`).
4. Deterministic date bounds:
   - `date_ge_and_delta_le_of_initBin`: `n ≥ J` and `exp(-r) ≤ (|a| K_r) exp(-0.999 χ₀ n)` for small `exp(-r)`.
   - `date_diff_bounded_of_unstableBin`: `|k_act| ≤ M_0` deterministically whenever `c' ∈ UnstableBin`
     and `c'_align.E` is close to `U_0`.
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

private lemma norm2_nn_3b4a3 (v : ℝ × ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

private lemma abs_det2_le_3b4a3 (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
    rw [mul_pow]; unfold norm2 normSq2
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    unfold det2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  nlinarith [sq_abs (det2 u v), mul_nonneg (norm2_nn_3b4a3 u) (norm2_nn_3b4a3 v)]

private lemma norm2_add_le_3b4a3 (u v : ℝ × ℝ) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have hdot : u.1 * v.1 + u.2 * v.2 ≤ norm2 u * norm2 v := by
    have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
      rw [mul_pow]; unfold norm2 normSq2
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm2_nn_3b4a3 u) (norm2_nn_3b4a3 v))
  have hsq : (norm2 (u + v)) ^ 2 ≤ (norm2 u + norm2 v) ^ 2 := by
    unfold norm2 normSq2 at hdot ⊢
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), add_sq,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    simp only [Prod.fst_add, Prod.snd_add]; nlinarith
  nlinarith [norm2_nn_3b4a3 (u + v), norm2_nn_3b4a3 u, norm2_nn_3b4a3 v]

private lemma stepFwd_iter_label_3b4a3 {γ : ℝ} (X : LabeledCrossing γ) (m : ℕ) :
    (LabeledCrossing.stepFwd^[m] X).label = X.label := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih

/-! ### 1. Measurable Lyapunov Exponent & `(10001 / 10000)^k` Bin Index -/

/-- Base `1.0001` for logarithmic Lyapunov exponent bins. -/
def binBase : ℝ := 10001 / 10000

lemma binBase_gt_one : 1 < binBase := by unfold binBase; norm_num

lemma log_binBase_pos : 0 < Real.log binBase := Real.log_pos binBase_gt_one

/-- Bin exponent `χ₀(k) = (10001 / 10000)^k > 0`. -/
def expBin (k : ℤ) : ℝ := binBase ^ k

lemma expBin_pos (k : ℤ) : 0 < expBin k := zpow_pos (by linarith [binBase_gt_one]) k

/-- Measurable Lyapunov exponent on `CrossingCode` extracted from forward `E`-growth. -/
def lyapExpRaw (γ : ℝ) (c : CrossingCode) : ℝ :=
  limMetric (fun n : ℕ => Real.log (norm2 (codeShift γ (n : ℤ) c).2.2.2.2.2.1) / (n : ℝ))

lemma measurable_lyapExpRaw (γ : ℝ) : Measurable (lyapExpRaw γ) := by
  refine measurable_limMetric fun n => ?_
  have hE : Measurable (fun c : CrossingCode => (codeShift γ (n : ℤ) c).2.2.2.2.2.1) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_codeShift γ (n : ℤ))
  have hnorm : Measurable (fun c : CrossingCode => norm2 (codeShift γ (n : ℤ) c).2.2.2.2.2.1) := by
    unfold norm2 normSq2
    exact Real.continuous_sqrt.measurable.comp ((hE.fst.pow_const 2).add (hE.snd.pow_const 2))
  exact (Real.measurable_log.comp hnorm).div_const (n : ℝ)

/-- Measurable integer bin index `k = ⌊log χ / log(1.0001)⌋`. -/
def lyapIdx (γ : ℝ) (c : CrossingCode) : ℤ :=
  Int.floor (Real.log (lyapExpRaw γ c) / Real.log binBase)

lemma measurable_lyapIdx (γ : ℝ) : Measurable (lyapIdx γ) :=
  Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_lyapExpRaw γ)).div_const _)

lemma lyapExpRaw_eq_of_regular {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    lyapExpRaw γ X.encode = χ := by
  unfold lyapExpRaw
  refine limMetric_eq_of_tendsto ?_
  have hE_eq : ∀ n : ℕ, (codeShift γ (n : ℤ) X.encode).2.2.2.2.2.1 =
      matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
        (scheduleDerivMat X.label.scale X.label.schedule) X.point n) X.E := fun n => by
    rw [codeShift_encode]
    change (LabeledCrossing.stepFwd^[n] X).E = _
    have hpt_E : ∀ m : ℕ,
        (LabeledCrossing.stepFwd^[m] X).label = X.label ∧
        (LabeledCrossing.stepFwd^[m] X).point.1.val = ((scheduleMap X.label.scale X.label.schedule)^[m] X.point).1.val ∧
        (LabeledCrossing.stepFwd^[m] X).point.2 = ((scheduleMap X.label.scale X.label.schedule)^[m] X.point).2 ∧
        (LabeledCrossing.stepFwd^[m] X).E =
          matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
            (scheduleDerivMat X.label.scale X.label.schedule) X.point m) X.E := fun m => by
      induction m with
      | zero => exact ⟨rfl, rfl, rfl, by simp [cocycleProdGen, matApp]⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rcases hU : LabeledCrossing.stepFwd^[m] X with ⟨LU, ptU, EU, YU, brU⟩
        rw [hU] at ih; dsimp only at ih
        obtain ⟨hl, hi, hp, hE⟩ := ih
        subst hl
        have hpt_eq : ptU = (scheduleMap X.label.scale X.label.schedule)^[m] X.point :=
          Prod.ext (Fin.ext hi) hp
        refine ⟨rfl, by rw [← hpt_eq]; rfl, by rw [← hpt_eq]; rfl, ?_⟩
        change matApp (scheduleDerivMat X.label.scale X.label.schedule ptU) EU = _
        rw [hpt_eq, hE, cocycleProdGen, matApp_mul]
    exact (hpt_E n).2.2.2
  simp_rw [hE_eq]
  exact hreg.2.2.1

lemma expBin_lyapIdx_bounds {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    expBin (lyapIdx γ X.encode) ≤ χ ∧ χ ≤ binBase * expBin (lyapIdx γ X.encode) := by
  have hχ_pos : 0 < χ := hreg.1
  have hl : lyapExpRaw γ X.encode = χ := lyapExpRaw_eq_of_regular hreg
  have hk_def : lyapIdx γ X.encode = Int.floor (Real.log χ / Real.log binBase) := by
    unfold lyapIdx; rw [hl]
  set k := lyapIdx γ X.encode
  have hfl1 : (k : ℝ) ≤ Real.log χ / Real.log binBase := by rw [hk_def]; exact Int.floor_le _
  have hfl2 : Real.log χ / Real.log binBase < (k : ℝ) + 1 := by rw [hk_def]; exact Int.lt_floor_add_one _
  have hlb := log_binBase_pos
  have h1 : (k : ℝ) * Real.log binBase ≤ Real.log χ := (le_div_iff₀ hlb).mp hfl1
  have h2 : Real.log χ ≤ ((k : ℝ) + 1) * Real.log binBase := ((div_lt_iff₀ hlb).mp hfl2).le
  have hexp_k : expBin k = Real.exp ((k : ℝ) * Real.log binBase) := by
    unfold expBin
    rw [← Real.rpow_intCast binBase k, Real.rpow_def_of_pos (by linarith [binBase_gt_one])]; ring_nf
  have hexp_k1 : binBase * expBin k = Real.exp (((k : ℝ) + 1) * Real.log binBase) := by
    rw [hexp_k, show ((k : ℝ) + 1) * Real.log binBase = Real.log binBase + (k : ℝ) * Real.log binBase by ring,
      Real.exp_add, Real.exp_log (by linarith [binBase_gt_one])]
  constructor
  · rw [hexp_k, ← Real.exp_log hχ_pos]; exact Real.exp_le_exp.mpr h1
  · rw [hexp_k1, ← Real.exp_log hχ_pos]; exact Real.exp_le_exp.mpr h2

lemma lyapIdx_codeToFund_heightShift {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (r : ℝ) :
    lyapIdx γ (codeToFund γ (codeHeightShift r c)) = lyapIdx γ c := by
  obtain ⟨X, χ, hXL, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  let Y := X.heightShift r
  have hr_h : IsScheduleRegular Y.label.scale Y.label.schedule Y.point Y.E Y.Y χ :=
    isScheduleRegular_heightShift hreg r
  obtain ⟨n, hn⟩ := exists_shiftDate_eq_codeToFund Y hr_h
  have hreg_n := isScheduleRegular_shiftDate hr_h n
  have heq : codeToFund γ (codeHeightShift r c) = (Y.shiftDate n).encode := by
    rw [← hX_enc, codeHeightShift_encode, hn]
  unfold lyapIdx
  rw [heq, ← hX_enc, lyapExpRaw_eq_of_regular hreg_n, lyapExpRaw_eq_of_regular hreg]

/-! ### 2. Measurable Reverse-Time Canonical Curve Evaluation on `CrossingCode` -/

/-- Reversed sheet index of `c : CrossingCode` for fixed label `L`. -/
def revIdxOf {γ : ℝ} (L : RigidityLabel γ) (c : CrossingCode) : Fin L.schedule.period :=
  revSheet L.schedule ⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩

/-- Measurable step-`m` point `C_rev.Γ m t` along the reverse canonical stable curve of `c`. -/
def revCurveAt {γ : ℝ} (L : RigidityLabel γ) (t : ℝ) (m : ℕ) (c : CrossingCode) : ℝ × ℝ :=
  let ir := revIdxOf L c
  let z0 := torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)
  let Y0 := swap2 c.2.2.2.2.2.1
  scheduleLiftIter L.scale L.schedule ir.val m (curve0Raw (scheduleKickSeq L.scale L.schedule ir.val) z0 Y0 t)

/-- Measurable step-`m` base orbit `C_rev.Γ m 0`. -/
def revBaseAt {γ : ℝ} (L : RigidityLabel γ) (m : ℕ) (c : CrossingCode) : ℝ × ℝ :=
  let ir := revIdxOf L c
  let z0 := torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)
  scheduleLiftIter L.scale L.schedule ir.val m z0

/-- Measurable step-`m` velocity `deriv (C_rev.Γ m) t`. -/
def revVelAt {γ : ℝ} (L : RigidityLabel γ) (t : ℝ) (m : ℕ) (c : CrossingCode) : ℝ × ℝ :=
  let ir := revIdxOf L c
  let z0 := torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)
  let Y0 := swap2 c.2.2.2.2.2.1
  matApp (scheduleLiftDerivIter L.scale L.schedule ir.val m
    (curve0Raw (scheduleKickSeq L.scale L.schedule ir.val) z0 Y0 t))
    (vel0Raw (scheduleKickSeq L.scale L.schedule ir.val) z0 Y0 t)

/-- Measurable step-`m` linearized velocity `matApp (DF^m(C_rev.Γ 0 0)) Y_rev`. -/
def revLinVelAt {γ : ℝ} (L : RigidityLabel γ) (m : ℕ) (c : CrossingCode) : ℝ × ℝ :=
  let ir := revIdxOf L c
  let z0 := torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)
  let Y0 := swap2 c.2.2.2.2.2.1
  matApp (scheduleLiftDerivIter L.scale L.schedule ir.val m z0) Y0

private lemma measurable_scheduleLiftIter_fixed (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (m : ℕ) :
    Measurable (scheduleLiftIter A d i₀ m) := by
  induction m with
  | zero => exact measurable_id
  | succ m ih =>
    have hstep : Continuous (scheduleLift A d (i₀ + m)) := by
      unfold scheduleLift
      exact ((((continuous_const.mul continuous_fst).add
        (continuous_const.mul (Real.continuous_sin.comp continuous_fst))).sub continuous_snd)).prodMk
        continuous_fst
    exact hstep.measurable.comp ih

private lemma measurable_scheduleLiftDerivIter_app_fixed (A : ℝ) (d : SineSchedule) (i₀ : ℤ) (m : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => matApp (scheduleLiftDerivIter A d i₀ m p.1) p.2) := by
  induction m with
  | zero => simpa [scheduleLiftDerivIter, matApp] using measurable_snd
  | succ m ih =>
    have hiter : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => scheduleLiftIter A d i₀ m p.1) :=
      (measurable_scheduleLiftIter_fixed A d i₀ m).comp measurable_fst
    have hcos : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        2 + A * d.entry (i₀ + m).natAbs * Real.cos (scheduleLiftIter A d i₀ m p.1).1) :=
      measurable_const.add (measurable_const.mul (Real.continuous_cos.measurable.comp hiter.fst))
    have hmul : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => matApp (scheduleLiftDerivIter A d i₀ (m + 1) p.1) p.2) =
        fun p => matApp (scheduleLiftDeriv A d (i₀ + m) (scheduleLiftIter A d i₀ m p.1))
          (matApp (scheduleLiftDerivIter A d i₀ m p.1) p.2) :=
      funext fun p => by simp [scheduleLiftDerivIter, matApp_mul]
    rw [hmul]
    unfold scheduleLiftDeriv matApp
    exact ((hcos.mul ih.fst).add (measurable_const.mul ih.snd)).prodMk
      ((measurable_const.mul ih.fst).add (measurable_const.mul ih.snd))

private lemma measurable_fin_split {γ : ℝ} (L : RigidityLabel γ) {β : Type*} [MeasurableSpace β]
    (f : Fin L.schedule.period → CrossingCode → β) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun c : CrossingCode => f (revIdxOf L c) c) := by
  have hir : Measurable (revIdxOf L) :=
    (measurable_of_countable (fun n : ℕ =>
      revSheet L.schedule ⟨n % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩)).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  intro S hS
  have hpre : (fun c => f (revIdxOf L c) c) ⁻¹' S =
      ⋃ i : Fin L.schedule.period, (revIdxOf L ⁻¹' {i}) ∩ (f i ⁻¹' S) := by
    ext c; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun i => (hir (measurableSet_singleton i)).inter (hf i hS)

private lemma measurable_rev_inputs :
    Measurable (fun c : CrossingCode => torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)) ∧
    Measurable (fun c : CrossingCode => swap2 c.2.2.2.2.2.1) := by
  have hpt : Measurable (fun c : CrossingCode => c.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hE : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact ⟨measurable_torusCanonLift.comp (hpt.snd.prodMk hpt.fst), hE.snd.prodMk hE.fst⟩

lemma measurable_revCurveAt {γ : ℝ} (L : RigidityLabel γ) (t : ℝ) (m : ℕ) :
    Measurable (revCurveAt L t m) := by
  refine measurable_fin_split L (fun i c =>
    scheduleLiftIter L.scale L.schedule i.val m
      (curve0Raw (scheduleKickSeq L.scale L.schedule i.val)
        (torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)) (swap2 c.2.2.2.2.2.1) t)) fun i => ?_
  have hin := measurable_rev_inputs
  have hc0 : Measurable (fun c : CrossingCode =>
      curve0Raw (scheduleKickSeq L.scale L.schedule i.val)
        (torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)) (swap2 c.2.2.2.2.2.1) t) := by
    change Measurable ((fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
        curve0Raw (scheduleKickSeq p.1 L.schedule i.val) p.2.1 p.2.2.1 p.2.2.2) ∘
      fun c : CrossingCode => (L.scale, torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1), swap2 c.2.2.2.2.2.1, t))
    exact (measurable_curve0Raw_1d2 L.schedule i).comp
      (measurable_const.prodMk (hin.1.prodMk (hin.2.prodMk measurable_const)))
  exact (measurable_scheduleLiftIter_fixed L.scale L.schedule i.val m).comp hc0

lemma measurable_revBaseAt {γ : ℝ} (L : RigidityLabel γ) (m : ℕ) :
    Measurable (revBaseAt L m) := by
  refine measurable_fin_split L (fun i c =>
    scheduleLiftIter L.scale L.schedule i.val m (torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1))) fun i => ?_
  exact (measurable_scheduleLiftIter_fixed L.scale L.schedule i.val m).comp measurable_rev_inputs.1

lemma measurable_revVelAt {γ : ℝ} (L : RigidityLabel γ) (t : ℝ) (m : ℕ) :
    Measurable (revVelAt L t m) := by
  refine measurable_fin_split L (fun i c =>
    matApp (scheduleLiftDerivIter L.scale L.schedule i.val m
      (curve0Raw (scheduleKickSeq L.scale L.schedule i.val)
        (torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)) (swap2 c.2.2.2.2.2.1) t))
      (vel0Raw (scheduleKickSeq L.scale L.schedule i.val)
        (torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)) (swap2 c.2.2.2.2.2.1) t)) fun i => ?_
  have hin := measurable_rev_inputs
  have hc0 : Measurable (fun c : CrossingCode =>
      curve0Raw (scheduleKickSeq L.scale L.schedule i.val)
        (torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)) (swap2 c.2.2.2.2.2.1) t) := by
    change Measurable ((fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
        curve0Raw (scheduleKickSeq p.1 L.schedule i.val) p.2.1 p.2.2.1 p.2.2.2) ∘
      fun c : CrossingCode => (L.scale, torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1), swap2 c.2.2.2.2.2.1, t))
    exact (measurable_curve0Raw_1d2 L.schedule i).comp
      (measurable_const.prodMk (hin.1.prodMk (hin.2.prodMk measurable_const)))
  have hv0 : Measurable (fun c : CrossingCode =>
      vel0Raw (scheduleKickSeq L.scale L.schedule i.val)
        (torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1)) (swap2 c.2.2.2.2.2.1) t) := by
    change Measurable ((fun p : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
        vel0Raw (scheduleKickSeq p.1 L.schedule i.val) p.2.1 p.2.2.1 p.2.2.2) ∘
      fun c : CrossingCode => (L.scale, torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1), swap2 c.2.2.2.2.2.1, t))
    exact (measurable_vel0Raw_1d2 L.schedule i).comp
      (measurable_const.prodMk (hin.1.prodMk (hin.2.prodMk measurable_const)))
  exact (measurable_scheduleLiftDerivIter_app_fixed L.scale L.schedule i.val m).comp (hc0.prodMk hv0)

lemma measurable_revLinVelAt {γ : ℝ} (L : RigidityLabel γ) (m : ℕ) :
    Measurable (revLinVelAt L m) := by
  refine measurable_fin_split L (fun i c =>
    matApp (scheduleLiftDerivIter L.scale L.schedule i.val m
      (torusCanonLift (c.2.2.2.2.1.2, c.2.2.2.2.1.1))) (swap2 c.2.2.2.2.2.1)) fun i => ?_
  have hin := measurable_rev_inputs
  exact (measurable_scheduleLiftDerivIter_app_fixed L.scale L.schedule i.val m).comp (hin.1.prodMk hin.2)

lemma revCurve_eq_mkCurveB {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (t : ℝ) (m : ℕ) :
    let X_rev := revCrossing X
    let C_rev := mkCurveB X_rev (isScheduleRegular_scheduleRev_iff.mpr hreg)
    revCurveAt X.label t m X.encode = C_rev.Γ m t ∧
    revBaseAt X.label m X.encode = C_rev.Γ m 0 ∧
    revVelAt X.label t m X.encode = deriv (C_rev.Γ m) t ∧
    revLinVelAt X.label m X.encode =
      matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m (C_rev.Γ 0 0))
        X_rev.Y := by
  intro X_rev C_rev
  have hir : revIdxOf X.label X.encode = X_rev.point.1 := by
    unfold revIdxOf LabeledCrossing.encode
    dsimp only [X_rev, revCrossing, scheduleRev]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt X.point.1.isLt)
  have hrev_reg : IsScheduleRegular X_rev.label.scale X_rev.label.schedule X_rev.point X_rev.E X_rev.Y χ :=
    isScheduleRegular_scheduleRev_iff.mpr hreg
  let D := mkRegularOrbitData X_rev.label.scale_pos X_rev.label.multiplier_ne_zero
    (radianLiftProj_torusCanonLift X_rev.point.2) hrev_reg X_rev.bracket_one
  have hc0 : curve0Raw (scheduleKickSeq X_rev.label.scale X_rev.label.schedule X_rev.point.1.val)
      (torusCanonLift X_rev.point.2) X_rev.Y t = C_rev.Γ 0 t := curve0Raw_eq_Γ D t
  have hv0 : vel0Raw (scheduleKickSeq X_rev.label.scale X_rev.label.schedule X_rev.point.1.val)
      (torusCanonLift X_rev.point.2) X_rev.Y t = deriv (C_rev.Γ 0) t := vel0Raw_eq_deriv_Γ D t
  have hΓ_iter : ∀ (s : ℝ) (k : ℕ),
      scheduleLiftIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val k (C_rev.Γ 0 s) =
        C_rev.Γ k s := fun s k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [scheduleLiftIter, ih, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, C_rev.transport]
  have hvel_iter : ∀ (k : ℕ),
      matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val k (C_rev.Γ 0 t))
        (deriv (C_rev.Γ 0) t) = deriv (C_rev.Γ k) t := fun k => by
    induction k with
    | zero => simp [scheduleLiftDerivIter, matApp]
    | succ k ih =>
      rw [scheduleLiftDerivIter, matApp_mul, ih, hΓ_iter t k]
      have hfun : C_rev.Γ ((k + 1 : ℕ) : ℤ) =
          fun s => scheduleLift X_rev.label.scale X_rev.label.schedule (X_rev.point.1.val + (k : ℤ)) (C_rev.Γ k s) :=
        funext fun s => by rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]; exact C_rev.transport (k : ℤ) s
      rw [hfun]
      have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (C_rev.Γ k t) := hasFDerivAt_fst
      have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (C_rev.Γ k t) := hasFDerivAt_snd
      have ha := hfst.const_mul (2 : ℝ)
      have hb : HasFDerivAt (fun p : ℝ × ℝ =>
            X_rev.label.scale * X_rev.label.schedule.entry (X_rev.point.1.val + (k : ℤ)).natAbs * Real.sin p.1)
          ((X_rev.label.scale * X_rev.label.schedule.entry (X_rev.point.1.val + (k : ℤ)).natAbs * Real.cos (C_rev.Γ k t).1) •
            ContinuousLinearMap.fst ℝ ℝ ℝ) (C_rev.Γ k t) := by
        have h1 := ((Real.hasDerivAt_sin (C_rev.Γ k t).1).comp_hasFDerivAt (C_rev.Γ k t) hfst).const_mul
          (X_rev.label.scale * X_rev.label.schedule.entry (X_rev.point.1.val + (k : ℤ)).natAbs)
        rwa [smul_smul] at h1
      have hprod := ((ha.add hb).sub hsnd).prodMk hfst
      have hclm : (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (X_rev.label.scale * X_rev.label.schedule.entry (X_rev.point.1.val + (k : ℤ)).natAbs * Real.cos (C_rev.Γ k t).1) •
            ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) =
          matToCLM (scheduleLiftDeriv X_rev.label.scale X_rev.label.schedule (X_rev.point.1.val + (k : ℤ)) (C_rev.Γ k t)) := by
        apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
        ext <;> (simp [matToCLM, matApp, scheduleLiftDeriv]; try ring)
      rw [hclm] at hprod
      have hcomp := hprod.comp_hasDerivAt t ((C_rev.analytic k t (mem_univ t)).differentiableAt.hasDerivAt)
      exact hcomp.deriv.symm
  have hir_val : (revIdxOf X.label X.encode).val = X_rev.point.1.val := congrArg Fin.val hir
  have hbase : torusCanonLift X_rev.point.2 = C_rev.Γ 0 0 := C_rev.base.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold revCurveAt; dsimp only; rw [hir_val]; exact (congrArg _ hc0).trans (hΓ_iter t m)
  · unfold revBaseAt; dsimp only; rw [hir_val]; exact (congrArg _ hbase).trans (hΓ_iter 0 m)
  · unfold revVelAt; dsimp only; rw [hir_val]
    change matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m
      (curve0Raw (scheduleKickSeq X_rev.label.scale X_rev.label.schedule X_rev.point.1.val)
        (torusCanonLift X_rev.point.2) X_rev.Y t))
      (vel0Raw (scheduleKickSeq X_rev.label.scale X_rev.label.schedule X_rev.point.1.val)
        (torusCanonLift X_rev.point.2) X_rev.Y t) = _
    rw [hc0, hv0]; exact hvel_iter m
  · unfold revLinVelAt; dsimp only; rw [hir_val]
    change matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m
      (torusCanonLift X_rev.point.2)) X_rev.Y = _
    exact congrArg (fun z => matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m z) X_rev.Y) hbase

/-! ### 3. Measurable `UnstableBin` and `InitBin` & Exhaustion -/

/-- Single-side uniform Pesin + canonical-curve tail bin for bin index `k : ℤ` and constant `K : ℕ`. -/
def UnstableBin {γ : ℝ} (L : RigidityLabel γ) (t : ℝ) (k : ℤ) (K : ℕ) : Set CrossingCode :=
  let χ₀ := expBin k
  let Kr : ℝ := (K : ℝ) + 1
  { c | labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) ∧
    IsRegCode γ c ∧ c ∈ fundDomCode γ ∧ lyapIdx γ c = k ∧
    (∀ m : ℕ, norm2 (codeShift γ (-(m : ℤ)) c).2.2.2.2.2.1 ≤ Kr * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) ∧
    (∀ m : ℕ, norm2 (codeShift γ (-(m : ℤ)) c).2.2.2.2.2.2 ≤ Kr * Real.exp ((1001 / 1000) * χ₀ * (m : ℝ))) ∧
    (∀ m : ℕ, norm2 (codeShift γ (m : ℤ) c).2.2.2.2.2.2 ≤ Kr * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) ∧
    (Kr⁻¹ ≤ norm2 (unstableShiftRaw γ t c).2.2.2.2.2.1 ∧ norm2 (unstableShiftRaw γ t c).2.2.2.2.2.1 ≤ Kr) ∧
    (∀ m : ℕ, norm2 (revCurveAt L t m c - revBaseAt L m c) + norm2 (revVelAt L t m c) ≤
      Kr * Real.exp (-(86 / 100) * χ₀ * (m : ℝ))) ∧
    (∀ m : ℕ, norm2 (revCurveAt L t m c - revBaseAt L m c - t • revLinVelAt L m c) +
      norm2 (revVelAt L t m c - revLinVelAt L m c) ≤ Kr * Real.exp (-(1718 / 1000) * χ₀ * (m : ℝ))) }

/-- Initial-date uniform Pesin bin for bin index `k : ℤ` and constant `K : ℕ`. -/
def InitBin {γ : ℝ} (L : RigidityLabel γ) (k : ℤ) (K : ℕ) : Set CrossingCode :=
  let χ₀ := expBin k
  let Kr : ℝ := (K : ℝ) + 1
  { c | labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) ∧
    IsRegCode γ c ∧ lyapIdx γ c = k ∧
    (∀ m : ℕ, norm2 (codeShift γ (m : ℤ) c).2.2.2.2.2.1 ≤ Kr * Real.exp ((1001 / 1000) * χ₀ * (m : ℝ))) ∧
    (∀ m : ℕ, norm2 (codeShift γ (m : ℤ) c).2.2.2.2.2.2 ≤ Kr * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) ∧
    (∀ m : ℕ, norm2 (codeShift γ (-(m : ℤ)) c).2.2.2.2.2.1 ≤ Kr * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ))) }

private lemma measurable_norm2_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ × ℝ} (hf : Measurable f) :
    Measurable (fun x => norm2 (f x)) := by
  unfold norm2 normSq2
  exact Real.continuous_sqrt.measurable.comp ((hf.fst.pow_const 2).add (hf.snd.pow_const 2))

private lemma measurable_sub_fn {α : Type*} [MeasurableSpace α] {f g : α → ℝ × ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x - g x) := hf.sub hg

private lemma measurable_smul_fn {α : Type*} [MeasurableSpace α] (t : ℝ) {f : α → ℝ × ℝ}
    (hf : Measurable f) : Measurable (fun x => t • f x) :=
  (continuous_const_smul t).measurable.comp hf

private lemma measurable_add_real_fn {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x + g x) := hf.add hg

lemma measurableSet_unstableBin {γ : ℝ} (L : RigidityLabel γ) (t : ℝ) (k : ℤ) (K : ℕ) :
    MeasurableSet (UnstableBin L t k K) := by
  let S_lbl : Set CrossingCode := { c | labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) }
  let S_reg : Set CrossingCode := { c | IsRegCode γ c }
  let S_fd : Set CrossingCode := fundDomCode γ
  let S_idx : Set CrossingCode := { c | lyapIdx γ c = k }
  let S1 : Set CrossingCode := ⋂ m : ℕ, { c | norm2 (codeShift γ (-(m : ℤ)) c).2.2.2.2.2.1 ≤
      ((K : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin k * (m : ℝ)) }
  let S2 : Set CrossingCode := ⋂ m : ℕ, { c | norm2 (codeShift γ (-(m : ℤ)) c).2.2.2.2.2.2 ≤
      ((K : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin k * (m : ℝ)) }
  let S3 : Set CrossingCode := ⋂ m : ℕ, { c | norm2 (codeShift γ (m : ℤ) c).2.2.2.2.2.2 ≤
      ((K : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin k * (m : ℝ)) }
  let S4 : Set CrossingCode := { c | ((K : ℝ) + 1)⁻¹ ≤ norm2 (unstableShiftRaw γ t c).2.2.2.2.2.1 ∧
      norm2 (unstableShiftRaw γ t c).2.2.2.2.2.1 ≤ ((K : ℝ) + 1) }
  let S5 : Set CrossingCode := ⋂ m : ℕ, { c | norm2 (revCurveAt L t m c - revBaseAt L m c) + norm2 (revVelAt L t m c) ≤
      ((K : ℝ) + 1) * Real.exp (-(86 / 100) * expBin k * (m : ℝ)) }
  let S6 : Set CrossingCode := ⋂ m : ℕ, { c | norm2 (revCurveAt L t m c - revBaseAt L m c - t • revLinVelAt L m c) +
      norm2 (revVelAt L t m c - revLinVelAt L m c) ≤ ((K : ℝ) + 1) * Real.exp (-(1718 / 1000) * expBin k * (m : ℝ)) }
  have hUn : UnstableBin L t k K = S_lbl ∩ (S_reg ∩ (S_fd ∩ (S_idx ∩
      (S1 ∩ (S2 ∩ (S3 ∩ (S4 ∩ (S5 ∩ S6)))))))) := by
    ext c
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨h0, h1, h2, h3, mem_iInter.mpr h4, mem_iInter.mpr h5, mem_iInter.mpr h6, h7,
        mem_iInter.mpr h8, mem_iInter.mpr h9⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨h0, h1, h2, h3, mem_iInter.mp h4, mem_iInter.mp h5, mem_iInter.mp h6, h7,
        mem_iInter.mp h8, mem_iInter.mp h9⟩
  rw [hUn]
  have hm_lbl : MeasurableSet S_lbl := measurable_labelCodeOf (measurableSet_singleton _)
  have hm_idx : MeasurableSet S_idx := (measurable_lyapIdx γ) (measurableSet_singleton k)
  have hm_shE : ∀ j : ℤ, Measurable (fun c : CrossingCode => norm2 (codeShift γ j c).2.2.2.2.2.1) := fun j =>
    measurable_norm2_comp ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_codeShift γ j))
  have hm_shY : ∀ j : ℤ, Measurable (fun c : CrossingCode => norm2 (codeShift γ j c).2.2.2.2.2.2) := fun j =>
    measurable_norm2_comp ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_codeShift γ j))
  have hm_uE : Measurable (fun c : CrossingCode => norm2 (unstableShiftRaw γ t c).2.2.2.2.2.1) :=
    measurable_norm2_comp ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp
      (measurable_unstableShiftRaw_comp_3b γ measurable_const measurable_id))
  have hm_c1 : ∀ m : ℕ, Measurable (fun c : CrossingCode =>
      norm2 (revCurveAt L t m c - revBaseAt L m c) + norm2 (revVelAt L t m c)) := fun m =>
    measurable_add_real_fn
      (measurable_norm2_comp (measurable_sub_fn (measurable_revCurveAt L t m) (measurable_revBaseAt L m)))
      (measurable_norm2_comp (measurable_revVelAt L t m))
  have hm_c2 : ∀ m : ℕ, Measurable (fun c : CrossingCode =>
      norm2 (revCurveAt L t m c - revBaseAt L m c - t • revLinVelAt L m c) +
      norm2 (revVelAt L t m c - revLinVelAt L m c)) := fun m =>
    measurable_add_real_fn
      (measurable_norm2_comp (measurable_sub_fn
        (measurable_sub_fn (measurable_revCurveAt L t m) (measurable_revBaseAt L m))
        (measurable_smul_fn t (measurable_revLinVelAt L m))))
      (measurable_norm2_comp (measurable_sub_fn (measurable_revVelAt L t m) (measurable_revLinVelAt L m)))
  have hS1 : MeasurableSet S1 := MeasurableSet.iInter fun m => measurableSet_le (hm_shE (-(m : ℤ))) measurable_const
  have hS2 : MeasurableSet S2 := MeasurableSet.iInter fun m => measurableSet_le (hm_shY (-(m : ℤ))) measurable_const
  have hS3 : MeasurableSet S3 := MeasurableSet.iInter fun m => measurableSet_le (hm_shY (m : ℤ)) measurable_const
  have hS4 : MeasurableSet S4 := (measurableSet_le measurable_const hm_uE).inter (measurableSet_le hm_uE measurable_const)
  have hS5 : MeasurableSet S5 := MeasurableSet.iInter fun m => measurableSet_le (hm_c1 m) measurable_const
  have hS6 : MeasurableSet S6 := MeasurableSet.iInter fun m => measurableSet_le (hm_c2 m) measurable_const
  exact hm_lbl.inter ((measurableSet_isRegCode γ).inter ((measurableSet_fundDomCode γ).inter
    (hm_idx.inter (hS1.inter (hS2.inter (hS3.inter (hS4.inter (hS5.inter hS6))))))))

lemma measurableSet_initBin {γ : ℝ} (L : RigidityLabel γ) (k : ℤ) (K : ℕ) :
    MeasurableSet (InitBin L k K) := by
  let S_lbl : Set CrossingCode := { c | labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier) }
  let S_reg : Set CrossingCode := { c | IsRegCode γ c }
  let S_idx : Set CrossingCode := { c | lyapIdx γ c = k }
  let S1 : Set CrossingCode := ⋂ m : ℕ, { c | norm2 (codeShift γ (m : ℤ) c).2.2.2.2.2.1 ≤
      ((K : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin k * (m : ℝ)) }
  let S2 : Set CrossingCode := ⋂ m : ℕ, { c | norm2 (codeShift γ (m : ℤ) c).2.2.2.2.2.2 ≤
      ((K : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin k * (m : ℝ)) }
  let S3 : Set CrossingCode := ⋂ m : ℕ, { c | norm2 (codeShift γ (-(m : ℤ)) c).2.2.2.2.2.1 ≤
      ((K : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin k * (m : ℝ)) }
  have hIn : InitBin L k K = S_lbl ∩ (S_reg ∩ (S_idx ∩ (S1 ∩ (S2 ∩ S3)))) := by
    ext c
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨h0, h1, h2, mem_iInter.mpr h3, mem_iInter.mpr h4, mem_iInter.mpr h5⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨h0, h1, h2, mem_iInter.mp h3, mem_iInter.mp h4, mem_iInter.mp h5⟩
  rw [hIn]
  have hm_lbl : MeasurableSet S_lbl := measurable_labelCodeOf (measurableSet_singleton _)
  have hm_idx : MeasurableSet S_idx := (measurable_lyapIdx γ) (measurableSet_singleton k)
  have hm_shE : ∀ j : ℤ, Measurable (fun c : CrossingCode => norm2 (codeShift γ j c).2.2.2.2.2.1) := fun j =>
    measurable_norm2_comp ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_codeShift γ j))
  have hm_shY : ∀ j : ℤ, Measurable (fun c : CrossingCode => norm2 (codeShift γ j c).2.2.2.2.2.2) := fun j =>
    measurable_norm2_comp ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_codeShift γ j))
  have hS1 : MeasurableSet S1 := MeasurableSet.iInter fun m => (hm_shE (m : ℤ)) measurableSet_Iic
  have hS2 : MeasurableSet S2 := MeasurableSet.iInter fun m => (hm_shY (m : ℤ)) measurableSet_Iic
  have hS3 : MeasurableSet S3 := MeasurableSet.iInter fun m => (hm_shE (-(m : ℤ))) measurableSet_Iic
  exact hm_lbl.inter ((measurableSet_isRegCode γ).inter (hm_idx.inter (hS1.inter (hS2.inter hS3))))

private lemma exists_const_exp_of_log_tendsto {f : ℕ → ℝ} {a b : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hlim : Tendsto (fun n : ℕ => Real.log (f n) / (n : ℝ)) atTop (𝓝 a)) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ C * Real.exp (b * (n : ℝ)) := by
  have hev := hlim.eventually (gt_mem_nhds hab)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let C_fin : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun n => f n * Real.exp (-b * (n : ℝ)))
  refine ⟨max 1 C_fin, by positivity, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle : f n * Real.exp (-b * (n : ℝ)) ≤ max 1 C_fin :=
      (Finset.le_sup' (fun m => f m * Real.exp (-b * (m : ℝ))) hmem).trans (le_max_right _ _)
    calc f n = (f n * Real.exp (-b * (n : ℝ))) * Real.exp (b * (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ max 1 C_fin * Real.exp (b * (n : ℝ)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  · have hge : N ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    by_cases hf0 : f n = 0
    · rw [hf0]; positivity
    · have hf_pos : 0 < f n := lt_of_le_of_ne (hf n) (Ne.symm hf0)
      have hlog : Real.log (f n) < b * (n : ℝ) := (div_lt_iff₀ hn_pos).mp (hN n hge)
      calc f n = Real.exp (Real.log (f n)) := (Real.exp_log hf_pos).symm
        _ ≤ Real.exp (b * (n : ℝ)) := Real.exp_le_exp.mpr hlog.le
        _ ≤ max 1 C_fin * Real.exp (b * (n : ℝ)) :=
            le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)

private lemma norm2_le_sqrt2_norm_toC2 (v : ℝ × ℝ) : norm2 v ≤ Real.sqrt 2 * ‖toC2 v‖ := by
  have h1 : |v.1| ≤ ‖toC2 v‖ := by
    have := norm_fst_le (toC2 v)
    simp only [toC2, Complex.norm_real, Real.norm_eq_abs] at this; exact this
  have h2 : |v.2| ≤ ‖toC2 v‖ := by
    have := norm_snd_le (toC2 v)
    simp only [toC2, Complex.norm_real, Real.norm_eq_abs] at this; exact this
  have hsq : (norm2 v) ^ 2 ≤ (Real.sqrt 2 * ‖toC2 v‖) ^ 2 := by
    rw [mul_pow]; unfold norm2 normSq2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_abs v.1, sq_abs v.2, abs_nonneg v.1, abs_nonneg v.2, norm_nonneg (toC2 v)]
  nlinarith [norm2_nn_3b4a3 v, mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (toC2 v))]

private lemma codeShift_cocycle_eq {γ : ℝ} (X : LabeledCrossing γ) (m : ℕ) :
    (codeShift γ (m : ℤ) X.encode).2.2.2.2.2.1 =
      matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
        (scheduleDerivMat X.label.scale X.label.schedule) X.point m) X.E ∧
    (codeShift γ (m : ℤ) X.encode).2.2.2.2.2.2 =
      matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
        (scheduleDerivMat X.label.scale X.label.schedule) X.point m) X.Y ∧
    (codeShift γ (-(m : ℤ)) X.encode).2.2.2.2.2.1 =
      matApp (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
        (scheduleInvDerivMat X.label.scale X.label.schedule) X.point m) X.E ∧
    (codeShift γ (-(m : ℤ)) X.encode).2.2.2.2.2.2 =
      matApp (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
        (scheduleInvDerivMat X.label.scale X.label.schedule) X.point m) X.Y := by
  have hfwd : ∀ k : ℕ,
      (LabeledCrossing.stepFwd^[k] X).label = X.label ∧
      (LabeledCrossing.stepFwd^[k] X).point.1.val = ((scheduleMap X.label.scale X.label.schedule)^[k] X.point).1.val ∧
      (LabeledCrossing.stepFwd^[k] X).point.2 = ((scheduleMap X.label.scale X.label.schedule)^[k] X.point).2 ∧
      (LabeledCrossing.stepFwd^[k] X).E =
        matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
          (scheduleDerivMat X.label.scale X.label.schedule) X.point k) X.E ∧
      (LabeledCrossing.stepFwd^[k] X).Y =
        matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
          (scheduleDerivMat X.label.scale X.label.schedule) X.point k) X.Y := fun k => by
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, by simp [cocycleProdGen, matApp], by simp [cocycleProdGen, matApp]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases hU : LabeledCrossing.stepFwd^[k] X with ⟨LU, ptU, EU, YU, brU⟩
      rw [hU] at ih; dsimp only at ih
      obtain ⟨hl, hi, hp, hE, hY⟩ := ih; subst hl
      have hpt : ptU = (scheduleMap X.label.scale X.label.schedule)^[k] X.point := Prod.ext (Fin.ext hi) hp
      refine ⟨rfl, by rw [← hpt]; rfl, by rw [← hpt]; rfl, ?_, ?_⟩
      · change matApp (scheduleDerivMat X.label.scale X.label.schedule ptU) EU = _
        rw [hpt, hE, cocycleProdGen, matApp_mul]
      · change matApp (scheduleDerivMat X.label.scale X.label.schedule ptU) YU = _
        rw [hpt, hY, cocycleProdGen, matApp_mul]
  have hbwd : ∀ k : ℕ,
      (LabeledCrossing.stepBwd^[k] X).label = X.label ∧
      (LabeledCrossing.stepBwd^[k] X).point.1.val = ((scheduleInvMap X.label.scale X.label.schedule)^[k] X.point).1.val ∧
      (LabeledCrossing.stepBwd^[k] X).point.2 = ((scheduleInvMap X.label.scale X.label.schedule)^[k] X.point).2 ∧
      (LabeledCrossing.stepBwd^[k] X).E =
        matApp (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
          (scheduleInvDerivMat X.label.scale X.label.schedule) X.point k) X.E ∧
      (LabeledCrossing.stepBwd^[k] X).Y =
        matApp (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
          (scheduleInvDerivMat X.label.scale X.label.schedule) X.point k) X.Y := fun k => by
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, by simp [cocycleProdGen, matApp], by simp [cocycleProdGen, matApp]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases hU : LabeledCrossing.stepBwd^[k] X with ⟨LU, ptU, EU, YU, brU⟩
      rw [hU] at ih; dsimp only at ih
      obtain ⟨hl, hi, hp, hE, hY⟩ := ih; subst hl
      have hpt : ptU = (scheduleInvMap X.label.scale X.label.schedule)^[k] X.point := Prod.ext (Fin.ext hi) hp
      refine ⟨rfl, by rw [← hpt]; rfl, by rw [← hpt]; rfl, ?_, ?_⟩
      · change matApp (scheduleInvDerivMat X.label.scale X.label.schedule ptU) EU = _
        rw [hpt, hE, cocycleProdGen, matApp_mul]
      · change matApp (scheduleInvDerivMat X.label.scale X.label.schedule ptU) YU = _
        rw [hpt, hY, cocycleProdGen, matApp_mul]
  refine ⟨by rw [codeShift_encode]; exact (hfwd m).2.2.2.1,
    by rw [codeShift_encode]; exact (hfwd m).2.2.2.2, ?_, ?_⟩
  · rw [codeShift_encode]
    cases m with
    | zero => exact (hbwd 0).2.2.2.1
    | succ r => exact (hbwd (r + 1)).2.2.2.1
  · rw [codeShift_encode]
    cases m with
    | zero => exact (hbwd 0).2.2.2.2
    | succ r => exact (hbwd (r + 1)).2.2.2.2

/-- Every regular `c` with label `L` belongs to `InitBin L (lyapIdx γ c) K` for some `K : ℕ`. -/
lemma exists_mem_initBin_of_regular {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) :
    ∃ K : ℕ, c ∈ InitBin L (lyapIdx γ c) K := by
  obtain ⟨X, χ, hXL, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  subst hXL; rw [← hX_enc]
  have hbin := expBin_lyapIdx_bounds hreg
  set k := lyapIdx γ X.encode
  have hχ₀_pos : 0 < expBin k := expBin_pos k
  have h1 : χ < (1001 / 1000) * expBin k := by
    have : binBase * expBin k < (1001 / 1000) * expBin k := by
      unfold binBase; nlinarith
    linarith [hbin.2]
  have h2 : -χ < -(999 / 1000) * expBin k := by nlinarith [hbin.1]
  obtain ⟨C₁, _, hC₁⟩ := exists_const_exp_of_log_tendsto (fun n => norm2_nn_3b4a3 _) hreg.2.2.1 h1
  obtain ⟨C₂, _, hC₂⟩ := exists_const_exp_of_log_tendsto (fun n => norm2_nn_3b4a3 _) hreg.2.2.2.1 h2
  obtain ⟨C₃, _, hC₃⟩ := exists_const_exp_of_log_tendsto (fun n => norm2_nn_3b4a3 _) hreg.2.2.2.2.1 h2
  let K : ℕ := Nat.ceil (max (max C₁ C₂) C₃)
  have hKr1 : C₁ ≤ (K : ℝ) + 1 := by
    linarith [Nat.le_ceil (max (max C₁ C₂) C₃), le_max_left C₁ C₂, le_max_left (max C₁ C₂) C₃]
  have hKr2 : C₂ ≤ (K : ℝ) + 1 := by
    linarith [Nat.le_ceil (max (max C₁ C₂) C₃), le_max_right C₁ C₂, le_max_left (max C₁ C₂) C₃]
  have hKr3 : C₃ ≤ (K : ℝ) + 1 := by
    linarith [Nat.le_ceil (max (max C₁ C₂) C₃), le_max_right (max C₁ C₂) C₃]
  refine ⟨K, by rwa [hX_enc], by rwa [hX_enc], rfl, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [(codeShift_cocycle_eq X m).1]
    exact (hC₁ m).trans (mul_le_mul_of_nonneg_right hKr1 (Real.exp_pos _).le)
  · rw [(codeShift_cocycle_eq X m).2.1]
    exact (hC₂ m).trans (mul_le_mul_of_nonneg_right hKr2 (Real.exp_pos _).le)
  · rw [(codeShift_cocycle_eq X m).2.2.1]
    exact (hC₃ m).trans (mul_le_mul_of_nonneg_right hKr3 (Real.exp_pos _).le)

/-- Every regular `c ∈ fundDomCode γ` with label `L` belongs to `UnstableBin L t (lyapIdx γ c) K`
for some `K : ℕ`. -/
lemma exists_mem_unstableBin_of_regular {γ : ℝ} (L : RigidityLabel γ) (t : ℝ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) (hfd : c ∈ fundDomCode γ) :
    ∃ K : ℕ, c ∈ UnstableBin L t (lyapIdx γ c) K := by
  obtain ⟨X, χ, hXL, hX_enc, hreg⟩ := crossing_of_isRegCode_label_2b L hlbl hr
  subst hXL; rw [← hX_enc] at hlbl hr hfd ⊢
  have hbin := expBin_lyapIdx_bounds hreg
  set k := lyapIdx γ X.encode
  have hχ₀_pos : 0 < expBin k := expBin_pos k
  have h1 : χ < (1001 / 1000) * expBin k := by
    have : binBase * expBin k < (1001 / 1000) * expBin k := by unfold binBase; nlinarith
    linarith [hbin.2]
  have h2 : -χ < -(999 / 1000) * expBin k := by nlinarith [hbin.1]
  obtain ⟨C₁, _, hC₁⟩ := exists_const_exp_of_log_tendsto (fun n => norm2_nn_3b4a3 _) hreg.2.2.2.2.1 h2
  obtain ⟨C₂, _, hC₂⟩ := exists_const_exp_of_log_tendsto (fun n => norm2_nn_3b4a3 _) hreg.2.2.2.2.2 h1
  obtain ⟨C₃, _, hC₃⟩ := exists_const_exp_of_log_tendsto (fun n => norm2_nn_3b4a3 _) hreg.2.2.2.1 h2
  -- Canonical curve tail bounds from `CanonicalCurve.lean` (`norm_Z_lim_sub_linear_le`, `norm_deriv_Γ_C_sub_Y_le`, `deriv_Γ_ne_zero`)
  let X_rev := revCrossing X
  have hrev_reg : IsScheduleRegular X_rev.label.scale X_rev.label.schedule X_rev.point X_rev.E X_rev.Y χ :=
    isScheduleRegular_scheduleRev_iff.mpr hreg
  let D := mkRegularOrbitData X_rev.label.scale_pos X_rev.label.multiplier_ne_zero
    (radianLiftProj_torusCanonLift X_rev.point.2) hrev_reg X_rev.bracket_one
  have hvel_ne : deriv (D.Γ 0) t ≠ 0 := D.deriv_Γ_ne_zero t
  have huE_eq : (unstableShiftRaw γ t X.encode).2.2.2.2.2.1 = swap2 (deriv (D.Γ 0) t) := by
    have hvel0 : vel0Raw (scheduleKickSeq X_rev.label.scale X_rev.label.schedule X_rev.point.1.val)
        (torusCanonLift X_rev.point.2) X_rev.Y t = deriv (D.Γ 0) t := vel0Raw_eq_deriv_Γ D t
    dsimp only [unstableShiftRaw]
    rw [← revCrossing_encode X]
    have hvel_congr : ∀ (d : SineSchedule) (hd_eq : X_rev.label.schedule = d),
        swap2 (stableShiftRawAt d X_rev.label.scale X_rev.label.multiplier
          ⟨X_rev.point.1.val % d.period, Nat.mod_lt _ d.period_pos⟩ X_rev.point.2 X_rev.Y t).2.2.2.2.2.2 =
          swap2 (deriv (D.Γ 0) t) := by
      intro d hd_eq; cases hd_eq
      have hmod : X_rev.point.1.val % X_rev.label.schedule.period = X_rev.point.1.val :=
        Nat.mod_eq_of_lt X_rev.point.1.isLt
      simp only [stableShiftRawAt, hmod, hvel0]
    have hst_val : ∀ (d : SineSchedule) (hd_eq : X_rev.label.schedule = d),
        stableShiftRaw γ t X_rev.encode =
          stableShiftRawAt d X_rev.label.scale X_rev.label.multiplier
            ⟨X_rev.point.1.val % d.period, Nat.mod_lt _ d.period_pos⟩ X_rev.point.2 X_rev.Y t := by
      intro d hd_eq
      unfold stableShiftRaw
      rcases X_rev.label.valid_schedule with hs | hs
      · have hd' : d = .constant := hd_eq.symm.trans hs
        subst hd'
        have hb : X_rev.encode.1 = false := by simp [LabeledCrossing.encode, hs, SineSchedule.isAlternating]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]; rfl
      · have hd' : d = .alternating γ := hd_eq.symm.trans hs
        subst hd'
        have hb : X_rev.encode.1 = true := by simp [LabeledCrossing.encode, hs, SineSchedule.isAlternating]
        simp only [hb, ↓reduceIte]; rfl
    change swap2 (stableShiftRaw γ t X_rev.encode).2.2.2.2.2.2 = _
    rw [hst_val X_rev.label.schedule rfl]
    exact hvel_congr X_rev.label.schedule rfl
  have huE_pos : 0 < norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1 := by
    rw [huE_eq, norm2_swap2]
    exact norm2_pos_of_ne_zero hvel_ne
  -- Tail quadratic bounds for `D.Γ m t` and `deriv (D.Γ m) t` for all `m : ℕ`
  set R_ball : ℝ := |t| + 2
  have hR2 : 2 ≤ R_ball := by dsimp [R_ball]; linarith [abs_nonneg t]
  have hR1 : 1 ≤ R_ball := by linarith
  have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (R_ball - 1) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp [R_ball]; linarith
  set N_cut : ℕ := D.radAnchor ⌈R_ball⌉₊
  have hD_χ : D.χ = χ := rfl
  have htail_large : ∀ m : ℕ, N_cut ≤ m →
      norm2 (revCurveAt X.label t m X.encode - revBaseAt X.label m X.encode - t • revLinVelAt X.label m X.encode) +
      norm2 (revVelAt X.label t m X.encode - revLinVelAt X.label m X.encode) ≤
        (2 * Real.sqrt 2 * D.opConst) * Real.exp (-(1718 / 1000) * expBin k * (m : ℝ)) := fun m hm => by
    have heq := revCurve_eq_mkCurveB hreg t m
    rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
    set m_rad := ⌈R_ball⌉₊
    have hRm : R_ball ≤ (m_rad : ℝ) + 2 := by linarith [Nat.le_ceil R_ball]
    have ht_m : (t : ℂ) ∈ ball (0 : ℂ) ((m_rad : ℝ) + 2) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at ht_ball ⊢; linarith
    have h1_le_m : (1 : ℝ) ≤ (m_rad : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m_rad]
    have hcut_m : D.cutoff ((m_rad : ℝ) + 2) h1_le_m ≤ m :=
      le_trans (D.cutoff_le_radAnchor m_rad) hm
    have hΓ_eq : D.Γ_C (m : ℤ) (t : ℂ) = toC2 (sineOrbit D.K_seq D.z₀ m) + D.Z_lim m (t : ℂ) := by
      rw [D.Γ_C_eq_anchorCurve m_rad (m : ℤ) ht_m]
      exact D.anchorCurve_nat_ge h1_le_m (D.cutoff_le_radAnchor m_rad) hm ht_m
    have hbase_eq : (mkCurveB X_rev hrev_reg).Γ m 0 = sineOrbit D.K_seq D.z₀ m := by
      have h0 : toC2 ((mkCurveB X_rev hrev_reg).Γ m 0) = toC2 (sineOrbit D.K_seq D.z₀ m) := by
        change toC2 (D.Γ m 0) = _
        rw [D.toC2_Γ]; simpa only [Complex.ofReal_zero] using (D.Γ_C_zero_at_nat m).1
      exact congrArg re2 h0 |>.trans (re2_toC2 _) |> fun h => (re2_toC2 _).symm.trans h
    have hY_eq : matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m
        ((mkCurveB X_rev hrev_reg).Γ 0 0)) X_rev.Y = D.Y_seq m := by
      have hkick_eq : ∀ j : ℕ, D.K_seq (j : ℤ) = X_rev.label.scale * X_rev.label.schedule.entry (X_rev.point.1.val + (j : ℤ)).natAbs :=
        fun j => rfl
      have horb_eq : ∀ j : ℕ, scheduleLiftIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val j D.z₀ =
          sineOrbit D.K_seq D.z₀ j := fun j => by
        induction j with
        | zero => rfl
        | succ j ihj => simp only [scheduleLiftIter, sineOrbit, ihj, scheduleLift, sineStepR, hkick_eq]
      have hder_eq : ∀ j : ℕ, scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val j D.z₀ =
          sineDerivProd D.K_seq D.z₀ j := fun j => by
        induction j with
        | zero => rfl
        | succ j ihj =>
          rw [scheduleLiftDerivIter, sineDerivProd, ihj, horb_eq]
          rfl
      have hbase0 : (mkCurveB X_rev hrev_reg).Γ 0 0 = D.z₀ := (mkCurveB X_rev hrev_reg).base
      rw [hbase0, hder_eq m]; rfl
    have h1_c : toC2 ((mkCurveB X_rev hrev_reg).Γ m t - (mkCurveB X_rev hrev_reg).Γ m 0 -
        t • matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m
          ((mkCurveB X_rev hrev_reg).Γ 0 0)) X_rev.Y) =
        D.Z_lim m (t : ℂ) - (t : ℂ) • toC2 (D.Y_seq m) := by
      rw [hbase_eq, hY_eq, toC2_sub, toC2_sub, toC2_smul]
      have hto : toC2 ((mkCurveB X_rev hrev_reg).Γ m t) = D.Γ_C (m : ℤ) (t : ℂ) := D.toC2_Γ (m : ℤ) t
      rw [hto, hΓ_eq]; abel
    have h2_c : toC2 (deriv ((mkCurveB X_rev hrev_reg).Γ m) t -
        matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m
          ((mkCurveB X_rev hrev_reg).Γ 0 0)) X_rev.Y) =
        deriv (D.Γ_C (m : ℤ)) (t : ℂ) - toC2 (D.Y_seq m) := by
      rw [hY_eq, toC2_sub]
      change toC2 (deriv (D.Γ (m : ℤ)) t) - toC2 (D.Y_seq m) = _
      rw [D.toC2_deriv_Γ]
    have hb1 := D.norm_Z_lim_sub_linear_le h1_le_m hcut_m ht_m
    have hb2 := D.norm_deriv_Γ_C_sub_Y_le hR2 hm ht_ball
    have hexp_le : Real.exp (-(194 / 100) * D.χ * (m : ℝ)) ≤ Real.exp (-(1718 / 1000) * expBin k * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by rw [hD_χ]; nlinarith [hbin.1, Nat.cast_nonneg (α := ℝ) m])
    have hop_nn : 0 ≤ D.opConst := by
      have hnn := norm_nonneg (D.Z_lim m (t : ℂ) - (t : ℂ) • toC2 (D.Y_seq m))
      nlinarith [hb1, Real.exp_pos (-(194 / 100) * D.χ * (m : ℝ))]
    have hn1 : norm2 ((mkCurveB X_rev hrev_reg).Γ m t - (mkCurveB X_rev hrev_reg).Γ m 0 -
        t • matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m
          ((mkCurveB X_rev hrev_reg).Γ 0 0)) X_rev.Y) ≤
        Real.sqrt 2 * D.opConst * Real.exp (-(1718 / 1000) * expBin k * (m : ℝ)) := by
      calc norm2 _ ≤ Real.sqrt 2 * ‖toC2 _‖ := norm2_le_sqrt2_norm_toC2 _
        _ = Real.sqrt 2 * ‖D.Z_lim m (t : ℂ) - (t : ℂ) • toC2 (D.Y_seq m)‖ := by rw [h1_c]
        _ ≤ Real.sqrt 2 * (D.opConst * Real.exp (-(194 / 100) * D.χ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hb1 (Real.sqrt_nonneg 2)
        _ ≤ Real.sqrt 2 * (D.opConst * Real.exp (-(1718 / 1000) * expBin k * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hop_nn) (Real.sqrt_nonneg 2)
        _ = _ := by ring
    have hn2 : norm2 (deriv ((mkCurveB X_rev hrev_reg).Γ m) t -
        matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m
          ((mkCurveB X_rev hrev_reg).Γ 0 0)) X_rev.Y) ≤
        Real.sqrt 2 * D.opConst * Real.exp (-(1718 / 1000) * expBin k * (m : ℝ)) := by
      calc norm2 _ ≤ Real.sqrt 2 * ‖toC2 _‖ := norm2_le_sqrt2_norm_toC2 _
        _ = Real.sqrt 2 * ‖deriv (D.Γ_C (m : ℤ)) (t : ℂ) - toC2 (D.Y_seq m)‖ := by rw [h2_c]
        _ ≤ Real.sqrt 2 * (D.opConst * Real.exp (-(194 / 100) * D.χ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hb2 (Real.sqrt_nonneg 2)
        _ ≤ Real.sqrt 2 * (D.opConst * Real.exp (-(1718 / 1000) * expBin k * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hop_nn) (Real.sqrt_nonneg 2)
        _ = _ := by ring
    linarith
  -- Extend tail bound to all `m : ℕ` by taking max over `m < N_cut`
  let f_tail : ℕ → ℝ := fun m =>
    (norm2 (revCurveAt X.label t m X.encode - revBaseAt X.label m X.encode - t • revLinVelAt X.label m X.encode) +
      norm2 (revVelAt X.label t m X.encode - revLinVelAt X.label m X.encode)) *
      Real.exp ((1718 / 1000) * expBin k * (m : ℝ))
  let C_tail : ℝ := max (2 * Real.sqrt 2 * D.opConst)
    ((Finset.range (N_cut + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ f_tail)
  have htail_all : ∀ m : ℕ,
      norm2 (revCurveAt X.label t m X.encode - revBaseAt X.label m X.encode - t • revLinVelAt X.label m X.encode) +
      norm2 (revVelAt X.label t m X.encode - revLinVelAt X.label m X.encode) ≤
        C_tail * Real.exp (-(1718 / 1000) * expBin k * (m : ℝ)) := fun m => by
    by_cases hm : m < N_cut
    · have hle : f_tail m ≤ C_tail :=
        (Finset.le_sup' f_tail (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
      calc _ = f_tail m * Real.exp (-(1718 / 1000) * expBin k * (m : ℝ)) := by
            dsimp [f_tail]; rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ C_tail * Real.exp (-(1718 / 1000) * expBin k * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    · exact (htail_large m (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  -- Boot bound from triangle inequality + `revLinVelAt` decay `C₁ * exp(-0.999 χ₀ m)`
  have hlin_dec : ∀ m : ℕ, norm2 (revLinVelAt X.label m X.encode) ≤ C₁ * Real.exp (-(999 / 1000) * expBin k * (m : ℝ)) := fun m => by
    have heq := (revCurve_eq_mkCurveB hreg t m).2.2.2
    rw [heq]
    have h1 : matApp (scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val m
        ((mkCurveB X_rev hrev_reg).Γ 0 0)) X_rev.Y =
        matApp (cocycleProdGen (scheduleMap X_rev.label.scale X_rev.label.schedule)
          (scheduleDerivMat X_rev.label.scale X_rev.label.schedule) X_rev.point m) X_rev.Y := by
      have hbase0 : radianLiftProj ((mkCurveB X_rev hrev_reg).Γ 0 0) = X_rev.point.2 := by
        rw [(mkCurveB X_rev hrev_reg).base]; exact radianLiftProj_torusCanonLift _
      have hmat : ∀ k : ℕ,
          scheduleLiftDerivIter X_rev.label.scale X_rev.label.schedule X_rev.point.1.val k ((mkCurveB X_rev hrev_reg).Γ 0 0) =
          cocycleProdGen (scheduleMap X_rev.label.scale X_rev.label.schedule)
            (scheduleDerivMat X_rev.label.scale X_rev.label.schedule) X_rev.point k := fun k => by
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [scheduleLiftDerivIter, cocycleProdGen, ihk]
          congr 1
          have hmap := scheduleMap_iter_lift X_rev.label.scale X_rev.label.schedule X_rev.point.1
            ((mkCurveB X_rev hrev_reg).Γ 0 0) k
          have hpt : (X_rev.point.1, radianLiftProj ((mkCurveB X_rev hrev_reg).Γ 0 0)) = X_rev.point :=
            Prod.ext rfl hbase0
          rw [hpt] at hmap; rw [hmap]
          unfold scheduleDerivMat scheduleLiftDeriv
          have he : X_rev.label.schedule.entry ((X_rev.point.1.val + k) % X_rev.label.schedule.period) =
              X_rev.label.schedule.entry ((X_rev.point.1.val : ℤ) + (k : ℤ)).natAbs := by
            have hnat : ((X_rev.point.1.val : ℤ) + (k : ℤ)).natAbs = X_rev.point.1.val + k := by omega
            rw [hnat]; generalize X_rev.point.1.val = iv
            cases X_rev.label.schedule <;> simp [SineSchedule.entry, SineSchedule.period]
          rw [he]; rfl
      rw [hmat m]
    rw [h1]
    have hsw := cocycleProdGen_scheduleRev_fwd X.label.scale X.label.schedule X.point m X.E
    change norm2 (matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
      (scheduleDerivMat X.label.scale X.label.schedule) (scheduleRev X.label.schedule X.point) m) (swap2 X.E)) ≤ _
    rw [hsw, norm2_swap2]
    exact hC₁ m
  let C_boot : ℝ := C_tail + (|t| + 1) * C₁
  have hboot_all : ∀ m : ℕ,
      norm2 (revCurveAt X.label t m X.encode - revBaseAt X.label m X.encode) + norm2 (revVelAt X.label t m X.encode) ≤
        C_boot * Real.exp (-(86 / 100) * expBin k * (m : ℝ)) := fun m => by
    have htri1 : norm2 (revCurveAt X.label t m X.encode - revBaseAt X.label m X.encode) ≤
        norm2 (revCurveAt X.label t m X.encode - revBaseAt X.label m X.encode - t • revLinVelAt X.label m X.encode) +
        |t| * norm2 (revLinVelAt X.label m X.encode) := by
      calc norm2 (revCurveAt X.label t m X.encode - revBaseAt X.label m X.encode)
          = norm2 ((revCurveAt X.label t m X.encode - revBaseAt X.label m X.encode - t • revLinVelAt X.label m X.encode) +
              t • revLinVelAt X.label m X.encode) := by congr 1; abel
        _ ≤ norm2 (revCurveAt X.label t m X.encode - revBaseAt X.label m X.encode - t • revLinVelAt X.label m X.encode) +
              norm2 (t • revLinVelAt X.label m X.encode) := norm2_add_le_3b4a3 _ _
        _ = _ := by rw [norm2_smul]
    have htri2 : norm2 (revVelAt X.label t m X.encode) ≤
        norm2 (revVelAt X.label t m X.encode - revLinVelAt X.label m X.encode) +
        norm2 (revLinVelAt X.label m X.encode) := by
      calc norm2 (revVelAt X.label t m X.encode)
          = norm2 ((revVelAt X.label t m X.encode - revLinVelAt X.label m X.encode) + revLinVelAt X.label m X.encode) := by
              congr 1; abel
        _ ≤ _ := norm2_add_le_3b4a3 _ _
    have hexp1 : Real.exp (-(1718 / 1000) * expBin k * (m : ℝ)) ≤ Real.exp (-(86 / 100) * expBin k * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have hexp2 : Real.exp (-(999 / 1000) * expBin k * (m : ℝ)) ≤ Real.exp (-(86 / 100) * expBin k * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have hCt_nn : 0 ≤ C_tail := by
      have := htail_all 0
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at this
      linarith [norm2_nn_3b4a3 (revCurveAt X.label t 0 X.encode - revBaseAt X.label 0 X.encode - t • revLinVelAt X.label 0 X.encode),
        norm2_nn_3b4a3 (revVelAt X.label t 0 X.encode - revLinVelAt X.label 0 X.encode)]
    have hC1_nn : 0 ≤ C₁ := by
      have := hC₁ 0; simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at this
      exact le_trans (norm2_nn_3b4a3 _) this
    have ht1 := (htail_all m).trans (mul_le_mul_of_nonneg_left hexp1 hCt_nn)
    have hl1 := (hlin_dec m).trans (mul_le_mul_of_nonneg_left hexp2 hC1_nn)
    have hl2 : (|t| + 1) * norm2 (revLinVelAt X.label m X.encode) ≤
        ((|t| + 1) * C₁) * Real.exp (-(86 / 100) * expBin k * (m : ℝ)) := by
      calc (|t| + 1) * norm2 (revLinVelAt X.label m X.encode)
          ≤ (|t| + 1) * (C₁ * Real.exp (-(86 / 100) * expBin k * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hl1 (by positivity)
        _ = _ := by ring
    dsimp only [C_boot]; linarith
  -- Choose a single `K : ℕ` dominating all constants and `(norm2 uE)⁻¹`
  let M_all : ℝ := max (max (max C₁ C₂) (max C₃ C_tail))
    (max C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)
      (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹))
  let K : ℕ := Nat.ceil M_all
  have hKr_ge : M_all ≤ (K : ℝ) + 1 := by linarith [Nat.le_ceil M_all]
  have hKr_pos : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨K, ?_⟩
  dsimp only [UnstableBin]
  refine ⟨hlbl, hr, hfd, rfl, fun m => ?_, fun m => ?_, fun m => ?_, ⟨?_, ?_⟩, fun m => ?_, fun m => ?_⟩
  · rw [(codeShift_cocycle_eq X m).2.2.1]
    exact (hC₁ m).trans (mul_le_mul_of_nonneg_right (by dsimp [M_all] at hKr_ge; linarith [le_max_left C₁ C₂, le_max_left (max C₁ C₂) (max C₃ C_tail), le_max_left (max (max C₁ C₂) (max C₃ C_tail)) (max C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹))]) (Real.exp_pos _).le)
  · rw [(codeShift_cocycle_eq X m).2.2.2]
    exact (hC₂ m).trans (mul_le_mul_of_nonneg_right (by dsimp [M_all] at hKr_ge; linarith [le_max_right C₁ C₂, le_max_left (max C₁ C₂) (max C₃ C_tail), le_max_left (max (max C₁ C₂) (max C₃ C_tail)) (max C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹))]) (Real.exp_pos _).le)
  · rw [(codeShift_cocycle_eq X m).2.1]
    exact (hC₃ m).trans (mul_le_mul_of_nonneg_right (by dsimp [M_all] at hKr_ge; linarith [le_max_left C₃ C_tail, le_max_right (max C₁ C₂) (max C₃ C_tail), le_max_left (max (max C₁ C₂) (max C₃ C_tail)) (max C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹))]) (Real.exp_pos _).le)
  · have hinv : (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹ ≤ (K : ℝ) + 1 := by
      dsimp [M_all] at hKr_ge
      linarith [le_max_right (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹,
        le_max_right C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹),
        le_max_right (max (max C₁ C₂) (max C₃ C_tail)) (max C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹))]
    exact (inv_le_comm₀ hKr_pos huE_pos).mpr hinv
  · dsimp [M_all] at hKr_ge
    linarith [le_max_left (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹,
      le_max_right C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹),
      le_max_right (max (max C₁ C₂) (max C₃ C_tail)) (max C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹))]
  · exact (hboot_all m).trans (mul_le_mul_of_nonneg_right (by dsimp [M_all] at hKr_ge; linarith [le_max_left C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹), le_max_right (max (max C₁ C₂) (max C₃ C_tail)) (max C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹))]) (Real.exp_pos _).le)
  · exact (htail_all m).trans (mul_le_mul_of_nonneg_right (by dsimp [M_all] at hKr_ge; linarith [le_max_right C₃ C_tail, le_max_right (max C₁ C₂) (max C₃ C_tail), le_max_left (max (max C₁ C₂) (max C₃ C_tail)) (max C_boot (max (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1) (norm2 (unstableShiftRaw γ t X.encode).2.2.2.2.2.1)⁻¹))]) (Real.exp_pos _).le)

/-! ### 4. Deterministic Date & Shift Bounds on `InitBin` and `UnstableBin` -/

/-- For `c₀ ∈ InitBin L k K` and small `δ = exp(-r)`, the magnified fundamental-domain date `n`
satisfies `n ≥ J` (in particular `n ≥ 0`) and `δ ≤ (|L.multiplier| * K_r) * exp(-0.999 * χ₀ * n)`. -/
lemma date_ge_and_delta_le_of_initBin {γ : ℝ} (L : RigidityLabel γ) {k : ℤ} {K J : ℕ}
    {c₀ : CrossingCode} {r : ℝ}
    (hinit : c₀ ∈ InitBin L k K)
    (hr_small : Real.exp (-r) < (((K : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin k * ((J : ℝ) + 1)))⁻¹) :
    ∃ n : ℕ, J ≤ n ∧
      codeToFund γ (codeHeightShift r c₀) = codeShift γ (n : ℤ) (codeHeightShift r c₀) ∧
      Real.exp (-r) ≤ (|L.multiplier| * ((K : ℝ) + 1)) * Real.exp (-(999 / 1000) * expBin k * (n : ℝ)) := by
  obtain ⟨hlbl, hreg, _, hEfwd, hYfwd, hEbwd⟩ := hinit
  obtain ⟨X₀, χ, hXL, hX₀_enc, hX₀_reg⟩ := crossing_of_isRegCode_label_2b L hlbl hreg
  subst hXL
  let Y := X₀.heightShift r
  have hY_reg := isScheduleRegular_heightShift hX₀_reg r
  obtain ⟨n_z, hn_z⟩ := exists_shiftDate_eq_codeToFund Y hY_reg
  have hfd : (Y.shiftDate n_z).encode ∈ fundDomCode γ := by
    rw [← hn_z, ← codeHeightShift_encode, hX₀_enc]
    exact (labelCodeOf_codeToFund_heightShift_2b X₀.label hlbl hreg r).2.2
  have hE_shift : ∀ j : ℤ, (codeShift γ j (codeHeightShift r c₀)).2.2.2.2.2.1 =
      Real.exp (-r) • (codeShift γ j c₀).2.2.2.2.2.1 := fun j => by
    rw [← hX₀_enc, codeHeightShift_encode, codeShift_encode, codeShift_encode]
    have h1 : ∀ m : ℕ, (LabeledCrossing.stepFwd^[m] (X₀.heightShift r)).E =
        Real.exp (-r) • (LabeledCrossing.stepFwd^[m] X₀).E := fun m => by
      have hc1 := (codeShift_cocycle_eq (X₀.heightShift r) m).1
      have hc2 := (codeShift_cocycle_eq X₀ m).1
      rw [codeShift_encode] at hc1 hc2
      change (LabeledCrossing.stepFwd^[m] (X₀.heightShift r)).E = _ at hc1
      change (LabeledCrossing.stepFwd^[m] X₀).E = _ at hc2
      rw [hc1, hc2]; simp [LabeledCrossing.heightShift, matApp_smul]
    have h2 : ∀ m : ℕ, (LabeledCrossing.stepBwd^[m] (X₀.heightShift r)).E =
        Real.exp (-r) • (LabeledCrossing.stepBwd^[m] X₀).E := fun m => by
      have hc1 := (codeShift_cocycle_eq (X₀.heightShift r) m).2.2.1
      have hc2 := (codeShift_cocycle_eq X₀ m).2.2.1
      rw [codeShift_encode] at hc1 hc2
      cases m with
      | zero => simp [LabeledCrossing.heightShift]
      | succ m =>
        change (LabeledCrossing.stepBwd^[m + 1] (X₀.heightShift r)).E = _ at hc1
        change (LabeledCrossing.stepBwd^[m + 1] X₀).E = _ at hc2
        rw [hc1, hc2]; simp [LabeledCrossing.heightShift, matApp_smul]
    cases j with
    | ofNat m => exact h1 m
    | negSucc m => exact h2 (m + 1)
  have hge_one : 1 ≤ Real.exp (-r) * norm2 (codeShift γ (n_z + 1) c₀).2.2.2.2.2.1 := by
    have h1 := hfd.2 0
    have hsh : (codeShiftFwd γ)^[1] (Y.shiftDate n_z).encode = codeShift γ (n_z + 1) (codeHeightShift r c₀) := by
      rw [← hX₀_enc, codeHeightShift_encode, ← codeShift_encode Y n_z]
      change codeShift γ 1 (codeShift γ n_z Y.encode) = codeShift γ (n_z + 1) Y.encode
      rw [← codeShift_add_of_idx_lt Y.encode (by
        have hb : Y.encode.1 = X₀.label.schedule.isAlternating := rfl
        rw [hb, codeSchedule_eq_of_valid X₀.label.valid_schedule]; exact X₀.point.1.isLt), add_comm]
    rw [hsh, hE_shift (n_z + 1), norm2_smul, abs_of_pos (Real.exp_pos _)] at h1
    exact h1
  have hKr_pos : 0 < (K : ℝ) + 1 := by positivity
  have hχ₀_pos : 0 < expBin k := expBin_pos k
  -- Show `J ≤ n_z` by contradiction!
  have hJ_le : (J : ℤ) ≤ n_z := by
    by_contra hlt; push Not at hlt
    have hE_bd : norm2 (codeShift γ (n_z + 1) c₀).2.2.2.2.2.1 ≤
        ((K : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin k * ((J : ℝ) + 1)) := by
      by_cases hnonneg : 0 ≤ n_z + 1
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, n_z + 1 = (m : ℤ) := ⟨(n_z + 1).toNat, by omega⟩
        have hm_le : (m : ℝ) ≤ (J : ℝ) + 1 := by exact_mod_cast (show m ≤ J + 1 by omega)
        rw [hm]
        exact (hEfwd m).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith)) hKr_pos.le)
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, n_z + 1 = -(m : ℤ) := ⟨(-(n_z + 1)).toNat, by omega⟩
        rw [hm]
        exact (hEbwd m).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) J])) hKr_pos.le)
    have hmul : Real.exp (-r) * norm2 (codeShift γ (n_z + 1) c₀).2.2.2.2.2.1 < 1 := by
      calc Real.exp (-r) * norm2 (codeShift γ (n_z + 1) c₀).2.2.2.2.2.1
          ≤ Real.exp (-r) * (((K : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin k * ((J : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hE_bd (Real.exp_pos _).le
        _ < (((K : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin k * ((J : ℝ) + 1)))⁻¹ *
            (((K : ℝ) + 1) * Real.exp ((1001 / 1000) * expBin k * ((J : ℝ) + 1))) :=
            mul_lt_mul_of_pos_right hr_small (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n_z = (n : ℤ) := ⟨n_z.toNat, by omega⟩
  have hJn : J ≤ n := by omega
  refine ⟨n, hJn, ?_, ?_⟩
  · rw [← hX₀_enc, codeHeightShift_encode, hn_z, hn_eq, codeShift_encode]
  · -- From `norm2 (Y.shiftDate n).E < 1` and `|a| * det2 E_n Y_n = 1` with `norm2 Y_n ≤ K_r exp(-0.999 χ₀ n)`
    have hlt1 : Real.exp (-r) * norm2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1 < 1 := by
      have h1 := hfd.1
      rw [← codeShift_encode, hn_eq, ← codeHeightShift_encode, hX₀_enc,
        hE_shift (n : ℤ), norm2_smul, abs_of_pos (Real.exp_pos _)] at h1
      exact h1
    have hbr_n : X₀.label.multiplier * det2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1
        (codeShift γ (n : ℤ) c₀).2.2.2.2.2.2 = 1 := by
      rw [← hX₀_enc, codeShift_encode]
      have hbr := (X₀.shiftDate (n : ℤ)).bracket_one
      have hlbl_n : (X₀.shiftDate (n : ℤ)).label = X₀.label := stepFwd_iter_label_3b4a3 X₀ n
      rwa [hlbl_n] at hbr
    have h1_le : 1 ≤ |X₀.label.multiplier| * norm2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1 *
        (((K : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin k * (n : ℝ))) := by
      have h1 : (1 : ℝ) = |X₀.label.multiplier| * |det2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1
          (codeShift γ (n : ℤ) c₀).2.2.2.2.2.2| := by
        rw [← abs_mul, hbr_n, abs_one]
      have h2 := abs_det2_le_3b4a3 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.2
      calc (1 : ℝ) = |X₀.label.multiplier| * |det2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1
            (codeShift γ (n : ℤ) c₀).2.2.2.2.2.2| := h1
        _ ≤ |X₀.label.multiplier| * (norm2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1 *
              norm2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.2) :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ |X₀.label.multiplier| * (norm2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1 *
              (((K : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin k * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hYfwd n) (norm2_nn_3b4a3 _)) (abs_nonneg _)
        _ = _ := by ring
    have hmul := mul_le_mul_of_nonneg_left h1_le (Real.exp_pos (-r)).le
    have hsub : Real.exp (-r) * (|X₀.label.multiplier| * norm2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1 *
        (((K : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin k * (n : ℝ)))) =
        (Real.exp (-r) * norm2 (codeShift γ (n : ℤ) c₀).2.2.2.2.2.1) *
        ((|X₀.label.multiplier| * ((K : ℝ) + 1)) * Real.exp (-(999 / 1000) * expBin k * (n : ℝ))) := by ring
    rw [mul_one, hsub] at hmul
    exact hmul.trans (mul_le_of_le_one_left (by positivity) hlt1.le)

/-- Deterministic shift-difference bound `|k_act| ≤ M_0`: if `c' ∈ UnstableBin L t k' K'`,
`c'_align = codeShift γ (-k_act) c'`, and `ρ_min ≤ norm2 c'_align.E ≤ ρ_max`, then `|k_act| ≤ M_0`. -/
lemma date_diff_bounded_of_unstableBin {γ : ℝ} (L : RigidityLabel γ) {t ρ_min ρ_max : ℝ}
    {k' : ℤ} {K' M₀ : ℕ} {c' : CrossingCode} {k_act : ℤ}
    (_hρ_min : 0 < ρ_min) (hρ_max : 0 < ρ_max)
    (hc' : c' ∈ UnstableBin L t k' K')
    (hE_lo : ρ_min ≤ norm2 (codeShift γ (-k_act) c').2.2.2.2.2.1)
    (hE_hi : norm2 (codeShift γ (-k_act) c').2.2.2.2.2.1 ≤ ρ_max)
    (hM_pos : ((K' : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin k' * (M₀ : ℝ)) < ρ_min)
    (hM_neg : ρ_max * (|L.multiplier| * ((K' : ℝ) + 1)) * Real.exp (-(999 / 1000) * expBin k' * (M₀ : ℝ)) < 1) :
    |k_act| ≤ (M₀ : ℤ) := by
  obtain ⟨hlbl, hreg, _, _, hEbwd, _, hYfwd, _, _, _⟩ := hc'
  have hχ'_pos : 0 < expBin k' := expBin_pos k'
  have hKr_pos : 0 < (K' : ℝ) + 1 := by positivity
  rw [abs_le]; constructor
  · -- Lower bound: `-(M₀ : ℤ) ≤ k_act`
    by_contra hlt; push Not at hlt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, -k_act = (m : ℤ) := ⟨(-k_act).toNat, by omega⟩
    have hMm : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show M₀ ≤ m by omega)
    obtain ⟨X', _, hXL, hX'_enc, _⟩ := crossing_of_isRegCode_label_2b L hlbl hreg
    subst hXL
    have hbr_m : X'.label.multiplier * det2 (codeShift γ (m : ℤ) c').2.2.2.2.2.1
        (codeShift γ (m : ℤ) c').2.2.2.2.2.2 = 1 := by
      rw [← hX'_enc, codeShift_encode]
      have hbr : (LabeledCrossing.stepFwd^[m] X').label.multiplier *
          det2 (LabeledCrossing.stepFwd^[m] X').E (LabeledCrossing.stepFwd^[m] X').Y = 1 :=
        (X'.shiftDate (m : ℤ)).bracket_one
      have hl := stepFwd_iter_label_3b4a3 X' m
      rwa [hl] at hbr
    rw [hm] at hE_hi
    have h1 : (1 : ℝ) = |X'.label.multiplier| * |det2 (codeShift γ (m : ℤ) c').2.2.2.2.2.1
        (codeShift γ (m : ℤ) c').2.2.2.2.2.2| := by rw [← abs_mul, hbr_m, abs_one]
    have h2 := abs_det2_le_3b4a3 (codeShift γ (m : ℤ) c').2.2.2.2.2.1 (codeShift γ (m : ℤ) c').2.2.2.2.2.2
    have h3 : (1 : ℝ) ≤ ρ_max * (|X'.label.multiplier| * ((K' : ℝ) + 1)) *
        Real.exp (-(999 / 1000) * expBin k' * (M₀ : ℝ)) := by
      have hexp : Real.exp (-(999 / 1000) * expBin k' * (m : ℝ)) ≤
          Real.exp (-(999 / 1000) * expBin k' * (M₀ : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc (1 : ℝ) = |X'.label.multiplier| * |det2 (codeShift γ (m : ℤ) c').2.2.2.2.2.1
            (codeShift γ (m : ℤ) c').2.2.2.2.2.2| := h1
        _ ≤ |X'.label.multiplier| * (norm2 (codeShift γ (m : ℤ) c').2.2.2.2.2.1 *
              norm2 (codeShift γ (m : ℤ) c').2.2.2.2.2.2) :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ |X'.label.multiplier| * (ρ_max * (((K' : ℝ) + 1) * Real.exp (-(999 / 1000) * expBin k' * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hE_hi (hYfwd m) (norm2_nn_3b4a3 _) hρ_max.le) (abs_nonneg _)
        _ = ρ_max * (|X'.label.multiplier| * ((K' : ℝ) + 1)) * Real.exp (-(999 / 1000) * expBin k' * (m : ℝ)) := by ring
        _ ≤ ρ_max * (|X'.label.multiplier| * ((K' : ℝ) + 1)) * Real.exp (-(999 / 1000) * expBin k' * (M₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    linarith
  · -- Upper bound: `k_act ≤ (M₀ : ℤ)`
    by_contra hlt; push Not at hlt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k_act = (m : ℤ) := ⟨k_act.toNat, by omega⟩
    have hMm : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show M₀ ≤ m by omega)
    rw [hm] at hE_lo
    have hexp : Real.exp (-(999 / 1000) * expBin k' * (m : ℝ)) ≤
        Real.exp (-(999 / 1000) * expBin k' * (M₀ : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hle := (hEbwd m).trans (mul_le_mul_of_nonneg_left hexp hKr_pos.le)
    linarith

end SmallParameterStandardMap.Rigidity.R11
