module

public import SmallParameterStandardMap.Tower.R02
public import OAI.Dynamics.StandardMap.EntropyEndpoint

@[expose] public section

/-!
# Track 1 Core (`SmallParameterStandardMap/Top/LimitingSlice.lean`): Measurability of `H`, Limiting Slice Lower Bound, and Final Deductions (`R29`)

Establishes the complete mathematical content of Track 1 (`SmallParameterStandardMap/Top/`):
1. `measurableH_proof : MeasurableHProp` (`Measurable SmallParameterStandardMap.H`), via sign symmetry
   `H(-k) = H(k)`, Pesin's formula, subadditivity, and continuity of finite-step log-norm averages.
2. `limitingSliceLowerBound_proof : LimitingSliceLowerBoundProp`, via positive-action conjugacy
   `Ψ(q, p) = (q / (2π), (q - p) / (2π))` between `radianShear (2π t)` and `standardMap t`
   at `t = D_i / s`, Fatou's lemma along `N = (q + 1) * (n + 1)`, and the 1D Jacobian change
   of variables `s = D_i / t`.
3. `asymptoticEntropyLowerBound_of_tracks`: deduction of `AsymptoticEntropyLowerBound` from the
   Track 2, 3, 4, and 8 deliverables via fixed-`C` comparison and monotone convergence exhaustion
   `E_j = E ∩ [1/(j+2), j+2]`.
4. `positiveLengthImpliesSmallKick_of_asymptotic`: deduction of `PositiveLengthImpliesSmallKick`
   from `AsymptoticEntropyLowerBound` and `MeasurableHProp`.
5. `mainTheorem_of_positiveLength`: deduction of `MainTheorem` from
   `PositiveLengthImpliesSmallKick`.
6. `smallKickPositiveEntropy_of_positiveLength`: unconditional `SmallKickPositiveEntropy`
   combining `PositiveLengthImpliesSmallKick` with `OAI.StandardMapEntropy.main_entropy`.
-/

set_option autoImplicit false

namespace SmallParameterStandardMap

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Sign Symmetry `H(-k) = H(k)` and Measurability of `SmallParameterStandardMap.H` -/

private lemma continuous_sine_circle : Continuous SmallParameterStandardMap.sine := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
  have hfn : SmallParameterStandardMap.sine ∘ ((↑) : ℝ → Circle) = fun x : ℝ => Real.sin (2 * Real.pi * x) := by
    ext x; rfl
  rw [hfn]
  exact Real.continuous_sin.comp (continuous_const.mul continuous_id)

private lemma continuous_cosine_circle : Continuous SmallParameterStandardMap.cosine := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
  have hfn : SmallParameterStandardMap.cosine ∘ ((↑) : ℝ → Circle) = fun x : ℝ => Real.cos (2 * Real.pi * x) := by
    ext x; rfl
  rw [hfn]
  exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma sine_add_half (x : Circle) :
    SmallParameterStandardMap.sine (x + ((1 / 2 : ℝ) : Circle)) = -SmallParameterStandardMap.sine x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [← QuotientAddGroup.mk_add]
    change Real.sin (2 * Real.pi * (r + 1 / 2)) = -Real.sin (2 * Real.pi * r)
    rw [show 2 * Real.pi * (r + 1 / 2) = 2 * Real.pi * r + Real.pi by ring, Real.sin_add_pi]

/-- Half-turn phase shift `(x, y) ↦ (x + 1/2, y)` conjugating `standardMap (-k)` to `standardMap k`. -/
private noncomputable def halfTurnShift (z : Torus) : Torus :=
  (z.1 + ((1 / 2 : ℝ) : Circle), z.2)

private lemma halfTurnShift_involutive : Function.Involutive halfTurnShift := by
  intro ⟨x, y⟩
  unfold halfTurnShift
  dsimp only
  ext
  · rw [add_assoc, ← QuotientAddGroup.mk_add, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num,
      AddCircle.coe_period, add_zero]
  · rfl

private lemma measurable_halfTurnShift : Measurable halfTurnShift :=
  (measurable_fst.add measurable_const).prodMk measurable_snd

private lemma measurePreserving_halfTurnShift :
    MeasurePreserving halfTurnShift SmallParameterStandardMap.area SmallParameterStandardMap.area := by
  unfold SmallParameterStandardMap.area halfTurnShift
  exact (measurePreserving_add_right (volume : Measure Circle) ((1 / 2 : ℝ) : Circle)).prod
    (MeasurePreserving.id (volume : Measure Circle))

private lemma halfTurnShift_standardMap_neg (k : ℝ) (z : Torus) :
    halfTurnShift (standardMap (-k) z) = standardMap k (halfTurnShift z) := by
  rcases z with ⟨x, y⟩
  unfold halfTurnShift standardMap
  dsimp only
  rw [sine_add_half, show k * -sine x = -k * sine x by ring]
  ext
  · abel_nf
  · rfl

private lemma halfTurnShift_iterate_neg (k : ℝ) (n : ℕ) (z : Torus) :
    halfTurnShift ((standardMap (-k))^[n] z) = (standardMap k)^[n] (halfTurnShift z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      halfTurnShift_standardMap_neg]

lemma H_neg_eq (k : ℝ) : SmallParameterStandardMap.H (-k) = SmallParameterStandardMap.H k := by
  have hle : ∀ t : ℝ, SmallParameterStandardMap.H (-t) ≤ SmallParameterStandardMap.H t := by
    intro t
    unfold SmallParameterStandardMap.H metricEntropy
    refine iSup_le fun r => iSup_le fun p => ?_
    let q : FinitePartition r := ⟨p.val ∘ halfTurnShift, p.property.comp measurable_halfTurnShift⟩
    refine le_iSup_of_le r (le_iSup_of_le q ?_)
    have hatom : ∀ (n : ℕ) (w : Fin n → Fin (r + 1)),
        blockAtom (standardMap (-t)) p n w =
          halfTurnShift ⁻¹' (blockAtom (standardMap t) q n w) := by
      intro n w
      ext z
      change (∀ i : Fin n, p.val ((standardMap (-t))^[i.val] z) = w i) ↔
        ∀ i : Fin n, p.val (halfTurnShift ((standardMap t)^[i.val] (halfTurnShift z))) = w i
      exact forall_congr' fun i => by
        rw [← halfTurnShift_iterate_neg, halfTurnShift_involutive]
    have hq_meas : ∀ (n : ℕ) (w : Fin n → Fin (r + 1)),
        MeasurableSet (blockAtom (standardMap t) q n w) := by
      intro n w
      have hset : blockAtom (standardMap t) q n w =
          ⋂ i : Fin n, (q.val ∘ (standardMap t)^[i.val]) ⁻¹' {w i} := by
        ext z; simp [blockAtom]
      rw [hset]
      refine MeasurableSet.iInter fun i => ?_
      exact (q.property.comp
        (((OAI.StandardMapEntropy.continuous_standardMap t).iterate i.val).measurable))
        (MeasurableSingletonClass.measurableSet_singleton (w i))
    have hblock : ∀ n : ℕ,
        blockEntropy SmallParameterStandardMap.area (standardMap (-t)) p n =
          blockEntropy SmallParameterStandardMap.area (standardMap t) q n := by
      intro n
      unfold blockEntropy
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hatom n w,
        measurePreserving_halfTurnShift.measure_preimage (hq_meas n w).nullMeasurableSet]
    unfold partitionEntropy
    simp_rw [hblock]
    exact le_rfl
  exact le_antisymm (hle k) (by simpa only [neg_neg] using hle (-k))

lemma H_abs_eq (k : ℝ) : SmallParameterStandardMap.H |k| = SmallParameterStandardMap.H k := by
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]
  · rw [abs_of_neg hk, H_neg_eq]

private lemma continuous_standardMap_uncurry :
    Continuous (fun p : ℝ × Torus => standardMap p.1 p.2) := by
  unfold standardMap
  have hcoe : Continuous (fun x : ℝ => (x : Circle)) := AddCircle.continuous_mk' 1
  have hk_sin : Continuous (fun p : ℝ × Torus => ((p.1 * sine p.2.1 : ℝ) : Circle)) :=
    hcoe.comp (continuous_fst.mul (continuous_sine_circle.comp (continuous_fst.comp continuous_snd)))
  have hx : Continuous (fun p : ℝ × Torus => p.2.1) := continuous_fst.comp continuous_snd
  have hy : Continuous (fun p : ℝ × Torus => p.2.2) := continuous_snd.comp continuous_snd
  exact ((hx.add hy).add hk_sin).prodMk (hy.add hk_sin)

private lemma continuous_standardMap_iterate_uncurry (n : ℕ) :
    Continuous (fun p : ℝ × Torus => (standardMap p.1)^[n] p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have hfn : (fun p : ℝ × Torus => (standardMap p.1)^[n + 1] p.2) =
        fun p : ℝ × Torus => standardMap p.1 ((standardMap p.1)^[n] p.2) := by
      funext p; exact Function.iterate_succ_apply' _ n p.2
    rw [hfn]
    exact continuous_standardMap_uncurry.comp (continuous_fst.prodMk ih)

private lemma continuous_matrix_fin2 {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j : Fin 2, Continuous (fun x => f x i j)) : Continuous f := by
  change Continuous (fun x (i : Fin 2) (j : Fin 2) => f x i j)
  exact continuous_pi fun i => continuous_pi fun j => h i j

private lemma continuous_matrix_mul {α : Type*} [TopologicalSpace α]
    {f g : α → Matrix (Fin 2) (Fin 2) ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) := by
  refine continuous_matrix_fin2 fun i j => ?_
  have hentry : ∀ (M : α → Matrix (Fin 2) (Fin 2) ℝ), Continuous M →
      ∀ r s : Fin 2, Continuous (fun x => M x r s) := fun M hM r s =>
    (continuous_apply s).comp ((continuous_apply r).comp hM)
  have hfn : (fun x => (f x * g x) i j) =
      fun x => f x i 0 * g x 0 j + f x i 1 * g x 1 j := by
    ext x; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfn]
  exact ((hentry f hf i 0).mul (hentry g hg 0 j)).add
    ((hentry f hf i 1).mul (hentry g hg 1 j))

private lemma continuous_standardDerivMat_uncurry :
    Continuous (fun p : ℝ × Torus => standardDerivMat p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × Torus => 2 * Real.pi * p.1 * cosine p.2.1) :=
    (continuous_const.mul continuous_fst).mul
      (continuous_cosine_circle.comp (continuous_fst.comp continuous_snd))
  refine continuous_matrix_fin2 fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [standardDerivMat, Matrix.of_apply]
  · exact continuous_const.add hc
  · exact continuous_const
  · exact hc
  · exact continuous_const

private lemma continuous_cocycleProd_standardMap_uncurry (n : ℕ) :
    Continuous (fun p : ℝ × Torus =>
      cocycleProd (standardMap p.1) (standardDerivMat p.1) p.2 n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_matrix_mul
      (continuous_standardDerivMat_uncurry.comp
        (continuous_fst.prodMk (continuous_standardMap_iterate_uncurry n))) ih

private lemma standardDerivMat_det_one (k : ℝ) (z : Torus) :
    (standardDerivMat k z).det = 1 := by
  unfold standardDerivMat
  rw [Matrix.det_fin_two_of]
  ring

private lemma cocycleProd_standardMap_det_one (k : ℝ) (z : Torus) (n : ℕ) :
    (cocycleProd (standardMap k) (standardDerivMat k) z n).det = 1 :=
  cocycleProdGen_det_one _ _ z n fun _ _ => standardDerivMat_det_one k _

private lemma continuous_avg_log_cocycleProd (m : ℕ) :
    Continuous (fun t : ℝ =>
      (∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z (m + 1)))
        ∂SmallParameterStandardMap.area) / (m + 1 : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let Φ : ℝ × Torus → ℝ := fun p =>
    Real.log (eucOpNorm (cocycleProd (standardMap p.1) (standardDerivMat p.1) p.2 (m + 1)))
  have hΦ_cont : Continuous Φ := by
    refine Continuous.log (continuous_eucOpNorm.comp
      (continuous_cocycleProd_standardMap_uncurry (m + 1))) fun p => ?_
    exact (lt_of_lt_of_le zero_lt_one
      (eucOpNorm_ge_one_of_det_eq_one (cocycleProd_standardMap_det_one p.1 p.2 (m + 1)))).ne'
  suffices hint_cont : Continuous (fun t : ℝ => ∫ z, Φ (t, z) ∂SmallParameterStandardMap.area) from
    hint_cont.div_const _
  rw [continuous_iff_continuousAt]
  intro t₀
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ (univ : Set Torus)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hΦ_cont.continuousOn
  have hnhds : Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hnhds] with t ht
    exact Eventually.of_forall fun z => hB (t, z) ⟨ht, trivial⟩
  · exact integrable_const B
  · exact Eventually.of_forall fun z =>
      (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Proof of `MeasurableHProp` (`R29`): `k ↦ SmallParameterStandardMap.H k` is Borel measurable on `ℝ`. -/
theorem measurableH_proof : MeasurableHProp := by
  unfold MeasurableHProp
  let g : ℕ → ℝ → ℝ := fun m t =>
    (∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z (m + 1)))
      ∂SmallParameterStandardMap.area) / (m + 1 : ℝ)
  have hg_meas : ∀ m : ℕ, Measurable (fun k : ℝ => ENNReal.ofReal (g m |k|)) := fun m =>
    ENNReal.measurable_ofReal.comp ((continuous_avg_log_cocycleProd m).measurable.comp
      continuous_abs.measurable)
  have hH_eq_iInf : ∀ k : ℝ, SmallParameterStandardMap.H k = ⨅ m : ℕ, ENNReal.ofReal (g m |k|) := by
    intro k
    rw [← H_abs_eq k]
    set t := |k|
    have ht : 0 ≤ t := abs_nonneg k
    rw [H_eq_oai t,
      OAI.StandardMapEntropy.metricEntropy_eq_integral_standardLyapunov t ht]
    set L_int : ℝ := ∫ z, OAI.StandardMapEntropy.standardLyapunov t ht z ∂SmallParameterStandardMap.area
    have h_tendsto_all :
        Tendsto (fun n : ℕ =>
          (∫ z, Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct t z n‖
            ∂SmallParameterStandardMap.area) / (n : ℝ)) atTop (𝓝 L_int) :=
      OAI.StandardMapEntropy.tendsto_integral_standardDerivative_average t ht
    have h_tendsto_g : Tendsto (fun m : ℕ => g m t) atTop (𝓝 L_int) := by
      have hshift := (tendsto_add_atTop_iff_nat 1).mpr h_tendsto_all
      refine hshift.congr fun m => ?_
      dsimp only [g]
      simp_rw [eucOpNorm_cocycleProd_standardMap]
      push_cast
      rfl
    have h_int_n : ∀ n : ℕ,
        Integrable (fun z =>
          Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z n)))
          SmallParameterStandardMap.area := by
      intro n
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      have hc : Continuous (fun z : Torus =>
          Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z n))) := by
        refine Continuous.log (continuous_eucOpNorm.comp
          ((continuous_cocycleProd_standardMap_uncurry n).comp
            (continuous_const.prodMk continuous_id))) fun z => ?_
        exact (lt_of_lt_of_le zero_lt_one
          (eucOpNorm_ge_one_of_det_eq_one (cocycleProd_standardMap_det_one t z n))).ne'
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hblock_pw : ∀ (p q : ℕ) (z : Torus),
        Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z ((q + 1) * p))) ≤
          ∑ r ∈ Finset.range (q + 1),
            Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
              ((standardMap t)^[r * p] z) p)) := by
      intro p q
      induction q with
      | zero =>
        intro z
        simp only [zero_add, one_mul, Finset.range_one, Finset.sum_singleton, zero_mul,
          Function.iterate_zero, id_eq, le_refl]
      | succ r ihr =>
        intro z
        rw [show (r + 1 + 1) * p = (r + 1) * p + p by ring]
        have hmul := cocycleProdGen_add (standardMap t) (standardDerivMat t) z ((r + 1) * p) p
        have hgeA := eucOpNorm_ge_one_of_det_eq_one
          (cocycleProd_standardMap_det_one t z ((r + 1) * p + p))
        have hge1 := eucOpNorm_ge_one_of_det_eq_one
          (cocycleProd_standardMap_det_one t ((standardMap t)^[(r + 1) * p] z) p)
        have hge2 := eucOpNorm_ge_one_of_det_eq_one
          (cocycleProd_standardMap_det_one t z ((r + 1) * p))
        have hle_norm :
            eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z ((r + 1) * p + p)) ≤
              eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                ((standardMap t)^[(r + 1) * p] z) p) *
                eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z ((r + 1) * p)) := by
          change eucOpNorm (cocycleProdGen _ _ z ((r + 1) * p + p)) ≤ _
          rw [hmul]; exact eucOpNorm_mul_le _ _
        have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hgeA) hle_norm
        rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hge1).ne'
          (lt_of_lt_of_le zero_lt_one hge2).ne'] at hlog
        rw [Finset.sum_range_succ]
        linarith [ihr z]
    apply le_antisymm
    · refine le_iInf fun m => ENNReal.ofReal_le_ofReal ?_
      let p : ℕ := m + 1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hmp := OAI.StandardMapEntropy.measurePreserving_standardMap t
      have hsub_q : ∀ q : ℕ,
          (∫ z, Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct t z ((q + 1) * p)‖
            ∂SmallParameterStandardMap.area) / (((q + 1) * p : ℕ) : ℝ) ≤ g m t := by
        intro q
        simp_rw [← eucOpNorm_cocycleProd_standardMap]
        have hN_pos : (0 : ℝ) < (((q + 1) * p : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hN_pos]
        have hint_le :
            (∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z
                ((q + 1) * p))) ∂SmallParameterStandardMap.area) ≤
              ((q + 1 : ℕ) : ℝ) *
                ∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z p))
                  ∂SmallParameterStandardMap.area := by
          calc
            _ ≤ ∫ z, (∑ r ∈ Finset.range (q + 1),
                  Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                    ((standardMap t)^[r * p] z) p))) ∂SmallParameterStandardMap.area :=
              integral_mono (h_int_n ((q + 1) * p))
                (integrable_finsetSum _ fun r _ =>
                  (hmp.iterate (r * p)).integrable_comp_of_integrable (h_int_n p))
                (hblock_pw p q)
            _ = ∑ r ∈ Finset.range (q + 1),
                  ∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                    ((standardMap t)^[r * p] z) p)) ∂SmallParameterStandardMap.area :=
              integral_finsetSum (Finset.range (q + 1)) fun r _ =>
                (hmp.iterate (r * p)).integrable_comp_of_integrable (h_int_n p)
            _ = ((q + 1 : ℕ) : ℝ) *
                  ∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z p))
                    ∂SmallParameterStandardMap.area := by
              have hterm : ∀ r : ℕ,
                  (∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                    ((standardMap t)^[r * p] z) p)) ∂SmallParameterStandardMap.area) =
                  ∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z p))
                    ∂SmallParameterStandardMap.area := fun r =>
                OAI.BoundedSubadditive.integral_comp (hmp.iterate (r * p))
                  (h_int_n p).aestronglyMeasurable
              simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcast_eq : (((q + 1) * p : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) * (m + 1 : ℝ) := by
          dsimp [p]; push_cast; ring
        have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
        calc
          (∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z
              ((q + 1) * p))) ∂SmallParameterStandardMap.area)
            ≤ ((q + 1 : ℕ) : ℝ) *
                ∫ z, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z p))
                  ∂SmallParameterStandardMap.area := hint_le
          _ = g m t * (((q + 1) * p : ℕ) : ℝ) := by
            dsimp [g, p]; rw [hcast_eq]; field_simp [hm1_ne]
      have hsubseq : StrictMono (fun q : ℕ => (q + 1) * p) := fun a b hab =>
        Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1) (Nat.succ_pos m)
      exact le_of_tendsto (h_tendsto_all.comp hsubseq.tendsto_atTop) (Eventually.of_forall hsub_q)
    · have hconv_enn :
          Tendsto (fun m : ℕ => ENNReal.ofReal (g m t)) atTop (𝓝 (ENNReal.ofReal L_int)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_tendsto_g
      exact ge_of_tendsto hconv_enn (Eventually.of_forall fun m => iInf_le _ m)
  have hfun_eq : SmallParameterStandardMap.H = fun k : ℝ => ⨅ m : ℕ, ENNReal.ofReal (g m |k|) :=
    funext hH_eq_iInf
  rw [hfun_eq]
  exact Measurable.iInf hg_meas

/-! ## 2. Positive-Action Conjugacy and `LimitingSliceLowerBoundProp` (`R29`, `R02` (4)) -/

/-- Rescaling isomorphism `ℝ / (2π ℤ) ≃+ ℝ / ℤ` sending `(r : RadianCircle) ↦ ((r / (2π)) : Circle)`. -/
private noncomputable def radToTurnEquiv : RadianCircle ≃+ Circle :=
  AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero

private lemma continuous_radToTurnEquiv : Continuous radToTurnEquiv :=
  AddCircle.continuous_equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero

private lemma radToTurnEquiv_mk (r : ℝ) :
    radToTurnEquiv (r : RadianCircle) = ((r / (2 * Real.pi) : ℝ) : Circle) := by
  change AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero (r : RadianCircle) = _
  rw [AddCircle.equivAddCircle_apply_mk]
  congr 1
  ring

private lemma sine_radToTurnEquiv (q : RadianCircle) :
    SmallParameterStandardMap.sine (radToTurnEquiv q) = sineRad q := by
  induction q using QuotientAddGroup.induction_on with
  | H r =>
    rw [radToTurnEquiv_mk]
    change Real.sin (2 * Real.pi * (r / (2 * Real.pi))) = Real.sin r
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

private lemma cosine_radToTurnEquiv (q : RadianCircle) :
    SmallParameterStandardMap.cosine (radToTurnEquiv q) = cosRad q := by
  induction q using QuotientAddGroup.induction_on with
  | H r =>
    rw [radToTurnEquiv_mk]
    change Real.cos (2 * Real.pi * (r / (2 * Real.pi))) = Real.cos r
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

private lemma measurePreserving_radToTurnEquiv :
    MeasurePreserving radToTurnEquiv radianHaar (volume : Measure Circle) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine ⟨continuous_radToTurnEquiv.measurable, ?_⟩
  ext U hU
  rw [Measure.map_apply continuous_radToTurnEquiv.measurable hU]
  unfold radianHaar
  rw [Measure.smul_apply, smul_eq_mul,
    AddCircle.add_projection_respects_measure (2 * Real.pi) 0
      (continuous_radToTurnEquiv.measurable hU),
    AddCircle.add_projection_respects_measure 1 0 hU, zero_add, zero_add]
  let S : Set ℝ := QuotientAddGroup.mk ⁻¹' U ∩ Ioc 0 1
  have hS_meas : MeasurableSet S :=
    ((AddCircle.continuous_mk' 1).measurable hU).inter measurableSet_Ioc
  have himg :
      QuotientAddGroup.mk ⁻¹' (radToTurnEquiv ⁻¹' U) ∩ Ioc 0 (2 * Real.pi) =
        (fun x : ℝ => 2 * Real.pi * x) '' S := by
    ext r
    constructor
    · rintro ⟨hrU, hr0, hr2pi⟩
      refine ⟨r / (2 * Real.pi), ⟨?_, div_pos hr0 Real.two_pi_pos,
        (div_le_one Real.two_pi_pos).mpr hr2pi⟩, mul_div_cancel₀ r Real.two_pi_pos.ne'⟩
      change ((r / (2 * Real.pi) : ℝ) : Circle) ∈ U
      rw [← radToTurnEquiv_mk r]
      exact hrU
    · rintro ⟨x, ⟨hxU, hx0, hx1⟩, rfl⟩
      refine ⟨?_, mul_pos Real.two_pi_pos hx0, ?_⟩
      · change radToTurnEquiv ((2 * Real.pi * x : ℝ) : RadianCircle) ∈ U
        rw [radToTurnEquiv_mk, mul_div_cancel_left₀ x Real.two_pi_pos.ne']
        exact hxU
      · nlinarith [Real.two_pi_pos]
  rw [himg]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hS_meas
    (f := fun x : ℝ => 2 * Real.pi * x) (f' := fun _ : ℝ => 2 * Real.pi)
    (fun x _ => by
      simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).hasDerivWithinAt)
    (fun x₁ _ x₂ _ h => mul_left_cancel₀ Real.two_pi_pos.ne' h)
    (fun _ => (1 : ℝ≥0∞))
  simp only [abs_of_pos Real.two_pi_pos, lintegral_const,
    Measure.restrict_apply_univ, one_mul, mul_one] at hjac
  rw [hjac, ← mul_assoc, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Phase-to-turn conjugacy `Ψ(q, p) = (q / (2π), (q - p) / (2π))` (`R29` L43). -/
private noncomputable def radianPhaseToTorus (w : RadianTorus) : Torus :=
  (radToTurnEquiv w.1, radToTurnEquiv (w.1 - w.2))

private lemma measurable_radianPhaseToTorus : Measurable radianPhaseToTorus :=
  (continuous_radToTurnEquiv.comp continuous_fst).measurable.prodMk
    (continuous_radToTurnEquiv.comp (continuous_fst.sub continuous_snd)).measurable

private lemma measurePreserving_radianPhaseToTorus :
    MeasurePreserving radianPhaseToTorus radianArea SmallParameterStandardMap.area := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hprod : MeasurePreserving (Prod.map radToTurnEquiv radToTurnEquiv)
      radianArea SmallParameterStandardMap.area :=
    measurePreserving_radToTurnEquiv.prod measurePreserving_radToTurnEquiv
  have hneg : MeasurePreserving (fun z : Torus => (z.1, -z.2))
      SmallParameterStandardMap.area SmallParameterStandardMap.area :=
    (MeasurePreserving.id (volume : Measure Circle)).prod
      ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure Circle)⟩
  let g : Circle → Circle → Circle := fun x y => y + x
  have hg_meas : Measurable (Function.uncurry g) := measurable_snd.add measurable_fst
  have hg_map : ∀ x : Circle, Measure.map (g x) (volume : Measure Circle) = volume :=
    fun x => map_add_right_eq_self (volume : Measure Circle) x
  have hskew : MeasurePreserving (fun z : Torus => (z.1, g z.1 z.2))
      SmallParameterStandardMap.area SmallParameterStandardMap.area :=
    (MeasurePreserving.id (volume : Measure Circle)).skew_product hg_meas
      (Eventually.of_forall hg_map)
  have hcomp := (hskew.comp hneg).comp hprod
  convert hcomp using 1
  funext ⟨q, p⟩
  simp only [Function.comp_apply, Prod.map_apply, radianPhaseToTorus, g, map_sub]
  congr 1
  abel_nf

private lemma radianPhaseToTorus_radianShear (t : ℝ) (w : RadianTorus) :
    radianPhaseToTorus (radianShear (2 * Real.pi * t) w) =
      standardMap t (radianPhaseToTorus w) := by
  rcases w with ⟨q, p⟩
  unfold radianPhaseToTorus radianShear standardMap
  dsimp only
  have hk_term :
      radToTurnEquiv ((2 * Real.pi * t * sineRad q : ℝ) : RadianCircle) =
        ((t * SmallParameterStandardMap.sine (radToTurnEquiv q) : ℝ) : Circle) := by
    rw [radToTurnEquiv_mk, sine_radToTurnEquiv,
      show 2 * Real.pi * t * sineRad q / (2 * Real.pi) = t * sineRad q by
        field_simp [Real.two_pi_pos.ne']]
  apply Prod.ext
  · dsimp only
    simp only [map_add, map_sub, hk_term]
    abel_nf
  · dsimp only
    rw [show q + q - p + ((2 * Real.pi * t * sineRad q : ℝ) : RadianCircle) - q =
        (q - p) + ((2 * Real.pi * t * sineRad q : ℝ) : RadianCircle) by abel_nf,
      map_add, hk_term]

/-- Involutive linear frame `J = !![1, 0; 1, -1]` intertwining `limitingAngleDeriv` and `standardDerivMat`. -/
private def shearToTurnMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, -1]

private lemma shearToTurnMat_mul_self : shearToTurnMat * shearToTurnMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearToTurnMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma shearToTurnMat_norm_le : eucOpNorm shearToTurnMat ≤ 2 := by
  refine (eucOpNorm_le_frob shearToTurnMat).trans ?_
  rw [ ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  simp [shearToTurnMat]
  norm_num

private lemma limitingMap_iterate_pos (D_plus D_minus : ℝ) {s : ℝ} (hs : 0 < s)
    (i : Bool) (w : RadianTorus) (n : ℕ) :
    (limitingMap D_plus D_minus)^[n] (s, i, w) =
      (s, i, (radianShear (2 * Real.pi * (sheetD D_plus D_minus i / s)))^[n] w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    unfold limitingMap radianShear
    simp only [hs.ne', ↓reduceIte, hs, abs_of_pos hs]

private lemma radianPhaseToTorus_iterate (t : ℝ) (w : RadianTorus) (n : ℕ) :
    radianPhaseToTorus ((radianShear (2 * Real.pi * t))^[n] w) =
      (standardMap t)^[n] (radianPhaseToTorus w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', radianPhaseToTorus_radianShear, ih,
      ← Function.iterate_succ_apply' (standardMap t)]

private lemma shearToTurnMat_conj_step (D_plus D_minus : ℝ) {s : ℝ} (hs : 0 < s)
    (i : Bool) (w : RadianTorus) :
    shearToTurnMat * limitingAngleDeriv D_plus D_minus (s, i, w) * shearToTurnMat =
      standardDerivMat (sheetD D_plus D_minus i / s) (radianPhaseToTorus w) := by
  unfold limitingAngleDeriv standardDerivMat radianPhaseToTorus
  simp only [hs.ne', ↓reduceIte, abs_of_pos hs, cosine_radToTurnEquiv]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [shearToTurnMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma shearToTurnMat_conj_prod (D_plus D_minus : ℝ) {s : ℝ} (hs : 0 < s)
    (i : Bool) (w : RadianTorus) (n : ℕ) :
    shearToTurnMat * limitingAngleDerivProd D_plus D_minus (s, i, w) n * shearToTurnMat =
      cocycleProd (standardMap (sheetD D_plus D_minus i / s))
        (standardDerivMat (sheetD D_plus D_minus i / s)) (radianPhaseToTorus w) n := by
  induction n with
  | zero =>
    simp only [limitingAngleDerivProd, cocycleProd, cocycleProdGen, Matrix.mul_one]
    exact shearToTurnMat_mul_self
  | succ n ih =>
    set t := sheetD D_plus D_minus i / s
    change shearToTurnMat *
        (limitingAngleDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[n] (s, i, w)) *
          limitingAngleDerivProd D_plus D_minus (s, i, w) n) * shearToTurnMat =
      standardDerivMat t ((standardMap t)^[n] (radianPhaseToTorus w)) *
        cocycleProd (standardMap t) (standardDerivMat t) (radianPhaseToTorus w) n
    rw [limitingMap_iterate_pos D_plus D_minus hs i w n, ← radianPhaseToTorus_iterate t w n,
      ← shearToTurnMat_conj_step D_plus D_minus hs i ((radianShear (2 * Real.pi * t))^[n] w),
      ← ih]
    calc
      shearToTurnMat *
          (limitingAngleDeriv D_plus D_minus (s, i, (radianShear (2 * Real.pi * t))^[n] w) *
            limitingAngleDerivProd D_plus D_minus (s, i, w) n) * shearToTurnMat
        = shearToTurnMat *
            limitingAngleDeriv D_plus D_minus (s, i, (radianShear (2 * Real.pi * t))^[n] w) *
            (1 : Matrix (Fin 2) (Fin 2) ℝ) *
            limitingAngleDerivProd D_plus D_minus (s, i, w) n * shearToTurnMat := by
          simp [Matrix.mul_assoc]
      _ = (shearToTurnMat *
            limitingAngleDeriv D_plus D_minus (s, i, (radianShear (2 * Real.pi * t))^[n] w) *
            shearToTurnMat) *
          (shearToTurnMat * limitingAngleDerivProd D_plus D_minus (s, i, w) n *
            shearToTurnMat) := by
          rw [← shearToTurnMat_mul_self]
          simp [Matrix.mul_assoc]

private lemma lintegral_inv_change_of_variables {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    (∫⁻ s in Ioo 0 C, SmallParameterStandardMap.H (D / s)) =
      ENNReal.ofReal D * ∫⁻ t in Ioi (D / C), SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2) := by
  have hDC_pos : 0 < D / C := div_pos hD hC
  let φ : ℝ → ℝ := fun t => D / t
  let φ' : ℝ → ℝ := fun t => -D / t ^ 2
  have himg : φ '' Ioi (D / C) = Ioo 0 C := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht_pos : 0 < t := hDC_pos.trans ht
      refine ⟨div_pos hD ht_pos, ?_⟩
      rw [div_lt_iff₀ ht_pos]
      have h1 : D < C * t := by
        have := (div_lt_iff₀ hC).mp ht
        linarith
      linarith
    · rintro ⟨hs0, hsC⟩
      refine ⟨D / s, ?_, ?_⟩
      · exact (div_lt_div_iff_of_pos_left hD hC hs0).mpr hsC
      · dsimp [φ]; field_simp [hs0.ne', hD.ne']
  have hderiv : ∀ t ∈ Ioi (D / C), HasDerivWithinAt φ (φ' t) (Ioi (D / C)) t := by
    intro t ht
    have ht_pos : 0 < t := hDC_pos.trans ht
    have hd : HasDerivAt φ (-D / t ^ 2) t := by
      simpa [φ, div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht_pos.ne').const_mul D
    exact hd.hasDerivWithinAt
  have hinj : InjOn φ (Ioi (D / C)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht₁_pos : 0 < t₁ := hDC_pos.trans ht₁
    have ht₂_pos : 0 < t₂ := hDC_pos.trans ht₂
    dsimp [φ] at heq
    have hmul : D * t₂ = D * t₁ := (div_eq_div_iff ht₁_pos.ne' ht₂_pos.ne').mp heq
    exact (mul_left_cancel₀ hD.ne' hmul).symm
  rw [← himg,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
      (fun s => SmallParameterStandardMap.H (D / s))]
  have hmeas_integrand :
      Measurable (fun t : ℝ => SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) :=
    measurableH_proof.div (ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable)
  rw [← lintegral_const_mul _ hmeas_integrand]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht_pos : 0 < t := hDC_pos.trans ht
  have habs : |φ' t| = D / t ^ 2 := by
    dsimp [φ']
    rw [abs_div, abs_neg, abs_of_pos hD, abs_of_pos (sq_pos_of_pos ht_pos)]
  have hφφ : D / φ t = t := by
    dsimp [φ]; field_simp [ht_pos.ne', hD.ne']
  rw [habs, hφφ, ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht_pos), ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul]
  ac_rfl

/-- Proof of `LimitingSliceLowerBoundProp` (`R29`, `R02` (4)). -/
theorem limitingSliceLowerBound_proof : LimitingSliceLowerBoundProp := by
  intro D_plus D_minus C hDp hDm hC
  have hprob_lim : IsProbabilityMeasure (limitingMeasure C) :=
    isProbabilityMeasure_limitingMeasure hC
  let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • (volume.restrict (Ioo (-C) C))
  let μ_b : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)
  have hprob_s : IsProbabilityMeasure μ_s := by
    refine ⟨?_⟩
    simp only [μ_s, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_neg_eq_add, smul_eq_mul, show C + C = 2 * C by ring]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  have hprob_b : IsProbabilityMeasure μ_b := by
    refine ⟨?_⟩
    simp only [μ_b, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let Φ : ℕ → LimitingState → ℝ≥0∞ := fun N x =>
    ENNReal.ofReal
      (Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x N)) / (N : ℝ))
  have hΦ_meas : ∀ N : ℕ, Measurable (Φ N) := fun N =>
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_log.comp
        (continuous_eucOpNorm.measurable.comp
          (measurable_limitingAngleDerivProd D_plus D_minus N))).div_const _)
  -- Step 1: Lower-bound `ENNReal.ofReal (I_N / N)` by Tonelli restriction to `s ∈ Ioo 0 C`.
  have hslice_tonelli : ∀ N : ℕ, 0 < N →
      ENNReal.ofReal (1 / (4 * C)) *
        (∫⁻ s in Ioo 0 C,
          ((∫⁻ w, Φ N (s, true, w) ∂radianArea) +
            (∫⁻ w, Φ N (s, false, w) ∂radianArea))) ≤
      ENNReal.ofReal
        ((∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x N))
            ∂limitingMeasure C) / (N : ℝ)) := by
    intro N _hN
    have hint_N :
        Integrable
          (fun x => Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x N)) / (N : ℝ))
          (limitingMeasure C) :=
      (integrable_log_limitingAngleDerivProd D_plus D_minus hC N).div_const _
    have hnn_N : ∀ x : LimitingState,
        0 ≤ Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x N)) / (N : ℝ) :=
      fun x => div_nonneg
        (Real.log_nonneg
          (eucOpNorm_ge_one_of_det_eq_one (limitingAngleDerivProd_det_one D_plus D_minus x N)))
        (Nat.cast_nonneg N)
    rw [← integral_div, ofReal_integral_eq_lintegral_ofReal hint_N (Eventually.of_forall hnn_N)]
    change _ ≤ ∫⁻ x, Φ N x ∂(μ_s.prod (μ_b.prod radianArea))
    rw [lintegral_prod _ (hΦ_meas N).aemeasurable]
    have dinner : ∀ s : ℝ,
        (∫⁻ y, Φ N (s, y) ∂(μ_b.prod radianArea)) =
          (2 : ℝ≥0∞)⁻¹ *
            ((∫⁻ w, Φ N (s, true, w) ∂radianArea) +
              (∫⁻ w, Φ N (s, false, w) ∂radianArea)) := by
      intro s
      have hm_s : Measurable (fun y : Bool × RadianTorus => Φ N (s, y)) :=
        (hΦ_meas N).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hm_s.aemeasurable]
      dsimp only [μ_b]
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_fintype]
      congr 1
      rw [Fintype.sum_bool]
      simp [Measure.count_singleton']
    simp_rw [dinner]
    have hmeas_sum :
        Measurable (fun s : ℝ =>
          (∫⁻ w, Φ N (s, true, w) ∂radianArea) +
            (∫⁻ w, Φ N (s, false, w) ∂radianArea)) :=
      (((hΦ_meas N).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).lintegral_prod_right').add
      (((hΦ_meas N).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).lintegral_prod_right')
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_const_mul _ hmeas_sum, ← mul_assoc]
    have hconst_eq :
        (ENNReal.ofReal (2 * C))⁻¹ * (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (4 * C)) := by
      have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2_eq, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * C),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hconst_eq]
    exact mul_le_mul_of_nonneg_left
      (lintegral_mono_set (Ioo_subset_Ioo_left (by linarith : -C ≤ 0))) zero_le
  -- Step 2: Pointwise positive-action slice convergence as `N → ∞`.
  have hslice_liminf : ∀ (s : ℝ), 0 < s → ∀ (p : ℕ), 0 < p →
      SmallParameterStandardMap.H (D_plus / s) + SmallParameterStandardMap.H (D_minus / s) ≤
        Filter.liminf
          (fun q : ℕ =>
            (∫⁻ w, Φ ((q + 1) * p) (s, true, w) ∂radianArea) +
              (∫⁻ w, Φ ((q + 1) * p) (s, false, w) ∂radianArea))
          atTop := by
    intro s hs p hp
    have hone_sheet : ∀ i : Bool,
        ∃ b_seq : ℕ → ℝ≥0∞,
          (∀ q : ℕ, b_seq q ≤ ∫⁻ w, Φ ((q + 1) * p) (s, i, w) ∂radianArea) ∧
          Tendsto b_seq atTop (𝓝 (SmallParameterStandardMap.H (sheetD D_plus D_minus i / s))) := by
      intro i
      set t : ℝ := sheetD D_plus D_minus i / s
      have ht_pos : 0 < t := by
        dsimp [t, sheetD]; cases i <;> [exact div_pos hDm hs; exact div_pos hDp hs]
      let b_real : ℕ → ℝ := fun q =>
        let N : ℕ := (q + 1) * p
        (∫ z, Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct t z N‖
          ∂SmallParameterStandardMap.area) / (N : ℝ) - (2 * Real.log 2) / (N : ℝ)
      refine ⟨fun q => ENNReal.ofReal (b_real q), fun q => ?_, ?_⟩
      · set N : ℕ := (q + 1) * p
        have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos q) hp
        have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        -- Boundedness and integrability on `radianArea` for fixed `s > 0`:
        have hmeas_w : Measurable (fun w : RadianTorus =>
            Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N)) / (N : ℝ)) :=
          ((Real.measurable_log.comp
            (continuous_eucOpNorm.measurable.comp
              (measurable_limitingAngleDerivProd D_plus D_minus N))).div_const _).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hnn_w : ∀ w : RadianTorus,
            0 ≤ Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N)) /
              (N : ℝ) :=
          fun w => div_nonneg
            (Real.log_nonneg (eucOpNorm_ge_one_of_det_eq_one
              (limitingAngleDerivProd_det_one D_plus D_minus (s, i, w) N)))
            hN_real_pos.le
        have hpw_le_upper : ∀ w : RadianTorus,
            Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N)) ≤
              Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                (radianPhaseToTorus w) N)) + 2 * Real.log 2 ∧
            Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                (radianPhaseToTorus w) N)) ≤
              Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N)) +
                2 * Real.log 2 := by
          intro w
          have hconj := shearToTurnMat_conj_prod D_plus D_minus hs i w N
          have hinv :
              limitingAngleDerivProd D_plus D_minus (s, i, w) N =
                shearToTurnMat * cocycleProd (standardMap t) (standardDerivMat t)
                  (radianPhaseToTorus w) N * shearToTurnMat := by
            calc
              limitingAngleDerivProd D_plus D_minus (s, i, w) N
                = 1 * limitingAngleDerivProd D_plus D_minus (s, i, w) N * 1 := by simp
              _ = (shearToTurnMat * shearToTurnMat) *
                    limitingAngleDerivProd D_plus D_minus (s, i, w) N *
                    (shearToTurnMat * shearToTurnMat) := by rw [shearToTurnMat_mul_self]
              _ = shearToTurnMat *
                    (shearToTurnMat * limitingAngleDerivProd D_plus D_minus (s, i, w) N *
                      shearToTurnMat) * shearToTurnMat := by simp [Matrix.mul_assoc]
              _ = _ := by rw [hconj]
          have hgeL := eucOpNorm_ge_one_of_det_eq_one
            (limitingAngleDerivProd_det_one D_plus D_minus (s, i, w) N)
          have hgeS := eucOpNorm_ge_one_of_det_eq_one
            (cocycleProd_standardMap_det_one t (radianPhaseToTorus w) N)
          have hJ_le := shearToTurnMat_norm_le
          have hnorm1 :
              eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N) ≤
                eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                  (radianPhaseToTorus w) N) * 4 := by
            calc
              eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N)
                = eucOpNorm (shearToTurnMat * cocycleProd (standardMap t) (standardDerivMat t)
                    (radianPhaseToTorus w) N * shearToTurnMat) := by rw [hinv]
              _ ≤ (eucOpNorm shearToTurnMat * eucOpNorm (cocycleProd (standardMap t)
                    (standardDerivMat t) (radianPhaseToTorus w) N)) * eucOpNorm shearToTurnMat :=
                (eucOpNorm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (eucOpNorm_mul_le _ _) (eucOpNorm_nonneg _))
              _ = eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                    (radianPhaseToTorus w) N) *
                    (eucOpNorm shearToTurnMat * eucOpNorm shearToTurnMat) := by ring
              _ ≤ eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                    (radianPhaseToTorus w) N) * (2 * 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hJ_le hJ_le (eucOpNorm_nonneg _) (by norm_num))
                  (eucOpNorm_nonneg _)
              _ = _ := by ring
          have hnorm2 :
              eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                (radianPhaseToTorus w) N) ≤
                eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N) * 4 := by
            calc
              eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                  (radianPhaseToTorus w) N)
                = eucOpNorm (shearToTurnMat *
                    limitingAngleDerivProd D_plus D_minus (s, i, w) N * shearToTurnMat) := by
                  rw [← hconj]
              _ ≤ (eucOpNorm shearToTurnMat *
                    eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N)) *
                    eucOpNorm shearToTurnMat :=
                (eucOpNorm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (eucOpNorm_mul_le _ _) (eucOpNorm_nonneg _))
              _ = eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N) *
                    (eucOpNorm shearToTurnMat * eucOpNorm shearToTurnMat) := by ring
              _ ≤ eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N) * (2 * 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hJ_le hJ_le (eucOpNorm_nonneg _) (by norm_num))
                  (eucOpNorm_nonneg _)
              _ = _ := by ring
          have hlog4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
          have hl1 := Real.log_le_log (lt_of_lt_of_le zero_lt_one hgeL) hnorm1
          rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hgeS).ne' (by norm_num), hlog4] at hl1
          have hl2 := Real.log_le_log (lt_of_lt_of_le zero_lt_one hgeS) hnorm2
          rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hgeL).ne' (by norm_num), hlog4] at hl2
          exact ⟨hl1, hl2⟩
        have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
        have hc_std : Continuous (fun z : Torus =>
            Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z N))) := by
          refine Continuous.log (continuous_eucOpNorm.comp
            ((continuous_cocycleProd_standardMap_uncurry N).comp
              (continuous_const.prodMk continuous_id))) fun z => ?_
          exact (lt_of_lt_of_le zero_lt_one
            (eucOpNorm_ge_one_of_det_eq_one (cocycleProd_standardMap_det_one t z N))).ne'
        have hint_std : Integrable (fun z : Torus =>
            Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z N)))
            SmallParameterStandardMap.area :=
          hc_std.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint_std_comp : Integrable (fun w : RadianTorus =>
            Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
              (radianPhaseToTorus w) N))) radianArea :=
          measurePreserving_radianPhaseToTorus.integrable_comp_of_integrable hint_std
        have hint_lim_w : Integrable (fun w : RadianTorus =>
            Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N)))
            radianArea := by
          have hmeas_raw : Measurable (fun w : RadianTorus =>
              Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus (s, i, w) N))) :=
            (Real.measurable_log.comp
              (continuous_eucOpNorm.measurable.comp
                (measurable_limitingAngleDerivProd D_plus D_minus N))).comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          refine (hint_std_comp.add (integrable_const (2 * Real.log 2))).mono'
            hmeas_raw.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (eucOpNorm_ge_one_of_det_eq_one
            (limitingAngleDerivProd_det_one D_plus D_minus (s, i, w) N)))]
          exact (hpw_le_upper w).1
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_lim_w.div_const _)
          (Eventually.of_forall hnn_w)]
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div]
        have heq_std_int :
            (∫ w, Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t)
                (radianPhaseToTorus w) N)) ∂radianArea) =
              ∫ z, Real.log ‖OAI.StandardMapEntropy.standardDerivativeProduct t z N‖
                ∂SmallParameterStandardMap.area := by
          have hasm : AEStronglyMeasurable
              (fun z : Torus =>
                Real.log (eucOpNorm (cocycleProd (standardMap t) (standardDerivMat t) z N)))
              (Measure.map radianPhaseToTorus radianArea) := by
            rw [measurePreserving_radianPhaseToTorus.map_eq]
            exact hint_std.aestronglyMeasurable
          have hmap := MeasureTheory.integral_map
            measurable_radianPhaseToTorus.aemeasurable hasm
          rw [measurePreserving_radianPhaseToTorus.map_eq] at hmap
          rw [← hmap]
          simp_rw [eucOpNorm_cocycleProd_standardMap]
        have hint_ineq := integral_mono hint_std_comp
          (hint_lim_w.add (integrable_const (2 * Real.log 2)))
          (fun w => (hpw_le_upper w).2)
        dsimp only [Pi.add_apply] at hint_ineq
        rw [integral_add hint_lim_w (integrable_const _), integral_const,
          Measure.real, measure_univ, ENNReal.toReal_one, one_smul, heq_std_int] at hint_ineq
        dsimp [b_real, N]
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hN_real_pos.le
      · -- Convergence `ENNReal.ofReal (b_real q) → SmallParameterStandardMap.H t` as `q → ∞`:
        rw [H_eq_oai t,
          OAI.StandardMapEntropy.metricEntropy_eq_integral_standardLyapunov t ht_pos.le]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hsubseq : StrictMono (fun q : ℕ => (q + 1) * p) := fun a b hab =>
          Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1) hp
        have h1 := (OAI.StandardMapEntropy.tendsto_integral_standardDerivative_average t
          ht_pos.le).comp hsubseq.tendsto_atTop
        have hden : Tendsto (fun q : ℕ => (((q + 1) * p : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hsubseq.tendsto_atTop
        have h2 : Tendsto (fun q : ℕ => (2 * Real.log 2) / (((q + 1) * p : ℕ) : ℝ))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hden
        have h12 := h1.sub h2
        rw [sub_zero] at h12
        exact h12.congr fun _ => rfl
    obtain ⟨b_pos, hle_pos, htend_pos⟩ := hone_sheet true
    obtain ⟨b_neg, hle_neg, htend_neg⟩ := hone_sheet false
    dsimp [sheetD] at htend_pos htend_neg
    have htend_sum := htend_pos.add htend_neg
    rw [← htend_sum.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun q => add_le_add (hle_pos q) (hle_neg q))
  -- Step 3: Fix arbitrary `n : ℕ` (`p = n + 1`), apply Fatou on `Ioo 0 C`, subadditivity along
  -- `N = (q + 1) * p`, and the 1D Jacobian change of variables `s = D_i / t`.
  rw [limitingMeanExponent]
  refine le_iInf fun n => ?_
  let p : ℕ := n + 1
  have hp : 0 < p := Nat.succ_pos n
  have hIp_int := integrable_log_limitingAngleDerivProd D_plus D_minus hC p
  have hmp_lim := measurePreserving_limitingMap D_plus D_minus C
  have hblock_pw : ∀ (q : ℕ) (x : LimitingState),
      Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x ((q + 1) * p))) ≤
        ∑ r ∈ Finset.range (q + 1),
          Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus
            ((limitingMap D_plus D_minus)^[r * p] x) p)) := by
    intro q
    induction q with
    | zero =>
      intro x
      simp only [zero_add, one_mul, Finset.range_one, Finset.sum_singleton, zero_mul,
        Function.iterate_zero, id_eq, le_refl]
    | succ r ihr =>
      intro x
      rw [show (r + 1 + 1) * p = (r + 1) * p + p by ring]
      have hmul := cocycleProdGen_add (limitingMap D_plus D_minus)
        (limitingAngleDeriv D_plus D_minus) x ((r + 1) * p) p
      have hgeA := eucOpNorm_ge_one_of_det_eq_one
        (limitingAngleDerivProd_det_one D_plus D_minus x ((r + 1) * p + p))
      have hge1 := eucOpNorm_ge_one_of_det_eq_one
        (limitingAngleDerivProd_det_one D_plus D_minus
          ((limitingMap D_plus D_minus)^[(r + 1) * p] x) p)
      have hge2 := eucOpNorm_ge_one_of_det_eq_one
        (limitingAngleDerivProd_det_one D_plus D_minus x ((r + 1) * p))
      have hle_norm :
          eucOpNorm (limitingAngleDerivProd D_plus D_minus x ((r + 1) * p + p)) ≤
            eucOpNorm (limitingAngleDerivProd D_plus D_minus
              ((limitingMap D_plus D_minus)^[(r + 1) * p] x) p) *
              eucOpNorm (limitingAngleDerivProd D_plus D_minus x ((r + 1) * p)) := by
        change eucOpNorm (cocycleProdGen _ _ x ((r + 1) * p + p)) ≤ _
        rw [hmul]; exact eucOpNorm_mul_le _ _
      have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hgeA) hle_norm
      rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hge1).ne'
        (lt_of_lt_of_le zero_lt_one hge2).ne'] at hlog
      rw [Finset.sum_range_succ]
      linarith [ihr x]
  have hsub_q : ∀ q : ℕ,
      ENNReal.ofReal
        ((∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x ((q + 1) * p)))
            ∂limitingMeasure C) / (((q + 1) * p : ℕ) : ℝ)) ≤
      ENNReal.ofReal
        ((∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (n + 1)))
            ∂limitingMeasure C) / (n + 1 : ℝ)) := by
    intro q
    apply ENNReal.ofReal_le_ofReal
    have hN_pos : (0 : ℝ) < (((q + 1) * p : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hN_pos]
    have hIN_int := integrable_log_limitingAngleDerivProd D_plus D_minus hC ((q + 1) * p)
    have hint_le :
        (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x ((q + 1) * p)))
          ∂limitingMeasure C) ≤
        ((q + 1 : ℕ) : ℝ) *
          ∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x p))
            ∂limitingMeasure C := by
      calc
        _ ≤ ∫ x, (∑ r ∈ Finset.range (q + 1),
              Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus
                ((limitingMap D_plus D_minus)^[r * p] x) p))) ∂limitingMeasure C :=
          integral_mono hIN_int
            (integrable_finsetSum _ fun r _ =>
              (hmp_lim.iterate (r * p)).integrable_comp_of_integrable hIp_int)
            (hblock_pw q)
        _ = ∑ r ∈ Finset.range (q + 1),
              ∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus
                ((limitingMap D_plus D_minus)^[r * p] x) p)) ∂limitingMeasure C :=
          integral_finsetSum (Finset.range (q + 1)) fun r _ =>
            (hmp_lim.iterate (r * p)).integrable_comp_of_integrable hIp_int
        _ = ((q + 1 : ℕ) : ℝ) *
              ∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x p))
                ∂limitingMeasure C := by
          have hterm : ∀ r : ℕ,
              (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus
                ((limitingMap D_plus D_minus)^[r * p] x) p)) ∂limitingMeasure C) =
              ∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x p))
                ∂limitingMeasure C := fun r =>
            OAI.BoundedSubadditive.integral_comp (hmp_lim.iterate (r * p))
              hIp_int.aestronglyMeasurable
          simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcast_eq : (((q + 1) * p : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) * (n + 1 : ℝ) := by
      dsimp [p]; push_cast; ring
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    calc
      (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x ((q + 1) * p)))
        ∂limitingMeasure C)
        ≤ ((q + 1 : ℕ) : ℝ) *
            ∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x p))
              ∂limitingMeasure C := hint_le
      _ = ((∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (n + 1)))
              ∂limitingMeasure C) / (n + 1 : ℝ)) * (((q + 1) * p : ℕ) : ℝ) := by
        dsimp [p]; rw [hcast_eq]; field_simp [hn1_ne]
  let F_seq : ℕ → ℝ → ℝ≥0∞ := fun q s =>
    (∫⁻ w, Φ ((q + 1) * p) (s, true, w) ∂radianArea) +
      (∫⁻ w, Φ ((q + 1) * p) (s, false, w) ∂radianArea)
  have hF_meas : ∀ q : ℕ, AEMeasurable (F_seq q) (volume.restrict (Ioo 0 C)) := fun q =>
    ((((hΦ_meas ((q + 1) * p)).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).lintegral_prod_right').add
    (((hΦ_meas ((q + 1) * p)).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).lintegral_prod_right')).aemeasurable
  have hmeas_Hp : Measurable (fun s : ℝ => SmallParameterStandardMap.H (D_plus / s)) :=
    measurableH_proof.comp (measurable_const.div measurable_id)
  calc
    ENNReal.ofReal (1 / (4 * C)) *
        (ENNReal.ofReal D_plus *
            (∫⁻ t in Ioi (D_plus / C), SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) +
          ENNReal.ofReal D_minus *
            (∫⁻ t in Ioi (D_minus / C), SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)))
      = ENNReal.ofReal (1 / (4 * C)) *
          ((∫⁻ s in Ioo 0 C, SmallParameterStandardMap.H (D_plus / s)) +
            (∫⁻ s in Ioo 0 C, SmallParameterStandardMap.H (D_minus / s))) := by
        rw [lintegral_inv_change_of_variables hDp hC, lintegral_inv_change_of_variables hDm hC]
    _ = ENNReal.ofReal (1 / (4 * C)) *
          ∫⁻ s in Ioo 0 C, (SmallParameterStandardMap.H (D_plus / s) + SmallParameterStandardMap.H (D_minus / s)) := by
        rw [lintegral_add_left hmeas_Hp]
    _ ≤ ENNReal.ofReal (1 / (4 * C)) *
          ∫⁻ s in Ioo 0 C, Filter.liminf (fun q => F_seq q s) atTop := by
        refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
          zero_le
        exact hslice_liminf s hs.1 p hp
    _ ≤ ENNReal.ofReal (1 / (4 * C)) *
          Filter.liminf (fun q => ∫⁻ s in Ioo 0 C, F_seq q s) atTop :=
        mul_le_mul_of_nonneg_left (MeasureTheory.lintegral_liminf_le' hF_meas) zero_le
    _ = Filter.liminf
          (fun q => ENNReal.ofReal (1 / (4 * C)) * ∫⁻ s in Ioo 0 C, F_seq q s) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
    _ ≤ ENNReal.ofReal
          ((∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (n + 1)))
              ∂limitingMeasure C) / (n + 1 : ℝ)) := by
        have hbound_q : ∀ q : ℕ,
            ENNReal.ofReal (1 / (4 * C)) * ∫⁻ s in Ioo 0 C, F_seq q s ≤
              ENNReal.ofReal
                ((∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (n + 1)))
                    ∂limitingMeasure C) / (n + 1 : ℝ)) := fun q =>
          (hslice_tonelli ((q + 1) * p) (Nat.mul_pos (Nat.succ_pos q) hp)).trans (hsub_q q)
        exact (Filter.liminf_le_liminf (Eventually.of_forall hbound_q)).trans_eq
          tendsto_const_nhds.liminf_eq

/-! ## 3. Quantitative Asymptotic Entropy Lower Bound and Final Deductions (`R29`, `MainTheorem`) -/

private lemma integrable_of_exp_log_tail {k : ℝ} (S : ReturnSection k)
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (htail : ∀ t : ℝ, 0 ≤ t →
      (S.prob { z | t < Real.log (S.stepBound z) }).toReal ≤ C₂ * Real.exp (-t)) :
    Integrable (fun z => max 0 (Real.log (S.stepBound z))) S.prob := by
  have hprob_S : IsProbabilityMeasure S.prob := by
    refine ⟨?_⟩
    unfold ReturnSection.prob
    simp only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    have hlt_top : SmallParameterStandardMap.area S.carrier < ⊤ :=
      (measure_mono (subset_univ _)).trans_lt (by simp)
    exact ENNReal.inv_mul_cancel S.area_pos.ne' hlt_top.ne
  let g : Torus → ℝ := fun z => max 0 (Real.log (S.stepBound z))
  have hg_meas : Measurable g :=
    measurable_const.max (Real.measurable_log.comp S.measurable_stepBound)
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hpw_le : ∀ z : Torus,
      ‖g z‖ₑ ≤
        1 + ∑' m : ℕ, ({ w : Torus | (m : ℝ) < Real.log (S.stepBound w) }).indicator
          (fun _ => (1 : ℝ≥0∞)) z := by
    intro z
    have hgnn : 0 ≤ g z := le_max_left 0 _
    rw [Real.enorm_eq_ofReal hgnn]
    by_cases hpos : 0 < Real.log (S.stepBound z)
    · have hgz : g z = Real.log (S.stepBound z) := max_eq_right hpos.le
      rw [hgz]
      let N : ℕ := ⌊Real.log (S.stepBound z)⌋₊
      have hlt_N1 : Real.log (S.stepBound z) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmem_m : ∀ m ∈ Finset.range N, (m : ℝ) < Real.log (S.stepBound z) := by
        intro m hm
        have hmN : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hm)
        exact hmN.trans_le (Nat.floor_le hpos.le)
      calc
        ENNReal.ofReal (Real.log (S.stepBound z))
          ≤ ENNReal.ofReal ((N : ℝ) + 1) := ENNReal.ofReal_le_ofReal hlt_N1.le
        _ = 1 + (N : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one, add_comm]
        _ = 1 + ∑ m ∈ Finset.range N,
              ({ w : Torus | (m : ℝ) < Real.log (S.stepBound w) }).indicator
                (fun _ => (1 : ℝ≥0∞)) z := by
          congr 1
          have hsum1 :
              (∑ m ∈ Finset.range N,
                ({ w : Torus | (m : ℝ) < Real.log (S.stepBound w) }).indicator
                  (fun _ => (1 : ℝ≥0∞)) z) =
              ∑ _m ∈ Finset.range N, (1 : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmz : z ∈ { w : Torus | (m : ℝ) < Real.log (S.stepBound w) } := hmem_m m hm
            simp [Set.indicator, hmz]
          rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ ≤ 1 + ∑' m : ℕ,
              ({ w : Torus | (m : ℝ) < Real.log (S.stepBound w) }).indicator
                (fun _ => (1 : ℝ≥0∞)) z :=
          add_le_add_right (ENNReal.sum_le_tsum (Finset.range N)) 1
    · have hgz : g z = 0 := max_eq_left (not_lt.mp hpos)
      rw [hgz, ENNReal.ofReal_zero]
      exact zero_le
  have hset_meas : ∀ m : ℕ, MeasurableSet { w : Torus | (m : ℝ) < Real.log (S.stepBound w) } :=
    fun m => measurableSet_lt measurable_const (Real.measurable_log.comp S.measurable_stepBound)
  have hprob_le : ∀ m : ℕ,
      S.prob { w : Torus | (m : ℝ) < Real.log (S.stepBound w) } ≤
        ENNReal.ofReal (C₂ * Real.exp (-(m : ℝ))) := by
    intro m
    have hfin : S.prob { w : Torus | (m : ℝ) < Real.log (S.stepBound w) } ≠ ⊤ :=
      measure_ne_top S.prob _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (htail (m : ℝ) (Nat.cast_nonneg m))
  have hr_lt1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : Summable (fun m : ℕ => C₂ * Real.exp (-(m : ℝ))) := by
    have hpow : (fun m : ℕ => C₂ * Real.exp (-(m : ℝ))) =
        fun m : ℕ => C₂ * (Real.exp (-1 : ℝ)) ^ m := by
      ext m
      rw [← Real.exp_natCast_mul, show (m : ℝ) * (-1 : ℝ) = -(m : ℝ) by ring]
    rw [hpow]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left C₂
  calc
    (∫⁻ z, ‖g z‖ₑ ∂S.prob)
      ≤ ∫⁻ z, (1 + ∑' m : ℕ,
          ({ w : Torus | (m : ℝ) < Real.log (S.stepBound w) }).indicator
            (fun _ => (1 : ℝ≥0∞)) z) ∂S.prob := lintegral_mono hpw_le
    _ = S.prob univ + ∑' m : ℕ, S.prob { w : Torus | (m : ℝ) < Real.log (S.stepBound w) } := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
        lintegral_tsum fun m => (measurable_const.indicator (hset_meas m)).aemeasurable]
      congr 1
      exact tsum_congr fun m => by rw [lintegral_indicator (hset_meas m), setLIntegral_one]
    _ ≤ 1 + ∑' m : ℕ, ENNReal.ofReal (C₂ * Real.exp (-(m : ℝ))) := by
      rw [measure_univ]
      exact add_le_add_right (ENNReal.tsum_le_tsum hprob_le) 1
    _ = 1 + ENNReal.ofReal (∑' m : ℕ, C₂ * Real.exp (-(m : ℝ))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

/-- Deduction of `AsymptoticEntropyLowerBound` (`R29`) from Track 4 (`DistinctLimitingStrengthsProp`),
Track 3 (`ReturnGeomProp`), Track 2 (`TowerReturnInequalityProp`), and sequential mean-return
exponent convergence (`R28`). -/
theorem asymptoticEntropyLowerBound_of_tracks
    (h_split : DistinctLimitingStrengthsProp)
    (h_geom : ReturnGeomProp)
    (h_tower : TowerReturnInequalityProp)
    (h_conv :
      ∀ (d_plus d_minus h_mult b : ℝ → ℝ) (C : ℝ)
        (F : ReturnGeomFamily d_plus d_minus h_mult b C)
        (ks : ℕ → ℝ) (D_plus D_minus : ℝ),
        SplittingHypothesis d_plus d_minus h_mult b →
        0 < C → 0 < D_plus → D_plus < D_minus →
        (∀ n, 0 < ks n) → Tendsto ks atTop (𝓝 0) →
        Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus) →
        Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus) →
        Tendsto (fun n => (F.sec (ks n)).meanExponent) atTop
          (𝓝 (limitingMeanExponent D_plus D_minus C))) :
    AsymptoticEntropyLowerBound := by
  obtain ⟨d_plus, d_minus, h_mult, D_plus, D_minus, hDp_pos, hDp_le, hSH, hT_dp, hT_dm⟩ := h_split
  have hDm_pos : 0 < D_minus := by nlinarith
  have hDp_lt_Dm : D_plus < D_minus := by nlinarith
  obtain ⟨C₀, hC₀_pos, hF_all⟩ := h_geom d_plus d_minus h_mult bScale hSH
  refine ⟨D_plus, D_minus, hDp_pos, hDp_lt_Dm, fun E hE_meas hE_sub => ?_⟩
  change ENNReal.ofReal (3 * ω ^ 3 * (D_plus + D_minus) / (2 * Real.pi ^ 2)) *
      (∫⁻ t in E, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) ≤
    Filter.liminf
      (fun k : ℝ => ENNReal.ofReal (aScale k * Real.exp (BExp k)) * SmallParameterStandardMap.H k)
      (𝓝[>] (0 : ℝ))
  -- Exhaust `E` by `E_seq j = E ∩ Icc (1 / (j + 2)) (j + 2)`:
  let E_seq : ℕ → Set ℝ := fun j => E ∩ Icc (1 / ((j : ℝ) + 2)) ((j : ℝ) + 2)
  have hE_seq_meas : ∀ j : ℕ, MeasurableSet (E_seq j) := fun j =>
    hE_meas.inter measurableSet_Icc
  have hE_seq_mono : Monotone E_seq := by
    intro i j hij t ⟨htE, ht_lo, ht_hi⟩
    have hij_r : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    refine ⟨htE, ?_, by linarith⟩
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans ht_lo
  have hE_union : (⋃ j : ℕ, E_seq j) = E := by
    ext t
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, htE, _⟩; exact htE
    · intro htE
      have ht_pos : 0 < t := hE_sub htE
      obtain ⟨j, hj⟩ := exists_nat_gt (max t (1 / t))
      have hj_t : t ≤ (j : ℝ) + 2 := by linarith [le_max_left t (1 / t)]
      have hj_inv : 1 / ((j : ℝ) + 2) ≤ t := by
        have h1 : 1 / t ≤ (j : ℝ) + 2 := by linarith [le_max_right t (1 / t)]
        have h2 := one_div_le_one_div_of_le (one_div_pos.mpr ht_pos) h1
        rwa [one_div_one_div] at h2
      exact mem_iUnion.mpr ⟨j, htE, hj_inv, hj_t⟩
  have hmeas_integrand : Measurable (fun t : ℝ => SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) :=
    measurableH_proof.div (ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable)
  have h_exhaust :
      (∫⁻ t in E, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) =
        ⨆ j : ℕ, ∫⁻ t in E_seq j, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2) := by
    let ψ : ℕ → ℝ → ℝ≥0∞ := fun j =>
      (E_seq j).indicator (fun t => SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))
    have hψ_meas : ∀ j : ℕ, Measurable (ψ j) := fun j =>
      hmeas_integrand.indicator (hE_seq_meas j)
    have hψ_mono : Monotone ψ := fun i j hij t =>
      Set.indicator_le_indicator_of_subset (hE_seq_mono hij) (fun _ => zero_le) t
    have hψ_sup : (fun t => ⨆ j : ℕ, ψ j t) =
        E.indicator (fun t => SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) := by
      ext t
      by_cases htE : t ∈ E
      · have hex : ∃ j₀ : ℕ, t ∈ E_seq j₀ := by
          rw [← mem_iUnion, hE_union]; exact htE
        obtain ⟨j₀, hj₀⟩ := hex
        simp only [Set.indicator_of_mem htE]
        refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le j₀ (by simp [ψ, hj₀]))
        by_cases htj : t ∈ E_seq j <;> simp [ψ, htj]
      · have hnot : ∀ j : ℕ, t ∉ E_seq j := fun j h => htE h.1
        simp [ψ, htE, hnot]
    calc
      (∫⁻ t in E, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))
        = ∫⁻ t, E.indicator (fun t => SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) t := by
          rw [lintegral_indicator hE_meas]
      _ = ∫⁻ t, ⨆ j : ℕ, ψ j t := by rw [← hψ_sup]
      _ = ⨆ j : ℕ, ∫⁻ t, ψ j t := lintegral_iSup hψ_meas hψ_mono
      _ = ⨆ j : ℕ, ∫⁻ t in E_seq j, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2) := by
          congr 1; ext j; rw [lintegral_indicator (hE_seq_meas j)]
  rw [h_exhaust, ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  -- Fix `u = 1 / (j + 2)` and `C = max C₀ (D_minus / u + 1)` (independent of `k`):
  let u : ℝ := 1 / ((j : ℝ) + 2)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  let C : ℝ := max C₀ (D_minus / u + 1)
  have hC₀_le : C₀ ≤ C := le_max_left _ _
  have hC_pos : 0 < C := hC₀_pos.trans_le hC₀_le
  obtain ⟨F⟩ := hF_all C hC₀_le
  have hDmC_lt_u : D_minus / C < u := by
    have h1 : D_minus / u < C := lt_of_lt_of_le (lt_add_one _) (le_max_right C₀ _)
    exact (div_lt_iff₀ hC_pos).mpr ((mul_comm u C) ▸ ((div_lt_iff₀ hu_pos).mp h1))
  have hE_sub_Dm : E_seq j ⊆ Ioi (D_minus / C) :=
    fun _ ⟨_, hlo, _⟩ => lt_of_lt_of_le hDmC_lt_u hlo
  have hE_sub_Dp : E_seq j ⊆ Ioi (D_plus / C) := fun t ht =>
    lt_trans (div_lt_div_of_pos_right hDp_lt_Dm hC_pos) (hE_sub_Dm ht)
  -- Step A: `L_*(C)` lower bound on `E_seq j`:
  have hL_star_ge :
      ENNReal.ofReal ((D_plus + D_minus) / (4 * C)) *
        (∫⁻ t in E_seq j, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) ≤
      limitingMeanExponent D_plus D_minus C := by
    have h1 := limitingSliceLowerBound_proof D_plus D_minus C hDp_pos hDm_pos hC_pos
    have hmono_p := lintegral_mono_set hE_sub_Dp
      (μ := volume) (f := fun t => SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))
    have hmono_m := lintegral_mono_set hE_sub_Dm
      (μ := volume) (f := fun t => SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))
    calc
      ENNReal.ofReal ((D_plus + D_minus) / (4 * C)) *
          (∫⁻ t in E_seq j, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))
        = ENNReal.ofReal (1 / (4 * C)) *
            (ENNReal.ofReal D_plus *
                (∫⁻ t in E_seq j, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) +
              ENNReal.ofReal D_minus *
                (∫⁻ t in E_seq j, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))) := by
          rw [← add_mul, ← ENNReal.ofReal_add hDp_pos.le hDm_pos.le, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity),
            show 1 / (4 * C) * (D_plus + D_minus) = (D_plus + D_minus) / (4 * C) by ring]
      _ ≤ ENNReal.ofReal (1 / (4 * C)) *
            (ENNReal.ofReal D_plus *
                (∫⁻ t in Ioi (D_plus / C), SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)) +
              ENNReal.ofReal D_minus *
                (∫⁻ t in Ioi (D_minus / C), SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hmono_p zero_le)
              (mul_le_mul_of_nonneg_left hmono_m zero_le)) zero_le
      _ ≤ limitingMeanExponent D_plus D_minus C := h1
  -- Step B: Upgrade sequential `h_conv` to filter convergence along `𝓝[>] (0 : ℝ)`:
  have hL_tendsto :
      Tendsto (fun k => (F.sec k).meanExponent) (𝓝[>] (0 : ℝ))
        (𝓝 (limitingMeanExponent D_plus D_minus C)) := by
    rw [Filter.tendsto_iff_seq_tendsto]
    intro ks hks
    rw [tendsto_nhdsWithin_iff] at hks
    obtain ⟨hks_0, hks_ev⟩ := hks
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hks_ev
    let ks' : ℕ → ℝ := fun n => ks (n + N₀)
    have hks'_pos : ∀ n : ℕ, 0 < ks' n := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hks'_0 : Tendsto ks' atTop (𝓝 0) := (tendsto_add_atTop_iff_nat N₀).mpr hks_0
    have hks'_nhds : Tendsto ks' atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hks'_0, Eventually.of_forall hks'_pos⟩
    have hconv' := h_conv d_plus d_minus h_mult bScale C F ks' D_plus D_minus hSH
      hC_pos hDp_pos hDp_lt_Dm hks'_pos hks'_0
      (hT_dp.comp hks'_nhds) (hT_dm.comp hks'_nhds)
    exact (tendsto_add_atTop_iff_nat N₀).mp hconv'
  -- Step C: Scaled area convergence `a(k) e^{B(k)} m(A_k) → 6 ω³ C / π²`:
  have ha_tendsto : Tendsto aScale (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous aScale := by
      unfold aScale
      exact (((continuous_const.mul continuous_id).pow 3).div_const 8).rpow_const
        fun _ => Or.inr (by norm_num)
    have ha0 : aScale 0 = 0 := by
      unfold aScale
      norm_num
    simpa only [ha0] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hh_tendsto : Tendsto h_mult (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul : Tendsto (fun k => (h_mult k / (3 * aScale k)) * (3 * aScale k))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 * (3 * 0))) :=
      hSH.h_asymp.mul (tendsto_const_nhds.mul ha_tendsto)
    simp only [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    have ha_pos : 0 < aScale k := by
      unfold aScale
      exact Real.rpow_pos_of_pos (by positivity) _
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨M_area, hM_area_nn, harea_ev⟩ := F.area_law
  have harea_scaled_real :
      Tendsto
        (fun k => aScale k * Real.exp (BExp k) * (SmallParameterStandardMap.area (F.sec k).carrier).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 (6 * ω ^ 3 * C / Real.pi ^ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper_tendsto :
        Tendsto (fun k => M_area * (3 * ω ^ 3 / (2 * Real.pi ^ 2)) * |h_mult k|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hh_tendsto.abs.const_mul (M_area * (3 * ω ^ 3 / (2 * Real.pi ^ 2))))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper_tendsto
    filter_upwards [self_mem_nhdsWithin, hSH.pos_h, harea_ev] with k (hk : 0 < k) hh_pos harea_k
    have ha_pos : 0 < aScale k := by
      unfold aScale; exact Real.rpow_pos_of_pos (by positivity) _
    have hω_pos : 0 < ω := by unfold ω; positivity
    let α : ℝ := aScale k * h_mult k * bScale k / (4 * Real.pi ^ 2)
    have hα_prod :
        aScale k * Real.exp (BExp k) * α =
          (3 * ω ^ 3 / (2 * Real.pi ^ 2)) * h_mult k := by
      dsimp [α, bScale]
      have ha_zpow : (aScale k) ^ (-2 : ℤ) = (aScale k ^ (2 : ℕ))⁻¹ := by
        rw [zpow_neg, zpow_two, ← sq]
      have hexp_cancel : Real.exp (BExp k) * Real.exp (-BExp k) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have ha_ne : aScale k ≠ 0 := ha_pos.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [ha_zpow]
      calc
        aScale k * Real.exp (BExp k) *
            (aScale k * h_mult k *
              (6 * ω ^ 3 * (aScale k ^ 2)⁻¹ * Real.exp (-BExp k)) / (4 * Real.pi ^ 2))
          = (3 * ω ^ 3 / (2 * Real.pi ^ 2)) * h_mult k *
              ((aScale k ^ 2 * (aScale k ^ 2)⁻¹) *
                (Real.exp (BExp k) * Real.exp (-BExp k))) := by ring
        _ = (3 * ω ^ 3 / (2 * Real.pi ^ 2)) * h_mult k := by
            rw [mul_inv_cancel₀ (pow_ne_zero 2 ha_ne), hexp_cancel, mul_one, mul_one]
    have hα_pos : 0 < α := by
      have hprod_pos : 0 < aScale k * Real.exp (BExp k) * α := by
        rw [hα_prod]; positivity
      have hae_pos : 0 < aScale k * Real.exp (BExp k) := mul_pos ha_pos (Real.exp_pos _)
      exact pos_of_mul_pos_right hprod_pos hae_pos.le
    have hdiff_eq :
        aScale k * Real.exp (BExp k) * (SmallParameterStandardMap.area (F.sec k).carrier).toReal -
            6 * ω ^ 3 * C / Real.pi ^ 2 =
          (aScale k * Real.exp (BExp k) * α) *
            ((SmallParameterStandardMap.area (F.sec k).carrier).toReal / α - 4 * C / h_mult k) := by
      have h1 : (aScale k * Real.exp (BExp k) * α) *
          ((SmallParameterStandardMap.area (F.sec k).carrier).toReal / α) =
          aScale k * Real.exp (BExp k) * (SmallParameterStandardMap.area (F.sec k).carrier).toReal := by
        rw [mul_assoc, mul_div_cancel₀ _ hα_pos.ne']
      have h2 : (aScale k * Real.exp (BExp k) * α) * (4 * C / h_mult k) =
          6 * ω ^ 3 * C / Real.pi ^ 2 := by
        rw [hα_prod]
        field_simp [hh_pos.ne', Real.pi_ne_zero]
        ring
      rw [mul_sub, h1, h2]
    rw [Real.norm_eq_abs, hdiff_eq, abs_mul, hα_prod,
      abs_of_pos (by positivity : 0 < (3 * ω ^ 3 / (2 * Real.pi ^ 2)) * h_mult k),
      abs_of_pos hh_pos]
    have hmul_le := mul_le_mul_of_nonneg_left harea_k
      (by positivity : 0 ≤ (3 * ω ^ 3 / (2 * Real.pi ^ 2)) * h_mult k)
    exact hmul_le.trans_eq (by ring)
  have harea_scaled_enn :
      Tendsto
        (fun k => ENNReal.ofReal (aScale k * Real.exp (BExp k)) *
          SmallParameterStandardMap.area (F.sec k).carrier)
        (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (6 * ω ^ 3 * C / Real.pi ^ 2))) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp harea_scaled_real).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    have ha_pos : 0 < aScale k := by unfold aScale; exact Real.rpow_pos_of_pos (by positivity) _
    have hfin : SmallParameterStandardMap.area (F.sec k).carrier ≠ ⊤ :=
      ((measure_mono (subset_univ _)).trans_lt (by simp)).ne
    rw [Function.comp_apply,
      ENNReal.ofReal_mul (mul_nonneg ha_pos.le (Real.exp_pos _).le),
      ENNReal.ofReal_toReal hfin]
  -- Step D: Eventual integrability of `returnTime` and `log (eucOpNorm returnDeriv)`, and tower bound:
  obtain ⟨C₁, C₂, hC₁_ge, hC₂_pos, htail_ev⟩ := F.stepBound_tail
  obtain ⟨M_rt, hM_rt_nn, hrt_ev⟩ := F.returnTime_asymp
  have htower_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (aScale k * Real.exp (BExp k)) *
          SmallParameterStandardMap.area (F.sec k).carrier * (F.sec k).meanExponent ≤
        ENNReal.ofReal (aScale k * Real.exp (BExp k)) * SmallParameterStandardMap.H k := by
    filter_upwards [self_mem_nhdsWithin, hSH.pos_h, htail_ev, hrt_ev] with
      k (hk : 0 < k) hh_pos ⟨_, hsb_ae, hsb_tail⟩ hrt_ae
    have hprob_Fk : IsProbabilityMeasure (F.sec k).prob := by
      refine ⟨?_⟩
      unfold ReturnSection.prob
      simp only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      have hlt_top : SmallParameterStandardMap.area (F.sec k).carrier < ⊤ :=
        (measure_mono (subset_univ _)).trans_lt (by simp)
      exact ENNReal.inv_mul_cancel (F.sec k).area_pos.ne' hlt_top.ne
    have hint_g : Integrable (fun z => max 0 (Real.log ((F.sec k).stepBound z)))
        (F.sec k).prob :=
      integrable_of_exp_log_tail (F.sec k) hC₂_pos hsb_tail
    have hdet_prob : ∀ᵐ z ∂(F.sec k).prob, ((F.sec k).returnDeriv z).det = 1 := by
      have hd := (F.sec k).det_returnDeriv
      rw [ae_iff] at hd ⊢
      simp [ReturnSection.prob, hd]
    have hs'_le_sb : ∀ᵐ z ∂(F.sec k).prob,
        max 0 (Real.log |((F.sec k).action (h_mult k) ((F.sec k).returnMap z))|⁻¹) ≤
          max 0 (Real.log ((F.sec k).stepBound z)) := by
      filter_upwards [hsb_ae] with z ⟨hs_ne, hs'_ne, hsb_eq⟩
      apply max_le_max_left 0
      apply Real.log_le_log (inv_pos.mpr (abs_pos.mpr hs'_ne))
      rw [hsb_eq]
      have hs_inv_nn : 0 ≤ |((F.sec k).action (h_mult k) z)|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
      have hs'_inv_nn :
          0 ≤ |((F.sec k).action (h_mult k) ((F.sec k).returnMap z))|⁻¹ :=
        inv_nonneg.mpr (abs_nonneg _)
      nlinarith
    have hint_tau : Integrable (fun z => ((F.sec k).returnTime z : ℝ)) (F.sec k).prob := by
      let C_tau : ℝ := |(3 / h_mult k) * Real.log (h_mult k / bScale k)| + M_rt / h_mult k
      have hmeas_tau : Measurable (fun z => ((F.sec k).returnTime z : ℝ)) :=
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (F.sec k).measurable_returnTime
      refine ((integrable_const C_tau).add
        (hint_g.const_mul (3 / h_mult k))).mono'
        hmeas_tau.aestronglyMeasurable ?_
      filter_upwards [hrt_ae, hs'_le_sb] with z ⟨h_tau, _⟩ hle_g
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 : ((F.sec k).returnTime z : ℝ) ≤
          (3 / h_mult k) * (Real.log (h_mult k / bScale k) -
            Real.log |((F.sec k).action (h_mult k) ((F.sec k).returnMap z))|) +
            M_rt / h_mult k := by
        linarith [(abs_le.mp h_tau).2]
      have h2 : -Real.log |((F.sec k).action (h_mult k) ((F.sec k).returnMap z))| ≤
          max 0 (Real.log ((F.sec k).stepBound z)) := by
        rw [← Real.log_inv]
        exact (le_max_right 0 _).trans hle_g
      have h3 : (3 / h_mult k) *
          (-Real.log |((F.sec k).action (h_mult k) ((F.sec k).returnMap z))|) ≤
          (3 / h_mult k) * max 0 (Real.log ((F.sec k).stepBound z)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (3 / h_mult k) * Real.log (h_mult k / bScale k) ≤
          |(3 / h_mult k) * Real.log (h_mult k / bScale k)| := le_abs_self _
      dsimp [C_tau]
      linarith
    have hint_deriv : Integrable
        (fun z => Real.log (eucOpNorm ((F.sec k).returnDeriv z))) (F.sec k).prob := by
      have hmeas_d : Measurable (fun z => Real.log (eucOpNorm ((F.sec k).returnDeriv z))) :=
        Real.measurable_log.comp (continuous_eucOpNorm.measurable.comp (F.sec k).measurable_returnDeriv)
      refine (((integrable_const (1 : ℝ)).add hint_g).const_mul M_rt).mono'
        hmeas_d.aestronglyMeasurable ?_
      filter_upwards [hrt_ae, hs'_le_sb, hdet_prob] with z ⟨_, h_der⟩ hle_g hdet1
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (eucOpNorm_ge_one_of_det_eq_one hdet1))]
      have h1 : Real.log (eucOpNorm ((F.sec k).returnDeriv z)) ≤
          M_rt * (1 + max 0 (Real.log |((F.sec k).action (h_mult k) ((F.sec k).returnMap z))|⁻¹)) :=
        by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right hle_g 1) hM_rt_nn)
    have h_ineq := h_tower k hk.le (F.sec k) hint_tau hint_deriv
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h_ineq zero_le
  -- Step E: Multiply limits (`0 < A_lim < ⊤`), cancel `C`, and conclude via `liminf_le_liminf`:
  have hω_pos : 0 < ω := by unfold ω; positivity
  have hAlim_pos : 0 < 6 * ω ^ 3 * C / Real.pi ^ 2 := by positivity
  have hprod_tendsto :
      Tendsto
        (fun k => ENNReal.ofReal (aScale k * Real.exp (BExp k)) *
          SmallParameterStandardMap.area (F.sec k).carrier * (F.sec k).meanExponent)
        (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal (6 * ω ^ 3 * C / Real.pi ^ 2) *
          limitingMeanExponent D_plus D_minus C)) :=
    ENNReal.Tendsto.mul harea_scaled_enn (Or.inl (ENNReal.ofReal_pos.mpr hAlim_pos).ne')
      hL_tendsto (Or.inr ENNReal.ofReal_ne_top)
  have hcoeff_cancel :
      ENNReal.ofReal (6 * ω ^ 3 * C / Real.pi ^ 2) *
        ENNReal.ofReal ((D_plus + D_minus) / (4 * C)) =
      ENNReal.ofReal (3 * ω ^ 3 * (D_plus + D_minus) / (2 * Real.pi ^ 2)) := by
    rw [← ENNReal.ofReal_mul hAlim_pos.le]
    congr 1
    field_simp [hC_pos.ne', Real.pi_ne_zero]
    ring
  calc
    ENNReal.ofReal (3 * ω ^ 3 * (D_plus + D_minus) / (2 * Real.pi ^ 2)) *
        (∫⁻ t in E_seq j, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))
      = ENNReal.ofReal (6 * ω ^ 3 * C / Real.pi ^ 2) *
          (ENNReal.ofReal ((D_plus + D_minus) / (4 * C)) *
            (∫⁻ t in E_seq j, SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2))) := by
        rw [← mul_assoc, hcoeff_cancel]
    _ ≤ ENNReal.ofReal (6 * ω ^ 3 * C / Real.pi ^ 2) *
          limitingMeanExponent D_plus D_minus C :=
        mul_le_mul_of_nonneg_left hL_star_ge zero_le
    _ = Filter.liminf
          (fun k => ENNReal.ofReal (aScale k * Real.exp (BExp k)) *
            SmallParameterStandardMap.area (F.sec k).carrier * (F.sec k).meanExponent)
          (𝓝[>] (0 : ℝ)) := hprod_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf
          (fun k => ENNReal.ofReal (aScale k * Real.exp (BExp k)) * SmallParameterStandardMap.H k)
          (𝓝[>] (0 : ℝ)) := Filter.liminf_le_liminf htower_ev

/-- Deduction of `PositiveLengthImpliesSmallKick` (`R29`) from `AsymptoticEntropyLowerBound`. -/
theorem positiveLengthImpliesSmallKick_of_asymptotic
    (h_asymp : AsymptoticEntropyLowerBound) :
    PositiveLengthImpliesSmallKick := by
  obtain ⟨D_plus, D_minus, hDp, hDp_lt_Dm, hbound⟩ := h_asymp
  intro E hE_meas hE_sub hE_vol hH_pos
  have hbound_E := hbound E hE_meas hE_sub
  let f : ℝ → ℝ≥0∞ := fun t => SmallParameterStandardMap.H t / ENNReal.ofReal (t ^ 2)
  have hf_meas : Measurable f :=
    measurableH_proof.div (ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable)
  have hsupp_pos : 0 < (volume.restrict E) (Function.support f) := by
    have hae_pos : ∀ᵐ t ∂(volume.restrict E), f t ≠ 0 := by
      filter_upwards [ae_restrict_mem hE_meas, hH_pos] with t htE hHt
      exact (ENNReal.div_pos hHt.ne' ENNReal.ofReal_ne_top).ne'
    have hnull : (volume.restrict E) (Function.support f)ᶜ = 0 := by
      rw [ae_iff] at hae_pos
      convert hae_pos using 2
      ext t; simp [Function.mem_support]
    have huniv : (volume.restrict E) univ = volume E := Measure.restrict_apply_univ E
    have hadd := measure_add_measure_compl
      (μ := volume.restrict E) (hf_meas (MeasurableSingletonClass.measurableSet_singleton 0)).compl
    change (volume.restrict E) (Function.support f) + (volume.restrict E) (Function.support f)ᶜ =
      (volume.restrict E) univ at hadd
    rw [hnull, add_zero, huniv] at hadd
    rwa [hadd]
  have hlint_pos : 0 < ∫⁻ t in E, f t :=
    (MeasureTheory.lintegral_pos_iff_support hf_meas).mpr hsupp_pos
  have hcoeff_pos :
      0 < ENNReal.ofReal (3 * (2 * Real.pi / 3) ^ 3 * (D_plus + D_minus) / (2 * Real.pi ^ 2)) := by
    apply ENNReal.ofReal_pos.mpr
    have : 0 < D_minus := lt_trans hDp hDp_lt_Dm
    positivity
  have hliminf_pos :
      0 < Filter.liminf
        (fun k : ℝ =>
          let a : ℝ := ((2 * Real.pi * k) ^ 3 / 8) ^ ((1 : ℝ) / 2)
          ENNReal.ofReal (a * Real.exp (Real.pi ^ 2 / (3 * a))) * SmallParameterStandardMap.H k)
        (𝓝[>] (0 : ℝ)) :=
    lt_of_lt_of_le (ENNReal.mul_pos hcoeff_pos.ne' hlint_pos.ne') hbound_E
  have hev := Filter.eventually_lt_of_lt_liminf hliminf_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun k hk0 hkδ => ?_⟩
  have hdist : dist k 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hk0]; exact hkδ
  have hprod_pos := hδ hdist hk0
  exact pos_iff_ne_zero.mpr fun h0 => by simp [h0] at hprod_pos

/-- Deduction of `MainTheorem` from `PositiveLengthImpliesSmallKick` (`R29`). -/
theorem mainTheorem_of_positiveLength
    (h_pos : PositiveLengthImpliesSmallKick) :
    MainTheorem := by
  intro ⟨t₀, ht₀⟩
  let E : Set ℝ := Ioi (max t₀ 1)
  have hE_meas : MeasurableSet E := measurableSet_Ioi
  have hE_sub : E ⊆ Ioi 0 := fun t ht =>
    lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right t₀ 1) ht)
  have hE_vol : 0 < volume E := by
    dsimp [E]; rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  have hH_pos : ∀ᵐ t ∂volume.restrict E, 0 < SmallParameterStandardMap.H t :=
    ae_restrict_of_forall_mem hE_meas fun t ht =>
      ht₀ t (le_trans (le_max_left t₀ 1) (le_of_lt ht))
  exact h_pos E hE_meas hE_sub hE_vol hH_pos

/-- Unconditional `SmallKickPositiveEntropy` combining `PositiveLengthImpliesSmallKick`
with `OAI.StandardMapEntropy.main_entropy`. -/
theorem smallKickPositiveEntropy_of_positiveLength
    (h_pos : PositiveLengthImpliesSmallKick) :
    SmallKickPositiveEntropy := by
  obtain ⟨k₀, _hk₀_pos, hent⟩ := OAI.StandardMapEntropy.main_entropy
  exact mainTheorem_of_positiveLength h_pos ⟨k₀, hent⟩

end SmallParameterStandardMap
