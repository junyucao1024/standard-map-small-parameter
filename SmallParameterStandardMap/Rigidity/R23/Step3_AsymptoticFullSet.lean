module

public import SmallParameterStandardMap.Rigidity.R23.Step2_RegularSelectors
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

/-! # Track 5 (`R23` Part 4, Stage 3, `≤ 600` lines): Sheetwise Lipschitz approx & asymptotic full set. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal Topology
namespace SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap

/-! ### 3A. Metric & lift helpers on `RadianCircle` and `RadianTorus` -/

lemma norm_radianCircle_mk_le (x : ℝ) : ‖(x : RadianCircle)‖ ≤ |x| := by
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi)) (m := x))

lemma norm_radianCircle_mk_eq_abs_of_le_pi {x : ℝ} (hx : |x| ≤ Real.pi) :
    ‖(x : RadianCircle)‖ = |x| := by
  apply le_antisymm (norm_radianCircle_mk_le x)
  rw [QuotientAddGroup.norm_mk]
  refine (Metric.le_infDist ⟨0, (AddSubgroup.zmultiples (2 * Real.pi)).zero_mem⟩).mpr ?_
  rintro s ⟨k, rfl⟩
  dsimp only
  rw [Real.dist_eq, zsmul_eq_mul]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hdiff : Real.pi ≤ x - (k : ℝ) * (2 * Real.pi) := by
      nlinarith [Real.pi_pos, (abs_le.mp hx).1]
    exact (hx.trans hdiff).trans (le_abs_self _)
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk
    have hdiff : Real.pi ≤ (k : ℝ) * (2 * Real.pi) - x := by
      nlinarith [Real.pi_pos, (abs_le.mp hx).2]
    exact (hx.trans hdiff).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))

lemma dist_radianLiftProj_le_max (u v : ℝ × ℝ) :
    dist (radianLiftProj u) (radianLiftProj v) ≤ max |u.1 - v.1| |u.2 - v.2| := by
  dsimp only [radianLiftProj]
  rw [Prod.dist_eq]
  refine max_le_max ?_ ?_
  · rw [dist_eq_norm, show (u.1 : RadianCircle) - (v.1 : RadianCircle) =
      ((u.1 - v.1 : ℝ) : RadianCircle) from rfl]
    exact norm_radianCircle_mk_le _
  · rw [dist_eq_norm, show (u.2 : RadianCircle) - (v.2 : RadianCircle) =
      ((u.2 - v.2 : ℝ) : RadianCircle) from rfl]
    exact norm_radianCircle_mk_le _

lemma dist_radianLiftProj_le_norm2 (u v : ℝ × ℝ) :
    dist (radianLiftProj u) (radianLiftProj v) ≤ norm2 (u - v) := by
  refine (dist_radianLiftProj_le_max u v).trans (max_le ?_ ?_) <;>
    { dsimp [norm2, normSq2]; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]) }

lemma dist_radianLiftProj_eq_max_of_le_pi {u v : ℝ × ℝ}
    (h1 : |u.1 - v.1| ≤ Real.pi) (h2 : |u.2 - v.2| ≤ Real.pi) :
    dist (radianLiftProj u) (radianLiftProj v) = max |u.1 - v.1| |u.2 - v.2| := by
  dsimp only [radianLiftProj]
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm,
    show (u.1 : RadianCircle) - (v.1 : RadianCircle) =
      ((u.1 - v.1 : ℝ) : RadianCircle) from rfl,
    show (u.2 : RadianCircle) - (v.2 : RadianCircle) =
      ((u.2 - v.2 : ℝ) : RadianCircle) from rfl,
    norm_radianCircle_mk_eq_abs_of_le_pi h1, norm_radianCircle_mk_eq_abs_of_le_pi h2]

lemma scheduleMap_iterate_fst (A : ℝ) (d : SineSchedule) (n : ℕ)
    (x : Fin d.period × RadianTorus) :
    ((scheduleMap A d)^[n] x).1 = (nextSheet d)^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

lemma scheduleInvMap_iterate_fst (A : ℝ) (d : SineSchedule) (n : ℕ)
    (x : Fin d.period × RadianTorus) :
    ((scheduleInvMap A d)^[n] x).1 = (prevSheet d)^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    exact congrArg _ (prevSheet_nextSheet d (prevSheet d x.1))

private lemma exists_lipschitz_uniform_of_continuous {f : RadianTorus → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ) (f_K : RadianTorus → ℝ),
      0 ≤ K ∧ Measurable f_K ∧
      (∀ u v : RadianTorus, |f_K u - f_K v| ≤ K * dist u v) ∧
      (∀ u : RadianTorus, |f_K u - f u| ≤ ε) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : RadianTorus, |f v| ≤ B := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
    have hv : f v ∈ Metric.closedBall (0 : ℝ) C := hC ⟨v, mem_univ v, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hv
    exact hv.trans (le_max_left _ _)
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  let K : ℝ := max 1 (2 * B / r)
  have hK_nonneg : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  let f_K : RadianTorus → ℝ := fun u => ⨅ v : RadianTorus, (f v + K * dist u v)
  have hbdd : ∀ u : RadianTorus, BddBelow (range fun v : RadianTorus => f v + K * dist u v) :=
    fun u => ⟨-B, by
      rintro _ ⟨v, rfl⟩
      linarith [(abs_le.mp (hB.2 v)).1, mul_nonneg hK_nonneg (dist_nonneg (x := u) (y := v))]⟩
  have hle_self : ∀ u : RadianTorus, f_K u ≤ f u := fun u => by
    simpa only [dist_self, mul_zero, add_zero] using ciInf_le (hbdd u) u
  have hge_self : ∀ u : RadianTorus, f u - ε ≤ f_K u := fun u => by
    refine le_ciInf fun v => ?_
    by_cases huv : dist u v < r
    · have hfv : |f v - f u| < ε := by simpa only [Real.dist_eq] using hr (by rwa [dist_comm])
      linarith [(abs_lt.mp hfv).1, mul_nonneg hK_nonneg (dist_nonneg (x := u) (y := v))]
    · have hKr : 2 * B ≤ K * dist u v :=
        (by field_simp [hr_pos.ne'] : 2 * B = (2 * B / r) * r).trans_le
          (mul_le_mul (le_max_right _ _) (not_lt.mp huv) hr_pos.le hK_nonneg)
      linarith [(abs_le.mp (hB.2 v)).1, (abs_le.mp (hB.2 u)).2]
  have hlip : ∀ u₁ u₂ : RadianTorus, |f_K u₁ - f_K u₂| ≤ K * dist u₁ u₂ := by
    have hone : ∀ u₁ u₂ : RadianTorus, f_K u₁ - f_K u₂ ≤ K * dist u₁ u₂ := fun u₁ u₂ => by
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
      refine le_ciInf fun v => ?_
      have h2 : K * dist u₁ v ≤ K * dist u₁ u₂ + K * dist u₂ v := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle u₁ u₂ v) hK_nonneg
      linarith [ciInf_le (hbdd u₁) v]
    exact fun u₁ u₂ => abs_sub_le_iff.mpr ⟨hone u₁ u₂, by rw [dist_comm]; exact hone u₂ u₁⟩
  have hcont_K : Continuous f_K := Metric.continuous_iff.mpr fun u δ hδ =>
    ⟨δ / (K + 1), div_pos hδ (by linarith), fun v huv => by
      rw [Real.dist_eq]
      calc |f_K v - f_K u| ≤ K * (δ / (K + 1)) :=
            (hlip v u).trans (mul_le_mul_of_nonneg_left huv.le hK_nonneg)
        _ < (K + 1) * (δ / (K + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one K) (div_pos hδ (by linarith))
        _ = δ := mul_div_cancel₀ δ (by linarith)⟩
  exact ⟨K, f_K, hK_nonneg, hcont_K.measurable, hlip,
    fun u => abs_le.mpr ⟨by linarith [hge_self u], by linarith [hle_self u]⟩⟩

private lemma exists_lipschitz_approx_radianTorus {f : RadianTorus → ℝ}
    (hf : Measurable f) {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ (K : ℝ) (f_K : RadianTorus → ℝ),
      0 ≤ K ∧ Measurable f_K ∧
      (∀ u v : RadianTorus, |f_K u - f_K v| ≤ K * dist u v) ∧
      radianArea { u | δ < |f_K u - f u| } ≤ η := by
  let η₂ : ℝ≥0∞ := min η 1 / 2
  have hη₂_pos : 0 < η₂ :=
    ENNReal.div_pos (lt_min (pos_iff_ne_zero.mpr hη) zero_lt_one).ne' (by norm_num)
  let tail : ℕ → Set RadianTorus := fun M => { u | (M : ℝ) < |f u| }
  have htail_meas : ∀ M, MeasurableSet (tail M) := fun M => measurableSet_lt measurable_const hf.norm
  have htail_anti : Antitone tail := fun M₁ M₂ h12 u (hu : (M₂ : ℝ) < |f u|) =>
    show (M₁ : ℝ) < |f u| from lt_of_le_of_lt (Nat.cast_le.mpr h12) hu
  have htail_empty : (⋂ M : ℕ, tail M) = ∅ := by
    ext u; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, tail, mem_ofPred,
      not_lt]; exact exists_nat_ge |f u|
  have htail_lim : Tendsto (radianArea ∘ tail) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun M => (htail_meas M).nullMeasurableSet)
      htail_anti ⟨0, measure_ne_top radianArea _⟩
    rwa [htail_empty, measure_empty] at h
  obtain ⟨M, hM_area⟩ : ∃ M : ℕ, radianArea (tail M) < η₂ :=
    ((tendsto_order.mp htail_lim).2 η₂ hη₂_pos).exists
  let f_M : RadianTorus → ℝ := fun u => max (-(M : ℝ)) (min (M : ℝ) (f u))
  have hf_M_int : Integrable f_M radianArea :=
    Integrable.of_bound (measurable_const.max (measurable_const.min hf)).aestronglyMeasurable
      (M : ℝ) (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (δ / 2)
  have hc_ne : c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hδ)).ne'
  obtain ⟨f_c, hf_c_int, _⟩ :=
    hf_M_int.exists_boundedContinuous_lintegral_sub_le (mul_ne_zero hc_ne hη₂_pos.ne')
  have hmarkov : radianArea { u | δ / 2 < |f_c u - f_M u| } ≤ η₂ := by
    have hsub : { u : RadianTorus | δ / 2 < |f_c u - f_M u| } ⊆
        { u : RadianTorus | c₀ ≤ ‖f_M u - f_c u‖ₑ } := fun u (hu : δ / 2 < |f_c u - f_M u|) => by
      change c₀ ≤ ‖f_M u - f_c u‖ₑ
      rw [Real.enorm_eq_ofReal_abs, abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal hu.le
    have hmul : c₀ * radianArea { u | δ / 2 < |f_c u - f_M u| } ≤ c₀ * η₂ := by
      have hle_sub : radianArea { u | δ / 2 < |f_c u - f_M u| } ≤
          radianArea { u | c₀ ≤ ‖f_M u - f_c u‖ₑ } := measure_mono hsub
      exact (by gcongr : c₀ * radianArea _ ≤ c₀ * radianArea { u | c₀ ≤ ‖f_M u - f_c u‖ₑ }).trans <|
        (mul_meas_ge_le_lintegral₀ (hf_M_int.aestronglyMeasurable.sub
          f_c.continuous.aestronglyMeasurable).enorm c₀).trans hf_c_int
    calc radianArea { u | δ / 2 < |f_c u - f_M u| }
        = c₀⁻¹ * (c₀ * radianArea { u | δ / 2 < |f_c u - f_M u| }) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne ENNReal.ofReal_ne_top, one_mul]
      _ ≤ c₀⁻¹ * (c₀ * η₂) := by gcongr
      _ = η₂ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne ENNReal.ofReal_ne_top, one_mul]
  obtain ⟨K, f_K, hK_nn, hf_K_meas, hlip, h_unif⟩ :=
    exists_lipschitz_uniform_of_continuous f_c.continuous (half_pos hδ)
  refine ⟨K, f_K, hK_nn, hf_K_meas, hlip, ?_⟩
  have hinc : { u : RadianTorus | δ < |f_K u - f u| } ⊆
      tail M ∪ { u : RadianTorus | δ / 2 < |f_c u - f_M u| } := fun u (hu : δ < |f_K u - f u|) => by
    by_contra hnot
    simp only [mem_union, not_or, tail, mem_ofPred, not_lt] at hnot
    have hfM_eq : f_M u = f u := by
      dsimp [f_M]; rw [min_eq_right (abs_le.mp hnot.1).2, max_eq_right (abs_le.mp hnot.1).1]
    have htri : |f_K u - f u| ≤ |f_K u - f_c u| + |f_c u - f_M u| := by
      rw [← hfM_eq]; exact abs_sub_le (f_K u) (f_c u) (f_M u)
    linarith [h_unif u, hnot.2]
  exact ((measure_mono hinc).trans (measure_union_le _ _)).trans
    ((add_le_add hM_area.le hmarkov).trans ((ENNReal.add_halves (min η 1)).trans_le (min_le_left _ _)))

/-- Sheetwise Lipschitz approximation in `scheduleArea` probability for any measurable `g`. -/
theorem exists_sheetwise_lipschitz_approx {d : SineSchedule}
    {g : Fin d.period × RadianTorus → ℝ} (hg : Measurable g) (l : ℕ) :
    ∃ (K : ℝ) (g_l : Fin d.period × RadianTorus → ℝ),
      0 ≤ K ∧ Measurable g_l ∧
      (∀ (i : Fin d.period) (u v : RadianTorus), |g_l (i, u) - g_l (i, v)| ≤ K * dist u v) ∧
      scheduleArea d { z | ((l + 1 : ℕ) : ℝ)⁻¹ < |g_l z - g z| } ≤ (2⁻¹ : ℝ≥0∞) ^ l := by
  have hδ : 0 < ((l + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hη : ((2⁻¹ : ℝ≥0∞) ^ l) ≠ 0 := pow_ne_zero l (ENNReal.inv_ne_zero.mpr (by norm_num))
  have hsheet : ∀ i : Fin d.period,
      ∃ (K : ℝ) (f_i : RadianTorus → ℝ), 0 ≤ K ∧ Measurable f_i ∧
        (∀ u v : RadianTorus, |f_i u - f_i v| ≤ K * dist u v) ∧
        radianArea { u | ((l + 1 : ℕ) : ℝ)⁻¹ < |f_i u - g (i, u)| } ≤ (2⁻¹ : ℝ≥0∞) ^ l := fun i =>
    exists_lipschitz_approx_radianTorus (hg.comp (measurable_const.prodMk measurable_id)) hδ hη
  choose K_i f_i hK_nn hf_meas hf_lip hf_area using hsheet
  let K : ℝ := ∑ i : Fin d.period, K_i i
  let g_l : Fin d.period × RadianTorus → ℝ := fun z => f_i z.1 z.2
  have hK_total : 0 ≤ K := Finset.sum_nonneg fun i _ => hK_nn i
  have hgl_meas : Measurable g_l := measurable_from_prod_countable_right fun i => by
    simpa only [g_l] using hf_meas i
  have hgl_lip : ∀ (i : Fin d.period) (u v : RadianTorus),
      |g_l (i, u) - g_l (i, v)| ≤ K * dist u v := fun i u v =>
    (hf_lip i u v).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hK_nn j) (Finset.mem_univ i)) dist_nonneg)
  refine ⟨K, g_l, hK_total, hgl_meas, hgl_lip, ?_⟩
  let S : Set (Fin d.period × RadianTorus) := { z | ((l + 1 : ℕ) : ℝ)⁻¹ < |g_l z - g z| }
  let U : Fin d.period → Set RadianTorus :=
    fun i => { u | ((l + 1 : ℕ) : ℝ)⁻¹ < |f_i i u - g (i, u)| }
  have hS_sub : S ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin d.period)), ({i} ×ˢ U i) := by
    rintro ⟨i, u⟩ hiu
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, rfl, hiu⟩
  calc scheduleArea d S
      ≤ scheduleArea d (⋃ i ∈ (Finset.univ : Finset (Fin d.period)), ({i} ×ˢ U i)) :=
        measure_mono hS_sub
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin d.period)), scheduleArea d ({i} ×ˢ U i) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin d.period)),
          (d.period : ℝ≥0∞)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ l := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold scheduleArea
        rw [Measure.prod_prod, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
        gcongr; exact hf_area i
    _ = (2⁻¹ : ℝ≥0∞) ^ l := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr d.period_pos.ne')
            (ENNReal.natCast_ne_top d.period),
          one_mul]

/-! ### 3C. Strictly invariant simultaneous full set for forward & backward asymptotic tails -/

private lemma strict_orbit_compl_invariant (A : ℝ) (d : SineSchedule)
    {E_bad : Set (Fin d.period × RadianTorus)}
    (hE_meas : MeasurableSet E_bad) (hE_null : scheduleArea d E_bad = 0) :
    ∃ T : Set (Fin d.period × RadianTorus),
      MeasurableSet T ∧ scheduleArea d Tᶜ = 0 ∧
      (∀ z ∈ T, z ∉ E_bad) ∧
      (∀ z, scheduleMap A d z ∈ T ↔ z ∈ T) ∧
      (∀ z, scheduleInvMap A d z ∈ T ↔ z ∈ T) := by
  let E_orb : Set (Fin d.period × RadianTorus) :=
    (⋃ n : ℕ, (scheduleMap A d)^[n] ⁻¹' E_bad) ∪ (⋃ n : ℕ, (scheduleInvMap A d)^[n] ⁻¹' E_bad)
  have hmeas_orb : MeasurableSet E_orb :=
    (MeasurableSet.iUnion fun n => ((measurable_scheduleMap A d).iterate n) hE_meas).union
      (MeasurableSet.iUnion fun n => ((measurable_scheduleInvMap A d).iterate n) hE_meas)
  have hnull_orb : scheduleArea d E_orb = 0 :=
    measure_union_null
      (measure_iUnion_null fun n => by
        rw [((measurePreserving_scheduleMap A d).iterate n).measure_preimage
          hE_meas.nullMeasurableSet]; exact hE_null)
      (measure_iUnion_null fun n => by
        rw [((measurePreserving_scheduleInvMap A d).iterate n).measure_preimage
          hE_meas.nullMeasurableSet]; exact hE_null)
  have hmap_orb : ∀ z, scheduleMap A d z ∈ E_orb ↔ z ∈ E_orb := fun z => ⟨
    fun h => h.elim
      (fun h1 => let ⟨n, hn⟩ := mem_iUnion.mp h1; Or.inl (mem_iUnion.mpr ⟨n + 1, by
        change (scheduleMap A d)^[n + 1] z ∈ E_bad; rw [Function.iterate_succ_apply]; exact hn⟩))
      (fun h2 => let ⟨n, hn⟩ := mem_iUnion.mp h2; match n, hn with
        | 0, hn0 => Or.inl (mem_iUnion.mpr ⟨1, hn0⟩)
        | m + 1, hnm => Or.inr (mem_iUnion.mpr ⟨m, by
            change (scheduleInvMap A d)^[m] z ∈ E_bad
            have hn' : (scheduleInvMap A d)^[m + 1] (scheduleMap A d z) ∈ E_bad := hnm
            rwa [Function.iterate_succ_apply, scheduleInvMap_scheduleMap] at hn'⟩)),
    fun h => h.elim
      (fun h1 => let ⟨n, hn⟩ := mem_iUnion.mp h1; match n, hn with
        | 0, hn0 => Or.inr (mem_iUnion.mpr ⟨1, by
            change scheduleInvMap A d (scheduleMap A d z) ∈ E_bad
            rw [scheduleInvMap_scheduleMap]; exact hn0⟩)
        | m + 1, hnm => Or.inl (mem_iUnion.mpr ⟨m, by
            change (scheduleMap A d)^[m] (scheduleMap A d z) ∈ E_bad
            have hn' : (scheduleMap A d)^[m + 1] z ∈ E_bad := hnm
            rwa [Function.iterate_succ_apply] at hn'⟩))
      (fun h2 => let ⟨n, hn⟩ := mem_iUnion.mp h2; Or.inr (mem_iUnion.mpr ⟨n + 1, by
        change (scheduleInvMap A d)^[n + 1] (scheduleMap A d z) ∈ E_bad
        rw [Function.iterate_succ_apply, scheduleInvMap_scheduleMap]; exact hn⟩))⟩
  refine ⟨E_orbᶜ, hmeas_orb.compl, by simpa only [compl_compl] using hnull_orb,
    fun z hz hbad => hz (Or.inl (mem_iUnion.mpr ⟨0, hbad⟩)),
    fun z => not_congr (hmap_orb z), fun z => ?_⟩
  simp only [mem_compl_iff]
  rw [← not_congr (hmap_orb (scheduleInvMap A d z)), scheduleMap_scheduleInvMap]

private lemma tendsto_lip_exp_zero {r : ℕ → ℕ} {K : ℕ → ℝ} (hr_mono : StrictMono r)
    (hK_nn : ∀ l, 0 ≤ K l) (hK_log : ∀ l, Real.log (1 + K l) ≤ Real.sqrt ((r l : ℕ) : ℝ))
    {C β : ℝ} (hβ : 0 < β) :
    Tendsto (fun l => K l * (max C 0 * Real.exp (-β * ((r l : ℕ) : ℝ)))) atTop (𝓝 0) := by
  have hr_top : Tendsto (fun l => ((r l : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr_mono.tendsto_atTop
  have hbot : Tendsto (fun l => -(β / 2) * ((r l : ℕ) : ℝ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (half_pos hβ) hr_top)).congr
      fun l => by simp only [Function.comp_apply, neg_mul]
  have hdecay : Tendsto (fun l => max C 0 * Real.exp (-(β / 2) * ((r l : ℕ) : ℝ))) atTop (𝓝 0) :=
    (by simpa only [mul_zero] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot) :
      Tendsto (fun l => max C 0 * (Real.exp ∘ fun m => -(β / 2) * ((r m : ℕ) : ℝ)) l)
        atTop (𝓝 0)).congr fun _ => rfl
  refine squeeze_zero_norm' ?_ hdecay
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 4 / β ^ 2 ≤ (N₀ : ℝ) := exists_nat_ge (4 / β ^ 2)
  filter_upwards [hr_mono.tendsto_atTop (eventually_ge_atTop (max N₀ 1))] with l hl
  have hrl_pos : (0 : ℝ) < ((r l : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hl))
  have hrl_ge : 4 / β ^ 2 ≤ ((r l : ℕ) : ℝ) :=
    hN₀.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hl))
  have hsqrt_le : Real.sqrt ((r l : ℕ) : ℝ) ≤ (β / 2) * ((r l : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq ((mul_pos (half_pos hβ) hrl_pos).le)]
    refine Real.sqrt_le_sqrt ?_
    have h2 : 1 ≤ ((r l : ℕ) : ℝ) * (β / 2) ^ 2 := by
      rw [← (by field_simp [hβ.ne']; ring : (4 / β ^ 2) * (β / 2) ^ 2 = 1)]
      exact mul_le_mul_of_nonneg_right hrl_ge (sq_nonneg _)
    nlinarith [hrl_pos]
  have hK_le : K l ≤ Real.exp (Real.sqrt ((r l : ℕ) : ℝ)) := by
    linarith [(Real.exp_log (by linarith [hK_nn l] : 0 < 1 + K l)).symm,
      Real.exp_le_exp.mpr (hK_log l)]
  rw [Real.norm_of_nonneg (mul_nonneg (hK_nn l) (mul_nonneg (le_max_right _ _)
    (Real.exp_pos _).le))]
  calc K l * (max C 0 * Real.exp (-β * ((r l : ℕ) : ℝ)))
      ≤ Real.exp (Real.sqrt ((r l : ℕ) : ℝ)) * (max C 0 * Real.exp (-β * ((r l : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hK_le (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    _ = max C 0 * Real.exp (Real.sqrt ((r l : ℕ) : ℝ) - β * ((r l : ℕ) : ℝ)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ max C 0 * Real.exp (-(β / 2) * ((r l : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_max_right _ _)

/-- Simultaneous strictly invariant full-measure set for two measurable functions `g₁, g₂`
along forward and backward exponentially asymptotic orbits (`R23` Part 4 & `R24`). -/
theorem exists_asymptotic_tail_full_set (A : ℝ) (d : SineSchedule)
    {N : Set (Fin d.period × RadianTorus)} (hN_meas : MeasurableSet N)
    (hN_null : scheduleArea d N = 0)
    {g₁ g₂ : Fin d.period × RadianTorus → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    ∃ (r : ℕ → ℕ) (T : Set (Fin d.period × RadianTorus)),
      StrictMono r ∧ MeasurableSet T ∧ scheduleArea d Tᶜ = 0 ∧
      (∀ z ∈ T, z ∉ N) ∧
      (∀ z, scheduleMap A d z ∈ T ↔ z ∈ T) ∧
      (∀ z, scheduleInvMap A d z ∈ T ↔ z ∈ T) ∧
      (∀ {w z : Fin d.period × RadianTorus}, w ∈ T → z ∈ T → w.1 = z.1 →
        (∃ C β : ℝ, 0 < β ∧ ∀ n : ℕ,
          dist ((scheduleMap A d)^[n] w).2 ((scheduleMap A d)^[n] z).2 ≤
            C * Real.exp (-β * (n : ℝ))) →
        Tendsto (fun l => g₁ ((scheduleMap A d)^[r l] w) - g₁ ((scheduleMap A d)^[r l] z))
          atTop (𝓝 0) ∧
        Tendsto (fun l => g₂ ((scheduleMap A d)^[r l] w) - g₂ ((scheduleMap A d)^[r l] z))
          atTop (𝓝 0)) ∧
      (∀ {w z : Fin d.period × RadianTorus}, w ∈ T → z ∈ T → w.1 = z.1 →
        (∃ C β : ℝ, 0 < β ∧ ∀ n : ℕ,
          dist ((scheduleInvMap A d)^[n] w).2 ((scheduleInvMap A d)^[n] z).2 ≤
            C * Real.exp (-β * (n : ℝ))) →
        Tendsto (fun l => g₁ ((scheduleInvMap A d)^[r l] w) - g₁ ((scheduleInvMap A d)^[r l] z))
          atTop (𝓝 0) ∧
        Tendsto (fun l => g₂ ((scheduleInvMap A d)^[r l] w) - g₂ ((scheduleInvMap A d)^[r l] z))
          atTop (𝓝 0)) := by
  choose K₁ g₁_seq hK₁_nn hg₁_meas hg₁_lip hg₁_area using
    fun l => exists_sheetwise_lipschitz_approx (d := d) hg₁ l
  choose K₂ g₂_seq hK₂_nn hg₂_meas hg₂_lip hg₂_area using
    fun l => exists_sheetwise_lipschitz_approx (d := d) hg₂ l
  let stepBound : ℕ → ℕ := fun l =>
    Nat.ceil ((Real.log (1 + K₁ l + K₂ l)) ^ 2) + 1
  let r : ℕ → ℕ := fun l =>
    Nat.rec (stepBound 0) (fun m prev => max (prev + 1) (stepBound (m + 1))) l
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun l =>
    lt_of_lt_of_le (Nat.lt_succ_self (r l)) (le_max_left _ _)
  have hr_bound : ∀ l, stepBound l ≤ r l := by
    intro l; cases l with
    | zero => exact le_refl _
    | succ m => exact le_max_right _ _
  have hK_log : ∀ (K : ℕ → ℝ), (∀ l, K l ≤ K₁ l + K₂ l) → (∀ l, 0 ≤ K l) →
      ∀ l, Real.log (1 + K l) ≤ Real.sqrt (Nat.cast (r l)) := by
    intro K hle hnn l
    have hlog_nn : 0 ≤ Real.log (1 + K₁ l + K₂ l) :=
      Real.log_nonneg (by linarith [hK₁_nn l, hK₂_nn l])
    have h1 : Real.log (1 + K l) ≤ Real.log (1 + K₁ l + K₂ l) :=
      Real.log_le_log (by linarith [hnn l]) (by linarith [hle l])
    have h2 : (Real.log (1 + K₁ l + K₂ l)) ^ 2 ≤ Nat.cast (r l) := by
      calc (Real.log (1 + K₁ l + K₂ l)) ^ 2
          ≤ (Nat.ceil ((Real.log (1 + K₁ l + K₂ l)) ^ 2) : ℝ) := Nat.le_ceil _
        _ ≤ Nat.cast (stepBound l) := by dsimp [stepBound]; push_cast; linarith
        _ ≤ Nat.cast (r l) := Nat.cast_le.mpr (hr_bound l)
    exact h1.trans ((Real.sqrt_sq hlog_nn).symm.le.trans (Real.sqrt_le_sqrt h2))
  let E₁ : ℕ → Set (Fin d.period × RadianTorus) :=
    fun l => { x | ((l + 1 : ℕ) : ℝ)⁻¹ < |g₁_seq l x - g₁ x| }
  let E₂ : ℕ → Set (Fin d.period × RadianTorus) :=
    fun l => { x | ((l + 1 : ℕ) : ℝ)⁻¹ < |g₂_seq l x - g₂ x| }
  have hE₁_meas : ∀ l, MeasurableSet (E₁ l) := fun l =>
    measurableSet_lt measurable_const ((hg₁_meas l).sub hg₁).norm
  have hE₂_meas : ∀ l, MeasurableSet (E₂ l) := fun l =>
    measurableSet_lt measurable_const ((hg₂_meas l).sub hg₂).norm
  let B : ℕ → Set (Fin d.period × RadianTorus) := fun l =>
    ((scheduleMap A d)^[r l] ⁻¹' E₁ l) ∪ ((scheduleInvMap A d)^[r l] ⁻¹' E₁ l) ∪
    ((scheduleMap A d)^[r l] ⁻¹' E₂ l) ∪ ((scheduleInvMap A d)^[r l] ⁻¹' E₂ l)
  have hB_meas : ∀ l, MeasurableSet (B l) := fun l =>
    ((((measurable_scheduleMap A d).iterate (r l)) (hE₁_meas l)).union
      (((measurable_scheduleInvMap A d).iterate (r l)) (hE₁_meas l))).union
      (((measurable_scheduleMap A d).iterate (r l)) (hE₂_meas l)) |>.union
      (((measurable_scheduleInvMap A d).iterate (r l)) (hE₂_meas l))
  have hB_sum : (∑' l : ℕ, scheduleArea d (B l)) ≠ ⊤ := by
    have hpre : ∀ (F : Fin d.period × RadianTorus → Fin d.period × RadianTorus),
        MeasurePreserving F (scheduleArea d) (scheduleArea d) →
        ∀ (S : Set (Fin d.period × RadianTorus)), MeasurableSet S → ∀ (l : ℕ),
        scheduleArea d S ≤ (2⁻¹ : ℝ≥0∞) ^ l → scheduleArea d (F^[r l] ⁻¹' S) ≤ (2⁻¹ : ℝ≥0∞) ^ l :=
      fun _ hmp _ hS l hle => by rwa [(hmp.iterate (r l)).measure_preimage hS.nullMeasurableSet]
    have hle : ∀ l, scheduleArea d (B l) ≤ 4 * (2⁻¹ : ℝ≥0∞) ^ l := fun l => by
      have hu : scheduleArea d (B l) ≤
          scheduleArea d ((scheduleMap A d)^[r l] ⁻¹' E₁ l) +
          scheduleArea d ((scheduleInvMap A d)^[r l] ⁻¹' E₁ l) +
          scheduleArea d ((scheduleMap A d)^[r l] ⁻¹' E₂ l) +
          scheduleArea d ((scheduleInvMap A d)^[r l] ⁻¹' E₂ l) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ (le_refl _))
        refine (measure_union_le _ _).trans (add_le_add ?_ (le_refl _))
        exact measure_union_le _ _
      have h4sum := add_le_add (add_le_add (add_le_add
        (hpre _ (measurePreserving_scheduleMap A d) _ (hE₁_meas l) l (hg₁_area l))
        (hpre _ (measurePreserving_scheduleInvMap A d) _ (hE₁_meas l) l (hg₁_area l)))
        (hpre _ (measurePreserving_scheduleMap A d) _ (hE₂_meas l) l (hg₂_area l)))
        (hpre _ (measurePreserving_scheduleInvMap A d) _ (hE₂_meas l) l (hg₂_area l))
      exact hu.trans (h4sum.trans_eq (by ring))
    have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      have : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by simpa only [one_div] using ENNReal.add_halves 1
      rw [← this]; exact ENNReal.add_sub_cancel_right (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ ⊤)
    have hsum_ne : (∑' l : ℕ, (4 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ l) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hhalf, inv_inv]; norm_num
    exact ne_top_of_le_ne_top hsum_ne (ENNReal.tsum_le_tsum hle)
  let B_lim : Set (Fin d.period × RadianTorus) := ⋂ M : ℕ, ⋃ l : ℕ, ⋃ (_ : M ≤ l), B l
  have hBlim_meas : MeasurableSet B_lim :=
    MeasurableSet.iInter fun M => MeasurableSet.iUnion fun l =>
      MeasurableSet.iUnion fun _ => hB_meas l
  have hBlim_null : scheduleArea d B_lim = 0 := by
    have hae := ae_eventually_notMem hB_sum
    rw [ae_iff] at hae
    refine measure_mono_null (fun z (hz : z ∈ B_lim) =>
      show z ∈ {x | ¬∀ᶠ l in atTop, x ∉ B l} from fun h_ev => ?_) hae
    obtain ⟨M, hM⟩ := eventually_atTop.mp h_ev
    have hzM := mem_iInter.mp hz M
    simp only [mem_iUnion, exists_prop] at hzM
    obtain ⟨l, hlM, hlB⟩ := hzM
    exact hM l hlM hlB
  obtain ⟨T, hT_meas, hT_null, hT_avoid, hT_map, hT_inv⟩ :=
    strict_orbit_compl_invariant A d (hN_meas.union hBlim_meas)
      (measure_union_null hN_null hBlim_null)
  have h_err_zero : ∀ {F : Fin d.period × RadianTorus → Fin d.period × RadianTorus}
      {g : Fin d.period × RadianTorus → ℝ} {g_seq : ℕ → Fin d.period × RadianTorus → ℝ}
      {x : Fin d.period × RadianTorus},
      (∀ᶠ l in atTop, |g_seq l (F^[r l] x) - g (F^[r l] x)| ≤ ((l + 1 : ℕ) : ℝ)⁻¹) →
      Tendsto (fun l => g_seq l (F^[r l] x) - g (F^[r l] x)) atTop (𝓝 0) := by
    intro F g g_seq x h_ev
    have hinv : Tendsto (fun l : ℕ => ((l + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun l => by
          simp only [Function.comp_apply, one_div]
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [h_ev] with l hl; rwa [Real.norm_eq_abs]
  have h_not_Blim : ∀ {z : Fin d.period × RadianTorus}, z ∈ T →
      ∀ᶠ l in atTop, z ∉ B l := by
    intro z hz
    have hnot : z ∉ B_lim := fun hb => hT_avoid z hz (Or.inr hb)
    simp only [B_lim, mem_iInter, mem_iUnion, exists_prop, not_forall, not_exists, not_and] at hnot
    obtain ⟨M, hM⟩ := hnot
    exact eventually_atTop.mpr ⟨M, hM⟩
  have h_asymp_gen : ∀ (F : Fin d.period × RadianTorus → Fin d.period × RadianTorus)
      (hF_fst : ∀ (n : ℕ) (w z : Fin d.period × RadianTorus), w.1 = z.1 → (F^[n] w).1 = (F^[n] z).1)
      (g : Fin d.period × RadianTorus → ℝ) (g_seq : ℕ → Fin d.period × RadianTorus → ℝ)
      (K : ℕ → ℝ) (hK_nn : ∀ l, 0 ≤ K l) (hK_le : ∀ l, K l ≤ K₁ l + K₂ l)
      (h_lip : ∀ l (i : Fin d.period) (u v : RadianTorus),
        |g_seq l (i, u) - g_seq l (i, v)| ≤ K l * dist u v)
      (h_in_B : ∀ {x : Fin d.period × RadianTorus} {l : ℕ}, x ∉ B l →
        |g_seq l (F^[r l] x) - g (F^[r l] x)| ≤ ((l + 1 : ℕ) : ℝ)⁻¹)
      {w z : Fin d.period × RadianTorus},
      w ∈ T → z ∈ T → w.1 = z.1 →
      (∃ C β : ℝ, 0 < β ∧ ∀ n : ℕ,
        dist (F^[n] w).2 (F^[n] z).2 ≤ C * Real.exp (-β * (n : ℝ))) →
      Tendsto (fun l => g (F^[r l] w) - g (F^[r l] z)) atTop (𝓝 0) := by
    intro F hF_fst g g_seq K hK_nn hK_le h_lip h_in_B w z hw hz hwz ⟨C, β, hβ, hdist⟩
    have herr_w := h_err_zero ((h_not_Blim hw).mono fun l hl => h_in_B hl)
    have herr_z := h_err_zero ((h_not_Blim hz).mono fun l hl => h_in_B hl)
    have hmid : Tendsto (fun l => g_seq l (F^[r l] w) - g_seq l (F^[r l] z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_lip_exp_zero hr_mono hK_nn (hK_log K hK_le hK_nn) (C := C) hβ)
      filter_upwards with l; rw [Real.norm_eq_abs]
      have hpw : F^[r l] w = ((F^[r l] z).1, (F^[r l] w).2) := Prod.ext (hF_fst (r l) w z hwz) rfl
      have hpz : F^[r l] z = ((F^[r l] z).1, (F^[r l] z).2) := Prod.ext rfl rfl
      calc |g_seq l (F^[r l] w) - g_seq l (F^[r l] z)|
          = |g_seq l ((F^[r l] z).1, (F^[r l] w).2) -
              g_seq l ((F^[r l] z).1, (F^[r l] z).2)| := by rw [← hpw, ← hpz]
        _ ≤ K l * dist (F^[r l] w).2 (F^[r l] z).2 := h_lip l _ _ _
        _ ≤ K l * (max C 0 * Real.exp (-β * Nat.cast (r l))) :=
            mul_le_mul_of_nonneg_left ((hdist (r l)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) (hK_nn l)
    have hcomb := (herr_w.neg.add hmid).add herr_z
    rw [neg_zero, add_zero, add_zero] at hcomb
    exact hcomb.congr fun l => by ring
  have hfst_fwd : ∀ (n : ℕ) (w z : Fin d.period × RadianTorus), w.1 = z.1 →
      ((scheduleMap A d)^[n] w).1 = ((scheduleMap A d)^[n] z).1 := fun n w z hwz => by
    rw [scheduleMap_iterate_fst, scheduleMap_iterate_fst, hwz]
  have hfst_bwd : ∀ (n : ℕ) (w z : Fin d.period × RadianTorus), w.1 = z.1 →
      ((scheduleInvMap A d)^[n] w).1 = ((scheduleInvMap A d)^[n] z).1 := fun n w z hwz => by
    rw [scheduleInvMap_iterate_fst, scheduleInvMap_iterate_fst, hwz]
  refine ⟨r, T, hr_mono, hT_meas, hT_null, fun z hz hN => hT_avoid z hz (Or.inl hN), hT_map, hT_inv,
    fun hw hz hwz hexp => ⟨
      h_asymp_gen (scheduleMap A d) hfst_fwd g₁ g₁_seq K₁ hK₁_nn
        (fun l => le_add_of_nonneg_right (hK₂_nn l)) hg₁_lip
        (fun hb => not_lt.mp fun hlt => hb (Or.inl (Or.inl (Or.inl hlt)))) hw hz hwz hexp,
      h_asymp_gen (scheduleMap A d) hfst_fwd g₂ g₂_seq K₂ hK₂_nn
        (fun l => le_add_of_nonneg_left (hK₁_nn l)) hg₂_lip
        (fun hb => not_lt.mp fun hlt => hb (Or.inl (Or.inr hlt))) hw hz hwz hexp⟩,
    fun hw hz hwz hexp => ⟨
      h_asymp_gen (scheduleInvMap A d) hfst_bwd g₁ g₁_seq K₁ hK₁_nn
        (fun l => le_add_of_nonneg_right (hK₂_nn l)) hg₁_lip
        (fun hb => not_lt.mp fun hlt => hb (Or.inl (Or.inl (Or.inr hlt)))) hw hz hwz hexp,
      h_asymp_gen (scheduleInvMap A d) hfst_bwd g₂ g₂_seq K₂ hK₂_nn
        (fun l => le_add_of_nonneg_left (hK₁_nn l)) hg₂_lip
        (fun hb => not_lt.mp fun hlt => hb (Or.inr hlt)) hw hz hwz hexp⟩⟩

/-- Specialization of `exists_asymptotic_tail_full_set` to `scheduleRegSet A d` and `P` (`R23`). -/
theorem exists_invariant_asymptotic_full_set_R23 (A : ℝ) (d : SineSchedule)
    {N P : Set (Fin d.period × RadianTorus)} (hN_meas : MeasurableSet N)
    (hN_null : scheduleArea d N = 0) (hP_meas : MeasurableSet P)
    (hP_inv : ∀ᵐ w ∂scheduleArea d, w ∈ P ↔ scheduleMap A d w ∈ P) :
    ∃ T : Set (Fin d.period × RadianTorus),
      MeasurableSet T ∧ scheduleArea d Tᶜ = 0 ∧ (∀ z ∈ T, z ∉ N) ∧
      (∀ z, scheduleMap A d z ∈ T ↔ z ∈ T) ∧ (∀ z, scheduleInvMap A d z ∈ T ↔ z ∈ T) ∧
      (∀ {w z : Fin d.period × RadianTorus}, w ∈ T → z ∈ T → w.1 = z.1 →
        (∃ C β : ℝ, 0 < β ∧ ∀ n : ℕ,
          dist ((scheduleMap A d)^[n] w).2 ((scheduleMap A d)^[n] z).2 ≤
            C * Real.exp (-β * (n : ℝ))) →
        (w ∈ scheduleRegSet A d ↔ z ∈ scheduleRegSet A d) ∧ (w ∈ P ↔ z ∈ P)) := by
  let D_P : Set (Fin d.period × RadianTorus) :=
    (P \ (scheduleMap A d ⁻¹' P)) ∪ ((scheduleMap A d ⁻¹' P) \ P)
  have hDP_meas : MeasurableSet D_P :=
    (hP_meas.diff ((measurable_scheduleMap A d) hP_meas)).union
      (((measurable_scheduleMap A d) hP_meas).diff hP_meas)
  have hDP_null : scheduleArea d D_P = 0 :=
    measure_mono_null (fun w (hw : w ∈ D_P) => show w ∈ {x | ¬(x ∈ P ↔ scheduleMap A d x ∈ P)} from
      fun hiff => hw.elim (fun h => h.2 (hiff.mp h.1)) (fun h => h.2 (hiff.mpr h.1)))
      (ae_iff.mp hP_inv)
  let g₁ : Fin d.period × RadianTorus → ℝ := (scheduleRegSet A d).indicator fun _ => (1 : ℝ)
  let g₂ : Fin d.period × RadianTorus → ℝ := P.indicator fun _ => (1 : ℝ)
  obtain ⟨r, T, _, hT_meas, hT_null, hT_avoid, hT_map, hT_inv, hT_fwd, _⟩ :=
    exists_asymptotic_tail_full_set A d (hN_meas.union hDP_meas)
      (measure_union_null hN_null hDP_null)
      (measurable_const.indicator (measurableSet_scheduleRegSet A d))
      (measurable_const.indicator hP_meas)
  have hT_iter : ∀ {x : Fin d.period × RadianTorus} (n : ℕ), x ∈ T → (scheduleMap A d)^[n] x ∈ T :=
    fun n hx => Nat.rec hx (fun m ih => by
      rw [Function.iterate_succ_apply']; exact (hT_map _).mpr ih) n
  have hReg_iter : ∀ (x : Fin d.period × RadianTorus) (n : ℕ),
      (scheduleMap A d)^[n] x ∈ scheduleRegSet A d ↔ x ∈ scheduleRegSet A d := fun x n =>
    Nat.rec Iff.rfl (fun m ih => by
      rw [Function.iterate_succ_apply', mem_scheduleRegSet_map_iff, ih]) n
  have hP_iter : ∀ {x : Fin d.period × RadianTorus} (n : ℕ), x ∈ T →
      ((scheduleMap A d)^[n] x ∈ P ↔ x ∈ P) := by
    intro x n hx; induction n with
    | zero => rfl
    | succ m ih =>
      have hxm_not_DP : (scheduleMap A d)^[m] x ∉ D_P :=
        fun h => hT_avoid _ (hT_iter m hx) (Or.inr h)
      have hstep : (scheduleMap A d)^[m + 1] x ∈ P ↔ (scheduleMap A d)^[m] x ∈ P := by
        rw [Function.iterate_succ_apply']
        exact ⟨fun h1 => by_contra fun h0 => hxm_not_DP (Or.inr ⟨h1, h0⟩),
               fun h0 => by_contra fun h1 => hxm_not_DP (Or.inl ⟨h0, h1⟩)⟩
      exact hstep.trans ih
  have hind_eq_iff : ∀ {S : Set (Fin d.period × RadianTorus)} {w z : Fin d.period × RadianTorus},
      S.indicator (fun _ => (1 : ℝ)) w - S.indicator (fun _ => (1 : ℝ)) z = 0 →
      (w ∈ S ↔ z ∈ S) := by
    intro S w z h0
    by_cases hwS : w ∈ S <;> by_cases hzS : z ∈ S
    · exact ⟨fun _ => hzS, fun _ => hwS⟩
    · simp [hwS, hzS] at h0
    · simp [hwS, hzS] at h0
    · exact ⟨fun h => False.elim (hwS h), fun h => False.elim (hzS h)⟩
  refine ⟨T, hT_meas, hT_null, fun z hz hN => hT_avoid z hz (Or.inl hN),
    hT_map, hT_inv, fun {w z} hw hz hwz hexp => ?_⟩
  obtain ⟨ht1, ht2⟩ := hT_fwd hw hz hwz hexp
  have hind_iff : ∀ {S : Set (Fin d.period × RadianTorus)} {a b : Fin d.period × RadianTorus},
      (a ∈ S ↔ b ∈ S) → S.indicator (fun _ => (1 : ℝ)) a = S.indicator (fun _ => (1 : ℝ)) b := by
    intro S a b hab
    by_cases hb : b ∈ S
    · rw [indicator_of_mem (hab.mpr hb), indicator_of_mem hb]
    · rw [indicator_of_notMem (fun ha => hb (hab.mp ha)), indicator_of_notMem hb]
  have hc1 : (fun l => g₁ ((scheduleMap A d)^[r l] w) - g₁ ((scheduleMap A d)^[r l] z)) =
      fun _ => g₁ w - g₁ z := funext fun l => by
    dsimp only [g₁]; rw [hind_iff (hReg_iter w (r l)), hind_iff (hReg_iter z (r l))]
  have hc2 : (fun l => g₂ ((scheduleMap A d)^[r l] w) - g₂ ((scheduleMap A d)^[r l] z)) =
      fun _ => g₂ w - g₂ z := funext fun l => by
    dsimp only [g₂]; rw [hind_iff (hP_iter (r l) hw), hind_iff (hP_iter (r l) hz)]
  rw [hc1] at ht1; rw [hc2] at ht2
  exact ⟨hind_eq_iff (tendsto_nhds_unique tendsto_const_nhds ht1),
    hind_eq_iff (tendsto_nhds_unique tendsto_const_nhds ht2)⟩

end SmallParameterStandardMap.Rigidity.R23
