module

public import SmallParameterStandardMap.Convergence.R27.Step7b1a_PairDiscrepancyDef
public import SmallParameterStandardMap.Convergence.R27.Step5b1_CondPosKernel

@[expose] public section

/-!
# R27 Step 7b1b (`R26` Discrepancy Continuity in `β` & Zero-Set Characterization)

Completes the analytical properties of `pairDiscrepancy` (`R26` L212–226):
1. `continuous_pairDiscrepancy_beta`: continuity of `β ↦ D(P, Q, β)` via `L¹` truncation
   and `tendsto_L1_translate_real`.
2. `pairDiscrepancy_zero_implies_ae_grid_zero`: `D(P, Q, β) = 0` forces `𝒟_q = 0` a.e.
   for every positive rational `q`.
3. `pairDiscrepancy_pos_of_ne_one`: for `β ≠ 1` and `BorelGoodCurve` `Q`, `D(P, Q, β) > 0`
   via linear change of variables + Fubini + `ae_eq_poly_of_iterFwdDiff_rat_ae_zero` +
   `profile_not_ae_eq_poly`.
4. `exists_poly_of_pairDiscrepancy_one_zero`: `D(P, Q, 1) = 0` forces `F_P - F_Q =ᵐ P_0.eval`
   with `P_0.natDegree < 2 * m`.
-/

namespace SmallParameterStandardMap.R27.Step7

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step5 SmallParameterStandardMap.R27.Step6

/-! ## 1. Continuity of `β ↦ D(P, Q, β)` (`R26` L212) -/

private lemma abs_min_one_abs_sub_le (x y : ℝ) :
    abs (min (1 : ℝ) |x| - min (1 : ℝ) |y|) ≤ min (1 : ℝ) |x - y| := by
  refine le_min ?_ ?_
  · rw [abs_le]; constructor <;> linarith [min_le_left (1 : ℝ) |x|, min_le_left (1 : ℝ) |y|,
      le_min zero_le_one (abs_nonneg x), le_min zero_le_one (abs_nonneg y)]
  · have h1 : abs (min (1 : ℝ) |x| - min (1 : ℝ) |y|) ≤ abs (|x| - |y|) := by
      rcases le_total (1 : ℝ) |x| with hx | hx <;> rcases le_total (1 : ℝ) |y| with hy | hy
      · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; linarith
      · rw [min_eq_right hx, min_eq_right hy]
    exact h1.trans (abs_abs_sub_abs_le_abs_sub x y)

private lemma min_one_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    min (1 : ℝ) (∑ i ∈ s, f i) ≤ ∑ i ∈ s, min (1 : ℝ) (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h2 : min (1 : ℝ) (f a + ∑ i ∈ s, f i) ≤ min (1 : ℝ) (f a) + min (1 : ℝ) (∑ i ∈ s, f i) := by
        rcases le_total (1 : ℝ) (f a) with hfa | hfa
        · rw [min_eq_left hfa]
          exact (min_le_left _ _).trans (by linarith [le_min zero_le_one hs0])
        · rcases le_total (1 : ℝ) (∑ i ∈ s, f i) with hfs | hfs
          · rw [min_eq_left hfs]
            exact (min_le_left _ _).trans (by linarith [le_min zero_le_one ha0])
          · rw [min_eq_right hfa, min_eq_right hfs]
            exact min_le_right _ _
      linarith

private lemma min_one_mul_le (c a : ℝ) (ha : 0 ≤ a) :
    min (1 : ℝ) (c * a) ≤ max 1 c * min (1 : ℝ) a := by
  rcases le_total (1 : ℝ) a with h1 | h1
  · rw [min_eq_left h1, mul_one]; exact (min_le_left _ _).trans (le_max_left _ _)
  · rw [min_eq_right h1]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)

private lemma measurable_gridDiff_uv (γ : ℝ) (m : ℕ) (h : ℝ) (P Q : CrossingCode) (β : ℝ) :
    Measurable (fun p : ℝ × ℝ => gridDiffDiscrepancy γ m h P Q β p.1 p.2) := by
  unfold gridDiffDiscrepancy
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact (measurable_borelProfileCode_apply γ (fc := fun _ => P) measurable_const
    ((measurable_snd.add measurable_const).add
      (measurable_const.mul (measurable_fst.add measurable_const)))).sub
    (measurable_borelProfileCode_apply γ (fc := fun _ => Q) measurable_const
      ((measurable_fst.add measurable_const).add
        (measurable_snd.add measurable_const)))

private lemma continuous_pairDiscrepancyTerm_beta (γ : ℝ) (m k N : ℕ) (P Q : CrossingCode) :
    Continuous (fun β : ℝ => pairDiscrepancyTerm γ m k N P Q β) := by
  rw [continuous_iff_continuousAt]
  intro β₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M : ℝ := ((N + 1 : ℕ) : ℝ)
  set h : ℝ := (posRatAt k : ℝ)
  have hMpos : 0 < M := by positivity
  have hhpos : 0 < h := posRatAt_pos k
  let f : ℝ → ℝ := borelProfileCode γ P
  have hf_meas : Measurable f := measurable_borelProfileCode_apply γ (fc := fun _ => P) measurable_const measurable_id
  let R_win : ℝ := M + (m : ℝ) * h + (|β₀| + 1) * (M + (m : ℝ) * h) + 1
  have hR_pos : 0 < R_win := by dsimp [R_win]; positivity
  let I_win : Set ℝ := Icc (-R_win) R_win
  let C_w : ℝ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
    max 1 |binomDiffWeight m i * binomDiffWeight m j|
  have hCw_pos : 0 < C_w := by
    have h0 : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    have hterm : 1 ≤ max 1 |binomDiffWeight m 0 * binomDiffWeight m 0| := le_max_left _ _
    have hnn : ∀ i ∈ Finset.range (m + 1),
        0 ≤ ∑ j ∈ Finset.range (m + 1), max 1 |binomDiffWeight m i * binomDiffWeight m j| :=
      fun _ _ => Finset.sum_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _)
    have h1 := Finset.single_le_sum hnn h0
    have h2 := Finset.single_le_sum (f := fun j => max 1 |binomDiffWeight m 0 * binomDiffWeight m j|)
      (fun _ _ => le_trans zero_le_one (le_max_left _ _)) h0
    linarith
  have htail_tend : Tendsto (fun K : ℕ =>
      (volume ({ t ∈ I_win | (K : ℝ) < |f t| })).toReal) atTop (𝓝 0) := by
    have hinter : ⋂ K : ℕ, { t ∈ I_win | (K : ℝ) < |f t| } = ∅ := by
      ext t; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨K, hK⟩ := exists_nat_gt |f t|
      exact not_lt_of_ge hK.le (hall K).2
    have hmeas : ∀ K : ℕ, MeasurableSet { t ∈ I_win | (K : ℝ) < |f t| } := fun K =>
      measurableSet_Icc.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf_meas))
    have hanti : Antitone (fun K : ℕ => { t ∈ I_win | (K : ℝ) < |f t| }) := by
      intro a b hab t ht
      exact ⟨ht.1, lt_of_le_of_lt (by exact_mod_cast hab) ht.2⟩
    have hfin : volume { t ∈ I_win | ((0 : ℕ) : ℝ) < |f t| } ≠ ⊤ :=
      ne_of_lt ((measure_mono (Set.sep_subset I_win _)).trans_lt measure_Icc_lt_top)
    have hlim := MeasureTheory.tendsto_measure_iInter_atTop (fun K => (hmeas K).nullMeasurableSet) hanti ⟨0, hfin⟩
    rw [hinter, measure_empty] at hlim
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  let η_vol : ℝ := ε * M / (4 * C_w)
  have hη_vol : 0 < η_vol := by dsimp [η_vol]; positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htail_tend.eventually (Iio_mem_nhds hη_vol))
  have hK_vol : (volume ({ t ∈ I_win | (K : ℝ) < |f t| })).toReal < η_vol := hK K le_rfl
  let g_K : ℝ → ℝ := I_win.indicator (fun t => max (-(K : ℝ)) (min (K : ℝ) (f t)))
  have hgK_int : Integrable g_K volume := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    refine (integrableOn_const (C := (K : ℝ)) measure_Icc_lt_top.ne).mono'
      ((measurable_const.max (measurable_const.min hf_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) K]) (min_le_left _ _)⟩
  have hL1 := tendsto_L1_translate_real hgK_int
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhds_nhds.mp hL1 (ε * M / (2 * C_w)) (by positivity)
  let δ : ℝ := min 1 (δ₀ / (M + (m : ℝ) * h + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ_pos, fun β hβ => ?_⟩
  rw [Real.dist_eq] at hβ ⊢
  have hβ1 : |β - β₀| < 1 := lt_of_lt_of_le hβ (min_le_left _ _)
  have hβ_sh : ∀ i ∈ Finset.range (m + 1), ∀ u ∈ Icc (-M) M,
      |(β - β₀) * (u + (i : ℝ) * h)| < δ₀ := fun i hi u hu => by
    have hi_le : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hu_le : |u + (i : ℝ) * h| ≤ M + (m : ℝ) * h := by
      have h1 : |u| ≤ M := abs_le.mpr hu
      calc |u + (i : ℝ) * h| ≤ |u| + |(i : ℝ) * h| := abs_add_le _ _
        _ = |u| + (i : ℝ) * h := by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg i) hhpos.le)]
        _ ≤ M + (m : ℝ) * h := by nlinarith
    have h2 : |β - β₀| < δ₀ / (M + (m : ℝ) * h + 1) := lt_of_lt_of_le hβ (min_le_right _ _)
    rw [abs_mul]
    calc |β - β₀| * |u + (i : ℝ) * h|
        ≤ |β - β₀| * (M + (m : ℝ) * h) := mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
      _ < (δ₀ / (M + (m : ℝ) * h + 1)) * (M + (m : ℝ) * h + 1) := by
          have : M + (m : ℝ) * h < M + (m : ℝ) * h + 1 := by linarith
          calc _ ≤ |β - β₀| * (M + (m : ℝ) * h + 1) :=
                mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
            _ < _ := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = δ₀ := div_mul_cancel₀ _ (by positivity)
  have harg_mem : ∀ (β' : ℝ), |β' - β₀| ≤ 1 → ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1),
      ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M,
      (v + (j : ℝ) * h) + β' * (u + (i : ℝ) * h) ∈ I_win := fun β' hβ' i hi j hj u hu v hv => by
    have hi_le : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hβ'le : |β'| ≤ |β₀| + 1 := by have := abs_sub_abs_le_abs_sub β' β₀; linarith
    have hu_le : |u + (i : ℝ) * h| ≤ M + (m : ℝ) * h := by
      have h1 : |u| ≤ M := abs_le.mpr hu
      calc |u + (i : ℝ) * h| ≤ |u| + (i : ℝ) * h := by
            simpa [abs_of_nonneg (show (0 : ℝ) ≤ (i : ℝ) * h by positivity)] using abs_add_le u ((i : ℝ) * h)
        _ ≤ M + (m : ℝ) * h := by nlinarith
    have hv_le : |v + (j : ℝ) * h| ≤ M + (m : ℝ) * h := by
      have h1 : |v| ≤ M := abs_le.mpr hv
      calc |v + (j : ℝ) * h| ≤ |v| + (j : ℝ) * h := by
            simpa [abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) * h by positivity)] using abs_add_le v ((j : ℝ) * h)
        _ ≤ M + (m : ℝ) * h := by nlinarith
    have htot : |(v + (j : ℝ) * h) + β' * (u + (i : ℝ) * h)| ≤ R_win := by
      calc _ ≤ |v + (j : ℝ) * h| + |β'| * |u + (i : ℝ) * h| := by
            simpa [abs_mul] using abs_add_le (v + (j : ℝ) * h) (β' * (u + (i : ℝ) * h))
        _ ≤ (M + (m : ℝ) * h) + (|β₀| + 1) * (M + (m : ℝ) * h) :=
            add_le_add hv_le (mul_le_mul hβ'le hu_le (abs_nonneg _) (by positivity))
        _ ≤ R_win := by dsimp [R_win]; linarith
    exact abs_le.mp htot
  let E_K : Set ℝ := { t ∈ I_win | (K : ℝ) < |f t| }
  have hEK_meas : MeasurableSet E_K :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf_meas))
  have hpt : ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M,
      abs (min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β u v| -
          min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β₀ u v|) ≤
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          max 1 |binomDiffWeight m i * binomDiffWeight m j| *
            (|g_K ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
              g_K ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))| +
             E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) +
             E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))) := fun u hu v hv => by
    refine (abs_min_one_abs_sub_le _ _).trans ?_
    have hdiff_eq : gridDiffDiscrepancy γ m h P Q β u v - gridDiffDiscrepancy γ m h P Q β₀ u v =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          binomDiffWeight m i * binomDiffWeight m j *
            (f ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
             f ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))) := by
      unfold gridDiffDiscrepancy
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]; ring
    rw [hdiff_eq]
    have habs : |∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          binomDiffWeight m i * binomDiffWeight m j *
            (f ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
             f ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h)))| ≤
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          |binomDiffWeight m i * binomDiffWeight m j| *
            |f ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
             f ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
    refine (min_le_min_left 1 habs).trans ?_
    refine (min_one_sum_le _ fun i _ => Finset.sum_nonneg fun j _ => by positivity).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    refine (min_one_sum_le _ fun j _ => by positivity).trans ?_
    refine Finset.sum_le_sum fun j hj => ?_
    refine (min_one_mul_le _ _ (abs_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left _ _))
    set x₁ := (v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)
    set x₂ := (v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h)
    have hx₁ : x₁ ∈ I_win := harg_mem β hβ1.le i hi j hj u hu v hv
    have hx₂ : x₂ ∈ I_win := harg_mem β₀ (by simp) i hi j hj u hu v hv
    by_cases h1 : x₁ ∈ E_K
    · rw [Set.indicator_of_mem h1]
      have hnn : 0 ≤ E_K.indicator (fun _ => (1 : ℝ)) x₂ := Set.indicator_nonneg (fun _ _ => zero_le_one) x₂
      linarith [min_le_left (1 : ℝ) |f x₁ - f x₂|, abs_nonneg (g_K x₁ - g_K x₂)]
    · by_cases h2 : x₂ ∈ E_K
      · rw [Set.indicator_of_mem h2]
        have hnn : 0 ≤ E_K.indicator (fun _ => (1 : ℝ)) x₁ := Set.indicator_nonneg (fun _ _ => zero_le_one) x₁
        linarith [min_le_left (1 : ℝ) |f x₁ - f x₂|, abs_nonneg (g_K x₁ - g_K x₂)]
      · have hg1 : g_K x₁ = f x₁ := by
          have hle : |f x₁| ≤ (K : ℝ) := not_lt.mp fun hlt => h1 ⟨hx₁, hlt⟩
          dsimp only [g_K]
          rw [Set.indicator_of_mem hx₁, min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
        have hg2 : g_K x₂ = f x₂ := by
          have hle : |f x₂| ≤ (K : ℝ) := not_lt.mp fun hlt => h2 ⟨hx₂, hlt⟩
          dsimp only [g_K]
          rw [Set.indicator_of_mem hx₂, min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
        rw [hg1, hg2, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, add_zero]
        exact min_le_right _ _
  have hinner_bd : ∀ u ∈ Icc (-M) M,
      abs ((∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β u v|) -
          (∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β₀ u v|)) < ε * M := fun u hu => by
    have hInt_beta : ∀ β' : ℝ, IntegrableOn
        (fun v => min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β' u v|) (Icc (-M) M) volume := fun β' => by
      have hm1 := (measurable_gridDiff_uv γ m h P Q β').comp (measurable_const (a := u) |>.prodMk measurable_id)
      have hm : Measurable (fun v : ℝ => gridDiffDiscrepancy γ m h P Q β' u v) := by
        simpa only [Function.comp_def, id_eq] using hm1
      refine (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
        ((measurable_const.min (continuous_abs.measurable.comp hm)).aestronglyMeasurable)
        (Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _)
    have hterm_int : ∀ i j : ℕ,
        let c₁ := (j : ℝ) * h + β * (u + (i : ℝ) * h)
        let c₂ := (j : ℝ) * h + β₀ * (u + (i : ℝ) * h)
        IntegrableOn (fun v => |g_K (v + c₁) - g_K (v + c₂)| +
            E_K.indicator (fun _ => (1 : ℝ)) (v + c₁) +
            E_K.indicator (fun _ => (1 : ℝ)) (v + c₂)) (Icc (-M) M) volume := fun i j => by
      intro c₁ c₂
      have hg1 : Integrable (fun v => g_K (v + c₁)) volume := hgK_int.comp_add_right c₁
      have hg2 : Integrable (fun v => g_K (v + c₂)) volume := hgK_int.comp_add_right c₂
      have he1 : IntegrableOn (fun v => E_K.indicator (fun _ => (1 : ℝ)) (v + c₁)) (Icc (-M) M) volume :=
        (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
          (((measurable_const.indicator hEK_meas).comp (measurable_id.add measurable_const)).aestronglyMeasurable)
          (Eventually.of_forall fun v => by by_cases hv : v + c₁ ∈ E_K <;> simp [hv])
      have he2 : IntegrableOn (fun v => E_K.indicator (fun _ => (1 : ℝ)) (v + c₂)) (Icc (-M) M) volume :=
        (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
          (((measurable_const.indicator hEK_meas).comp (measurable_id.add measurable_const)).aestronglyMeasurable)
          (Eventually.of_forall fun v => by by_cases hv : v + c₂ ∈ E_K <;> simp [hv])
      exact ((hg1.sub hg2).abs.integrableOn.add he1).add he2
    have hterm_bd : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1),
        ∫ v in Icc (-M) M, (|g_K ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
            g_K ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))| +
           E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) +
           E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))) <
          ε * M / C_w := fun i hi j hj => by
      let c₁ := (j : ℝ) * h + β * (u + (i : ℝ) * h)
      let c₂ := (j : ℝ) * h + β₀ * (u + (i : ℝ) * h)
      have hrew : ∀ v, (v + (j : ℝ) * h) + β * (u + (i : ℝ) * h) = v + c₁ ∧
          (v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h) = v + c₂ := fun v => ⟨by dsimp [c₁]; ring, by dsimp [c₂]; ring⟩
      have hg1 : Integrable (fun v => g_K (v + c₁)) volume := hgK_int.comp_add_right c₁
      have hg2 : Integrable (fun v => g_K (v + c₂)) volume := hgK_int.comp_add_right c₂
      have he_bd : ∀ c : ℝ, ∫ v in Icc (-M) M, E_K.indicator (fun _ => (1 : ℝ)) (v + c) ≤ (volume E_K).toReal := fun c => by
        have hI : Integrable (fun v => E_K.indicator (fun _ => (1 : ℝ)) (v + c)) volume := by
          have h0 : Integrable (E_K.indicator (fun _ => (1 : ℝ))) volume :=
            (integrableOn_const (C := (1 : ℝ)) ((measure_mono (fun x (ht : x ∈ E_K) => ht.1)).trans_lt measure_Icc_lt_top).ne).integrable_indicator hEK_meas
          exact h0.comp_add_right c
        calc ∫ v in Icc (-M) M, E_K.indicator (fun _ => (1 : ℝ)) (v + c)
            ≤ ∫ v, E_K.indicator (fun _ => (1 : ℝ)) (v + c) :=
              setIntegral_le_integral hI (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          _ = ∫ v, E_K.indicator (fun _ => (1 : ℝ)) v := integral_add_right_eq_self _ c
          _ = (volume E_K).toReal := by rw [integral_indicator_const _ hEK_meas]; simp [Measure.real]
      have hg_bd : ∫ v in Icc (-M) M, |g_K (v + c₁) - g_K (v + c₂)| < ε * M / (2 * C_w) := by
        have h1 : ∫ v in Icc (-M) M, |g_K (v + c₁) - g_K (v + c₂)| ≤
            ∫ v, |g_K (v + c₁) - g_K (v + c₂)| :=
          setIntegral_le_integral (hg1.sub hg2).abs (Eventually.of_forall fun _ => abs_nonneg _)
        have h2 : ∫ v, |g_K (v + c₁) - g_K (v + c₂)| =
            ∫ v, |g_K (v + (β - β₀) * (u + (i : ℝ) * h)) - g_K v| := by
          have := integral_add_right_eq_self (μ := volume) (fun v => |g_K (v + (β - β₀) * (u + (i : ℝ) * h)) - g_K v|) c₂
          rw [← this]
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          have harg : v + c₁ = v + c₂ + (β - β₀) * (u + (i : ℝ) * h) := by dsimp [c₁, c₂]; ring
          dsimp only; rw [harg]
        have h3 := hδ₀ (x := (β - β₀) * (u + (i : ℝ) * h)) (by rw [Real.dist_eq, sub_zero]; exact hβ_sh i hi u hu)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h3
        have h3' : ∫ v, |g_K (v + (β - β₀) * (u + (i : ℝ) * h)) - g_K v| =
            ∫ v, |g_K ((β - β₀) * (u + (i : ℝ) * h) + v) - g_K v| := by
          congr 1; funext v; rw [add_comm]
        linarith
      have he1 : IntegrableOn (fun v => E_K.indicator (fun _ => (1 : ℝ)) (v + c₁)) (Icc (-M) M) volume :=
        (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
          (((measurable_const.indicator hEK_meas).comp (measurable_id.add measurable_const)).aestronglyMeasurable)
          (Eventually.of_forall fun v => by by_cases hv : v + c₁ ∈ E_K <;> simp [hv])
      have he2 : IntegrableOn (fun v => E_K.indicator (fun _ => (1 : ℝ)) (v + c₂)) (Icc (-M) M) volume :=
        (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
          (((measurable_const.indicator hEK_meas).comp (measurable_id.add measurable_const)).aestronglyMeasurable)
          (Eventually.of_forall fun v => by by_cases hv : v + c₂ ∈ E_K <;> simp [hv])
      have hcongr : ∫ v in Icc (-M) M, (|g_K ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
            g_K ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))| +
           E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) +
           E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))) =
          ∫ v in Icc (-M) M, (|g_K (v + c₁) - g_K (v + c₂)| +
            E_K.indicator (fun _ => (1 : ℝ)) (v + c₁) +
            E_K.indicator (fun _ => (1 : ℝ)) (v + c₂)) :=
        setIntegral_congr_fun measurableSet_Icc fun v _ => by rw [(hrew v).1, (hrew v).2]
      have hgab : IntegrableOn (fun v => |g_K (v + c₁) - g_K (v + c₂)|) (Icc (-M) M) volume :=
        (hg1.sub hg2).abs.integrableOn
      have hgab1 : IntegrableOn (fun v => |g_K (v + c₁) - g_K (v + c₂)| +
          E_K.indicator (fun _ => (1 : ℝ)) (v + c₁)) (Icc (-M) M) volume := hgab.add he1
      rw [hcongr, integral_add hgab1 he2, integral_add hgab he1]
      have h1 := he_bd c₁
      have h2 := he_bd c₂
      have h3 : (volume E_K).toReal < ε * M / (4 * C_w) := hK_vol
      have hsum_eq : ε * M / (2 * C_w) + ε * M / (4 * C_w) + ε * M / (4 * C_w) = ε * M / C_w := by
        field_simp [hCw_pos.ne']; ring
      linarith
    have hti_rew : ∀ i j : ℕ, IntegrableOn
        (fun v => max 1 |binomDiffWeight m i * binomDiffWeight m j| *
          (|g_K ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
            g_K ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))| +
           E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) +
           E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))))
        (Icc (-M) M) volume := fun i j =>
      ((hterm_int i j).const_mul (max 1 |binomDiffWeight m i * binomDiffWeight m j|)).congr
        (Eventually.of_forall fun v => by simp only [add_assoc])
    calc abs ((∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β u v|) -
          (∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β₀ u v|))
        = abs (∫ v in Icc (-M) M, (min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β u v| -
            min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β₀ u v|)) := by
          rw [← integral_sub (hInt_beta β) (hInt_beta β₀)]
      _ ≤ ∫ v in Icc (-M) M, abs (min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β u v| -
            min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β₀ u v|) := abs_integral_le_integral_abs
      _ ≤ ∫ v in Icc (-M) M, ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
            max 1 |binomDiffWeight m i * binomDiffWeight m j| *
              (|g_K ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
                g_K ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))| +
               E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) +
               E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))) :=
          setIntegral_mono_on ((hInt_beta β).sub (hInt_beta β₀)).abs
            (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hti_rew i j)
            measurableSet_Icc (hpt u hu)
      _ = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
            max 1 |binomDiffWeight m i * binomDiffWeight m j| *
              ∫ v in Icc (-M) M, (|g_K ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) -
                g_K ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))| +
               E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β * (u + (i : ℝ) * h)) +
               E_K.indicator (fun _ => (1 : ℝ)) ((v + (j : ℝ) * h) + β₀ * (u + (i : ℝ) * h))) := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hti_rew i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hti_rew i j]
          refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      _ < ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
            max 1 |binomDiffWeight m i * binomDiffWeight m j| * (ε * M / C_w) := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
            fun i hi => Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
              fun j hj => mul_lt_mul_of_pos_left (hterm_bd i hi j hj) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      _ = ε * M := by simp_rw [← Finset.sum_mul]; dsimp [C_w]; field_simp
  have houter_int : ∀ β' : ℝ, IntegrableOn
      (fun u => ∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β' u v|) (Icc (-M) M) volume := fun β' => by
    have h2 : Measurable (fun p : ℝ × ℝ => min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β' p.1 p.2|) :=
      measurable_const.min (continuous_abs.measurable.comp (measurable_gridDiff_uv γ m h P Q β'))
    refine (integrableOn_const (C := 2 * M) measure_Icc_lt_top.ne).mono'
      (h2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => le_min zero_le_one (abs_nonneg _))]
        have hvol : (volume (Icc (-M) M)).toReal = 2 * M := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
        calc _ ≤ ∫ _v in Icc (-M) M, (1 : ℝ) :=
              setIntegral_mono ((integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
                ((by simpa only [Function.comp_def, id_eq] using h2.comp (measurable_const (a := u) |>.prodMk measurable_id) :
                  Measurable (fun v => min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β' u v|)).aestronglyMeasurable)
                (Eventually.of_forall fun v => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _))
                (integrableOn_const measure_Icc_lt_top.ne) fun _ => min_le_left _ _
          _ = 2 * M := by rw [setIntegral_const, Measure.real_def, hvol, smul_eq_mul, mul_one])
  unfold pairDiscrepancyTerm
  have hvol : (volume (Icc (-M) M)).toReal = 2 * M := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * M ^ 2))]
  calc (1 / (4 * M ^ 2)) * abs ((∫ u in Icc (-M) M, ∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β u v|) -
          (∫ u in Icc (-M) M, ∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β₀ u v|))
      = (1 / (4 * M ^ 2)) * abs (∫ u in Icc (-M) M,
          ((∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β u v|) -
           (∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β₀ u v|))) := by
        rw [← integral_sub (houter_int β) (houter_int β₀)]
    _ ≤ (1 / (4 * M ^ 2)) * ∫ u in Icc (-M) M,
          abs ((∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β u v|) -
           (∫ v in Icc (-M) M, min (1 : ℝ) |gridDiffDiscrepancy γ m h P Q β₀ u v|)) :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
    _ ≤ (1 / (4 * M ^ 2)) * ∫ _u in Icc (-M) M, (ε * M) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on ((houter_int β).sub (houter_int β₀)).abs
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun u hu => (hinner_bd u hu).le) (by positivity)
    _ = ε / 2 := by rw [setIntegral_const, Measure.real_def, hvol, smul_eq_mul]; field_simp; ring
    _ < ε := half_lt_self hε

/-- **Continuity of `β ↦ D(P, Q, β)` (`R26` L212).** -/
theorem continuous_pairDiscrepancy_beta (γ : ℝ) (m : ℕ) (P Q : CrossingCode) :
    Continuous (fun β : ℝ => pairDiscrepancy γ m P Q β) := by
  unfold pairDiscrepancy
  exact continuous_tsum
    (fun p => continuous_const.mul (continuous_pairDiscrepancyTerm_beta γ m p.1 p.2 P Q))
    summable_discrepancyWeight
    (fun p β => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (discrepancyWeight_pos p).le
        (pairDiscrepancyTerm_nonneg γ m p.1 p.2 P Q β))]
      simpa using mul_le_mul_of_nonneg_left (pairDiscrepancyTerm_le_one γ m p.1 p.2 P Q β)
        (discrepancyWeight_pos p).le)

/-! ## 2. Zero-set analysis of `D(P, Q, β)` (`R26` L217–226) -/

/-- Vanishing `D(P, Q, β) = 0` forces `gridDiffDiscrepancy = 0` a.e. on `ℝ × ℝ` for every
positive rational `q > 0` (`R26` L217–221). -/
lemma pairDiscrepancy_zero_implies_ae_grid_zero {γ : ℝ} {m : ℕ} {P Q : CrossingCode} {β : ℝ}
    (hD : pairDiscrepancy γ m P Q β = 0) (q : ℚ) (hq : (0 : ℝ) < (q : ℝ)) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      gridDiffDiscrepancy γ m (q : ℝ) P Q β p.1 p.2 = 0 := by
  obtain ⟨k, hk⟩ := exists_posRatAt_eq hq
  have hterm0 : ∀ N : ℕ, pairDiscrepancyTerm γ m k N P Q β = 0 := fun N => by
    have hsum := summable_pairDiscrepancy γ m P Q β
    have hnn : ∀ p : ℕ × ℕ, 0 ≤ discrepancyWeight p * pairDiscrepancyTerm γ m p.1 p.2 P Q β :=
      fun p => mul_nonneg (discrepancyWeight_pos p).le (pairDiscrepancyTerm_nonneg γ m p.1 p.2 P Q β)
    have hle : discrepancyWeight (k, N) * pairDiscrepancyTerm γ m k N P Q β ≤
        pairDiscrepancy γ m P Q β := hsum.le_tsum (k, N) fun p _ => hnn p
    have h0 : discrepancyWeight (k, N) * pairDiscrepancyTerm γ m k N P Q β = 0 :=
      le_antisymm (hle.trans_eq hD) (hnn (k, N))
    exact (mul_eq_zero.mp h0).resolve_left (discrepancyWeight_pos (k, N)).ne'
  have hN_ae : ∀ N : ℕ,
      let M : ℝ := ((N + 1 : ℕ) : ℝ)
      ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))),
        gridDiffDiscrepancy γ m (q : ℝ) P Q β p.1 p.2 = 0 := fun N => by
    intro M
    have h0 := hterm0 N
    unfold pairDiscrepancyTerm at h0
    have hMpos : 0 < M := by positivity
    have hint0 : ∫ u in Icc (-M) M, ∫ v in Icc (-M) M,
        min (1 : ℝ) |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β u v| = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by positivity)
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        min (1 : ℝ) |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β p.1 p.2|) :=
      measurable_const.min (continuous_abs.measurable.comp (measurable_gridDiff_uv γ m (posRatAt k : ℝ) P Q β))
    have hInt : Integrable (fun p : ℝ × ℝ => min (1 : ℝ) |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β p.1 p.2|)
        ((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))) := by
      have : IsFiniteMeasure (volume.restrict (Icc (-M) M)) := ⟨by simp⟩
      refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _
    have hprod0 : ∫ p : ℝ × ℝ, min (1 : ℝ) |gridDiffDiscrepancy γ m (posRatAt k : ℝ) P Q β p.1 p.2|
        ∂((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))) = 0 := by
      rw [integral_prod _ hInt]; exact hint0
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => le_min zero_le_one (abs_nonneg _)) hInt).mp hprod0
    refine hae0.mono fun p hp => ?_
    dsimp only [Pi.zero_apply] at hp
    rw [hk] at hp
    have habs0 : |gridDiffDiscrepancy γ m (q : ℝ) P Q β p.1 p.2| = 0 := by
      rcases min_cases (1 : ℝ) |gridDiffDiscrepancy γ m (q : ℝ) P Q β p.1 p.2| with ⟨h1, _⟩ | ⟨h1, _⟩
      · exfalso; linarith
      · linarith
    exact abs_eq_zero.mp habs0
  have hnull : (volume.prod volume) { p : ℝ × ℝ | gridDiffDiscrepancy γ m (q : ℝ) P Q β p.1 p.2 ≠ 0 } = 0 := by
    have hcov : { p : ℝ × ℝ | gridDiffDiscrepancy γ m (q : ℝ) P Q β p.1 p.2 ≠ 0 } ⊆
        ⋃ N : ℕ, (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) ×ˢ
            Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) ∩
          { p : ℝ × ℝ | gridDiffDiscrepancy γ m (q : ℝ) P Q β p.1 p.2 ≠ 0 } := by
      intro ⟨u, v⟩ huv
      obtain ⟨N, hN⟩ := exists_nat_gt (max |u| |v|)
      refine Set.mem_iUnion.mpr ⟨N, ⟨⟨abs_le.mp ?_, abs_le.mp ?_⟩, huv⟩⟩
      · exact (le_max_left _ _).trans (hN.le.trans (by push_cast; linarith))
      · exact (le_max_right _ _).trans (hN.le.trans (by push_cast; linarith))
    refine measure_mono_null hcov (measure_iUnion_null fun N => ?_)
    have h1 := ae_iff.mp (hN_ae N)
    rw [Measure.prod_restrict, Measure.restrict_apply'] at h1
    · simpa [Set.inter_comm] using h1
    · exact measurableSet_Icc.prod measurableSet_Icc
  exact ae_iff.mpr hnull

/-- **`R26` L222–226:** If `β ≠ 1` and `Q` is a `BorelGoodCurve` crossing, then
`0 < pairDiscrepancy γ m P Q.encode β` for every `m ≥ 1` and every `P : CrossingCode`. -/
theorem pairDiscrepancy_pos_of_ne_one {γ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hR23 : RegularProfilesProp) {P : CrossingCode} {Q : LabeledCrossing γ}
    (hgoodQ : BorelGoodCurve (diagFrameMat Q.label.multiplier) Q.label.scale Q.label.schedule Q.point Q.Y)
    {β : ℝ} (hβ : β ≠ 1) :
    0 < pairDiscrepancy γ m P Q.encode β := by
  refine lt_of_le_of_ne (pairDiscrepancy_nonneg γ m P Q.encode β) (Ne.symm fun hD0 => ?_)
  let F_Q : ℝ → ℝ := borelProfileCode γ Q.encode
  have hFQ_meas : Measurable F_Q := measurable_borelProfileCode_apply γ (fc := fun _ => Q.encode) measurable_const measurable_id
  have hdiff_Q : ∀ q : ℚ, (0 : ℝ) < (q : ℝ) →
      ∀ᵐ t ∂(volume : Measure ℝ), iterFwdDiff (q : ℝ) (2 * m + 1) F_Q t = 0 := by
    intro q hq
    have hae := pairDiscrepancy_zero_implies_ae_grid_zero hD0 q hq
    let g_P : ℝ → ℝ := iterFwdDiff (β * (q : ℝ)) m (iterFwdDiff (q : ℝ) m (borelProfileCode γ P))
    let g_Q : ℝ → ℝ := iterFwdDiff (q : ℝ) (2 * m) F_Q
    have hae_eq : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), g_P (p.2 + β * p.1) = g_Q (p.1 + p.2) :=
      hae.mono fun p hp => by
        rw [gridDiffDiscrepancy_eq_iterFwdDiff] at hp
        exact sub_eq_zero.mp hp
    -- Change of variables `(x, y) ↦ (u, v) = ((x - y)/(β - 1), (β y - x)/(β - 1))`
    -- via two elementary shears (Fubini + `add_right`/`mul_left` quasi-measure-preservation!)
    have hae_step1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), g_P ((β - 1) * p.1 + p.2) = g_Q p.2 := by
      have h1 := Measure.ae_ae_of_ae_prod hae_eq
      have h2 : ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ), g_P ((β - 1) * u + y) = g_Q y :=
        h1.mono fun u hu => by
          have hsh := (measurePreserving_add_right volume (-u)).quasiMeasurePreserving.ae hu
          exact hsh.mono fun y hy => by
            have h1' : (y + -u) + β * u = (β - 1) * u + y := by ring
            have h2' : u + (y + -u) = y := by ring
            rwa [h1', h2'] at hy
      have hmeas_eq : MeasurableSet { p : ℝ × ℝ | g_P ((β - 1) * p.1 + p.2) = g_Q p.2 } := by
        have hiter_m : ∀ (step : ℝ) (n : ℕ) {f : ℝ → ℝ}, Measurable f → Measurable (iterFwdDiff step n f) := by
          intro step n; induction n with
          | zero => intro f hf; exact hf
          | succ n ih =>
              intro f hf
              exact (ih hf |>.comp (measurable_id.add measurable_const)).sub (ih hf)
        have hgP_m : Measurable g_P := hiter_m _ _ (hiter_m _ _
          (measurable_borelProfileCode_apply γ (fc := fun _ => P) measurable_const measurable_id))
        have hgQ_m : Measurable g_Q := hiter_m _ _ hFQ_meas
        exact measurableSet_eq_fun (hgP_m.comp ((measurable_const.mul measurable_fst).add measurable_snd))
          (hgQ_m.comp measurable_snd)
      exact Measure.ae_prod_iff_ae_ae hmeas_eq |>.mpr h2
    have hae_xy : ∀ᵐ xy : ℝ × ℝ ∂(volume.prod volume), g_P xy.1 = g_Q xy.2 := by
      have hswap1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), g_P ((β - 1) * p.2 + p.1) = g_Q p.1 :=
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hae_step1
      have h1 := Measure.ae_ae_of_ae_prod hswap1
      have h2 : ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ), g_P x = g_Q y :=
        h1.mono fun y hy => by
          have hmul_ae : ∀ᵐ z ∂(volume : Measure ℝ), g_P ((β - 1) * ((β - 1)⁻¹ * z) + y) = g_Q y := by
            dsimp only at hy
            rw [ae_iff] at hy ⊢
            have hpre : { z : ℝ | ¬ g_P ((β - 1) * ((β - 1)⁻¹ * z) + y) = g_Q y } =
                (fun z : ℝ => (β - 1)⁻¹ * z) ⁻¹' { z : ℝ | ¬ g_P ((β - 1) * z + y) = g_Q y } := rfl
            rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero (sub_ne_zero.mpr hβ)), hy, mul_zero]
          have hsh := (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae hmul_ae
          exact hsh.mono fun x hx => by
            have hx' : (β - 1) * ((β - 1)⁻¹ * (x + -y)) + y = x := by
              field_simp [sub_ne_zero.mpr hβ]; ring
            rwa [hx'] at hx
      have hmeas_eq : MeasurableSet { xy : ℝ × ℝ | g_P xy.2 = g_Q xy.1 } := by
        have hiter_m : ∀ (step : ℝ) (n : ℕ) {f : ℝ → ℝ}, Measurable f → Measurable (iterFwdDiff step n f) := by
          intro step n; induction n with
          | zero => intro f hf; exact hf
          | succ n ih =>
              intro f hf
              exact (ih hf |>.comp (measurable_id.add measurable_const)).sub (ih hf)
        have hgP_m : Measurable g_P := hiter_m _ _ (hiter_m _ _
          (measurable_borelProfileCode_apply γ (fc := fun _ => P) measurable_const measurable_id))
        have hgQ_m : Measurable g_Q := hiter_m _ _ hFQ_meas
        exact measurableSet_eq_fun (hgP_m.comp measurable_snd) (hgQ_m.comp measurable_fst)
      have hae_yx : ∀ᵐ yx : ℝ × ℝ ∂(volume.prod volume), g_P yx.2 = g_Q yx.1 :=
        (Measure.ae_prod_iff_ae_ae hmeas_eq).mpr h2
      exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hae_yx
    obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hae_xy).exists
    have hx₀' : ∀ᵐ y ∂(volume : Measure ℝ), g_Q y = g_P x₀ := hx₀.mono fun y hy => hy.symm
    have hshift : ∀ᵐ t ∂(volume : Measure ℝ), g_Q (t + (q : ℝ)) = g_P x₀ :=
      (measurePreserving_add_right volume (q : ℝ)).quasiMeasurePreserving.ae hx₀'
    refine (hx₀'.and hshift).mono fun t ⟨h1, h2⟩ => ?_
    change g_Q (t + (q : ℝ)) - g_Q t = 0
    rw [h1, h2, sub_self]
  obtain ⟨P₀, _, hP₀⟩ := ae_eq_poly_of_iterFwdDiff_rat_ae_zero (d := 2 * m + 1) (by omega) hFQ_meas hdiff_Q
  have hBdet : (diagFrameMat Q.label.multiplier).det ≠ 0 := by
    rw [diagFrameMat_det]; exact Q.label.multiplier_ne_zero
  have hnot := profile_not_ae_eq_poly hR23 Q.label.scale_pos hBdet hgoodQ (show (0 : ℝ) < 1 by norm_num) P₀
  apply hnot
  filter_upwards [ae_restrict_of_ae hP₀] with t ht
  simpa [F_Q, borelProfileCode_encode] using ht

/-- **`R26` L222, L235:** If `D(P, Q, 1) = 0` and `m ≥ 1`, then `F_P - F_Q` agrees a.e. with
a polynomial `P_0` of degree `< 2 * m`. -/
theorem exists_poly_of_pairDiscrepancy_one_zero {γ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {P Q : CrossingCode} (hD : pairDiscrepancy γ m P Q 1 = 0) :
    ∃ P₀ : Polynomial ℝ, P₀.natDegree < 2 * m ∧
      ∀ᵐ t ∂(volume : Measure ℝ), borelProfileCode γ P t - borelProfileCode γ Q t = P₀.eval t := by
  let f : ℝ → ℝ := fun t => borelProfileCode γ P t - borelProfileCode γ Q t
  have hf_meas : Measurable f :=
    (measurable_borelProfileCode_apply γ (fc := fun _ => P) measurable_const measurable_id).sub
      (measurable_borelProfileCode_apply γ (fc := fun _ => Q) measurable_const measurable_id)
  refine ae_eq_poly_of_iterFwdDiff_rat_ae_zero (d := 2 * m) (by omega) hf_meas fun q hq => ?_
  have hae := pairDiscrepancy_zero_implies_ae_grid_zero hD q hq
  have hae_diff : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), iterFwdDiff (q : ℝ) (2 * m) f (p.1 + p.2) = 0 := by
    refine hae.mono fun p hp => ?_
    rw [gridDiffDiscrepancy_eq_iterFwdDiff] at hp
    have hlin : iterFwdDiff (q : ℝ) (2 * m) f (p.1 + p.2) =
        iterFwdDiff (q : ℝ) (2 * m) (borelProfileCode γ P) (p.1 + p.2) -
        iterFwdDiff (q : ℝ) (2 * m) (borelProfileCode γ Q) (p.1 + p.2) := by
      rw [iterFwdDiff_eq_sum_binom, iterFwdDiff_eq_sum_binom, iterFwdDiff_eq_sum_binom, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; dsimp [f]; ring
    have hP2m : iterFwdDiff (1 * (q : ℝ)) m (iterFwdDiff (q : ℝ) m (borelProfileCode γ P)) (p.2 + 1 * p.1) =
        iterFwdDiff (q : ℝ) (2 * m) (borelProfileCode γ P) (p.1 + p.2) := by
      rw [one_mul, one_mul, add_comm p.2 p.1, two_mul, iterFwdDiff_add]
    rw [hlin, ← hP2m]; exact hp
  obtain ⟨u₀, hu₀⟩ := (Measure.ae_ae_of_ae_prod hae_diff).exists
  have htr := (measurePreserving_add_left volume (-u₀)).quasiMeasurePreserving.ae hu₀
  refine htr.mono fun t ht => ?_
  simpa [add_neg_cancel_left] using ht

end SmallParameterStandardMap.R27.Step7
