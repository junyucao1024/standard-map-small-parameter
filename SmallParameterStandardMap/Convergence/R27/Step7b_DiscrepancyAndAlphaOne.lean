module

public import SmallParameterStandardMap.Convergence.R27.Step7b1b_DiscrepancyContAndZeros

@[expose] public section

/-!
# R27 Step 7b (`R26` Forcing `α = 1` a.s., `D(X, Z, 1) = 0` a.s., & Analytic Match Germ)

Completes the final two stages of `R26` (`R26` L226–237):
1. `compactDiscrepancyInf`: measurable lower bound `b_l(P, Q) > 0` on `K_l = {|β| ≤ l, |β - 1| ≥ 1/l}`.
2. `prob_alpha_ne_one_eq_zero_and_discrepancy_one_ae_zero`: from `𝔼 D(P_i, Q_i, α_i) → 0` with
   fixed marginals `law(P_i, Q_i) = π_PQ` and `law(α_i) = ν_α`, proves `α = 1` a.s. and
   `D(P, Q, 1) = 0` for `π_PQ`-a.e. `(P, Q)` (requiring NO independence of `α_i` from `(P_i, Q_i)`).
3. `exists_simultaneous_analytic_match_of_discrepancy_zero`: upgrades `D(X, Z, 1) = 0` on
   `BorelGoodCurve` crossings `(X, Z)` into the exact real-analytic physical-determinant-1
   matching matrix germ `L(t)` required by `CrossingMatchLaw.analytic_match`.
-/

namespace SmallParameterStandardMap.R27.Step7

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step6

/-! ## 1. Compact infimum `b_l(P, Q)` and forcing `α = 1`, `D(P, Q, 1) = 0` a.s. (`R26` L226–236) -/

/-- Compact parameter set `K_l = { β : ℝ | |β| ≤ l ∧ 1/l ≤ |β - 1| }` (`R26` L228). -/
def compactParamSet (l : ℕ) : Set ℝ :=
  { β : ℝ | |β| ≤ (l : ℝ) ∧ (1 : ℝ) / (l : ℝ) ≤ |β - 1| }

lemma isCompact_compactParamSet (l : ℕ) : IsCompact (compactParamSet l) := by
  have hsub : compactParamSet l ⊆ Icc (-(l : ℝ)) (l : ℝ) := fun β hβ => abs_le.mp hβ.1
  have hclosed : IsClosed (compactParamSet l) :=
    (isClosed_le continuous_abs continuous_const).inter
      (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

lemma measurableSet_compactParamSet (l : ℕ) : MeasurableSet (compactParamSet l) :=
  (isCompact_compactParamSet l).isClosed.measurableSet

/-- Measurable infimum `b_l(P, Q) = inf_{q ∈ K_l ∩ ℚ} D(P, Q, q)` in `ℝ≥0∞` (`R26` L230). -/
noncomputable def compactDiscrepancyInf (γ : ℝ) (m l : ℕ) (P Q : CrossingCode) : ℝ≥0∞ :=
  ⨅ q : { q : ℚ // (q : ℝ) ∈ compactParamSet l },
    ENNReal.ofReal (pairDiscrepancy γ m P Q (q.1 : ℝ))

lemma measurable_compactDiscrepancyInf (γ : ℝ) (m l : ℕ) :
    Measurable (fun pq : CrossingCode × CrossingCode => compactDiscrepancyInf γ m l pq.1 pq.2) := by
  unfold compactDiscrepancyInf
  refine Measurable.iInf fun q => ENNReal.measurable_ofReal.comp ?_
  have h1 := (measurable_pairDiscrepancy γ m).comp (measurable_id.prodMk (measurable_const (a := (q.1 : ℝ))))
  simpa only [Function.comp_def, id_eq] using h1

lemma compactDiscrepancyInf_le_of_mem {γ : ℝ} {m l : ℕ} (hl : 2 ≤ l)
    (P Q : CrossingCode) {β : ℝ} (hβ : β ∈ compactParamSet l) :
    compactDiscrepancyInf γ m l P Q ≤ ENNReal.ofReal (pairDiscrepancy γ m P Q β) := by
  -- Every `β ∈ K_l = [-l, 1 - 1/l] ∪ [1 + 1/l, l]` is a limit of rationals in `K_l`.
  have hlpos : (0 : ℝ) < (l : ℝ) := by positivity
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h1l_le : (1 : ℝ) / (l : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hlpos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hex_seq : ∃ q : ℕ → ℚ, (∀ n, (q n : ℝ) ∈ compactParamSet l) ∧
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 β) := by
    have hsplit : β ∈ Icc (-(l : ℝ)) (1 - 1 / (l : ℝ)) ∨ β ∈ Icc (1 + 1 / (l : ℝ)) (l : ℝ) := by
      have h1 := abs_le.mp hβ.1
      rcases le_abs.mp hβ.2 with h2 | h2
      · exact Or.inr ⟨by linarith, h1.2⟩
      · exact Or.inl ⟨h1.1, by linarith⟩
    have hIcc_rat : ∀ (a b : ℝ), a < b → β ∈ Icc a b →
        ∃ q : ℕ → ℚ, (∀ n, (q n : ℝ) ∈ Icc a b) ∧ Tendsto (fun n => (q n : ℝ)) atTop (𝓝 β) := by
      intro a b hab hmem
      have hpick : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc a b ∧ |(q : ℝ) - β| < 1 / ((n : ℝ) + 1) := by
        intro n
        have hε : (0 : ℝ) < min (1 / ((n : ℝ) + 1)) ((b - a) / 2) := lt_min (by positivity) (by linarith)
        by_cases hmid : β ≤ (a + b) / 2
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show β < β + min (1 / ((n : ℝ) + 1)) ((b - a) / 2) by linarith)
          refine ⟨q, ⟨hmem.1.trans hq1.le, hq2.le.trans (by linarith [min_le_right (1 / ((n : ℝ) + 1)) ((b - a) / 2)])⟩, ?_⟩
          rw [abs_of_pos (sub_pos.mpr hq1)]
          linarith [min_le_left (1 / ((n : ℝ) + 1)) ((b - a) / 2)]
        · push Not at hmid
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show β - min (1 / ((n : ℝ) + 1)) ((b - a) / 2) < β by linarith)
          refine ⟨q, ⟨(by linarith [min_le_right (1 / ((n : ℝ) + 1)) ((b - a) / 2)] : a ≤ _).trans hq1.le, hq2.le.trans hmem.2⟩, ?_⟩
          rw [abs_of_neg (sub_neg.mpr hq2)]
          linarith [min_le_left (1 / ((n : ℝ) + 1)) ((b - a) / 2)]
      choose q hq_mem hq_dist using hpick
      refine ⟨q, hq_mem, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [Real.dist_eq]
      refine (hq_dist n).trans ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
    have h1l_pos : (0 : ℝ) < 1 / (l : ℝ) := by positivity
    rcases hsplit with hL | hR
    · obtain ⟨q, hqm, hqt⟩ := hIcc_rat (-(l : ℝ)) (1 - 1 / (l : ℝ)) (by linarith) hL
      refine ⟨q, fun n => ?_, hqt⟩
      have hq1 := (hqm n).1
      have hq2 := (hqm n).2
      refine ⟨abs_le.mpr ⟨hq1, by linarith⟩, ?_⟩
      rw [abs_of_nonpos (by linarith)]; linarith
    · obtain ⟨q, hqm, hqt⟩ := hIcc_rat (1 + 1 / (l : ℝ)) (l : ℝ) (by linarith) hR
      refine ⟨q, fun n => ?_, hqt⟩
      have hq1 := (hqm n).1
      have hq2 := (hqm n).2
      refine ⟨abs_le.mpr ⟨by linarith, hq2⟩, ?_⟩
      rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨q, hq_mem, hq_tend⟩ := hex_seq
  have ht : Tendsto (fun n => ENNReal.ofReal (pairDiscrepancy γ m P Q (q n : ℝ))) atTop
      (𝓝 (ENNReal.ofReal (pairDiscrepancy γ m P Q β))) :=
    (ENNReal.continuous_ofReal.comp (continuous_pairDiscrepancy_beta γ m P Q)).continuousAt.tendsto.comp hq_tend
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  exact iInf_le (fun r : { r : ℚ // (r : ℝ) ∈ compactParamSet l } =>
    ENNReal.ofReal (pairDiscrepancy γ m P Q (r.1 : ℝ))) ⟨q n, hq_mem n⟩

lemma compactDiscrepancyInf_pos_of_pos_ne_one {γ : ℝ} {m l : ℕ} (hl : 2 ≤ l)
    {P Q : CrossingCode} (hpos : ∀ β : ℝ, β ≠ 1 → 0 < pairDiscrepancy γ m P Q β) :
    0 < compactDiscrepancyInf γ m l P Q := by
  have hne : (compactParamSet l).Nonempty := ⟨0, by
    have hlpos : (0 : ℝ) < (l : ℝ) := by positivity
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    refine ⟨by simp, ?_⟩
    simp only [zero_sub, abs_neg, abs_one]
    exact (div_le_one hlpos).mpr (by linarith)⟩
  obtain ⟨β₀, hβ₀_mem, hβ₀_min⟩ := (isCompact_compactParamSet l).exists_isMinOn hne
    (continuous_pairDiscrepancy_beta γ m P Q).continuousOn
  have hβ₀_ne : β₀ ≠ 1 := fun h1 => by
    have h2 := hβ₀_mem.2; rw [h1, sub_self, abs_zero] at h2
    have : (0 : ℝ) < 1 / (l : ℝ) := by positivity
    linarith
  have hm0 : 0 < pairDiscrepancy γ m P Q β₀ := hpos β₀ hβ₀_ne
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hm0) ?_
  exact le_iInf fun q => ENNReal.ofReal_le_ofReal (hβ₀_min q.2)

/-- **`R26` L226–236:** From `𝔼 D(P_i, Q_i, α_i) → 0` with fixed marginals
`law(P_i, Q_i) = π_PQ` and `law(α_i) = ν_α`, deduces `α = 1` a.s. and `D(P, Q, 1) = 0`
for `π_PQ`-a.e. `(P, Q)` (without requiring independence of `α_i` from `(P_i, Q_i)`). -/
theorem prob_alpha_ne_one_eq_zero_and_discrepancy_one_ae_zero
    {γ : ℝ} {m : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (P Q : ∀ i, Ω i → CrossingCode) (α : ∀ i, Ω i → ℝ)
    (hP : ∀ i, Measurable (P i)) (hQ : ∀ i, Measurable (Q i)) (hα : ∀ i, Measurable (α i))
    (π_PQ : Measure (CrossingCode × CrossingCode)) [IsProbabilityMeasure π_PQ]
    (ν_α : Measure ℝ) [IsProbabilityMeasure ν_α]
    (hPQ_law : ∀ i, (μ i).map (fun ω => (P i ω, Q i ω)) = π_PQ)
    (hα_law : ∀ i, (μ i).map (α i) = ν_α)
    (hpos_ne_one : ∀ᵐ pq ∂π_PQ, ∀ β : ℝ, β ≠ 1 → 0 < pairDiscrepancy γ m pq.1 pq.2 β)
    (hD_tend : Tendsto (fun i => ∫ ω, pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) ∂(μ i)) l (𝓝 0)) :
    ν_α { β : ℝ | β ≠ 1 } = 0 ∧
    ∀ᵐ pq ∂π_PQ, pairDiscrepancy γ m pq.1 pq.2 1 = 0 := by
  -- Step 1: Show `ν_α (compactParamSet k) = 0` for every `k ≥ 2`
  have hKl_zero : ∀ k : ℕ, 2 ≤ k → ν_α (compactParamSet k) = 0 := by
    intro k hk
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        (ν_α (compactParamSet k)).toReal ≤
          (π_PQ { pq | compactDiscrepancyInf γ m k pq.1 pq.2 ≤ ENNReal.ofReal ε }).toReal := by
      intro ε hε
      have hbound : ∀ i : ι, (ν_α (compactParamSet k)).toReal ≤
          (π_PQ { pq | compactDiscrepancyInf γ m k pq.1 pq.2 ≤ ENNReal.ofReal ε }).toReal +
          ε⁻¹ * ∫ ω, pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) ∂(μ i) := by
        intro i
        let A_i : Set (Ω i) := { ω | α i ω ∈ compactParamSet k }
        let B_i : Set (Ω i) := { ω | compactDiscrepancyInf γ m k (P i ω) (Q i ω) ≤ ENNReal.ofReal ε }
        let C_i : Set (Ω i) := { ω | ε ≤ pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) }
        have hsub : A_i ⊆ B_i ∪ C_i := fun ω hω => by
          by_cases hB : ω ∈ B_i
          · exact Or.inl hB
          · right
            have hlt : ENNReal.ofReal ε < compactDiscrepancyInf γ m k (P i ω) (Q i ω) := lt_of_not_ge hB
            have hle := compactDiscrepancyInf_le_of_mem (γ := γ) (m := m) hk (P i ω) (Q i ω) hω
            have hlt2 : ENNReal.ofReal ε < ENNReal.ofReal (pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω)) :=
              hlt.trans_le hle
            have hposD : 0 < pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) :=
              ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hε).trans hlt2)
            exact ((ENNReal.ofReal_lt_ofReal_iff hposD).mp hlt2).le
        have hA_eq : μ i A_i = ν_α (compactParamSet k) := by
          rw [← hα_law i, Measure.map_apply (hα i) (measurableSet_compactParamSet k)]; rfl
        have hB_meas_PQ : MeasurableSet { pq : CrossingCode × CrossingCode |
            compactDiscrepancyInf γ m k pq.1 pq.2 ≤ ENNReal.ofReal ε } :=
          measurableSet_le (measurable_compactDiscrepancyInf γ m k) measurable_const
        have hB_eq : μ i B_i = π_PQ { pq | compactDiscrepancyInf γ m k pq.1 pq.2 ≤ ENNReal.ofReal ε } := by
          rw [← hPQ_law i, Measure.map_apply ((hP i).prodMk (hQ i)) hB_meas_PQ]; rfl
        have hC_meas : MeasurableSet C_i := by
          have hDm : Measurable (fun ω => pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω)) := by
            have h1 := (measurable_pairDiscrepancy γ m).comp (((hP i).prodMk (hQ i)).prodMk (hα i))
            simpa only [Function.comp_def] using h1
          exact measurableSet_le measurable_const hDm
        have hIntD : Integrable (fun ω => pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω)) (μ i) := by
          have hDm : Measurable (fun ω => pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω)) := by
            have h1 := (measurable_pairDiscrepancy γ m).comp (((hP i).prodMk (hQ i)).prodMk (hα i))
            simpa only [Function.comp_def] using h1
          refine (integrable_const (1 : ℝ)).mono' hDm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (pairDiscrepancy_nonneg _ _ _ _ _)]
          exact pairDiscrepancy_le_one _ _ _ _ _
        have hMarkov : (μ i C_i).toReal ≤ ε⁻¹ * ∫ ω, pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) ∂(μ i) := by
          have h1 : ε * (μ i C_i).toReal ≤ ∫ ω, pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) ∂(μ i) := by
            have hpt : ∀ ω, C_i.indicator (fun _ => ε) ω ≤ pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) := fun ω => by
              by_cases hω : ω ∈ C_i
              · simp only [Set.indicator_of_mem hω]; exact hω
              · simp only [Set.indicator_of_notMem hω]; exact pairDiscrepancy_nonneg _ _ _ _ _
            have h2 := integral_mono ((integrable_const ε).indicator hC_meas) hIntD hpt
            simpa [integral_indicator_const _ hC_meas, Measure.real, mul_comm] using h2
          exact (le_inv_mul_iff₀ hε).mpr h1
        have hle_m : (μ i A_i).toReal ≤ (μ i B_i).toReal + (μ i C_i).toReal := by
          calc (μ i A_i).toReal ≤ (μ i (B_i ∪ C_i)).toReal :=
                ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
            _ ≤ (μ i B_i + μ i C_i).toReal :=
                ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
                  (measure_union_le B_i C_i)
            _ = (μ i B_i).toReal + (μ i C_i).toReal :=
                ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
        rw [hA_eq, hB_eq] at hle_m
        linarith
      have ht : Tendsto (fun i => (π_PQ { pq | compactDiscrepancyInf γ m k pq.1 pq.2 ≤ ENNReal.ofReal ε }).toReal +
          ε⁻¹ * ∫ ω, pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) ∂(μ i)) l
          (𝓝 (π_PQ { pq | compactDiscrepancyInf γ m k pq.1 pq.2 ≤ ENNReal.ofReal ε }).toReal) := by
        simpa using tendsto_const_nhds.add (hD_tend.const_mul ε⁻¹)
      exact ge_of_tendsto ht (Eventually.of_forall hbound)
    have htail0 : Tendsto (fun n : ℕ =>
        (π_PQ { pq | compactDiscrepancyInf γ m k pq.1 pq.2 ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) }).toReal)
        atTop (𝓝 0) := by
      let S : ℕ → Set (CrossingCode × CrossingCode) := fun n =>
        { pq | compactDiscrepancyInf γ m k pq.1 pq.2 ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) }
      have hS_m : ∀ n, MeasurableSet (S n) := fun n =>
        measurableSet_le (measurable_compactDiscrepancyInf γ m k) measurable_const
      have hanti : Antitone S := fun a b hab pq hpq =>
        hpq.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hab 1)))
      have hinter_null : π_PQ (⋂ n : ℕ, S n) = 0 := by
        refine measure_mono_null (t := { pq | compactDiscrepancyInf γ m k pq.1 pq.2 = 0 }) ?_ ?_
        · intro pq hpq
          simp only [Set.mem_iInter, S, Set.mem_ofPred] at hpq
          have ht0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
          exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht0 (Eventually.of_forall hpq)) zero_le
        · simpa only [ne_eq, not_not] using ae_iff.mp (hpos_ne_one.mono fun pq hpq =>
            (compactDiscrepancyInf_pos_of_pos_ne_one (γ := γ) (m := m) hk hpq).ne')
      have hlim := MeasureTheory.tendsto_measure_iInter_atTop (μ := π_PQ) (fun n => (hS_m n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top π_PQ (S 0)⟩
      rw [hinter_null] at hlim
      simpa only [Function.comp_def, S, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    have h0 : (ν_α (compactParamSet k)).toReal ≤ 0 :=
      ge_of_tendsto htail0 (Eventually.of_forall fun n => hle_eps (1 / ((n : ℝ) + 1)) (by positivity))
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h0 ENNReal.toReal_nonneg) |>.resolve_right
      (measure_ne_top _ _)
  have hne1_zero : ν_α { β : ℝ | β ≠ 1 } = 0 := by
    have hcov : { β : ℝ | β ≠ 1 } ⊆ ⋃ k : ℕ, compactParamSet (k + 2) := by
      intro β hβ
      have hpos : 0 < |β - 1| := abs_pos.mpr (sub_ne_zero.mpr hβ)
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt |β|
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / |β - 1|)
      refine Set.mem_iUnion.mpr ⟨max k₁ k₂, ⟨?_, ?_⟩⟩
      · exact hk₁.le.trans (by exact_mod_cast (le_max_left k₁ k₂).trans (Nat.le_add_right _ 2))
      · have hgt : 1 / |β - 1| < ((max k₁ k₂ + 2 : ℕ) : ℝ) :=
          hk₂.trans_le (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_add_right _ 2))
        have hpos_m : (0 : ℝ) < ((max k₁ k₂ + 2 : ℕ) : ℝ) := by positivity
        exact ((div_le_iff₀ hpos_m).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hpos).mp hgt).le))
    exact measure_mono_null hcov (measure_iUnion_null fun k => hKl_zero (k + 2) (by omega))
  refine ⟨hne1_zero, ?_⟩
  -- Step 2: Since `α i ω = 1` a.e., `∫ D(P_i, Q_i, α_i) = ∫ D(pq.1, pq.2, 1) dπ_PQ`, which tends to `0`!
  have hconst_int : ∀ i : ι,
      ∫ ω, pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) ∂(μ i) =
        ∫ pq, pairDiscrepancy γ m pq.1 pq.2 1 ∂π_PQ := fun i => by
    have hae1 : ∀ᵐ ω ∂(μ i), α i ω = 1 := by
      have hnull : μ i { ω | α i ω ≠ 1 } = 0 := by
        have hm : MeasurableSet { β : ℝ | β ≠ 1 } := (MeasurableSet.singleton 1).compl
        rw [← hα_law i, Measure.map_apply (hα i) hm] at hne1_zero
        exact hne1_zero
      exact ae_iff.mpr hnull
    have heq1 : ∫ ω, pairDiscrepancy γ m (P i ω) (Q i ω) (α i ω) ∂(μ i) =
        ∫ ω, pairDiscrepancy γ m (P i ω) (Q i ω) 1 ∂(μ i) :=
      integral_congr_ae (hae1.mono fun ω hω => by dsimp only; rw [hω])
    rw [heq1, ← hPQ_law i]
    have hD1_m : Measurable (fun pq : CrossingCode × CrossingCode => pairDiscrepancy γ m pq.1 pq.2 1) := by
      have h1 := (measurable_pairDiscrepancy γ m).comp (measurable_id.prodMk (measurable_const (a := (1 : ℝ))))
      simpa only [Function.comp_def, id_eq] using h1
    exact (integral_map ((hP i).prodMk (hQ i)).aemeasurable hD1_m.aestronglyMeasurable).symm
  have hint_zero : ∫ pq, pairDiscrepancy γ m pq.1 pq.2 1 ∂π_PQ = 0 := by
    have ht1 : Tendsto (fun _ : ι => ∫ pq, pairDiscrepancy γ m pq.1 pq.2 1 ∂π_PQ) l (𝓝 0) :=
      hD_tend.congr hconst_int
    exact tendsto_nhds_unique tendsto_const_nhds ht1
  have hD1_int : Integrable (fun pq : CrossingCode × CrossingCode => pairDiscrepancy γ m pq.1 pq.2 1) π_PQ := by
    have hD1_m : Measurable (fun pq : CrossingCode × CrossingCode => pairDiscrepancy γ m pq.1 pq.2 1) := by
      have h1 := (measurable_pairDiscrepancy γ m).comp (measurable_id.prodMk (measurable_const (a := (1 : ℝ))))
      simpa only [Function.comp_def, id_eq] using h1
    refine (integrable_const (1 : ℝ)).mono' hD1_m.aestronglyMeasurable (Eventually.of_forall fun pq => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pairDiscrepancy_nonneg _ _ _ _ _)]
    exact pairDiscrepancy_le_one _ _ _ _ _
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun pq => pairDiscrepancy_nonneg _ _ _ _ _) hD1_int).mp hint_zero
  exact hae0.mono fun pq hpq => hpq

/-! ## 2. Real-analytic physical-determinant-1 matching germ (`R26` L237) -/

private lemma frameComp_analyticAt_and_det {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    {Y : ℝ → ℝ × ℝ} {t₀ : ℝ} (hY0 : Y t₀ ≠ 0)
    (hY1 : AnalyticAt ℝ (fun t => (Y t).1) t₀) (hY2 : AnalyticAt ℝ (fun t => (Y t).2) t₀) :
    AnalyticAt ℝ (fun t => (frameComp B (Y t)).1) t₀ ∧
    AnalyticAt ℝ (fun t => (frameComp B (Y t)).2) t₀ ∧
    ∀ t : ℝ, Y t ≠ 0 → B.det * det2 (frameComp B (Y t)) (Y t) = 1 := by
  have hBY_ne : ∀ y : ℝ × ℝ, y ≠ 0 → matApp B y ≠ 0 := fun y hy h0 => by
    apply hy
    have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    have h1 := congrArg (matApp B⁻¹) h0
    rw [← matApp_mul_eq, Matrix.nonsing_inv_mul _ hu, matApp_one_eq] at h1
    exact Prod.ext (by simpa [matApp] using congrArg Prod.fst h1) (by simpa [matApp] using congrArg Prod.snd h1)
  have hnsq_ne : normSq2 (matApp B (Y t₀)) ≠ 0 := fun h0 => by
    apply hBY_ne (Y t₀) hY0
    unfold normSq2 at h0
    have h1 : (matApp B (Y t₀)).1 = 0 := by nlinarith [sq_nonneg (matApp B (Y t₀)).1, sq_nonneg (matApp B (Y t₀)).2, h0]
    have h2 : (matApp B (Y t₀)).2 = 0 := by nlinarith [sq_nonneg (matApp B (Y t₀)).1, sq_nonneg (matApp B (Y t₀)).2, h0]
    exact Prod.ext h1 h2
  have hBY1 : AnalyticAt ℝ (fun t => (matApp B (Y t)).1) t₀ :=
    (analyticAt_const.mul hY1).add (analyticAt_const.mul hY2)
  have hBY2 : AnalyticAt ℝ (fun t => (matApp B (Y t)).2) t₀ :=
    (analyticAt_const.mul hY1).add (analyticAt_const.mul hY2)
  have hnsq : AnalyticAt ℝ (fun t => normSq2 (matApp B (Y t))) t₀ :=
    (hBY1.pow 2).add (hBY2.pow 2)
  have heuc1 : AnalyticAt ℝ (fun t => (eucComp (matApp B (Y t))).1) t₀ := hBY2.div hnsq hnsq_ne
  have heuc2 : AnalyticAt ℝ (fun t => (eucComp (matApp B (Y t))).2) t₀ := hBY1.neg.div hnsq hnsq_ne
  refine ⟨(analyticAt_const.mul heuc1).add (analyticAt_const.mul heuc2),
    (analyticAt_const.mul heuc1).add (analyticAt_const.mul heuc2), fun t hYt => ?_⟩
  have hBYt : normSq2 (matApp B (Y t)) ≠ 0 := fun h0 => by
    apply hBY_ne (Y t) hYt
    unfold normSq2 at h0
    have h1 : (matApp B (Y t)).1 = 0 := by nlinarith [sq_nonneg (matApp B (Y t)).1, sq_nonneg (matApp B (Y t)).2, h0]
    have h2 : (matApp B (Y t)).2 = 0 := by nlinarith [sq_nonneg (matApp B (Y t)).1, sq_nonneg (matApp B (Y t)).2, h0]
    exact Prod.ext h1 h2
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hdet_mul : det2 (matApp B (frameComp B (Y t))) (matApp B (Y t)) =
      B.det * det2 (frameComp B (Y t)) (Y t) := by
    rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
  rw [← hdet_mul]
  have hBB : matApp B (frameComp B (Y t)) = eucComp (matApp B (Y t)) := by
    unfold frameComp; rw [← matApp_mul_eq, Matrix.mul_nonsing_inv _ hu, matApp_one_eq]
  rw [hBB]
  unfold normSq2 at hBYt
  unfold det2 eucComp normSq2
  dsimp only
  field_simp [hBYt]
  ring

private lemma expand_E_in_frameComp {B : Matrix (Fin 2) (Fin 2) ℝ} {E Y : ℝ × ℝ}
    (hbr : B.det * det2 E Y = 1) (hDbr : B.det * det2 (frameComp B Y) Y = 1) :
    E = frameComp B Y + (B.det * det2 (frameComp B Y) E) • Y := by
  have hBne : B.det ≠ 0 := fun h0 => by rw [h0, zero_mul] at hbr; exact zero_ne_one hbr
  have h1 := basis_expand_of_det2_eq_one (e := B.det • frameComp B Y) (y := Y)
    (by unfold det2 at hDbr ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith) E
  have hcoeff1 : det2 E Y = B.det⁻¹ := eq_inv_of_mul_eq_one_right hbr
  have hcoeff2 : det2 (B.det • frameComp B Y) E = B.det * det2 (frameComp B Y) E := by
    unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hcoeff1, hcoeff2] at h1
  conv_lhs => rw [h1]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [hBne]

private lemma hasApproxContAt_sub {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasApproxContAt f x) (hg : HasApproxContAt g x) :
    HasApproxContAt (fun t => f t - g t) x := fun ε hε => by
  have hsum : Tendsto (fun r : ℝ =>
      (volume { t ∈ Icc (x - r) (x + r) | ε / 2 < |f t - f x| }).toReal / (2 * r) +
      (volume { t ∈ Icc (x - r) (x + r) | ε / 2 < |g t - g x| }).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (by linarith [Set.mem_Ioi.mp hr])
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hrpos : 0 < r := Set.mem_Ioi.mp hr
    have hsub : { t ∈ Icc (x - r) (x + r) | ε < |(f t - g t) - (f x - g x)| } ⊆
        { t ∈ Icc (x - r) (x + r) | ε / 2 < |f t - f x| } ∪
        { t ∈ Icc (x - r) (x + r) | ε / 2 < |g t - g x| } := fun t ht => by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred, not_or, not_and, not_lt] at hnot
      have h1 : |f t - f x| ≤ ε / 2 := hnot.1 ht.1
      have h2 : |g t - g x| ≤ ε / 2 := hnot.2 ht.1
      have h3 : |(f t - g t) - (f x - g x)| ≤ |f t - f x| + |g t - g x| := by
        rw [show (f t - g t) - (f x - g x) = (f t - f x) - (g t - g x) by ring]
        exact abs_sub _ _
      linarith [ht.2]
    have hfin1 : volume { t ∈ Icc (x - r) (x + r) | ε / 2 < |f t - f x| } ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ h => h.1)
    have hfin2 : volume { t ∈ Icc (x - r) (x + r) | ε / 2 < |g t - g x| } ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ h => h.1)
    have hmeas : (volume { t ∈ Icc (x - r) (x + r) | ε < |(f t - g t) - (f x - g x)| }).toReal ≤
        (volume { t ∈ Icc (x - r) (x + r) | ε / 2 < |f t - f x| }).toReal +
        (volume { t ∈ Icc (x - r) (x + r) | ε / 2 < |g t - g x| }).toReal := by
      rw [← ENNReal.toReal_add hfin1 hfin2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
    rw [← add_div]
    exact div_le_div_of_nonneg_right hmeas (by linarith)

/-- **`R26` L237:** Upgrades `pairDiscrepancy γ m X.encode Z.encode 1 = 0` on `BorelGoodCurve`
regular crossings `(X, Z)` into the exact real-analytic physical-determinant-1 matching matrix
germ `L` required by `CrossingMatchLaw.analytic_match`. -/
theorem exists_simultaneous_analytic_match_of_discrepancy_zero {γ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hR23 : RegularProfilesProp) {X Z : LabeledCrossing γ} {χX χZ : ℝ}
    (hregX : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χX)
    (hregZ : IsScheduleRegular Z.label.scale Z.label.schedule Z.point Z.E Z.Y χZ)
    (hgoodX : BorelGoodCurve (diagFrameMat X.label.multiplier) X.label.scale X.label.schedule X.point X.Y)
    (hgoodZ : BorelGoodCurve (diagFrameMat Z.label.multiplier) Z.label.scale Z.label.schedule Z.point Z.Y)
    (hD1 : pairDiscrepancy γ m X.encode Z.encode 1 = 0) :
    ∃ (z₁_lift z₂_lift : ℝ × ℝ)
      (C₁ : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z₁_lift X.E X.Y X.label.multiplier)
      (C₂ : CanonicalStableCurve Z.label.scale Z.label.schedule Z.point.1.val z₂_lift Z.E Z.Y Z.label.multiplier)
      (δ : ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      radianLiftProj z₁_lift = X.point.2 ∧
      radianLiftProj z₂_lift = Z.point.2 ∧
      0 < δ ∧
      (∀ i j : Fin 2, AnalyticAt ℝ (fun t => L t i j) 0) ∧
      (∀ t ∈ Ioo (-δ) δ, Z.label.multiplier * (L t).det = X.label.multiplier) ∧
      matApp (L 0) X.E = Z.E ∧
      matApp (L 0) X.Y = Z.Y ∧
      ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
        ∃ (E₁_t E₂_t : ℝ × ℝ) (χ₁_t χ₂_t : ℝ),
          X.label.multiplier * det2 E₁_t (deriv (C₁.Γ 0) t) = 1 ∧
          Z.label.multiplier * det2 E₂_t (deriv (C₂.Γ 0) t) = 1 ∧
          IsScheduleRegular X.label.scale X.label.schedule
            (X.point.1, radianLiftProj (C₁.Γ 0 t)) E₁_t (deriv (C₁.Γ 0) t) χ₁_t ∧
          IsScheduleRegular Z.label.scale Z.label.schedule
            (Z.point.1, radianLiftProj (C₂.Γ 0 t)) E₂_t (deriv (C₂.Γ 0) t) χ₂_t ∧
          matApp (L t) E₁_t = E₂_t ∧
          matApp (L t) (deriv (C₁.Γ 0) t) = deriv (C₂.Γ 0) t := by
  let B_X := diagFrameMat X.label.multiplier
  let B_Z := diagFrameMat Z.label.multiplier
  have hBX_det : B_X.det = X.label.multiplier := diagFrameMat_det _
  have hBZ_det : B_Z.det = Z.label.multiplier := diagFrameMat_det _
  have hBX_ne : B_X.det ≠ 0 := by rw [hBX_det]; exact X.label.multiplier_ne_zero
  have hBZ_ne : B_Z.det ≠ 0 := by rw [hBZ_det]; exact Z.label.multiplier_ne_zero
  set z₁ := canonicalRadianLift X.point.2
  set z₂ := canonicalRadianLift Z.point.2
  have hz₁_proj : radianLiftProj z₁ = X.point.2 := radianLiftProj_canonicalRadianLift _
  have hz₂_proj : radianLiftProj z₂ = Z.point.2 := radianLiftProj_canonicalRadianLift _
  have hbrX : B_X.det * det2 X.E X.Y = 1 := by rw [hBX_det]; exact X.bracket_one
  have hbrZ : B_Z.det * det2 Z.E Z.Y = 1 := by rw [hBZ_det]; exact Z.bracket_one
  have hEX_eq : borelExpandingE B_X X.label.scale X.label.schedule X.point X.Y = X.E :=
    (borelExpandingE_eq_of_regular hBX_ne hregX hbrX).2.2
  have hEZ_eq : borelExpandingE B_Z Z.label.scale Z.label.schedule Z.point Z.Y = Z.E :=
    (borelExpandingE_eq_of_regular hBZ_ne hregZ hbrZ).2.2
  obtain ⟨⟨C₁, _, hG₁_ana⟩, _, _, _⟩ :=
    (hR23.1 X.label.schedule X.label.scale B_X X.label.scale_pos hBX_ne).1
      X.point z₁ X.E X.Y χX hz₁_proj hregX hbrX
  obtain ⟨⟨C₂, _, hG₂_ana⟩, _, _, _⟩ :=
    (hR23.1 Z.label.schedule Z.label.scale B_Z Z.label.scale_pos hBZ_ne).1
      Z.point z₂ Z.E Z.Y χZ hz₂_proj hregZ hbrZ
  let hC₁ : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z₁ X.E X.Y X.label.multiplier :=
    ⟨C₁.Γ, C₁.analytic, C₁.base, C₁.vel0, C₁.transport, C₁.decay, fun t => by
      rw [← hBX_det]; exact C₁.normalization t⟩
  let hC₂ : CanonicalStableCurve Z.label.scale Z.label.schedule Z.point.1.val z₂ Z.E Z.Y Z.label.multiplier :=
    ⟨C₂.Γ, C₂.analytic, C₂.base, C₂.vel0, C₂.transport, C₂.decay, fun t => by
      rw [← hBZ_det]; exact C₂.normalization t⟩
  have hregX_z₁ : IsScheduleRegular X.label.scale X.label.schedule (X.point.1, radianLiftProj z₁) X.E X.Y χX := by
    rwa [hz₁_proj, Prod.mk.eta]
  have hregZ_z₂ : IsScheduleRegular Z.label.scale Z.label.schedule (Z.point.1, radianLiftProj z₂) Z.E Z.Y χZ := by
    rwa [hz₂_proj, Prod.mk.eta]
  have hΓ₁_eq : borelGamma X.label.scale X.label.schedule X.point.1.val z₁ X.Y 0 = C₁.Γ 0 :=
    funext fun t => (borelGamma_eq_of_regular hR23 X.label.scale_pos hBX_ne hbrX hregX_z₁).2 C₁ 0 t
  have hΓ₂_eq : borelGamma Z.label.scale Z.label.schedule Z.point.1.val z₂ Z.Y 0 = C₂.Γ 0 :=
    funext fun t => (borelGamma_eq_of_regular hR23 Z.label.scale_pos hBZ_ne hbrZ hregZ_z₂).2 C₂ 0 t
  have hdΓ₁_eq : ∀ t : ℝ, borelGammaDeriv X.label.scale X.label.schedule X.point.1.val z₁ X.Y 0 t = deriv (C₁.Γ 0) t :=
    fun t => by
      change borelDerivVec (borelGamma X.label.scale X.label.schedule X.point.1.val z₁ X.Y 0) t = deriv (C₁.Γ 0) t
      rw [hΓ₁_eq]
      exact borelDerivVec_eq_of_hasDerivAt (C₁.analytic 0 t trivial).differentiableAt.hasDerivAt
  have hdΓ₂_eq : ∀ t : ℝ, borelGammaDeriv Z.label.scale Z.label.schedule Z.point.1.val z₂ Z.Y 0 t = deriv (C₂.Γ 0) t :=
    fun t => by
      change borelDerivVec (borelGamma Z.label.scale Z.label.schedule Z.point.1.val z₂ Z.Y 0) t = deriv (C₂.Γ 0) t
      rw [hΓ₂_eq]
      exact borelDerivVec_eq_of_hasDerivAt (C₂.analytic 0 t trivial).differentiableAt.hasDerivAt
  have hG₁_eq : borelShearSeries B_X X.label.scale X.label.schedule X.point.1.val z₁ X.Y = curveShearSeries B_X C₁ :=
    funext (borelShearSeries_eq_of_regular hR23 X.label.scale_pos hBX_ne hbrX hregX_z₁ C₁).2.2
  have hG₂_eq : borelShearSeries B_Z Z.label.scale Z.label.schedule Z.point.1.val z₂ Z.Y = curveShearSeries B_Z C₂ :=
    funext (borelShearSeries_eq_of_regular hR23 Z.label.scale_pos hBZ_ne hbrZ hregZ_z₂ C₂).2.2
  -- Polynomial `P₀` for `F_X - F_Z =ᵐ P₀.eval` and equality at `0` by approximate continuity
  obtain ⟨P₀, _, hP₀_ae⟩ := exists_poly_of_pairDiscrepancy_one_zero hm hD1
  have hP₀_ae' : ∀ᵐ t ∂(volume : Measure ℝ),
      borelProfile B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t -
      borelProfile B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t - P₀.eval t = 0 :=
    hP₀_ae.mono fun t ht => by
      rw [borelProfileCode_encode, borelProfileCode_encode] at ht
      linarith
  have hcont0 : HasApproxContAt (fun t =>
      borelProfile B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t -
      borelProfile B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t - P₀.eval t) 0 := by
    have hX0 := profile_hasApproxContAt_zero hR23 X.label.scale_pos hBX_ne hgoodX
    have hZ0 := profile_hasApproxContAt_zero hR23 Z.label.scale_pos hBZ_ne hgoodZ
    have hsub' := hasApproxContAt_sub hX0 hZ0
    have hP0_cont : ContinuousAt (fun t => -P₀.eval t) 0 := P₀.continuous.neg.continuousAt
    simpa [sub_eq_add_neg] using HasApproxContAt.add_continuousAt hsub' hP0_cont
  have hP₀_zero : borelProfile B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y 0 -
      borelProfile B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y 0 - P₀.eval 0 = 0 :=
    eq_zero_of_hasApproxContAt_of_ae_zero hcont0 hP₀_ae'
  -- Construct `H(t) = G_X(t) - G_Z(t) - P₀(t)` and `L(t) = analyticMatchMatrix D_X Y_X D_Z Y_Z H t`
  let Y_X : ℝ → ℝ × ℝ := deriv (C₁.Γ 0)
  let Y_Z : ℝ → ℝ × ℝ := deriv (C₂.Γ 0)
  let D_X : ℝ → ℝ × ℝ := fun t => frameComp B_X (Y_X t)
  let D_Z : ℝ → ℝ × ℝ := fun t => frameComp B_Z (Y_Z t)
  let H : ℝ → ℝ := fun t => curveShearSeries B_X C₁ t - curveShearSeries B_Z C₂ t - P₀.eval t
  let L : ℝ → Matrix (Fin 2) (Fin 2) ℝ := analyticMatchMatrix D_X Y_X D_Z Y_Z H
  have hYX0 : Y_X 0 ≠ 0 := by
    have h1 : Y_X 0 = X.Y := C₁.vel0
    rw [h1]; intro h0; rw [h0] at hbrX; simp [det2] at hbrX
  have hYZ0 : Y_Z 0 ≠ 0 := by
    have h1 : Y_Z 0 = Z.Y := C₂.vel0
    rw [h1]; intro h0; rw [h0] at hbrZ; simp [det2] at hbrZ
  have hYX_ana : AnalyticAt ℝ Y_X 0 := (C₁.analytic 0 0 trivial).deriv
  have hYZ_ana : AnalyticAt ℝ Y_Z 0 := (C₂.analytic 0 0 trivial).deriv
  have hYX1_ana : AnalyticAt ℝ (fun t => (Y_X t).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (Y_X 0) |>.comp hYX_ana
  have hYX2_ana : AnalyticAt ℝ (fun t => (Y_X t).2) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (Y_X 0) |>.comp hYX_ana
  have hYZ1_ana : AnalyticAt ℝ (fun t => (Y_Z t).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (Y_Z 0) |>.comp hYZ_ana
  have hYZ2_ana : AnalyticAt ℝ (fun t => (Y_Z t).2) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (Y_Z 0) |>.comp hYZ_ana
  obtain ⟨hDX1_ana, hDX2_ana, hDX_det⟩ := frameComp_analyticAt_and_det hBX_ne hYX0 hYX1_ana hYX2_ana
  obtain ⟨hDZ1_ana, hDZ2_ana, hDZ_det⟩ := frameComp_analyticAt_and_det hBZ_ne hYZ0 hYZ1_ana hYZ2_ana
  have hP₀_ana : AnalyticAt ℝ (fun t => P₀.eval t) 0 := by
    have hpoly : ∀ P : Polynomial ℝ, AnalyticAt ℝ (fun t => P.eval t) 0 := fun P => by
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq =>
          exact (ihp.add ihq).congr (Eventually.of_forall fun t => (Polynomial.eval_add).symm)
      | monomial n a =>
          have h1 : AnalyticAt ℝ (fun t : ℝ => a * t ^ n) 0 := analyticAt_const.mul (analyticAt_id.pow n)
          simpa only [Polynomial.eval_monomial] using h1
    exact hpoly P₀
  have hH_ana : AnalyticAt ℝ H 0 := ((hG₁_ana 0 trivial).sub (hG₂_ana 0 trivial)).sub hP₀_ana
  -- Choose `δ > 0` so `Y_X t ≠ 0` and `Y_Z t ≠ 0` on `Ioo (-δ) δ`
  have hne_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), Y_X t ≠ 0 ∧ Y_Z t ≠ 0 :=
    (hYX_ana.continuousAt.eventually_ne hYX0).and (hYZ_ana.continuousAt.eventually_ne hYZ0)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hne_nhds
  have hδ_ne : ∀ t ∈ Ioo (-δ) δ, Y_X t ≠ 0 ∧ Y_Z t ≠ 0 := fun t ht =>
    hδ_ball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)
  obtain ⟨hL_alg, hL_ana⟩ := analyticMatchMatrix_properties (D_X := D_X) (Y_X := Y_X)
    (D_Z := D_Z) (Y_Z := Y_Z) (H := H) X.label.multiplier_ne_zero Z.label.multiplier_ne_zero
  have hDX_br : ∀ t ∈ Ioo (-δ) δ, X.label.multiplier * det2 (D_X t) (Y_X t) = 1 := fun t ht => by
    rw [← hBX_det]; exact hDX_det t (hδ_ne t ht).1
  have hDZ_br : ∀ t ∈ Ioo (-δ) δ, Z.label.multiplier * det2 (D_Z t) (Y_Z t) = 1 := fun t ht => by
    rw [← hBZ_det]; exact hDZ_det t (hδ_ne t ht).2
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
  have hL0 := hL_alg 0 (hDX_br 0 h0_mem) (hDZ_br 0 h0_mem)
  -- Match at `t = 0`
  have hL0_Y : matApp (L 0) X.Y = Z.Y := by
    have h1 := hL0.2.2.1; dsimp [Y_X, Y_Z] at h1; rwa [C₁.vel0, C₂.vel0] at h1
  have hcX0 : borelCurveCoeffC B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y 0 =
      B_X.det * det2 (D_X 0) X.E := by
    unfold borelCurveCoeffC; rw [hΓ₁_eq, C₁.base, hz₁_proj, Prod.mk.eta, hdΓ₁_eq, C₁.vel0]
    have h1 := (borelExpandingE_eq_of_regular hBX_ne hregX hbrX).2.1
    simpa [D_X, Y_X, C₁.vel0] using h1
  have hcZ0 : borelCurveCoeffC B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y 0 =
      B_Z.det * det2 (D_Z 0) Z.E := by
    unfold borelCurveCoeffC; rw [hΓ₂_eq, C₂.base, hz₂_proj, Prod.mk.eta, hdΓ₂_eq, C₂.vel0]
    have h1 := (borelExpandingE_eq_of_regular hBZ_ne hregZ hbrZ).2.1
    simpa [D_Z, Y_Z, C₂.vel0] using h1
  have hH0 : H 0 = borelCurveCoeffC B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y 0 -
      borelCurveCoeffC B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y 0 := by
    unfold borelProfile at hP₀_zero
    rw [hG₁_eq, hG₂_eq] at hP₀_zero
    dsimp [H]; linarith
  have hL0_E : matApp (L 0) X.E = Z.E := by
    have hEX_exp := expand_E_in_frameComp hbrX (by rw [hBX_det]; simpa [D_X, Y_X, C₁.vel0] using hDX_br 0 h0_mem)
    have hEZ_exp := expand_E_in_frameComp hbrZ (by rw [hBZ_det]; simpa [D_Z, Y_Z, C₂.vel0] using hDZ_br 0 h0_mem)
    have h1 := hL0.2.2.2 (borelCurveCoeffC B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y 0)
      (borelCurveCoeffC B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y 0) hH0
    rw [hcX0, hcZ0] at h1
    have hDX0 : D_X 0 = frameComp B_X X.Y := by dsimp [D_X, Y_X]; rw [C₁.vel0]
    have hDZ0 : D_Z 0 = frameComp B_Z Z.Y := by dsimp [D_Z, Y_Z]; rw [C₂.vel0]
    dsimp only [Y_X, Y_Z] at h1
    rw [C₁.vel0, C₂.vel0] at h1
    rw [hEX_exp, hEZ_exp, ← hDX0, ← hDZ0]
    exact h1
  -- Assemble all fields of `CrossingMatchLaw.analytic_match`
  refine ⟨z₁, z₂, hC₁, hC₂, δ, L, hz₁_proj, hz₂_proj, hδ_pos,
    hL_ana 0 (hDX_br 0 h0_mem) hDX1_ana hDX2_ana hYX1_ana hYX2_ana hDZ1_ana hDZ2_ana hYZ1_ana hYZ2_ana hH_ana,
    fun t ht => (hL_alg t (hDX_br t ht) (hDZ_br t ht)).1,
    hL0_E, hL0_Y, ?_⟩
  have hae_comb : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
      t ∈ Ioo (-δ) δ ∧
      (B_X.det * det2 (borelCurveE B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t) (Y_X t) = 1 ∧
       ∃ χ₁_t, IsScheduleRegular X.label.scale X.label.schedule
         (X.point.1, radianLiftProj (C₁.Γ 0 t)) (borelCurveE B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t) (Y_X t) χ₁_t) ∧
      (B_Z.det * det2 (borelCurveE B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t) (Y_Z t) = 1 ∧
       ∃ χ₂_t, IsScheduleRegular Z.label.scale Z.label.schedule
         (Z.point.1, radianLiftProj (C₂.Γ 0 t)) (borelCurveE B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t) (Y_Z t) χ₂_t) ∧
      (borelProfile B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t -
       borelProfile B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t - P₀.eval t = 0) := by
    have hX_ae : ∀ᵐ t ∂(volume : Measure ℝ),
        B_X.det * det2 (borelCurveE B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t) (Y_X t) = 1 ∧
        ∃ χ₁_t, IsScheduleRegular X.label.scale X.label.schedule
          (X.point.1, radianLiftProj (C₁.Γ 0 t)) (borelCurveE B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t) (Y_X t) χ₁_t :=
      hgoodX.2.1.mono fun t ht => by
        dsimp only at ht
        rwa [hΓ₁_eq, hdΓ₁_eq] at ht
    have hZ_ae : ∀ᵐ t ∂(volume : Measure ℝ),
        B_Z.det * det2 (borelCurveE B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t) (Y_Z t) = 1 ∧
        ∃ χ₂_t, IsScheduleRegular Z.label.scale Z.label.schedule
          (Z.point.1, radianLiftProj (C₂.Γ 0 t)) (borelCurveE B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t) (Y_Z t) χ₂_t :=
      hgoodZ.2.1.mono fun t ht => by
        dsimp only at ht
        rwa [hΓ₂_eq, hdΓ₂_eq] at ht
    exact (ae_restrict_mem measurableSet_Ioo).and
      ((ae_restrict_of_ae hX_ae).and ((ae_restrict_of_ae hZ_ae).and (ae_restrict_of_ae hP₀_ae')))
  refine hae_comb.mono fun t ⟨ht, ⟨hbr1, χ₁_t, hreg1⟩, ⟨hbr2, χ₂_t, hreg2⟩, hP0_t⟩ => ?_
  let E₁_t := borelCurveE B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t
  let E₂_t := borelCurveE B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t
  have hLt := hL_alg t (hDX_br t ht) (hDZ_br t ht)
  have hc1 : borelCurveCoeffC B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t = B_X.det * det2 (D_X t) E₁_t := by
    unfold borelCurveCoeffC; rw [hΓ₁_eq, hdΓ₁_eq]
    exact (borelExpandingE_eq_of_regular hBX_ne hreg1 hbr1).2.1
  have hc2 : borelCurveCoeffC B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t = B_Z.det * det2 (D_Z t) E₂_t := by
    unfold borelCurveCoeffC; rw [hΓ₂_eq, hdΓ₂_eq]
    exact (borelExpandingE_eq_of_regular hBZ_ne hreg2 hbr2).2.1
  have hHt : H t = borelCurveCoeffC B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t -
      borelCurveCoeffC B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t := by
    unfold borelProfile at hP0_t; rw [hG₁_eq, hG₂_eq] at hP0_t; dsimp [H]; linarith
  have hLt_E : matApp (L t) E₁_t = E₂_t := by
    have hE1_exp := expand_E_in_frameComp hbr1 (by rw [hBX_det]; exact hDX_br t ht)
    have hE2_exp := expand_E_in_frameComp hbr2 (by rw [hBZ_det]; exact hDZ_br t ht)
    have h1 := hLt.2.2.2 (borelCurveCoeffC B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t)
      (borelCurveCoeffC B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t) hHt
    rw [hc1, hc2] at h1
    dsimp only [D_X, D_Z] at h1
    change matApp (L t) (borelCurveE B_X X.label.scale X.label.schedule X.point.1 z₁ X.Y t) =
      borelCurveE B_Z Z.label.scale Z.label.schedule Z.point.1 z₂ Z.Y t
    rw [hE1_exp, hE2_exp]
    exact h1
  refine ⟨E₁_t, E₂_t, χ₁_t, χ₂_t, ?_, ?_, hreg1, hreg2, hLt_E, hLt.2.2.1⟩
  · change X.label.multiplier * det2 E₁_t (Y_X t) = 1
    rw [← hBX_det]; exact hbr1
  · change Z.label.multiplier * det2 E₂_t (Y_Z t) = 1
    rw [← hBZ_det]; exact hbr2

end SmallParameterStandardMap.R27.Step7
