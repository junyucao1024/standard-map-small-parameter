module

public import SmallParameterStandardMap.Convergence.R27.Step6a1_SectionAndRecenter
public import SmallParameterStandardMap.Convergence.R27.Step6b1a1_InverseMapAndTransport
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

/-!
# R27 Step 6b2 (`R26` Compact Graph Continuity, `borelAlpha`, & Measure Identification)

Auxiliary Polish-space & Borel tools for `R26` (`R26` L89, L96, L174):
1. `codeDist`: explicit metric on `CrossingCode` inducing the exact product topology, with
   `tendsto_iff_tendsto_codeDist` and `measurable_codeDist`.
2. `exists_compact_continuousOn_of_measurable`: graph-compactness Lusin theorem on Polish spaces
   via `MeasurableSet.exists_isCompact_sdiff_lt` and `Continuous.homeoOfEquivCompactToT2`.
3. `borelAlpha` & `borelAlpha_eq_of_regular`: measurable forcing-slope functional
   `α = [E_0, V] + κ ∑_{i < 0} e_i d_i sin q_i` with absolute convergence on regular crossings.
4. `measure_eq_of_tendsto_prob_dist_zero`: identifies two probability measures on a metric space
   from `d(X_n, Y_n) → 0` in probability plus TV convergence of `law(X_n) → ν₁` and fixed `law(Y_n) = ν₂`.
-/

namespace SmallParameterStandardMap.R27.Step6

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-! ## 1. Explicit metric `codeDist` on `CrossingCode` -/

/-- Explicit metric on `CrossingCode` (`R26` L91: discrete labels, reals, torus, vectors). -/
noncomputable def codeDist (c₁ c₂ : CrossingCode) : ℝ :=
  (if c₁.1 = c₂.1 then 0 else 1) +
  |c₁.2.1 - c₂.2.1| +
  |c₁.2.2.1 - c₂.2.2.1| +
  (if c₁.2.2.2.1 = c₂.2.2.2.1 then 0 else 1) +
  dist c₁.2.2.2.2.1 c₂.2.2.2.2.1 +
  norm2 (c₁.2.2.2.2.2.1 - c₂.2.2.2.2.2.1) +
  norm2 (c₁.2.2.2.2.2.2 - c₂.2.2.2.2.2.2)

lemma codeDist_nonneg (c₁ c₂ : CrossingCode) : 0 ≤ codeDist c₁ c₂ := by
  unfold codeDist
  have h1 : (0 : ℝ) ≤ if c₁.1 = c₂.1 then 0 else 1 := by split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ if c₁.2.2.2.1 = c₂.2.2.2.1 then 0 else 1 := by split_ifs <;> norm_num
  have h3 := abs_nonneg (c₁.2.1 - c₂.2.1)
  have h4 := abs_nonneg (c₁.2.2.1 - c₂.2.2.1)
  have h5 := dist_nonneg (x := c₁.2.2.2.2.1) (y := c₂.2.2.2.2.1)
  have h6 := norm2_nonneg (c₁.2.2.2.2.2.1 - c₂.2.2.2.2.2.1)
  have h7 := norm2_nonneg (c₁.2.2.2.2.2.2 - c₂.2.2.2.2.2.2)
  linarith

lemma codeDist_self (c : CrossingCode) : codeDist c c = 0 := by
  simp [codeDist, norm2, normSq2]

lemma codeDist_comm (c₁ c₂ : CrossingCode) : codeDist c₁ c₂ = codeDist c₂ c₁ := by
  unfold codeDist
  have h1 : (if c₁.1 = c₂.1 then (0 : ℝ) else 1) = if c₂.1 = c₁.1 then 0 else 1 := by
    by_cases h : c₁.1 = c₂.1 <;> simp [h, eq_comm]
  have h2 : (if c₁.2.2.2.1 = c₂.2.2.2.1 then (0 : ℝ) else 1) =
      if c₂.2.2.2.1 = c₁.2.2.2.1 then 0 else 1 := by
    by_cases h : c₁.2.2.2.1 = c₂.2.2.2.1 <;> simp [h, eq_comm]
  have hnorm_neg : ∀ u v : ℝ × ℝ, norm2 (u - v) = norm2 (v - u) := fun u v => by
    unfold norm2 normSq2
    change Real.sqrt ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) = Real.sqrt ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2)
    congr 1; ring
  rw [h1, h2, abs_sub_comm c₁.2.1, abs_sub_comm c₁.2.2.1, dist_comm,
    hnorm_neg c₁.2.2.2.2.2.1, hnorm_neg c₁.2.2.2.2.2.2]

lemma codeDist_triangle (c₁ c₂ c₃ : CrossingCode) :
    codeDist c₁ c₃ ≤ codeDist c₁ c₂ + codeDist c₂ c₃ := by
  unfold codeDist
  have h1 : (if c₁.1 = c₃.1 then (0 : ℝ) else 1) ≤
      (if c₁.1 = c₂.1 then 0 else 1) + (if c₂.1 = c₃.1 then 0 else 1) := by
    by_cases ha : c₁.1 = c₂.1 <;> by_cases hb : c₂.1 = c₃.1
    · rw [ha, hb]; simp
    · rw [ha]; simp [hb]
    · rw [← hb]; simp [ha]
    · split_ifs <;> norm_num
  have h2 : (if c₁.2.2.2.1 = c₃.2.2.2.1 then (0 : ℝ) else 1) ≤
      (if c₁.2.2.2.1 = c₂.2.2.2.1 then 0 else 1) + (if c₂.2.2.2.1 = c₃.2.2.2.1 then 0 else 1) := by
    by_cases ha : c₁.2.2.2.1 = c₂.2.2.2.1 <;> by_cases hb : c₂.2.2.2.1 = c₃.2.2.2.1
    · rw [ha, hb]; simp
    · rw [ha]; simp [hb]
    · rw [← hb]; simp [ha]
    · split_ifs <;> norm_num
  have h3 := abs_sub_le c₁.2.1 c₂.2.1 c₃.2.1
  have h4 := abs_sub_le c₁.2.2.1 c₂.2.2.1 c₃.2.2.1
  have h5 := dist_triangle c₁.2.2.2.2.1 c₂.2.2.2.2.1 c₃.2.2.2.2.1
  have h6 : norm2 (c₁.2.2.2.2.2.1 - c₃.2.2.2.2.2.1) ≤
      norm2 (c₁.2.2.2.2.2.1 - c₂.2.2.2.2.2.1) + norm2 (c₂.2.2.2.2.2.1 - c₃.2.2.2.2.2.1) := by
    simpa [sub_add_sub_cancel] using norm2_add_le (c₁.2.2.2.2.2.1 - c₂.2.2.2.2.2.1) (c₂.2.2.2.2.2.1 - c₃.2.2.2.2.2.1)
  have h7 : norm2 (c₁.2.2.2.2.2.2 - c₃.2.2.2.2.2.2) ≤
      norm2 (c₁.2.2.2.2.2.2 - c₂.2.2.2.2.2.2) + norm2 (c₂.2.2.2.2.2.2 - c₃.2.2.2.2.2.2) := by
    simpa [sub_add_sub_cancel] using norm2_add_le (c₁.2.2.2.2.2.2 - c₂.2.2.2.2.2.2) (c₂.2.2.2.2.2.2 - c₃.2.2.2.2.2.2)
  linarith

lemma continuous_codeDist : Continuous (fun p : CrossingCode × CrossingCode => codeDist p.1 p.2) := by
  have h1 : Continuous (fun p : CrossingCode × CrossingCode => if p.1.1 = p.2.1 then (0 : ℝ) else 1) :=
    (continuous_of_discreteTopology (f := fun q : Bool × Bool => if q.1 = q.2 then (0 : ℝ) else 1)).comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous (fun p : CrossingCode × CrossingCode => |p.1.2.1 - p.2.2.1|) :=
    continuous_abs.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have h3 : Continuous (fun p : CrossingCode × CrossingCode => |p.1.2.2.1 - p.2.2.2.1|) :=
    continuous_abs.comp ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).sub
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have h4 : Continuous (fun p : CrossingCode × CrossingCode =>
      if p.1.2.2.2.1 = p.2.2.2.2.1 then (0 : ℝ) else 1) :=
    (continuous_of_discreteTopology (f := fun q : ℕ × ℕ => if q.1 = q.2 then (0 : ℝ) else 1)).comp
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk
       (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  have h5 : Continuous (fun p : CrossingCode × CrossingCode => dist p.1.2.2.2.2.1 p.2.2.2.2.2.1) :=
    continuous_dist.comp
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))).prodMk
       (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  have hnorm_cont : Continuous (fun v : ℝ × ℝ => norm2 v) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have h6 : Continuous (fun p : CrossingCode × CrossingCode => norm2 (p.1.2.2.2.2.2.1 - p.2.2.2.2.2.2.1)) :=
    hnorm_cont.comp
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))).sub
       (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))
  have h7 : Continuous (fun p : CrossingCode × CrossingCode => norm2 (p.1.2.2.2.2.2.2 - p.2.2.2.2.2.2.2)) :=
    hnorm_cont.comp
      ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))).sub
       (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))
  exact (((((h1.add h2).add h3).add h4).add h5).add h6).add h7

lemma measurable_codeDist : Measurable (fun p : CrossingCode × CrossingCode => codeDist p.1 p.2) := by
  have h1 : Measurable (fun p : CrossingCode × CrossingCode => if p.1.1 = p.2.1 then (0 : ℝ) else 1) :=
    (Measurable.of_discrete (f := fun q : Bool × Bool => if q.1 = q.2 then (0 : ℝ) else 1)).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : CrossingCode × CrossingCode => |p.1.2.1 - p.2.2.1|) :=
    continuous_abs.measurable.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h3 : Measurable (fun p : CrossingCode × CrossingCode => |p.1.2.2.1 - p.2.2.2.1|) :=
    continuous_abs.measurable.comp ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).sub
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have h4 : Measurable (fun p : CrossingCode × CrossingCode =>
      if p.1.2.2.2.1 = p.2.2.2.2.1 then (0 : ℝ) else 1) :=
    (Measurable.of_discrete (f := fun q : ℕ × ℕ => if q.1 = q.2 then (0 : ℝ) else 1)).comp
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
       (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have h5 : Measurable (fun p : CrossingCode × CrossingCode => dist p.1.2.2.2.2.1 p.2.2.2.2.2.1) :=
    continuous_dist.measurable.comp
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))).prodMk
       (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  have hnorm_meas : Measurable (fun v : ℝ × ℝ => norm2 v) :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have h6 : Measurable (fun p : CrossingCode × CrossingCode => norm2 (p.1.2.2.2.2.2.1 - p.2.2.2.2.2.2.1)) :=
    hnorm_meas.comp
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).sub
       (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
  have h7 : Measurable (fun p : CrossingCode × CrossingCode => norm2 (p.1.2.2.2.2.2.2 - p.2.2.2.2.2.2.2)) :=
    hnorm_meas.comp
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).sub
       (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
  exact (((((h1.add h2).add h3).add h4).add h5).add h6).add h7

lemma tendsto_iff_tendsto_codeDist {ι : Type*} {l : Filter ι} {f : ι → CrossingCode} {c : CrossingCode} :
    Tendsto f l (𝓝 c) ↔ Tendsto (fun i => codeDist (f i) c) l (𝓝 0) := by
  constructor
  · intro hf
    have hc : Continuous (fun x : CrossingCode => codeDist x c) :=
      continuous_codeDist.comp (continuous_id.prodMk continuous_const)
    have h1 := (hc.tendsto c).comp hf
    simpa [Function.comp_def, codeDist_self] using h1
  · intro hd
    have hnn : ∀ i, 0 ≤ (if (f i).1 = c.1 then (0 : ℝ) else 1) ∧
        0 ≤ |(f i).2.1 - c.2.1| ∧ 0 ≤ |(f i).2.2.1 - c.2.2.1| ∧
        0 ≤ (if (f i).2.2.2.1 = c.2.2.2.1 then (0 : ℝ) else 1) ∧
        0 ≤ dist (f i).2.2.2.2.1 c.2.2.2.2.1 ∧
        0 ≤ norm2 ((f i).2.2.2.2.2.1 - c.2.2.2.2.2.1) ∧
        0 ≤ norm2 ((f i).2.2.2.2.2.2 - c.2.2.2.2.2.2) := fun i =>
      ⟨by split_ifs <;> norm_num, abs_nonneg _, abs_nonneg _, by split_ifs <;> norm_num,
       dist_nonneg, norm2_nonneg _, norm2_nonneg _⟩
    have ht1 : Tendsto (fun i => (f i).1) l (𝓝 c.1) := by
      rw [nhds_discrete, tendsto_pure]
      filter_upwards [hd.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
      by_contra hne
      have := hnn i; unfold codeDist at hi; simp only [hne, ↓reduceIte] at hi; linarith
    have ht2 : Tendsto (fun i => (f i).2.1) l (𝓝 c.2.1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hd.eventually (Iio_mem_nhds hε)] with i hi
      have := hnn i; unfold codeDist at hi; rw [Real.dist_eq]; linarith
    have ht3 : Tendsto (fun i => (f i).2.2.1) l (𝓝 c.2.2.1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hd.eventually (Iio_mem_nhds hε)] with i hi
      have := hnn i; unfold codeDist at hi; rw [Real.dist_eq]; linarith
    have ht4 : Tendsto (fun i => (f i).2.2.2.1) l (𝓝 c.2.2.2.1) := by
      rw [nhds_discrete, tendsto_pure]
      filter_upwards [hd.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
      by_contra hne
      have := hnn i; unfold codeDist at hi; simp only [hne, ↓reduceIte] at hi; linarith
    have ht5 : Tendsto (fun i => (f i).2.2.2.2.1) l (𝓝 c.2.2.2.2.1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hd.eventually (Iio_mem_nhds hε)] with i hi
      have := hnn i; unfold codeDist at hi; linarith
    have ht_vec : ∀ (g : ι → ℝ × ℝ) (v : ℝ × ℝ),
        Tendsto (fun i => norm2 (g i - v)) l (𝓝 0) → Tendsto g l (𝓝 v) := fun g v hg => by
      refine (Metric.tendsto_nhds.mpr fun ε hε => ?_).prodMk_nhds
        (Metric.tendsto_nhds.mpr fun ε hε => ?_)
      · filter_upwards [hg.eventually (Iio_mem_nhds hε)] with i hi
        rw [Real.dist_eq]; exact (abs_fst_le_norm2 (g i - v)).trans_lt hi
      · filter_upwards [hg.eventually (Iio_mem_nhds hε)] with i hi
        rw [Real.dist_eq]; exact (abs_snd_le_norm2 (g i - v)).trans_lt hi
    have ht6 : Tendsto (fun i => (f i).2.2.2.2.2.1) l (𝓝 c.2.2.2.2.2.1) :=
      ht_vec _ _ (squeeze_zero (fun i => norm2_nonneg _)
        (fun i => by have := hnn i; unfold codeDist; linarith) hd)
    have ht7 : Tendsto (fun i => (f i).2.2.2.2.2.2) l (𝓝 c.2.2.2.2.2.2) :=
      ht_vec _ _ (squeeze_zero (fun i => norm2_nonneg _)
        (fun i => by have := hnn i; unfold codeDist; linarith) hd)
    exact ht1.prodMk_nhds (ht2.prodMk_nhds (ht3.prodMk_nhds (ht4.prodMk_nhds
      (ht5.prodMk_nhds (ht6.prodMk_nhds ht7)))))

/-! ## 2. Graph-compactness Lusin theorem on Polish spaces (`R26` L96, L197) -/

/-- **Graph-Compactness Lusin Theorem (`R26` L96):**
For any finite Borel measure `μ` on a Polish space `α`, any measurable map `f : α → β` into a
Polish space `β`, any measurable set `A ⊆ α`, and any `ε > 0`, there exists a compact set `K ⊆ A`
with `μ (A \ K) < ε` such that `ContinuousOn f K`. -/
theorem exists_compact_continuousOn_of_measurable
    {α β : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → β} (hf : Measurable f)
    {A : Set α} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set α, K ⊆ A ∧ IsCompact K ∧ μ (A \ K) < ε ∧ ContinuousOn f K := by
  let g : α → α × β := fun x => (x, f x)
  have hg : Measurable g := measurable_id.prodMk hf
  let ν : Measure (α × β) := μ.map g
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ g
  let S : Set (α × β) := { p | p.1 ∈ A ∧ p.2 = f p.1 }
  have hS_meas : MeasurableSet S := by
    have hdiag : MeasurableSet { q : β × β | q.1 = q.2 } := isClosed_diagonal.measurableSet
    have heq : S = (Prod.fst ⁻¹' A) ∩ ((fun p : α × β => (p.2, f p.1)) ⁻¹' { q : β × β | q.1 = q.2 }) := by
      ext ⟨x, y⟩; simp [S]
    rw [heq]
    exact (measurable_fst hA).inter ((measurable_snd.prodMk (hf.comp measurable_fst)) hdiag)
  obtain ⟨G, hGS, hGc, hGdiff⟩ := hS_meas.exists_isCompact_sdiff_lt (measure_ne_top ν S) hε
  let K : Set α := Prod.fst '' G
  have hKA : K ⊆ A := by rintro x ⟨⟨x', y'⟩, hp, rfl⟩; exact (hGS hp).1
  have hKc : IsCompact K := hGc.image continuous_fst
  have hpre : g ⁻¹' (S \ G) = A \ K := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, S, Set.mem_ofPred_eq, K, Set.mem_image, g]
    constructor
    · rintro ⟨⟨hxA, _⟩, hnotG⟩
      refine ⟨hxA, ?_⟩
      rintro ⟨⟨x', y'⟩, hpG, rfl⟩
      have hy : y' = f x' := (hGS hpG).2
      subst hy; exact hnotG hpG
    · rintro ⟨hxA, hnotK⟩
      exact ⟨⟨hxA, trivial⟩, fun hxG => hnotK ⟨(x, f x), hxG, rfl⟩⟩
  have hKdiff : μ (A \ K) < ε := by
    have h1 : ν (S \ G) = μ (g ⁻¹' (S \ G)) :=
      Measure.map_apply hg (hS_meas.diff hGc.isClosed.measurableSet)
    rw [← hpre, ← h1]; exact hGdiff
  -- Continuity of `f` on `K` via homeomorphism `G ≃ₜ K` (`Prod.fst` is a continuous bijection from compact to T2)
  have hcont : ContinuousOn f K := by
    let e : G ≃ K :=
      { toFun := fun p => ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
        invFun := fun x => ⟨(x.1, f x.1), by
          rcases x with ⟨x₀, ⟨⟨x', y'⟩, hpG, rfl⟩⟩
          have hy : y' = f x' := (hGS hpG).2
          simpa [hy] using hpG⟩
        left_inv := fun ⟨⟨x', y'⟩, hpG⟩ => by
          ext
          · rfl
          · exact (hGS hpG).2.symm
        right_inv := fun ⟨_, _⟩ => rfl }
    have : CompactSpace G := isCompact_iff_compactSpace.mp hGc
    have he_cont : Continuous e := Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _
    let h_homeo : G ≃ₜ K := he_cont.homeoOfEquivCompactToT2
    have hcomp : Continuous (fun x : K => f x.1) := by
      have heq : (fun x : K => f x.1) = (fun p : G => p.1.2) ∘ h_homeo.symm := by
        funext x; rfl
      rw [heq]
      exact (continuous_snd.comp continuous_subtypeVal).comp h_homeo.symm.continuous
    exact continuousOn_iff_continuous_domRestrict.mpr hcomp
  exact ⟨K, hKA, hKc, hKdiff, hcont⟩

/-! ## 3. Measurable forcing slope `borelAlpha` (`R26` L81, L89) -/

/-- Schedule-specialized Borel forcing slope `α = [E_0, V] + κ ∑_{i < 0} e_i d_i sin q_i`
(`R26` L81, L89, using ordinary-det-1 expanding vector `E_ord = a • E`). -/
noncomputable def borelAlpha (γ : ℝ) (c : CrossingCode) (V : ℝ × ℝ) (κ : ℝ) : ℝ :=
  let d : SineSchedule := if c.1 then .alternating γ else .constant
  det2 (c.2.2.1 • c.2.2.2.2.2.1) V +
    κ * limUnder atTop (fun N : ℕ =>
      ∑ k ∈ Finset.range N,
        let w := codeShiftDate γ (-(k + 1 : ℤ)) c
        (w.2.2.1 * w.2.2.2.2.2.1.1) * d.entry w.2.2.2.1 * sineRad w.2.2.2.2.1.1)

lemma measurable_borelAlpha (γ : ℝ) :
    Measurable (fun p : CrossingCode × (ℝ × ℝ) × ℝ => borelAlpha γ p.1 p.2.1 p.2.2) := by
  have hc : Measurable (fun p : CrossingCode × (ℝ × ℝ) × ℝ => p.1) := measurable_fst
  have hV : Measurable (fun p : CrossingCode × (ℝ × ℝ) × ℝ => p.2.1) := measurable_fst.comp measurable_snd
  have hκ : Measurable (fun p : CrossingCode × (ℝ × ℝ) × ℝ => p.2.2) := measurable_snd.comp measurable_snd
  have h1 : Measurable (fun p : CrossingCode × (ℝ × ℝ) × ℝ => det2 (p.1.2.2.1 • p.1.2.2.2.2.2.1) p.2.1) := by
    have ha := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hc))
    have hE := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))))
    exact ((ha.mul hE.fst).mul hV.snd).sub ((ha.mul hE.snd).mul hV.fst)
  have hsum : ∀ d : SineSchedule, Measurable (fun c : CrossingCode =>
      limUnder atTop (fun N : ℕ => ∑ k ∈ Finset.range N,
        let w := codeShiftDate γ (-(k + 1 : ℤ)) c
        (w.2.2.1 * w.2.2.2.2.2.1.1) * d.entry w.2.2.2.1 * sineRad w.2.2.2.2.1.1)) := fun d => by
    refine measurable_limUnder_complete fun N => Finset.measurable_sum (Finset.range N) fun k _ => ?_
    have hw := measurable_codeShiftDate γ (-(k + 1 : ℤ))
    have hwa := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hw))
    have hwE1 := measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hw))))))
    have hwi := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hw)))
    have hwq := measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hw)))))
    exact ((hwa.mul hwE1).mul ((measurable_from_top (f := fun n : ℕ => d.entry n)).comp hwi)).mul
      (continuous_sineRad.measurable.comp hwq)
  have hlim : Measurable (fun c : CrossingCode =>
      let d : SineSchedule := if c.1 then .alternating γ else .constant
      limUnder atTop (fun N : ℕ => ∑ k ∈ Finset.range N,
        let w := codeShiftDate γ (-(k + 1 : ℤ)) c
        (w.2.2.1 * w.2.2.2.2.2.1.1) * d.entry w.2.2.2.1 * sineRad w.2.2.2.2.1.1)) := by
    have heq : (fun c : CrossingCode =>
        let d : SineSchedule := if c.1 then .alternating γ else .constant
        limUnder atTop (fun N : ℕ => ∑ k ∈ Finset.range N,
          let w := codeShiftDate γ (-(k + 1 : ℤ)) c
          (w.2.2.1 * w.2.2.2.2.2.1.1) * d.entry w.2.2.2.1 * sineRad w.2.2.2.2.1.1)) =
      fun c => if c.1 = true then
        limUnder atTop (fun N : ℕ => ∑ k ∈ Finset.range N,
          let w := codeShiftDate γ (-(k + 1 : ℤ)) c
          (w.2.2.1 * w.2.2.2.2.2.1.1) * (SineSchedule.alternating γ).entry w.2.2.2.1 * sineRad w.2.2.2.2.1.1)
      else
        limUnder atTop (fun N : ℕ => ∑ k ∈ Finset.range N,
          let w := codeShiftDate γ (-(k + 1 : ℤ)) c
          (w.2.2.1 * w.2.2.2.2.2.1.1) * SineSchedule.constant.entry w.2.2.2.1 * sineRad w.2.2.2.2.1.1) := by
      funext c; cases h : c.1 <;> simp
    rw [heq]
    exact Measurable.ite (measurable_fst (MeasurableSet.singleton true))
      (hsum (.alternating γ)) (hsum .constant)
  exact h1.add (hκ.mul (hlim.comp hc))

/-- On any regular crossing `X`, the backward forcing series in `borelAlpha` converges absolutely
and equals the `tsum` (`R26` L89). -/
lemma borelAlpha_summable_and_eq_of_regular {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (V : ℝ × ℝ) (κ : ℝ) :
    let term : ℕ → ℝ := fun k =>
      let X_k := X.shiftDate (-(k + 1 : ℤ))
      (X.label.multiplier * X_k.E.1) * X.label.schedule.entry X_k.point.1.val * sineRad X_k.point.2.1
    Summable term ∧
    borelAlpha γ X.encode V κ = det2 (X.label.multiplier • X.E) V + κ * ∑' k : ℕ, term k := by
  intro term
  rcases hreg with ⟨hχ, _, _, _, hEb, _⟩
  have hE_bwd : ∀ k : ℕ, (X.shiftDate (-(k + 1 : ℤ))).E =
      matApp (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
        (scheduleInvDerivMat X.label.scale X.label.schedule) X.point (k + 1)) X.E := fun k => by
    rw [show -(k + 1 : ℤ) = Int.negSucc k from rfl]
    exact (shiftDate_point_and_Y_encode X (Int.negSucc k)).2.2.1
  have hsum : Summable term := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hEb (χ / 2) (half_pos hχ)).and (eventually_ge_atTop 1))
    let C₀ : ℝ := |X.label.multiplier| * scheduleEntryBound X.label.schedule
    have hdom : Summable (fun k : ℕ => C₀ * Real.exp (-(χ / 2) * ((k + 1 : ℕ) : ℝ))) := by
      have hr : Summable (fun k : ℕ => (Real.exp (-(χ / 2))) ^ k) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine (hr.mul_left (C₀ * Real.exp (-(χ / 2)))).congr fun k => ?_
      rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    refine Summable.of_norm_bounded_eventually_nat (g := fun k => C₀ * Real.exp (-(χ / 2) * ((k + 1 : ℕ) : ℝ))) hdom ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    obtain ⟨hdist, _⟩ := hN (k + 1) (by omega)
    rw [Real.dist_eq] at hdist
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (norm2 (X.shiftDate (-(k + 1 : ℤ))).E) ≤ -(χ / 2) * ((k + 1 : ℕ) : ℝ) := by
      rw [hE_bwd k]
      have hdiv : Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
          (scheduleInvDerivMat X.label.scale X.label.schedule) X.point (k + 1)) X.E)) / ((k + 1 : ℕ) : ℝ) ≤ -(χ / 2) := by
        linarith [(abs_lt.mp hdist).2]
      exact (div_le_iff₀ hkpos).mp hdiv
    have hE_le : norm2 (X.shiftDate (-(k + 1 : ℤ))).E ≤ Real.exp (-(χ / 2) * ((k + 1 : ℕ) : ℝ)) := by
      by_cases h0 : norm2 (X.shiftDate (-(k + 1 : ℤ))).E = 0
      · rw [h0]; exact (Real.exp_pos _).le
      · have hpos : 0 < norm2 (X.shiftDate (-(k + 1 : ℤ))).E :=
          lt_of_le_of_ne (norm2_nonneg _) (Ne.symm h0)
        calc _ = Real.exp (Real.log (norm2 (X.shiftDate (-(k + 1 : ℤ))).E)) := (Real.exp_log hpos).symm
          _ ≤ _ := Real.exp_le_exp.mpr hlog_le
    rw [Real.norm_eq_abs]; dsimp only [term]
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |(X.shiftDate (-(k + 1 : ℤ))).E.1| ≤ Real.exp (-(χ / 2) * ((k + 1 : ℕ) : ℝ)) :=
      (abs_fst_le_norm2 _).trans hE_le
    have h2 : |X.label.schedule.entry (X.shiftDate (-(k + 1 : ℤ))).point.1.val| ≤
        scheduleEntryBound X.label.schedule := sineSchedule_entry_abs_le _ _
    have h3 : |sineRad (X.shiftDate (-(k + 1 : ℤ))).point.2.1| ≤ 1 := by
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.shiftDate (-(k + 1 : ℤ))).point.2.1
      rw [← hx]; change |Real.sin_periodic.lift (x : RadianCircle)| ≤ 1
      rw [Real.sin_periodic.lift_coe]; exact Real.abs_sin_le_one x
    have h4 : |X.label.multiplier| * |(X.shiftDate (-(k + 1 : ℤ))).E.1| ≤
        |X.label.multiplier| * Real.exp (-(χ / 2) * ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h5 := mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
    have h6 := mul_le_mul h5 h3 (abs_nonneg _) (by have := scheduleEntryBound_nonneg X.label.schedule; positivity)
    exact h6.trans_eq (by dsimp [C₀]; ring)
  refine ⟨hsum, ?_⟩
  have hd : (if X.encode.1 then SineSchedule.alternating γ else .constant) = X.label.schedule := by
    rcases X.label.valid_schedule with h | h <;> simp [LabeledCrossing.encode, h, SineSchedule.isAlternating]
  have hterm_eq : ∀ k : ℕ,
      (let w := codeShiftDate γ (-(k + 1 : ℤ)) X.encode
       (w.2.2.1 * w.2.2.2.2.2.1.1) * (if X.encode.1 then SineSchedule.alternating γ else .constant).entry w.2.2.2.1 *
         sineRad w.2.2.2.2.1.1) = term k := fun k => by
    dsimp only [term]; rw [codeShiftDate_encode, hd]
    have hl := shiftDate_label X (-(k + 1 : ℤ))
    simp only [LabeledCrossing.encode, hl]
  unfold borelAlpha
  simp_rw [hterm_eq]
  rw [hsum.hasSum.tendsto_sum_nat.limUnder_eq]
  rfl

/-! ## 4. Measure identification from convergence in probability + TV (`R26` L174) -/

/-- If `d(X_n, Y_n) → 0` in probability under `μ_n`, `μ_n.map X_n → ν₁` setwise (in particular
in total variation), and `μ_n.map Y_n = ν₂` for all `n`, then `ν₁ = ν₂` on any metric space `α`. -/
theorem measure_eq_of_tendsto_prob_dist_zero
    {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X Y : ∀ i, Ω i → α) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (ν₁ ν₂ : Measure α) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hdist : ∀ ε > 0, Tendsto (fun i => (μ i { ω | ε ≤ dist (X i ω) (Y i ω) }).toReal) l (𝓝 0))
    (htv : ∀ s : Set α, MeasurableSet s →
      Tendsto (fun i => ((μ i).map (X i) s).toReal) l (𝓝 (ν₁ s).toReal))
    (hfix : ∀ i, (μ i).map (Y i) = ν₂) :
    ν₁ = ν₂ := by
  -- Show `∫ φ ∂ν₁ = ∫ φ ∂ν₂` for every bounded Lipschitz function `φ : α → [0, 1]`, then apply to
  -- `φ_m(x) = max 0 (1 - m * infDist x F)` for closed sets `F`!
  have hint_eq : ∀ (φ : α → ℝ) (K : ℝ), 0 ≤ K →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      (∀ x y, |φ x - φ y| ≤ K * dist x y) →
      ∫ x, φ x ∂ν₁ = ∫ x, φ x ∂ν₂ := by
    intro φ K hK hφ_bd hφ_lip
    have hφ_cont : Continuous φ := Metric.continuous_iff.mpr fun x ε hε =>
      ⟨ε / (K + 1), by positivity, fun y hy => by
        rw [Real.dist_eq]
        calc |φ y - φ x| ≤ K * dist y x := hφ_lip y x
          _ ≤ (K + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)⟩
    have hφ_meas : Measurable φ := hφ_cont.measurable
    have hdiff_tend : Tendsto (fun i => |∫ ω, φ (X i ω) ∂(μ i) - ∫ ω, φ (Y i ω) ∂(μ i)|) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let δ : ℝ := ε / (2 * (K + 1))
      have hδ : 0 < δ := by positivity
      filter_upwards [(hdist δ hδ).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
      have hIntX : Integrable (fun ω => φ (X i ω)) (μ i) :=
        (integrable_const (1 : ℝ)).mono' (hφ_meas.comp (hX i)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd _).1]; exact (hφ_bd _).2)
      have hIntY : Integrable (fun ω => φ (Y i ω)) (μ i) :=
        (integrable_const (1 : ℝ)).mono' (hφ_meas.comp (hY i)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd _).1]; exact (hφ_bd _).2)
      let B : Set (Ω i) := { ω | δ ≤ dist (X i ω) (Y i ω) }
      have hB_meas : MeasurableSet B :=
        measurableSet_le measurable_const (continuous_dist.measurable.comp ((hX i).prodMk (hY i)))
      have hpt : ∀ ω, |φ (X i ω) - φ (Y i ω)| ≤ K * δ + B.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
        by_cases hω : ω ∈ B
        · simp only [Set.indicator_of_mem hω]
          have h1 : |φ (X i ω) - φ (Y i ω)| ≤ 1 := abs_le.mpr ⟨by linarith [(hφ_bd (X i ω)).1, (hφ_bd (Y i ω)).2],
            by linarith [(hφ_bd (X i ω)).2, (hφ_bd (Y i ω)).1]⟩
          linarith [mul_nonneg hK hδ.le]
        · simp only [Set.indicator_of_notMem hω, add_zero]
          have hlt : dist (X i ω) (Y i ω) < δ := lt_of_not_ge hω
          exact (hφ_lip _ _).trans (mul_le_mul_of_nonneg_left hlt.le hK)
      have hIntInd : Integrable (B.indicator (fun _ => (1 : ℝ))) (μ i) :=
        (integrable_const (1 : ℝ)).indicator hB_meas
      calc |∫ ω, φ (X i ω) ∂(μ i) - ∫ ω, φ (Y i ω) ∂(μ i)|
          = |∫ ω, (φ (X i ω) - φ (Y i ω)) ∂(μ i)| := by rw [← integral_sub hIntX hIntY]
        _ ≤ ∫ ω, |φ (X i ω) - φ (Y i ω)| ∂(μ i) := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (K * δ + B.indicator (fun _ => (1 : ℝ)) ω) ∂(μ i) :=
            integral_mono (hIntX.sub hIntY).abs ((integrable_const _).add hIntInd) hpt
        _ = K * δ + (μ i B).toReal := by
            rw [integral_add (integrable_const _) hIntInd, integral_const, integral_indicator_const _ hB_meas]
            simp [Measure.real]
        _ < ε := by
            have hKδ : K * δ < ε / 2 := by
              have h1 : K < K + 1 := by linarith
              calc K * (ε / (2 * (K + 1))) < (K + 1) * (ε / (2 * (K + 1))) :=
                    mul_lt_mul_of_pos_right h1 (by positivity)
                _ = ε / 2 := by field_simp
            linarith
    -- Also `∫ φ d(μ i.map (X i)) → ∫ φ dν₁` by dyadic / uniform simple-function approximation of `φ ∈ [0, 1]`
    have hX_tend : Tendsto (fun i => ∫ ω, φ (X i ω) ∂(μ i)) l (𝓝 (∫ x, φ x ∂ν₁)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨M, hM⟩ : ∃ M : ℕ, 0 < M ∧ (1 : ℝ) / (M : ℝ) < ε / 4 := by
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε / 4)
        exact ⟨M + 1, Nat.succ_pos M, by push_cast; exact hM⟩
      let S_m : Fin M → Set α := fun k => { x | ((k.val : ℝ) + 1) / (M : ℝ) ≤ φ x }
      have hSm_meas : ∀ k, MeasurableSet (S_m k) := fun k => measurableSet_le measurable_const hφ_meas
      let ψ : α → ℝ := fun x => ∑ k : Fin M, ((1 : ℝ) / (M : ℝ)) * (S_m k).indicator (fun _ => (1 : ℝ)) x
      have hψ_approx : ∀ x, |φ x - ψ x| ≤ (1 : ℝ) / (M : ℝ) := fun x => by
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM.1
        let m := Nat.floor ((M : ℝ) * φ x)
        have hψ_eq : ψ x = ((min m M : ℕ) : ℝ) / (M : ℝ) := by
          have hcard : ∑ k : Fin M, (S_m k).indicator (fun _ => (1 : ℝ)) x = ((min m M : ℕ) : ℝ) := by
            have hmem : ∀ k : Fin M, x ∈ S_m k ↔ k.val < m := fun k => by
              simp only [S_m, Set.mem_ofPred_eq]
              rw [div_le_iff₀ hMpos, mul_comm]
              have h1 : ((k.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) * φ x ↔ k.val + 1 ≤ m :=
                (Nat.le_floor_iff (mul_nonneg hMpos.le (hφ_bd x).1)).symm
              simpa [Nat.cast_add, Nat.cast_one, Nat.succ_le_iff] using h1
            have hsum : ∑ k : Fin M, (S_m k).indicator (fun _ => (1 : ℝ)) x =
                ((Finset.univ.filter fun k : Fin M => k.val < m).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : k.val < m
              · simp only [Set.indicator_of_mem ((hmem k).mpr hk), hk, ↓reduceIte, Nat.cast_one]
              · simp only [Set.indicator_of_notMem (mt (hmem k).mp hk), hk, ↓reduceIte, Nat.cast_zero]
            rw [hsum]; congr 1
            have hbij : (Finset.univ.filter fun k : Fin M => k.val < m).card = (Finset.range (min m M)).card := by
              refine Finset.card_bij (fun k _ => k.val) (fun k hk => ?_) (fun a _ b _ h => Fin.ext h) (fun n hn => ?_)
              · rw [Finset.mem_range]; exact lt_min (Finset.mem_filter.mp hk).2 k.isLt
              · rw [Finset.mem_range] at hn
                exact ⟨⟨n, lt_of_lt_of_le hn (min_le_right _ _)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hn (min_le_left _ _)⟩, rfl⟩
            rw [hbij, Finset.card_range]
          dsimp only [ψ]; rw [← Finset.mul_sum, hcard]; ring
        rw [hψ_eq]
        have hfl_le : (m : ℝ) ≤ (M : ℝ) * φ x := Nat.floor_le (mul_nonneg hMpos.le (hφ_bd x).1)
        have hfl_lt : (M : ℝ) * φ x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        by_cases hmM : m ≤ M
        · rw [min_eq_left hmM, abs_le]
          constructor
          · have hle : (m : ℝ) / (M : ℝ) ≤ φ x := (div_le_iff₀ hMpos).mpr (by linarith)
            linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
          · have hle : φ x ≤ ((m : ℝ) + 1) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith)
            rw [add_div] at hle; linarith
        · push Not at hmM
          have hφ1 : φ x = 1 := by
            have h1 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM.le
            have h2 : (M : ℝ) ≤ (M : ℝ) * φ x := h1.trans hfl_le
            have h3 : 1 ≤ φ x := by nlinarith
            exact le_antisymm (hφ_bd x).2 h3
          rw [min_eq_right hmM.le, div_self hMpos.ne', hφ1, sub_self, abs_zero]; positivity
      have hψ_tend : Tendsto (fun i => ∫ x, ψ x ∂((μ i).map (X i))) l (𝓝 (∫ x, ψ x ∂ν₁)) := by
        have hint_ψ : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ],
            ∫ x, ψ x ∂ρ = ∑ k : Fin M, ((1 : ℝ) / (M : ℝ)) * (ρ (S_m k)).toReal := fun ρ _ => by
          dsimp only [ψ]
          rw [integral_finsetSum _ fun k _ => ((integrable_const (1 : ℝ)).indicator (hSm_meas k)).const_mul _]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_const_mul, integral_indicator_const _ (hSm_meas k)]; simp [Measure.real]
        simp_rw [hint_ψ]
        exact tendsto_finsetSum Finset.univ fun k _ => (htv (S_m k) (hSm_meas k)).const_mul _
      filter_upwards [hψ_tend.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 2))] with i hi
      rw [Real.dist_eq] at hi
      rw [Real.dist_eq]
      have hmap : ∫ ω, φ (X i ω) ∂(μ i) = ∫ x, φ x ∂((μ i).map (X i)) :=
        (integral_map (hX i).aemeasurable hφ_meas.aestronglyMeasurable).symm
      have happrox_int : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ],
          |∫ x, φ x ∂ρ - ∫ x, ψ x ∂ρ| ≤ (1 : ℝ) / (M : ℝ) := fun ρ _ => by
        have hI1 : Integrable φ ρ := (integrable_const (1 : ℝ)).mono' hφ_meas.aestronglyMeasurable
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd x).1]; exact (hφ_bd x).2)
        have hI2 : Integrable ψ ρ := integrable_finsetSum _ fun k _ =>
          ((integrable_const (1 : ℝ)).indicator (hSm_meas k)).const_mul _
        calc |∫ x, φ x ∂ρ - ∫ x, ψ x ∂ρ| = |∫ x, (φ x - ψ x) ∂ρ| := by rw [← integral_sub hI1 hI2]
          _ ≤ ∫ x, |φ x - ψ x| ∂ρ := abs_integral_le_integral_abs
          _ ≤ ∫ _x, ((1 : ℝ) / (M : ℝ)) ∂ρ := integral_mono (hI1.sub hI2).abs (integrable_const _) hψ_approx
          _ = (1 : ℝ) / (M : ℝ) := by simp
      rw [hmap]
      have h1 := happrox_int ((μ i).map (X i))
      have h2 := happrox_int ν₁
      rw [abs_sub_comm] at h2
      linarith [abs_sub_le (∫ x, φ x ∂((μ i).map (X i))) (∫ x, ψ x ∂((μ i).map (X i))) (∫ x, φ x ∂ν₁),
        abs_sub_le (∫ x, ψ x ∂((μ i).map (X i))) (∫ x, ψ x ∂ν₁) (∫ x, φ x ∂ν₁)]
    have hY_eq : ∀ i, ∫ ω, φ (Y i ω) ∂(μ i) = ∫ x, φ x ∂ν₂ := fun i => by
      rw [← hfix i, integral_map (hY i).aemeasurable hφ_meas.aestronglyMeasurable]
    have ht1 : Tendsto (fun i => |∫ ω, φ (X i ω) ∂(μ i) - ∫ x, φ x ∂ν₂|) l (𝓝 0) := by
      simpa [hY_eq] using hdiff_tend
    have ht2 : Tendsto (fun i => |∫ ω, φ (X i ω) ∂(μ i) - ∫ x, φ x ∂ν₂|) l
        (𝓝 |∫ x, φ x ∂ν₁ - ∫ x, φ x ∂ν₂|) := (hX_tend.sub tendsto_const_nhds).abs
    have h0 : |∫ x, φ x ∂ν₁ - ∫ x, φ x ∂ν₂| = 0 := tendsto_nhds_unique ht2 ht1
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  -- Deduce `ν₁ F = ν₂ F` for every closed set `F` using `φ_m(x) = max 0 (1 - m * infDist x F)`
  have hclosed : ∀ F : Set α, IsClosed F → ν₁ F = ν₂ F := fun F hF => by
    by_cases hFe : F = ∅
    · subst hFe; simp
    · have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hFe
      let φ : ℕ → α → ℝ := fun m x => max 0 (1 - (m : ℝ) * Metric.infDist x F)
      have hφ_eq : ∀ m : ℕ, ∫ x, φ m x ∂ν₁ = ∫ x, φ m x ∂ν₂ := fun m =>
        hint_eq (φ m) (m : ℝ) (Nat.cast_nonneg m)
          (fun x => ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [Metric.infDist_nonneg (x := x) (s := F), Nat.cast_nonneg (α := ℝ) m])⟩)
          (fun x y => by
            dsimp only [φ]
            have h1 : |max (0 : ℝ) (1 - (m : ℝ) * Metric.infDist x F) -
                max (0 : ℝ) (1 - (m : ℝ) * Metric.infDist y F)| ≤
                |(1 - (m : ℝ) * Metric.infDist x F) - (1 - (m : ℝ) * Metric.infDist y F)| := by
              rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
              exact abs_max_sub_max_le_abs _ _ _
            have h2 : |(1 - (m : ℝ) * Metric.infDist x F) - (1 - (m : ℝ) * Metric.infDist y F)| =
                (m : ℝ) * |Metric.infDist x F - Metric.infDist y F| := by
              rw [show (1 - (m : ℝ) * Metric.infDist x F) - (1 - (m : ℝ) * Metric.infDist y F) =
                -(m : ℝ) * (Metric.infDist x F - Metric.infDist y F) by ring, abs_mul, abs_neg,
                abs_of_nonneg (Nat.cast_nonneg m)]
            have h3 : |Metric.infDist x F - Metric.infDist y F| ≤ dist x y := by
              simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt F).dist_le_mul x y
            exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)))
      have hφ_pt : ∀ x : α, Tendsto (fun m : ℕ => φ m x) atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) x)) := fun x => by
        by_cases hx : x ∈ F
        · simp only [φ, Metric.infDist_zero_of_mem hx, mul_zero, sub_zero, max_eq_right zero_le_one,
            Set.indicator_of_mem hx]
          exact tendsto_const_nhds
        · simp only [Set.indicator_of_notMem hx]
          have hpos : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hFne).mp hx
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm => ?_
          have hge : 1 ≤ (m : ℝ) * Metric.infDist x F := by
            have h1 : 1 / Metric.infDist x F < (m : ℝ) := hN.trans_le (by exact_mod_cast hm)
            exact ((div_lt_iff₀ hpos).mp h1).le
          exact max_eq_left (by linarith)
      have hlim : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ],
          Tendsto (fun m : ℕ => ∫ x, φ m x ∂ρ) atTop (𝓝 (ρ F).toReal) := fun ρ _ => by
        have h1 : Tendsto (fun m : ℕ => ∫ x, φ m x ∂ρ) atTop (𝓝 (∫ x, F.indicator (fun _ => (1 : ℝ)) x ∂ρ)) :=
          tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun m => ((continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))).measurable).aestronglyMeasurable)
            (integrable_const 1)
            (fun m => Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
              exact max_le zero_le_one (by nlinarith [Metric.infDist_nonneg (x := x) (s := F), Nat.cast_nonneg (α := ℝ) m]))
            (Eventually.of_forall hφ_pt)
        simpa [integral_indicator_const _ hF.measurableSet, Measure.real] using h1
      have htoReal : (ν₁ F).toReal = (ν₂ F).toReal :=
        tendsto_nhds_unique (hlim ν₁) (by simpa [hφ_eq] using hlim ν₂)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ F) (measure_ne_top ν₂ F)).mp htoReal
  refine MeasureTheory.ext_of_generate_finite { U : Set α | IsOpen U } BorelSpace.measurable_eq
    isPiSystem_isOpen (fun U hU => ?_) (by simp)
  have h1 := measure_compl hU.isClosed_compl.measurableSet (measure_ne_top ν₁ Uᶜ)
  have h2 := measure_compl hU.isClosed_compl.measurableSet (measure_ne_top ν₂ Uᶜ)
  simp only [compl_compl, measure_univ] at h1 h2
  rw [h1, h2, hclosed Uᶜ hU.isClosed_compl]

end SmallParameterStandardMap.R27.Step6
