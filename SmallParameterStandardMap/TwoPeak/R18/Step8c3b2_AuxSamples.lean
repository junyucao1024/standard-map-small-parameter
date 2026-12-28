module

public import SmallParameterStandardMap.TwoPeak.R18.Step8c2b1a_ArrayCompletion
public import SmallParameterStandardMap.TwoPeak.R18.Step8c3a3_AxisCondEnt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# `R18` Step 8c3b2: Exact Conditional Auxiliary Samples, `X = q x` Uniformity & Tiny `P`-Probes (`R14` Part 2, L36–45, L105–125)

1. `condCopyKernel`, `condCopyListKernel`, `attachCopies`, and `attachCopies_props` (`R14` L109):
   on any Standard Borel space `E`, attaches `k` conditionally i.i.d. copies of law `P_law` fixing
   `Φ : E → Φ_sp` to any original entry `X₀` inside an arbitrary ambient coupling `(Ω, Λ)`
   without altering `Λ`, preserving exact marginal `P_law`, fixing `Φ` a.e., and giving `(X₀, copies)`
   the exact `(k + 1)`-fold conditional product law given `Φ(X₀)`.
2. `condFinEnt_compProd_eq_integral` & `finEnt_measPow`: exact conditional entropy disintegration
   `log M - condFinEnt (μ ⊗ₘ κ) = ∫ φ, (log M - finEnt (κ φ)) ∂μ` and `finEnt (measPow μ k) = k * finEnt μ`.
3. `dyadicFloorRescale`, `mean_cond_blTest_diff_le`, `probe_strip_prob_le_of_bl`, and
   `sum_axisEnt_window_diff_le` (`R14` L40, L111–118): mean conditional `d_BL` convergence of
   rescaled `X = q x` copy lists to `unifCube (k + 1)` and quantitative `η`-strip collision bound
   `≤ 8 η + 2 δ_s + ε_BL / min 1 δ_s`.
4. `finEnt_le_log_two_add_one_sub_max`, `iid_adj_cell_prob_le_of_entDef`, and
   `tiny_probe_param_bounds_of_nonadj` (`R14` L41–44, L120–125): equal-or-adjacent `n₂`-cell
   probability `≤ 3 / g + 3 * (g * log 2 - finEnt μ) / (g * log 2)` and exact exponential scale
   separation `e^{-α₂ (b - x)} ≤ |τ_x| ≤ e^{-α₁ (b - x)}`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## 1. Conditional Full-Entry Resampling & Ambient Attachment (`R14` L109) -/

/-- One-copy conditional resampling Markov kernel on a Standard Borel space `E` given `Φ : E → Φ_sp`. -/
def condCopyKernel {E Φ_sp : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace Φ_sp] (P_law : Measure E) [IsProbabilityMeasure P_law] (Φ : E → Φ_sp) :
    Kernel Φ_sp E :=
  (P_law.map (fun e => (Φ e, e))).condKernel

instance isMarkovKernel_condCopyKernel {E Φ_sp : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] [MeasurableSpace Φ_sp] (P_law : Measure E) [IsProbabilityMeasure P_law]
    (Φ : E → Φ_sp) : IsMarkovKernel (condCopyKernel P_law Φ) := by
  unfold condCopyKernel; infer_instance

/-- `k`-copy conditionally i.i.d. resampling Markov kernel given `Φ : E → Φ_sp`. -/
def condCopyListKernel {E Φ_sp : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace Φ_sp] (P_law : Measure E) [IsProbabilityMeasure P_law] (Φ : E → Φ_sp) (k : ℕ) :
    Kernel Φ_sp (Fin k → E) :=
  kernelFinProd (fun _ : Fin k => condCopyKernel P_law Φ)

instance isMarkovKernel_condCopyListKernel {E Φ_sp : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] [MeasurableSpace Φ_sp] (P_law : Measure E) [IsProbabilityMeasure P_law]
    (Φ : E → Φ_sp) (k : ℕ) : IsMarkovKernel (condCopyListKernel P_law Φ k) := by
  unfold condCopyListKernel; infer_instance

/-- Attach `k` conditionally i.i.d. copies of law `P_law` fixing `Φ(X₀ ω)` to an ambient coupling `(Ω, Λ)`. -/
def attachCopies {Ω E Φ_sp : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] [MeasurableSpace Φ_sp]
    (Λ : Measure Ω) (P_law : Measure E) [IsProbabilityMeasure P_law]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {Φ : E → Φ_sp} (hΦ : Measurable Φ) (k : ℕ) :
    Measure (Ω × (Fin k → E)) :=
  Λ ⊗ₘ (condCopyListKernel P_law Φ k).comap (Φ ∘ X₀) (hΦ.comp hX₀)

lemma condCopyKernel_disint {E Φ_sp : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace Φ_sp] (P_law : Measure E) [IsProbabilityMeasure P_law]
    {Φ : E → Φ_sp} (hΦ : Measurable Φ) :
    (P_law.map Φ) ⊗ₘ condCopyKernel P_law Φ = P_law.map (fun e => (Φ e, e)) := by
  have hm_pair : Measurable fun e : E => (Φ e, e) := hΦ.prodMk measurable_id
  have hfst : (P_law.map (fun e => (Φ e, e))).fst = P_law.map Φ := by
    rw [Measure.fst, Measure.map_map measurable_fst hm_pair]; rfl
  have _hP : IsProbabilityMeasure (P_law.map (fun e => (Φ e, e))) :=
    ⟨by rw [Measure.map_apply hm_pair MeasurableSet.univ]; exact measure_univ⟩
  rw [← hfst]
  unfold condCopyKernel
  exact Measure.disintegrate (P_law.map (fun e => (Φ e, e))) _

/-- **Four exact properties of `attachCopies` (`R14` L36 & L109)**:
1. Ambient coupling `Λ` is completely untouched (`Λ_ext.fst = Λ`).
2. Every copy `i : Fin k` has exact marginal `P_law`.
3. If `Φ_sp` is Standard Borel, every copy fixes `Φ` almost surely (`Φ (p.2 i) = Φ (X₀ p.1)`).
4. The joint law of `(Φ(X₀), (X₀, copies))` is `(P_law.map Φ) ⊗ₘ condCopyListKernel P_law Φ (k + 1)`. -/
theorem attachCopies_props {Ω E Φ_sp : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableSpace Φ_sp]
    (Λ : Measure Ω) [IsProbabilityMeasure Λ] (P_law : Measure E) [IsProbabilityMeasure P_law]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {Φ : E → Φ_sp} (hΦ : Measurable Φ)
    (hmarg : Λ.map X₀ = P_law) (k : ℕ) :
    let Λ_ext := attachCopies Λ P_law hX₀ hΦ k
    IsProbabilityMeasure Λ_ext ∧
    Λ_ext.fst = Λ ∧
    (∀ i : Fin k, Λ_ext.map (fun p => p.2 i) = P_law) ∧
    (StandardBorelSpace Φ_sp → ∀ i : Fin k, ∀ᵐ p ∂Λ_ext, Φ (p.2 i) = Φ (X₀ p.1)) ∧
    Λ_ext.map (fun p => (Φ (X₀ p.1), Fin.cons (X₀ p.1) p.2)) =
      (P_law.map Φ) ⊗ₘ condCopyListKernel P_law Φ (k + 1) := by
  intro Λ_ext
  let κ := condCopyKernel P_law Φ
  let κk := condCopyListKernel P_law Φ k
  let K := κk.comap (Φ ∘ X₀) (hΦ.comp hX₀)
  have _hP : IsProbabilityMeasure Λ_ext := by dsimp only [Λ_ext, attachCopies]; infer_instance
  have hfst : Λ_ext.fst = Λ := Measure.fst_compProd Λ K
  have hΦX_marg : Λ.map (Φ ∘ X₀) = P_law.map Φ := by
    rw [← Measure.map_map hΦ hX₀, hmarg]
  have hdis := condCopyKernel_disint P_law hΦ
  -- Joint law `(Φ(X₀), X₀, copies)` via rectangles on `Φ_sp × (E × (Fin k → E))`
  have hjoint_pair : Λ_ext.map (fun p => (Φ (X₀ p.1), (X₀ p.1, p.2))) =
      (P_law.map Φ) ⊗ₘ (κ ×ₖ κk) := by
    have hm_j : Measurable fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), (X₀ p.1, p.2)) :=
      ((hΦ.comp hX₀).comp measurable_fst).prodMk ((hX₀.comp measurable_fst).prodMk measurable_snd)
    have hrec : ∀ (A : Set Φ_sp) (B : Set E) (C : Set (Fin k → E)),
        MeasurableSet A → MeasurableSet B → MeasurableSet C →
        (Λ_ext.map (fun p => (Φ (X₀ p.1), (X₀ p.1, p.2)))) (A ×ˢ (B ×ˢ C)) =
          ((P_law.map Φ) ⊗ₘ (κ ×ₖ κk)) (A ×ˢ (B ×ˢ C)) := fun A B C hA hB hC => by
      rw [Measure.map_apply hm_j (hA.prod (hB.prod hC)), Measure.compProd_apply (hA.prod (hB.prod hC))]
      dsimp only [Λ_ext, attachCopies]
      rw [Measure.compProd_apply (hm_j (hA.prod (hB.prod hC)))]
      have hsec_L : ∀ ω : Ω, K ω (Prod.mk ω ⁻¹' ((fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), (X₀ p.1, p.2))) ⁻¹'
          (A ×ˢ (B ×ˢ C)))) = ((fun e => (Φ e, e)) ⁻¹' (A ×ˢ B)).indicator (fun e => κk (Φ e) C) (X₀ ω) := fun ω => by
        by_cases h1 : Φ (X₀ ω) ∈ A ∧ X₀ ω ∈ B
        · have hpre : Prod.mk ω ⁻¹' ((fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), (X₀ p.1, p.2))) ⁻¹'
              (A ×ˢ (B ×ˢ C))) = C := by ext v; simp [h1]
          rw [hpre, Set.indicator_of_mem (show X₀ ω ∈ (fun e => (Φ e, e)) ⁻¹' (A ×ˢ B) from h1)]; rfl
        · have hpre : Prod.mk ω ⁻¹' ((fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), (X₀ p.1, p.2))) ⁻¹'
              (A ×ˢ (B ×ˢ C))) = ∅ := by
            ext v; exact ⟨fun ⟨hA', hB', _⟩ => h1 ⟨hA', hB'⟩, False.elim⟩
          rw [hpre, measure_empty, Set.indicator_of_notMem (show X₀ ω ∉ (fun e => (Φ e, e)) ⁻¹' (A ×ˢ B) from h1)]
      change ∫⁻ ω, K ω (Prod.mk ω ⁻¹' ((fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), (X₀ p.1, p.2))) ⁻¹'
          (A ×ˢ (B ×ˢ C)))) ∂Λ = _
      simp_rw [hsec_L]
      have hm_ind : Measurable (((fun e : E => (Φ e, e)) ⁻¹' (A ×ˢ B)).indicator (fun e => κk (Φ e) C)) :=
        ((Kernel.measurable_coe κk hC).comp hΦ).indicator ((hΦ.prodMk measurable_id) (hA.prod hB))
      rw [← lintegral_map hm_ind hX₀, hmarg]
      have hsec_R : ∀ φ : Φ_sp, (κ ×ₖ κk) φ (Prod.mk φ ⁻¹' (A ×ˢ (B ×ˢ C))) =
          A.indicator (fun φ => κ φ B * κk φ C) φ := fun φ => by
        by_cases hφ : φ ∈ A
        · have hpre : Prod.mk φ ⁻¹' (A ×ˢ (B ×ˢ C)) = B ×ˢ C := by ext p; simp [hφ]
          rw [hpre, Kernel.prod_apply_prod, Set.indicator_of_mem hφ]
        · have hpre : Prod.mk φ ⁻¹' (A ×ˢ (B ×ˢ C)) = ∅ := by ext p; simp [hφ]
          rw [hpre, measure_empty, Set.indicator_of_notMem hφ]
      simp_rw [hsec_R]
      have hm_f : Measurable ((A ×ˢ B).indicator (fun p : Φ_sp × E => κk p.1 C)) :=
        ((Kernel.measurable_coe κk hC).comp measurable_fst).indicator (hA.prod hB)
      have hm_pair : Measurable fun e : E => (Φ e, e) := hΦ.prodMk measurable_id
      have hdis_int : ∫⁻ p : Φ_sp × E, (A ×ˢ B).indicator (fun p => κk p.1 C) p ∂(P_law.map (fun e => (Φ e, e))) =
          ∫⁻ φ : Φ_sp, A.indicator (fun φ => κ φ B * κk φ C) φ ∂(P_law.map Φ) := by
        rw [← hdis, Measure.lintegral_compProd hm_f]
        refine lintegral_congr fun φ => ?_
        by_cases hφ : φ ∈ A
        · rw [Set.indicator_of_mem hφ]
          have hcongr : ∀ e : E, (A ×ˢ B).indicator (fun p : Φ_sp × E => κk p.1 C) (φ, e) =
              B.indicator (fun _ => κk φ C) e := fun e => by
            by_cases he : e ∈ B <;> simp [Set.indicator, hφ, he]
          simp_rw [hcongr, lintegral_indicator_const hB, mul_comm]; rfl
        · rw [Set.indicator_of_notMem hφ]
          have h0 : ∀ e : E, (A ×ˢ B).indicator (fun p : Φ_sp × E => κk p.1 C) (φ, e) = 0 := fun e => by
            simp [Set.indicator, hφ]
          simp_rw [h0, lintegral_zero]
      rw [← hdis_int, lintegral_map hm_f hm_pair]
      rfl
    have _hP1 : IsProbabilityMeasure (Λ_ext.map (fun p => (Φ (X₀ p.1), (X₀ p.1, p.2)))) :=
      ⟨by rw [Measure.map_apply hm_j MeasurableSet.univ]; exact measure_univ⟩
    have _hPΦ : IsProbabilityMeasure (P_law.map Φ) :=
      ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ]; exact measure_univ⟩
    let C_gen : Set (Set (Φ_sp × (E × (Fin k → E)))) :=
      { s | ∃ (A : Set Φ_sp) (B : Set E) (C : Set (Fin k → E)),
        MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧ s = A ×ˢ (B ×ˢ C) }
    refine Measure.ext_of_generateFrom_of_iUnion (C := C_gen) (B := fun _ : ℕ => univ)
      ?_ ?_ (Set.iUnion_const univ)
      (fun _ => ⟨univ, univ, univ, MeasurableSet.univ, MeasurableSet.univ, MeasurableSet.univ, by simp⟩)
      (fun _ => measure_ne_top _ _) ?_
    · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le ?_ ?_
        · rintro _ ⟨A, hA, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨A, univ, univ, hA, MeasurableSet.univ, MeasurableSet.univ, by ext p; simp⟩
        · change MeasurableSpace.comap Prod.snd
              (MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _) ≤ _
          rw [MeasurableSpace.comap_sup]
          refine sup_le ?_ ?_
          · rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
            exact MeasurableSpace.measurableSet_generateFrom
              ⟨univ, B, univ, MeasurableSet.univ, hB, MeasurableSet.univ, by ext p; simp⟩
          · rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
            exact MeasurableSpace.measurableSet_generateFrom
              ⟨univ, univ, C, MeasurableSet.univ, MeasurableSet.univ, hC, by ext p; simp⟩
      · rintro _ ⟨A, B, C, hA, hB, hC, rfl⟩; exact hA.prod (hB.prod hC)
    · rintro _ ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁, rfl⟩ _ ⟨A₂, B₂, C₂, hA₂, hB₂, hC₂, rfl⟩ _
      exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, C₁ ∩ C₂, hA₁.inter hA₂, hB₁.inter hB₂, hC₁.inter hC₂, by ext p; simp; tauto⟩
    · rintro _ ⟨A, B, C, hA, hB, hC, rfl⟩
      exact hrec A B C hA hB hC
  have hcons_eq : Λ_ext.map (fun p => (Φ (X₀ p.1), Fin.cons (X₀ p.1) p.2)) =
      (P_law.map Φ) ⊗ₘ condCopyListKernel P_law Φ (k + 1) := by
    have hmap_f : (fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), Fin.cons (X₀ p.1) p.2)) =
        Prod.map id (finConsEquiv E k) ∘ (fun p => (Φ (X₀ p.1), (X₀ p.1, p.2))) := rfl
    have hm_j : Measurable fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), (X₀ p.1, p.2)) :=
      ((hΦ.comp hX₀).comp measurable_fst).prodMk ((hX₀.comp measurable_fst).prodMk measurable_snd)
    rw [hmap_f, ← Measure.map_map (measurable_id.prodMap (finConsEquiv E k).measurable) hm_j,
      hjoint_pair]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap (finConsEquiv E k).measurable) hs,
      Measure.compProd_apply ((measurable_id.prodMap (finConsEquiv E k).measurable) hs),
      Measure.compProd_apply hs]
    refine lintegral_congr fun φ => ?_
    change (κ ×ₖ κk) φ ((finConsEquiv E k) ⁻¹' (Prod.mk φ ⁻¹' s)) =
      ((κ ×ₖ κk).map (finConsEquiv E k)) φ (Prod.mk φ ⁻¹' s)
    rw [Kernel.map_apply' _ (finConsEquiv E k).measurable _ (hs.preimage measurable_prodMk_left)]
  have hcopy_pair : ∀ i : Fin k, Λ_ext.map (fun p => (Φ (X₀ p.1), p.2 i)) = P_law.map (fun e => (Φ e, e)) := fun i => by
    have hcomp : (fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), p.2 i)) =
        (fun q : Φ_sp × (Fin (k + 1) → E) => (q.1, q.2 i.succ)) ∘
          (fun p => (Φ (X₀ p.1), Fin.cons (α := fun _ => E) (X₀ p.1) p.2)) := by
      ext p <;> simp
    have hm_c : Measurable fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), Fin.cons (α := fun _ => E) (X₀ p.1) p.2) :=
      ((hΦ.comp hX₀).comp measurable_fst).prodMk
        ((finConsEquiv E k).measurable.comp ((hX₀.comp measurable_fst).prodMk measurable_snd))
    have hm_proj : Measurable fun q : Φ_sp × (Fin (k + 1) → E) => (q.1, q.2 i.succ) :=
      measurable_fst.prodMk ((measurable_pi_apply i.succ).comp measurable_snd)
    rw [hcomp, ← Measure.map_map hm_proj hm_c, hcons_eq]
    have _hPΦ : IsProbabilityMeasure (P_law.map Φ) :=
      ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ]; exact measure_univ⟩
    rw [condCopyListKernel, map_eval_compProd_kernelFinProd (P_law.map Φ) (fun _ => condCopyKernel P_law Φ) i.succ, hdis]
  have hm_pair : Measurable fun e : E => (Φ e, e) := hΦ.prodMk measurable_id
  refine ⟨_hP, hfst, fun i => ?_, fun hSB i => ?_, hcons_eq⟩
  · have hm_copy : Measurable fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), p.2 i) :=
      ((hΦ.comp hX₀).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hcomp : (fun p : Ω × (Fin k → E) => p.2 i) = Prod.snd ∘ (fun p => (Φ (X₀ p.1), p.2 i)) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hm_copy, hcopy_pair i,
      Measure.map_map measurable_snd hm_pair]
    exact Measure.map_id
  · have hm_copy : Measurable fun p : Ω × (Fin k → E) => (Φ (X₀ p.1), p.2 i) :=
      ((hΦ.comp hX₀).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hmeas_eq : MeasurableSet { q : Φ_sp × E | Φ q.2 = q.1 } :=
      measurableSet_eq_standardBorel (hΦ.comp measurable_snd) measurable_fst
    have h0 : (P_law.map (fun e => (Φ e, e))) { q : Φ_sp × E | Φ q.2 = q.1 }ᶜ = 0 := by
      rw [Measure.map_apply hm_pair hmeas_eq.compl]
      have hemp : (fun e => (Φ e, e)) ⁻¹' { q : Φ_sp × E | Φ q.2 = q.1 }ᶜ = ∅ := by ext e; simp
      rw [hemp, measure_empty]
    rw [← hcopy_pair i, Measure.map_apply hm_copy hmeas_eq.compl] at h0
    exact ae_iff.mpr h0

/-! ## 2. Conditional Entropy Disintegration & Product Entropy -/

/-- Product measure of a coordinate rectangle under `measPow`. -/
lemma measPow_univ_pi {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ (m : ℕ) (S : Fin m → Set α), (∀ i, MeasurableSet (S i)) →
      measPow μ m (Set.univ.pi S) = ∏ i : Fin m, μ (S i)
  | 0, S, _ => by
    have huniv : Set.univ.pi S = univ := by ext f; simp
    rw [huniv, measure_univ]; simp
  | m + 1, S, hS => by
    have hmap : measPow μ (m + 1) = (μ.prod (measPow μ m)).map (finConsEquiv α m) := by
      unfold measPow; dsimp only [kernelPow]
      rw [Kernel.map_apply _ (finConsEquiv α m).measurable, Kernel.prod_apply, Kernel.const_apply]
    have hpre : (finConsEquiv α m) ⁻¹' Set.univ.pi S = S 0 ×ˢ Set.univ.pi (S ∘ Fin.succ) := by
      ext ⟨a, f⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod, Function.comp_apply, finConsEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h => ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩,
        fun ⟨h0, hs⟩ i => Fin.cases h0 hs i⟩
    rw [hmap, Measure.map_apply (finConsEquiv α m).measurable (MeasurableSet.univ_pi hS),
      hpre, Measure.prod_prod, measPow_univ_pi μ m (S ∘ Fin.succ) (fun i => hS i.succ),
      Fin.prod_univ_succ]; rfl

/-- Exact product formula for Shannon entropy: `finEnt (measPow μ k) = k * finEnt μ`. -/
lemma finEnt_measPow {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ k : ℕ, finEnt (measPow μ k) = (k : ℝ) * finEnt μ
  | 0 => by
    unfold finEnt
    have h1 : ∀ f : Fin 0 → α, f = Fin.elim0 := fun f => funext fun i => Fin.elim0 i
    have hcard : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact h1 f
    rw [hcard, Finset.sum_singleton]
    have hval : measPow μ 0 {Fin.elim0} = 1 := by
      have : ({Fin.elim0} : Set (Fin 0 → α)) = univ := by ext f; simp [h1 f]
      rw [this, measure_univ]
    rw [hval, ENNReal.toReal_one, Real.log_one, mul_zero, Nat.cast_zero, zero_mul]
  | k + 1 => by
    have hmap : measPow μ (k + 1) = (μ.prod (measPow μ k)).map (finConsEquiv α k) := by
      unfold measPow; dsimp only [kernelPow]
      rw [Kernel.map_apply _ (finConsEquiv α k).measurable, Kernel.prod_apply, Kernel.const_apply]
    have hbij : finEnt (measPow μ (k + 1)) = finEnt (μ.prod (measPow μ k)) := by
      unfold finEnt
      rw [hmap]
      refine Finset.sum_bij (fun f _ => (finConsEquiv α k).symm f) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => (finConsEquiv α k).symm.injective h)
        (fun p _ => ⟨finConsEquiv α k p, Finset.mem_univ _, (finConsEquiv α k).symm_apply_apply p⟩)
        (fun f _ => ?_)
      rw [Measure.map_apply (finConsEquiv α k).measurable (measurableSet_singleton f)]
      have hpre : (finConsEquiv α k) ⁻¹' {f} = {(finConsEquiv α k).symm f} := by
        ext p; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h => by rw [← h]; exact ((finConsEquiv α k).symm_apply_apply p).symm,
          fun h => by rw [h]; exact (finConsEquiv α k).apply_symm_apply f⟩
      rw [hpre]
    have hprod_ent : finEnt (μ.prod (measPow μ k)) = finEnt μ + finEnt (measPow μ k) := by
      unfold finEnt
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (a : α) (f : Fin k → α),
          ((μ.prod (measPow μ k)) {(a, f)}).toReal * Real.log (((μ.prod (measPow μ k)) {(a, f)}).toReal) =
          (μ {a}).toReal * (measPow μ k {f}).toReal * Real.log ((μ {a}).toReal) +
          (μ {a}).toReal * (measPow μ k {f}).toReal * Real.log ((measPow μ k {f}).toReal) := fun a f => by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ {a})) with h0 | ha_pos
        · rw [← h0]; simp
        · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := measPow μ k {f})) with h0' | hf_pos
          · rw [← h0']; simp
          · rw [Real.log_mul ha_pos.ne' hf_pos.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsum1 : ∑ a : α, (μ {a}).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _),
          ← measure_biUnion_finset (fun a _ b _ hab => disjoint_singleton.mpr hab) (fun a _ => measurableSet_singleton a),
          show (⋃ a ∈ (Finset.univ : Finset α), ({a} : Set α)) = univ by ext x; simp,
          measure_univ, ENNReal.toReal_one]
      have hsum2 : ∑ f : Fin k → α, (measPow μ k {f}).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
          ← measure_biUnion_finset (fun a _ b _ hab => disjoint_singleton.mpr hab) (fun a _ => measurableSet_singleton a),
          show (⋃ f ∈ (Finset.univ : Finset (Fin k → α)), ({f} : Set (Fin k → α))) = univ by ext x; simp,
          measure_univ, ENNReal.toReal_one]
      have hL : ∑ a : α, ∑ f : Fin k → α, (μ {a}).toReal * (measPow μ k {f}).toReal * Real.log ((μ {a}).toReal) =
          ∑ a : α, (μ {a}).toReal * Real.log ((μ {a}).toReal) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hrew : ∀ f : Fin k → α, (μ {a}).toReal * (measPow μ k {f}).toReal * Real.log ((μ {a}).toReal) =
            (measPow μ k {f}).toReal * ((μ {a}).toReal * Real.log ((μ {a}).toReal)) := fun _ => by ring
        simp_rw [hrew, ← Finset.sum_mul, hsum2, one_mul]
      have hR : ∑ a : α, ∑ f : Fin k → α, (μ {a}).toReal * (measPow μ k {f}).toReal * Real.log ((measPow μ k {f}).toReal) =
          ∑ f : Fin k → α, (measPow μ k {f}).toReal * Real.log ((measPow μ k {f}).toReal) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hrew : ∀ a : α, (μ {a}).toReal * (measPow μ k {f}).toReal * Real.log ((measPow μ k {f}).toReal) =
            (μ {a}).toReal * ((measPow μ k {f}).toReal * Real.log ((measPow μ k {f}).toReal)) := fun _ => by ring
        simp_rw [hrew, ← Finset.sum_mul, hsum1, one_mul]
      rw [hL, hR]; ring
    rw [hbij, hprod_ent, finEnt_measPow μ k]; push_cast; ring

/-- Exact conditional entropy disintegration for any Markov kernel `κ : Kernel X γ` into a finite
alphabet `γ`: `∫ x, (log |γ| - finEnt (κ x)) ∂μ = log |γ| - condFinEnt (μ ⊗ₘ κ)`. -/
lemma integral_finEnt_deficiency_compProd {X γ : Type*} [MeasurableSpace X]
    [Fintype γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X γ) [IsMarkovKernel κ] :
    ∫ x, (Real.log (Fintype.card γ : ℝ) - finEnt (κ x)) ∂μ =
      Real.log (Fintype.card γ : ℝ) - condFinEnt (μ ⊗ₘ κ) := by
  classical
  let ρ := μ ⊗ₘ κ
  let π := μ.prod (unifFin γ)
  have hcard_pos : (0 : ℝ) < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne0 : (Fintype.card γ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let f_rn : X × γ → ℝ≥0∞ := fun p => (Fintype.card γ : ℝ≥0∞) * κ p.1 {p.2}
  have hf_m : Measurable f_rn := by
    refine measurable_const.mul ?_
    intro s hs
    have heq : (fun p : X × γ => κ p.1 {p.2}) ⁻¹' s =
        ⋃ a : γ, ((fun x => κ x {a}) ⁻¹' s) ×ˢ ({a} : Set γ) := by
      ext ⟨x, a⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion fun a => (Kernel.measurable_coe κ (measurableSet_singleton a) hs).prod (measurableSet_singleton a)
  have hwd : π.withDensity f_rn = ρ := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, Measure.compProd_apply hs,
      lintegral_prod _ (hf_m.indicator hs).aemeasurable]
    refine lintegral_congr fun x => ?_
    unfold unifFin
    rw [lintegral_finsetSum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← Finset.mul_sum]
    have hsum_eq : ∑ a : γ, s.indicator f_rn (x, a) =
        (Fintype.card γ : ℝ≥0∞) * κ x (Prod.mk x ⁻¹' s) := by
      have hterm : ∀ a : γ, s.indicator f_rn (x, a) =
          (Fintype.card γ : ℝ≥0∞) * (Prod.mk x ⁻¹' s).indicator (fun a => κ x {a}) a := fun a => by
        by_cases ha : (x, a) ∈ s <;> simp [Set.indicator, f_rn, ha]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hpart : Prod.mk x ⁻¹' s = ⋃ a ∈ Finset.univ.filter (fun a => (x, a) ∈ s), ({a} : Set γ) := by
        ext a; simp
      rw [hpart, measure_biUnion_finset (fun a _ b _ hab => disjoint_singleton.mpr hab)
        (fun a _ => measurableSet_singleton a), Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => by by_cases ha : (x, a) ∈ s <;> simp [Set.indicator, ha]
    rw [hsum_eq, ← mul_assoc, ENNReal.inv_mul_cancel hcard_ne0 (ENNReal.natCast_ne_top _), one_mul]
  have hac : ρ ≪ π := by rw [← hwd]; exact withDensity_absolutelyContinuous π f_rn
  have hrn_ae : ρ.rnDeriv π =ᵐ[ρ] f_rn := hac (by rw [← hwd]; exact Measure.rnDeriv_withDensity π hf_m)
  have hfbdd : ∀ p : X × γ, |(f_rn p).toReal * Real.log ((f_rn p).toReal)| ≤
      max 1 ((Fintype.card γ : ℝ) * Real.log (Fintype.card γ : ℝ)) := fun p => by
    have hle1 : (κ p.1 {p.2}).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κ p.1) (s := {p.2}))
      rwa [ENNReal.toReal_one] at this
    have hval : (f_rn p).toReal = (Fintype.card γ : ℝ) * (κ p.1 {p.2}).toReal := by
      dsimp only [f_rn]; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have hnn : 0 ≤ (f_rn p).toReal := ENNReal.toReal_nonneg
    have hleC : (f_rn p).toReal ≤ (Fintype.card γ : ℝ) := by rw [hval]; nlinarith
    by_cases h1 : (f_rn p).toReal ≤ 1
    · exact (mul_log_abs_le_one hnn h1).trans (le_max_left _ _)
    · push Not at h1
      have hlog_nn : 0 ≤ Real.log (f_rn p).toReal := Real.log_nonneg h1.le
      rw [abs_of_nonneg (mul_nonneg hnn hlog_nn)]
      exact (mul_le_mul hleC (Real.log_le_log (by linarith) hleC) hlog_nn hcard_pos.le).trans (le_max_right _ _)
  have hf_lt_top : ∀ p, f_rn p < ⊤ := fun p =>
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _)
  have hint_llr : Integrable (llr ρ π) ρ := by
    have hfl_int : Integrable (fun p => Real.log (f_rn p).toReal) (π.withDensity f_rn) := by
      refine ⟨(Real.measurable_log.comp (ENNReal.measurable_toReal.comp hf_m)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _ (g := fun p => ‖Real.log (f_rn p).toReal‖ₑ)
        hf_m (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hf_m)).enorm]
      calc ∫⁻ p, f_rn p * ‖Real.log (f_rn p).toReal‖ₑ ∂π
          ≤ ∫⁻ _p, ENNReal.ofReal (max 1 ((Fintype.card γ : ℝ) * Real.log (Fintype.card γ : ℝ))) ∂π := by
            refine lintegral_mono fun p => ?_
            rw [Real.enorm_eq_ofReal_abs]
            nth_rw 1 [← ENNReal.ofReal_toReal (hf_lt_top p).ne]
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ← abs_of_nonneg (ENNReal.toReal_nonneg (a := f_rn p)),
              ← abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg (a := f_rn p))]
            exact ENNReal.ofReal_le_ofReal (hfbdd p)
        _ = ENNReal.ofReal (max 1 ((Fintype.card γ : ℝ) * Real.log (Fintype.card γ : ℝ))) := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
    rw [hwd] at hfl_int
    exact hfl_int.congr (hrn_ae.mono fun p hp => by dsimp only [llr]; rw [hp])
  have h1 := klDiv_prod_unif_eq ρ
  have hfst_ρ : ρ.fst = μ := Measure.fst_compProd μ κ
  rw [hfst_ρ] at h1
  have h2 : InformationTheory.klDiv ρ π = ENNReal.ofReal (∫ x, (Real.log (Fintype.card γ : ℝ) - finEnt (κ x)) ∂μ) := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hac hint_llr]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    congr 1
    rw [integral_congr_ae (hrn_ae.mono fun p hp => by unfold llr; rw [hp]),
      ← hwd, integral_withDensity_eq_integral_toReal_smul hf_m (ae_of_all _ hf_lt_top)]
    let F : X × γ → ℝ := fun p => (f_rn p).toReal * Real.log (f_rn p).toReal
    have hF_int : Integrable F π :=
      Integrable.of_bound ((ENNReal.measurable_toReal.comp hf_m).mul
        (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hf_m))).aestronglyMeasurable _
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hfbdd p)
    change ∫ p, F p ∂π = _
    rw [MeasureTheory.integral_prod F hF_int]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold unifFin
    have hinv_ne : ((Fintype.card γ : ℝ≥0∞))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hcard_ne0
    dsimp only
    rw [integral_finsetSum_measure fun a _ => (integrable_dirac (by simp)).smul_measure hinv_ne]
    simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
    have hterm : ∀ a : γ, (Fintype.card γ : ℝ)⁻¹ * F (x, a) =
        (κ x {a}).toReal * Real.log ((κ x {a}).toReal / (Fintype.card γ : ℝ)⁻¹) := fun a => by
      dsimp only [F, f_rn]
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, div_inv_eq_mul]
      field_simp [hcard_pos.ne']
    rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ => hterm a]
    exact (finEnt_deficiency_eq_finKL (κ x)).symm
  have hnn1 : 0 ≤ Real.log (Fintype.card γ : ℝ) - condFinEnt ρ := by
    have := (condFinEnt_le_finEnt ρ).trans (finEnt_le_log_card ρ.snd); linarith
  have hnn2 : 0 ≤ ∫ x, (Real.log (Fintype.card γ : ℝ) - finEnt (κ x)) ∂μ :=
    integral_nonneg fun x => sub_nonneg.mpr (finEnt_le_log_card (κ x))
  exact (ENNReal.ofReal_eq_ofReal_iff hnn2 hnn1).mp (h2.symm.trans h1)

/-! ## 3. `X = q x` Offset-Probe Uniformity & Strip Collision Bound (`R14` L40, L111–118) -/

/-- Rescaled coordinate `2^n * y - ⌊2^n * y⌋ ∈ [0, 1)` inside the depth-`n` dyadic cell. -/
def dyadicFloorRescale (n : ℕ) (y : ℝ) : ℝ :=
  (2 : ℝ) ^ n * y - (dyadicFloor n y : ℝ)

lemma measurable_dyadicFloorRescale (n : ℕ) : Measurable (dyadicFloorRescale n) :=
  (measurable_const.mul measurable_id).sub (measurable_from_top.comp (measurable_dyadicFloor n))

lemma dyadicFloorRescale_mem_Ico (n : ℕ) (y : ℝ) : dyadicFloorRescale n y ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

lemma dyadicCell_dyadicFloorRescale_eq (n r : ℕ) (y : ℝ) :
    dyadicCell r (dyadicFloorRescale n y) = dyadicFloorSub n r y := by
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hmul : (2 : ℝ) ^ r * dyadicFloorRescale n y =
      (2 : ℝ) ^ (n + r) * y - (((2 ^ r : ℤ) * dyadicFloor n y : ℤ) : ℝ) := by
    dsimp only [dyadicFloorRescale]; rw [pow_add]; push_cast; ring
  have hfl_eq : ⌊(2 : ℝ) ^ r * dyadicFloorRescale n y⌋ =
      dyadicFloor (n + r) y - (2 ^ r : ℤ) * dyadicFloor n y := by
    rw [hmul, Int.floor_sub_intCast]; rfl
  have hadd := dyadicFloor_add_eq n r y
  have hsub_val : ⌊(2 : ℝ) ^ r * dyadicFloorRescale n y⌋ = ((dyadicFloorSub n r y).val : ℤ) := by
    rw [hfl_eq, hadd]; ring
  ext
  simp only [dyadicCell, hsub_val, Int.toNat_natCast, Nat.min_eq_right (Nat.le_sub_one_of_lt (dyadicFloorSub n r y).isLt)]

/-- **Mean conditional `d_BL` bound for `(k + 1)`-lists of rescaled coordinates (`R14` L116)**:
averaging over the conditioning fiber `φ = (Φ_base e, dyadicFloor n (y e))`, for every
`1`-bounded `1`-Lipschitz test `ψ`,
`∫ φ, |∫ v, ψ (rescaled v) ∂(κ_{k+1} φ) - ∫ u, ψ u ∂(unifCube (k+1))| ∂(P_law.map Φ_n) ≤
  2 (k + 1) 2^{-r} + 2 √((k + 1) (r log 2 - condFinEnt ρ_nr) / 2)`. -/
theorem mean_cond_blTest_diff_le {E Φ_sp : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] [MeasurableSpace Φ_sp]
    (P_law : Measure E) [IsProbabilityMeasure P_law]
    {Φ_base : E → Φ_sp} (hΦ_base : Measurable Φ_base)
    {y_coord : E → ℝ} (hy : Measurable y_coord)
    (n r k : ℕ) {ψ : (Fin (k + 1) → ℝ) → ℝ} (hψ : IsBLTest ψ) :
    let Φ_n : E → Φ_sp × ℤ := fun e => (Φ_base e, dyadicFloor n (y_coord e))
    let ρ_nr : Measure ((Φ_sp × ℤ) × Fin (2 ^ r)) :=
      P_law.map (fun e => (Φ_n e, dyadicFloorSub n r (y_coord e)))
    ∫ φ, |∫ v, ψ (fun i => dyadicFloorRescale n (y_coord (v i))) ∂(condCopyListKernel P_law Φ_n (k + 1) φ) -
          ∫ u, ψ u ∂(unifCube (k + 1))| ∂(P_law.map Φ_n) ≤
      2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) +
        2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log 2 - condFinEnt ρ_nr) / 2) := by
  intro Φ_n ρ_nr
  have hΦn_m : Measurable Φ_n := hΦ_base.prodMk ((measurable_dyadicFloor n).comp hy)
  have _hPΦ : IsProbabilityMeasure (P_law.map Φ_n) :=
    ⟨by rw [Measure.map_apply hΦn_m MeasurableSet.univ]; exact measure_univ⟩
  let κ := condCopyKernel P_law Φ_n
  let κ_r : Kernel (Φ_sp × ℤ) (Fin (2 ^ r)) := κ.map (fun e => dyadicFloorSub n r (y_coord e))
  have _hκrM : IsMarkovKernel κ_r := Kernel.IsMarkovKernel.map κ ((measurable_dyadicFloorSub n r).comp hy)
  -- Pointwise `d_BL` bound on each fiber `φ`
  have hpt : ∀ φ : Φ_sp × ℤ,
      |∫ v, ψ (fun i => dyadicFloorRescale n (y_coord (v i))) ∂(condCopyListKernel P_law Φ_n (k + 1) φ) -
        ∫ u, ψ u ∂(unifCube (k + 1))| ≤
      2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) +
        2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log 2 - finEnt (κ_r φ)) / 2) := fun φ => by
    let resc : (Fin (k + 1) → E) → (Fin (k + 1) → ℝ) := fun v i => dyadicFloorRescale n (y_coord (v i))
    have hresc_m : Measurable resc :=
      measurable_pi_iff.mpr fun i => (measurable_dyadicFloorRescale n).comp (hy.comp (measurable_pi_apply i))
    let ν_φ : Measure (Fin (k + 1) → ℝ) := (condCopyListKernel P_law Φ_n (k + 1) φ).map resc
    have _hPν : IsProbabilityMeasure ν_φ :=
      ⟨by rw [Measure.map_apply hresc_m MeasurableSet.univ]; exact measure_univ⟩
    have hsupp : ∀ᵐ z ∂ν_φ, ∀ i : Fin (k + 1), z i ∈ Icc (0 : ℝ) 1 := by
      have hall : ∀ v : Fin (k + 1) → E, ∀ i : Fin (k + 1), resc v i ∈ Icc (0 : ℝ) 1 := fun v i =>
        ⟨(dyadicFloorRescale_mem_Ico n _).1, (dyadicFloorRescale_mem_Ico n _).2.le⟩
      have hsupp_set : ∀ᵐ z ∂ν_φ, z ∈ ⋂ i : Fin (k + 1), (fun f : Fin (k + 1) → ℝ => f i) ⁻¹' Icc (0 : ℝ) 1 :=
        (ae_map_iff hresc_m.aemeasurable (MeasurableSet.iInter fun i =>
          measurableSet_Icc.preimage (measurable_pi_apply i))).mpr (ae_of_all _ fun v => mem_iInter.mpr (hall v))
      exact hsupp_set.mono fun z hz => mem_iInter.mp hz
    have hint_eq : ∫ v, ψ (resc v) ∂(condCopyListKernel P_law Φ_n (k + 1) φ) = ∫ z, ψ z ∂ν_φ :=
      (integral_map hresc_m.aemeasurable hψ.1.aestronglyMeasurable).symm
    rw [hint_eq]
    have hbl := blTest_diff_le_of_digit_deficiency (r := r) ν_φ hsupp hψ
    dsimp only at hbl
    -- Identify `ν_φ.map (fun z i => dyadicCell r (z i)) = measPow (κ_r φ) (k + 1)`
    have hdigit_eq : ν_φ.map (fun z i => dyadicCell r (z i)) = measPow (κ_r φ) (k + 1) := by
      have hm_dcell : Measurable fun (z : Fin (k + 1) → ℝ) (i : Fin (k + 1)) => dyadicCell r (z i) :=
        measurable_pi_iff.mpr fun i => (measurable_dyadicCell r).comp (measurable_pi_apply i)
      rw [Measure.map_map hm_dcell hresc_m]
      have hcomp_eq : ((fun (z : Fin (k + 1) → ℝ) (i : Fin (k + 1)) => dyadicCell r (z i)) ∘ resc) =
          fun v i => dyadicFloorSub n r (y_coord (v i)) := by
        funext v i; exact dyadicCell_dyadicFloorRescale_eq n r (y_coord (v i))
      rw [hcomp_eq]
      -- Check equality on coordinate rectangles `Set.univ.pi S`
      have hm_d : Measurable fun (v : Fin (k + 1) → E) (i : Fin (k + 1)) => dyadicFloorSub n r (y_coord (v i)) :=
        measurable_pi_iff.mpr fun i => ((measurable_dyadicFloorSub n r).comp hy).comp (measurable_pi_apply i)
      have _hP1 : IsProbabilityMeasure ((condCopyListKernel P_law Φ_n (k + 1) φ).map
          (fun v i => dyadicFloorSub n r (y_coord (v i)))) :=
        ⟨by rw [Measure.map_apply hm_d MeasurableSet.univ]; exact measure_univ⟩
      refine Measure.ext_of_generateFrom_of_iUnion
        (C := { s | ∃ S : Fin (k + 1) → Set (Fin (2 ^ r)), (∀ i, MeasurableSet (S i)) ∧ s = Set.univ.pi S })
        (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
        (fun _ => ⟨fun _ => univ, fun _ => MeasurableSet.univ, by ext f; simp⟩)
        (fun _ => measure_ne_top _ _) ?_
      · rw [← generateFrom_pi]; congr 1; ext s; simp [eq_comm]
      · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ _
        exact ⟨fun i => S i ∩ T i, fun i => (hS i).inter (hT i), by ext f; simp [forall_and]⟩
      · rintro _ ⟨S, hS, rfl⟩
        rw [Measure.map_apply hm_d (MeasurableSet.univ_pi hS)]
        have hpre : (fun (v : Fin (k + 1) → E) (i : Fin (k + 1)) => dyadicFloorSub n r (y_coord (v i))) ⁻¹' Set.univ.pi S =
            Set.univ.pi (fun i => ((fun e => dyadicFloorSub n r (y_coord e)) ⁻¹' S i)) := by ext v; simp
        have hpre_m : ∀ i, MeasurableSet ((fun e => dyadicFloorSub n r (y_coord e)) ⁻¹' S i) := fun i =>
          ((measurable_dyadicFloorSub n r).comp hy) (hS i)
        rw [hpre, condCopyListKernel, kernelFinProd_univ_pi _ φ _ hpre_m]
        have hmp : measPow (κ_r φ) (k + 1) (Set.univ.pi S) = ∏ i : Fin (k + 1), κ_r φ (S i) :=
          measPow_univ_pi (κ_r φ) (k + 1) S hS
        rw [hmp]
        have hm_sub : Measurable fun e : E => dyadicFloorSub n r (y_coord e) :=
          (measurable_dyadicFloorSub n r).comp hy
        refine Finset.prod_congr rfl fun i _ => ?_
        exact (Kernel.map_apply' κ hm_sub φ (hS i)).symm
    rw [hdigit_eq, finEnt_measPow (κ_r φ) (k + 1)] at hbl
    have hring : ((k + 1 : ℕ) : ℝ) * (r : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * finEnt (κ_r φ) =
        ((k + 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log 2 - finEnt (κ_r φ)) := by ring
    rwa [hring] at hbl
  -- Integrate `hpt` and apply Cauchy–Schwarz `∫ √D ≤ √(∫ D)`
  let D_fun : Φ_sp × ℤ → ℝ := fun φ => ((k + 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log 2 - finEnt (κ_r φ)) / 2
  have hD_nn : ∀ φ, 0 ≤ D_fun φ := fun φ => by
    have hle := finEnt_le_log_card (κ_r φ)
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle)) zero_le_two
  have hD_m : Measurable D_fun := by
    have hm_ent : Measurable fun φ => finEnt (κ_r φ) := by
      unfold finEnt
      refine Finset.measurable_sum Finset.univ fun a _ => ?_
      have hm_a : Measurable fun φ => (κ_r φ {a}).toReal :=
        ENNReal.measurable_toReal.comp (Kernel.measurable_coe κ_r (measurableSet_singleton a))
      exact hm_a.neg.mul (Real.measurable_log.comp hm_a)
    exact (measurable_const.mul (measurable_const.sub hm_ent)).div_const 2
  have hD_bdd : ∀ φ, |D_fun φ| ≤ ((k + 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log 2) / 2 := fun φ => by
    rw [abs_of_nonneg (hD_nn φ)]
    have hfe_nn : 0 ≤ finEnt (κ_r φ) := by
      unfold finEnt
      refine Finset.sum_nonneg fun a _ => ?_
      rw [neg_mul, neg_nonneg]
      refine mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_
      exact Real.log_nonpos ENNReal.toReal_nonneg (by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κ_r φ) (s := {a}))
        rwa [ENNReal.toReal_one] at this)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) zero_le_two
  have hD_int : Integrable D_fun (P_law.map Φ_n) :=
    Integrable.of_bound hD_m.aestronglyMeasurable _ (ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact hD_bdd φ)
  have hsqrt_int : Integrable (fun φ => Real.sqrt (D_fun φ)) (P_law.map Φ_n) :=
    Integrable.of_bound (Real.continuous_sqrt.measurable.comp hD_m).aestronglyMeasurable
      (Real.sqrt (((k + 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log 2) / 2))
      (ae_of_all _ fun φ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt ((abs_of_nonneg (hD_nn φ)) ▸ hD_bdd φ))
  have hlhs_m : Measurable fun φ =>
      |∫ v, ψ (fun i => dyadicFloorRescale n (y_coord (v i))) ∂(condCopyListKernel P_law Φ_n (k + 1) φ) -
        ∫ u, ψ u ∂(unifCube (k + 1))| := by
    have hm_int : Measurable fun φ =>
        ∫ v, ψ (fun i => dyadicFloorRescale n (y_coord (v i))) ∂(condCopyListKernel P_law Φ_n (k + 1) φ) :=
      ((hψ.1.comp (measurable_pi_iff.mpr fun i =>
        (measurable_dyadicFloorRescale n).comp (hy.comp (measurable_pi_apply i)))).stronglyMeasurable.integral_kernel).measurable
    exact continuous_abs.measurable.comp (hm_int.sub measurable_const)
  have hlhs_int : Integrable (fun φ =>
      |∫ v, ψ (fun i => dyadicFloorRescale n (y_coord (v i))) ∂(condCopyListKernel P_law Φ_n (k + 1) φ) -
        ∫ u, ψ u ∂(unifCube (k + 1))|) (P_law.map Φ_n) :=
    Integrable.of_bound hlhs_m.aestronglyMeasurable 2 (ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 : |∫ v, ψ (fun i => dyadicFloorRescale n (y_coord (v i))) ∂(condCopyListKernel P_law Φ_n (k + 1) φ)| ≤ 1 :=
        (abs_integral_le_integral_abs).trans <| by
          calc ∫ v, |ψ (fun i => dyadicFloorRescale n (y_coord (v i)))| ∂(condCopyListKernel P_law Φ_n (k + 1) φ)
              ≤ ∫ _v, (1 : ℝ) ∂(condCopyListKernel P_law Φ_n (k + 1) φ) :=
                integral_mono (Integrable.of_bound (continuous_abs.measurable.comp (hψ.1.comp
                  (measurable_pi_iff.mpr fun i => (measurable_dyadicFloorRescale n).comp
                    (hy.comp (measurable_pi_apply i))))).aestronglyMeasurable 1
                  (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_abs]; exact hψ.2.1 _))
                  (integrable_const 1) (fun v => hψ.2.1 _)
            _ = 1 := by simp
      have h2 : |∫ u, ψ u ∂(unifCube (k + 1))| ≤ 1 :=
        (abs_integral_le_integral_abs).trans <| by
          calc ∫ u, |ψ u| ∂(unifCube (k + 1)) ≤ ∫ _u, (1 : ℝ) ∂(unifCube (k + 1)) :=
                integral_mono (Integrable.of_bound (continuous_abs.measurable.comp hψ.1).aestronglyMeasurable 1
                  (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_abs]; exact hψ.2.1 _))
                  (integrable_const 1) (fun u => hψ.2.1 _)
            _ = 1 := by simp
      exact (abs_sub _ _).trans (by linarith))
  have hmono := integral_mono
    (g := fun φ => 2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) + 2 * Real.sqrt (D_fun φ))
    hlhs_int ((integrable_const _).add (hsqrt_int.const_mul 2)) hpt
  rw [integral_add (integrable_const _) (hsqrt_int.const_mul 2), integral_const, smul_eq_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul] at hmono
  -- Jensen: `∫ √(D_fun) ≤ √(∫ D_fun)` via `(√x - √M)^2 ≥ 0`
  have hjensen : ∫ φ, Real.sqrt (D_fun φ) ∂(P_law.map Φ_n) ≤ Real.sqrt (∫ φ, D_fun φ ∂(P_law.map Φ_n)) := by
    set M := ∫ φ, D_fun φ ∂(P_law.map Φ_n)
    have hM_nn : 0 ≤ M := integral_nonneg hD_nn
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hae0 : ∀ᵐ φ ∂(P_law.map Φ_n), D_fun φ = 0 :=
        (integral_eq_zero_iff_of_nonneg hD_nn hD_int).mp hM0.symm
      rw [integral_congr_ae (hae0.mono fun φ hφ => show Real.sqrt (D_fun φ) = 0 by simp [hφ]),
        integral_zero, ← hM0, Real.sqrt_zero]
    · have hpt_j : ∀ φ, Real.sqrt (D_fun φ) ≤ (Real.sqrt M) / 2 + D_fun φ / (2 * Real.sqrt M) := fun φ => by
        have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
        have hsq : 0 ≤ (Real.sqrt (D_fun φ) - Real.sqrt M) ^ 2 := sq_nonneg _
        have h1 : (Real.sqrt (D_fun φ) - Real.sqrt M) ^ 2 =
            D_fun φ - 2 * Real.sqrt M * Real.sqrt (D_fun φ) + M := by
          ring_nf; rw [Real.sq_sqrt (hD_nn φ), Real.sq_sqrt hM_nn]
        rw [h1] at hsq
        have h2 : 2 * Real.sqrt M * Real.sqrt (D_fun φ) ≤ M + D_fun φ := by linarith
        have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt M)
        have hL : 2 * Real.sqrt M * Real.sqrt (D_fun φ) / (2 * Real.sqrt M) = Real.sqrt (D_fun φ) := by
          field_simp [hsM.ne']
        have hR : (M + D_fun φ) / (2 * Real.sqrt M) = Real.sqrt M / 2 + D_fun φ / (2 * Real.sqrt M) := by
          have hM_div : M / (2 * Real.sqrt M) = Real.sqrt M / 2 := by
            have hsqM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_nn
            field_simp [hsM.ne']; nlinarith
          rw [add_div, hM_div]
        linarith
      have hint_r := integral_mono (g := fun φ => Real.sqrt M / 2 + D_fun φ / (2 * Real.sqrt M))
        hsqrt_int ((integrable_const _).add (hD_int.div_const _)) hpt_j
      rw [integral_add (integrable_const _) (hD_int.div_const _), integral_const, smul_eq_mul,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, integral_div] at hint_r
      have hM_id : Real.sqrt M / 2 + M / (2 * Real.sqrt M) = Real.sqrt M := by
        have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
        have hM_div : M / (2 * Real.sqrt M) = Real.sqrt M / 2 := by
          have hsqM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_nn
          field_simp [hsM.ne']; nlinarith
        rw [hM_div]; ring
      linarith
  -- Identify `∫ φ, D_fun φ ∂(P_law.map Φ_n) = (k + 1) * (r * log 2 - condFinEnt ρ_nr) / 2`
  have hρ_comp : ρ_nr = (P_law.map Φ_n) ⊗ₘ κ_r := by
    have hm_sub : Measurable fun e : E => dyadicFloorSub n r (y_coord e) :=
      (measurable_dyadicFloorSub n r).comp hy
    have hm_pm : Measurable (Prod.map (id : Φ_sp × ℤ → Φ_sp × ℤ) (fun e => dyadicFloorSub n r (y_coord e))) :=
      measurable_id.prodMap hm_sub
    have hm_pair : Measurable fun e : E => (Φ_n e, e) := hΦn_m.prodMk measurable_id
    have hcomp : (fun e : E => (Φ_n e, dyadicFloorSub n r (y_coord e))) =
        Prod.map id (fun e => dyadicFloorSub n r (y_coord e)) ∘ (fun e => (Φ_n e, e)) := rfl
    rw [show ρ_nr = P_law.map (fun e => (Φ_n e, dyadicFloorSub n r (y_coord e))) from rfl,
      hcomp, ← Measure.map_map hm_pm hm_pair, ← condCopyKernel_disint P_law hΦn_m]
    ext s hs
    rw [Measure.map_apply hm_pm hs, Measure.compProd_apply (hm_pm hs), Measure.compProd_apply hs]
    refine lintegral_congr fun φ => ?_
    exact (Kernel.map_apply' κ hm_sub φ (hs.preimage measurable_prodMk_left)).symm
  have hint_D : ∫ φ, D_fun φ ∂(P_law.map Φ_n) =
      ((k + 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log 2 - condFinEnt ρ_nr) / 2 := by
    dsimp only [D_fun]
    rw [integral_div, integral_const_mul]
    have hdis_ent := integral_finEnt_deficiency_compProd (P_law.map Φ_n) κ_r
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← hρ_comp] at hdis_ent
    rw [hdis_ent]
  rw [hint_D] at hjensen
  linarith

/-- **Quantitative `η`-strip collision bound from `d_BL` (`R14` L118)**:
for any probability measure `ν` on `Fin m → ℝ` whose `d_BL`-distance from `unifCube m` is `≤ ε_BL`,
distinct coordinates `i ≠ j`, and any `η > 0`, `δ_s > 0`,
`(ν { u | |u i - u j| ≤ 4 * η }).toReal ≤ 8 * η + 2 * δ_s + ε_BL / min 1 δ_s`. -/
lemma probe_strip_prob_le_of_bl {m : ℕ} (ν : Measure (Fin m → ℝ)) [IsProbabilityMeasure ν]
    {i j : Fin m} (hij : i ≠ j) {η δ_s ε_BL : ℝ} (hη : 0 < η) (hδ : 0 < δ_s) (_hε : 0 ≤ ε_BL)
    (hbl : ∀ ψ : (Fin m → ℝ) → ℝ, IsBLTest ψ → |∫ u, ψ u ∂ν - ∫ u, ψ u ∂(unifCube m)| ≤ ε_BL) :
    (ν { u | |u i - u j| ≤ 4 * η }).toReal ≤ 8 * η + 2 * δ_s + ε_BL / min 1 δ_s := by
  let c_sc : ℝ := min 1 δ_s
  have hc_pos : 0 < c_sc := lt_min zero_lt_one hδ
  have hc_le1 : c_sc ≤ 1 := min_le_left _ _
  have hc_leδ : c_sc ≤ δ_s := min_le_right _ _
  let tent : ℝ → ℝ := fun t => max 0 (min 1 (1 - (t - 4 * η) / δ_s))
  let ψ : (Fin m → ℝ) → ℝ := fun u => c_sc * tent |u i - u j|
  have htent_bd : ∀ t, 0 ≤ tent t ∧ tent t ≤ 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have htent_lip : ∀ t₁ t₂, |tent t₁ - tent t₂| ≤ |t₁ - t₂| / δ_s := fun t₁ t₂ => by
    have h1 : |min 1 (1 - (t₁ - 4 * η) / δ_s) - min 1 (1 - (t₂ - 4 * η) / δ_s)| ≤
        |(1 - (t₁ - 4 * η) / δ_s) - (1 - (t₂ - 4 * η) / δ_s)| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
    have h2 : |tent t₁ - tent t₂| ≤ |min 1 (1 - (t₁ - 4 * η) / δ_s) - min 1 (1 - (t₂ - 4 * η) / δ_s)| :=
      abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
    refine h2.trans (h1.trans ?_)
    have hrew : (1 - (t₁ - 4 * η) / δ_s) - (1 - (t₂ - 4 * η) / δ_s) = -(t₁ - t₂) / δ_s := by
      field_simp [hδ.ne']; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos hδ]
  have hm_diff : Measurable fun u : Fin m → ℝ => |u i - u j| :=
    continuous_abs.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hψ_BL : IsBLTest ψ := by
    refine ⟨measurable_const.mul (measurable_const.max (measurable_const.min (measurable_const.sub
      ((hm_diff.sub measurable_const).div_const δ_s)))), fun u => ?_, fun u v => ?_⟩
    · rw [abs_of_nonneg (mul_nonneg hc_pos.le (htent_bd _).1)]
      exact (mul_le_mul_of_nonneg_left (htent_bd _).2 hc_pos.le).trans (by linarith)
    · rw [show ψ u - ψ v = c_sc * (tent |u i - u j| - tent |v i - v j|) by ring,
        abs_mul, abs_of_pos hc_pos]
      calc c_sc * |tent (|u i - u j|) - tent (|v i - v j|)|
          ≤ c_sc * (|(|u i - u j|) - (|v i - v j|)| / δ_s) :=
            mul_le_mul_of_nonneg_left (htent_lip _ _) hc_pos.le
        _ ≤ |(|u i - u j|) - (|v i - v j|)| := by
            rw [← mul_div_assoc, mul_comm c_sc, mul_div_assoc]
            exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hδ).mpr hc_leδ)
        _ ≤ |(u i - u j) - (v i - v j)| := abs_abs_sub_abs_le _ _
        _ ≤ |u i - v i| + |u j - v j| := by
            rw [show (u i - u j) - (v i - v j) = (u i - v i) - (u j - v j) by ring]
            exact abs_sub _ _
        _ ≤ ∑ l : Fin m, |u l - v l| := by
            have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => abs_nonneg (u l - v l))
            rwa [Finset.sum_pair hij] at hsum
  have hbl_ψ := (abs_le.mp (hbl ψ hψ_BL)).2
  -- Lower bound `∫ ψ dν ≥ c_sc * (ν { |u i - u j| ≤ 4 η }).toReal`
  have hS_m : MeasurableSet { u : Fin m → ℝ | |u i - u j| ≤ 4 * η } :=
    measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))) measurable_const
  have hν_lo : c_sc * (ν { u | |u i - u j| ≤ 4 * η }).toReal ≤ ∫ u, ψ u ∂ν := by
    have hpt : ∀ u : Fin m → ℝ, { u | |u i - u j| ≤ 4 * η }.indicator (fun _ => c_sc) u ≤ ψ u := fun u => by
      by_cases hu : |u i - u j| ≤ 4 * η
      · rw [Set.indicator_of_mem (show u ∈ { u : Fin m → ℝ | |u i - u j| ≤ 4 * η } from hu)]
        have h1 : 1 ≤ 1 - (|u i - u j| - 4 * η) / δ_s := by
          have : (|u i - u j| - 4 * η) / δ_s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
          linarith
        have ht1 : tent |u i - u j| = 1 := by simp [tent, min_eq_left h1]
        simp [ψ, ht1]
      · rw [Set.indicator_of_notMem (show u ∉ { u : Fin m → ℝ | |u i - u j| ≤ 4 * η } from hu)]
        exact mul_nonneg hc_pos.le (htent_bd _).1
    have hint1 : Integrable ({ u : Fin m → ℝ | |u i - u j| ≤ 4 * η }.indicator (fun _ => c_sc)) ν :=
      (integrable_const c_sc).indicator hS_m
    have hint2 : Integrable ψ ν :=
      Integrable.of_bound hψ_BL.1.aestronglyMeasurable 1 (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hψ_BL.2.1 u)
    have hmono := integral_mono hint1 hint2 hpt
    rwa [integral_indicator_const _ hS_m, smul_eq_mul, measureReal_def, mul_comm] at hmono
  -- Upper bound `∫ ψ d(unifCube m) ≤ c_sc * (8 * η + 2 * δ_s)`
  have hunif_hi : ∫ u, ψ u ∂(unifCube m) ≤ c_sc * (8 * η + 2 * δ_s) := by
    let T_strip : Set (Fin m → ℝ) := { u | |u i - u j| ≤ 4 * η + δ_s }
    have hT_m : MeasurableSet T_strip :=
      measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))) measurable_const
    have hpt_u : ∀ u : Fin m → ℝ, ψ u ≤ T_strip.indicator (fun _ => c_sc) u := fun u => by
      by_cases hu : |u i - u j| ≤ 4 * η + δ_s
      · rw [Set.indicator_of_mem (show u ∈ T_strip from hu)]
        exact mul_le_of_le_one_right hc_pos.le (htent_bd _).2
      · push Not at hu
        rw [Set.indicator_of_notMem (show u ∉ T_strip from not_le.mpr hu)]
        have hle0 : 1 - (|u i - u j| - 4 * η) / δ_s ≤ 0 := by
          have : 1 ≤ (|u i - u j| - 4 * η) / δ_s := (one_le_div hδ).mpr (by linarith)
          linarith
        have ht0 : tent |u i - u j| = 0 := by
          dsimp only [tent]
          rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
        simp [ψ, ht0]
    have hint_ψ : Integrable ψ (unifCube m) :=
      Integrable.of_bound hψ_BL.1.aestronglyMeasurable 1 (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hψ_BL.2.1 u)
    have h1 := integral_mono hint_ψ ((integrable_const c_sc).indicator hT_m) hpt_u
    rw [integral_indicator_const _ hT_m, smul_eq_mul, measureReal_def, mul_comm] at h1
    -- Compute `(unifCube m) T_strip ≤ ENNReal.ofReal (8 * η + 2 * δ_s)` via 2D marginal `(u i, u j)`
    have hpair_marg : (unifCube m).map (fun u : Fin m → ℝ => (u i, u j)) =
        (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
      have _h1 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
      have hm_ij : Measurable fun u : Fin m → ℝ => (u i, u j) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      have _hP1 : IsProbabilityMeasure ((unifCube m).map (fun u : Fin m → ℝ => (u i, u j))) :=
        ⟨by rw [Measure.map_apply hm_ij MeasurableSet.univ]; exact measure_univ⟩
      refine Measure.ext_of_generateFrom_of_iUnion
        (C := { s | ∃ (A B : Set ℝ), MeasurableSet A ∧ MeasurableSet B ∧ s = A ×ˢ B })
        (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
        (fun _ => ⟨univ, univ, MeasurableSet.univ, MeasurableSet.univ, by simp⟩)
        (fun _ => measure_ne_top _ _) ?_
      · rw [← generateFrom_prod]; congr 1; ext s; simp [Set.mem_image2, eq_comm]
      · rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
        exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext p; simp; tauto⟩
      · rintro _ ⟨A, B, hA, hB, rfl⟩
        rw [Measure.map_apply hm_ij (hA.prod hB), Measure.prod_prod]
        let S : Fin m → Set ℝ := fun l => if l = i then A else if l = j then B else univ
        have hpre : (fun u : Fin m → ℝ => (u i, u j)) ⁻¹' (A ×ˢ B) = Set.univ.pi S := by
          ext u; simp only [S, mem_preimage, mem_prod, mem_univ_pi]
          constructor
          · rintro ⟨hi, hj⟩ l; split_ifs with h1 h2
            · exact h1 ▸ hi
            · exact h2 ▸ hj
            · exact mem_univ _
          · intro h; refine ⟨by simpa using h i, by simpa [hij.symm] using h j⟩
        rw [hpre]
        have hS_m : ∀ l, MeasurableSet (S l) := fun l => by
          dsimp only [S]; split_ifs; exact hA; exact hB; exact MeasurableSet.univ
        have hprod := measPow_univ_pi (volume.restrict (Icc (0 : ℝ) 1)) m S hS_m
        change measPow (volume.restrict (Icc (0 : ℝ) 1)) m (Set.univ.pi S) = _
        rw [hprod]
        have hprod_eq : ∏ l : Fin m, (volume.restrict (Icc (0 : ℝ) 1)) (S l) =
            (volume.restrict (Icc (0 : ℝ) 1)) A * (volume.restrict (Icc (0 : ℝ) 1)) B := by
          have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.prod_subset hsub (fun l _ hl => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [S, hl.1, hl.2, measure_univ]), Finset.prod_pair hij]
          simp [S, hij.symm]
        exact hprod_eq
    have hvol_strip : ((unifCube m) T_strip).toReal ≤ 8 * η + 2 * δ_s := by
      let S2 : Set (ℝ × ℝ) := { p | |p.1 - p.2| ≤ 4 * η + δ_s }
      have hS2_m : MeasurableSet S2 :=
        measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const
      have hmeq : (unifCube m) T_strip =
          ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) S2 := by
        rw [← hpair_marg, Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hS2_m]; rfl
      rw [hmeq, Measure.prod_apply hS2_m]
      have hslice : ∀ a : ℝ, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk a ⁻¹' S2) ≤
          ENNReal.ofReal (8 * η + 2 * δ_s) := fun a => by
        calc (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk a ⁻¹' S2)
            ≤ volume (Icc (a - (4 * η + δ_s)) (a + (4 * η + δ_s))) := by
              rw [Measure.restrict_apply (hS2_m.preimage measurable_prodMk_left)]
              exact measure_mono fun b ⟨hb, _⟩ => by
                have hb' : |a - b| ≤ 4 * η + δ_s := hb
                have := abs_le.mp hb'; exact ⟨by linarith, by linarith⟩
          _ = ENNReal.ofReal (8 * η + 2 * δ_s) := by rw [Real.volume_Icc]; congr 1; ring
      have hle_e : ∫⁻ a, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk a ⁻¹' S2) ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤
          ENNReal.ofReal (8 * η + 2 * δ_s) :=
        (lintegral_mono hslice).trans (by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one])
      have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
      rwa [ENNReal.toReal_ofReal (by linarith)] at htoR
    exact h1.trans (mul_le_mul_of_nonneg_left hvol_strip hc_pos.le)
  have hcomb : c_sc * (ν { u | |u i - u j| ≤ 4 * η }).toReal ≤ c_sc * (8 * η + 2 * δ_s) + ε_BL := by linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hc_pos.le
  rw [mul_div_cancel_left₀ _ hc_pos.ne', add_div, mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
  exact hdiv

/-! ## 4. Exponentially Separated Tiny `P`-Probes (`R14` L41–44, L120–125) -/

/-- **Binary-split entropy upper bound (`R14` L120)**:
for any probability measure `μ` on `Fin (2 ^ g)` (`g ≥ 1`) and any `a* : Fin (2 ^ g)` with
`p = (μ {a*}).toReal`, `finEnt μ ≤ log 2 + (1 - p) * g * log 2`. -/
lemma finEnt_le_log_two_add_one_sub_max {g : ℕ} (μ : Measure (Fin (2 ^ g))) [IsProbabilityMeasure μ]
    (a_star : Fin (2 ^ g)) :
    let p := (μ {a_star}).toReal
    finEnt μ ≤ Real.log 2 + (1 - p) * ((g : ℝ) * Real.log 2) := by
  intro p
  have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
  have hp_le1 : p ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := {a_star}))
    rwa [ENNReal.toReal_one] at this
  have hsum_all : ∑ a : Fin (2 ^ g), (μ {a}).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _),
      ← measure_biUnion_finset (fun a _ b _ hab => disjoint_singleton.mpr hab) (fun a _ => measurableSet_singleton a),
      show (⋃ a ∈ (Finset.univ : Finset (Fin (2 ^ g))), ({a} : Set (Fin (2 ^ g)))) = univ by ext x; simp,
      measure_univ, ENNReal.toReal_one]
  let S_rest : Finset (Fin (2 ^ g)) := Finset.univ.erase a_star
  have hsum_rest : ∑ a ∈ S_rest, (μ {a}).toReal = 1 - p := by
    have := Finset.add_sum_erase Finset.univ (fun a => (μ {a}).toReal) (Finset.mem_univ a_star)
    dsimp only [S_rest, p]; linarith
  have hsplit : finEnt μ = -(p * Real.log p) + ∑ a ∈ S_rest, -((μ {a}).toReal * Real.log ((μ {a}).toReal)) := by
    unfold finEnt
    rw [← Finset.add_sum_erase Finset.univ (fun a => -(μ {a}).toReal * Real.log ((μ {a}).toReal))
      (Finset.mem_univ a_star)]
    simp only [neg_mul]; rfl
  -- Bound `binEnt p ≤ log 2`
  have hbin_le : -(p * Real.log p) - (1 - p) * Real.log (1 - p) ≤ Real.log 2 := by
    rcases eq_or_lt_of_le hp_nn with h0 | hp_pos
    · rw [← h0]; simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · rcases eq_or_lt_of_le (sub_nonneg.mpr hp_le1) with h1 | h1p_pos
      · have : p = 1 := by linarith
        rw [this]; simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      · have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp_pos)
        have h2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) h1p_pos)
        rw [Real.log_div (by norm_num) hp_pos.ne', one_div, Real.log_inv] at h1
        rw [Real.log_div (by norm_num) h1p_pos.ne', one_div, Real.log_inv] at h2
        have hm1 := mul_le_mul_of_nonneg_left h1 hp_pos.le
        have hm2 := mul_le_mul_of_nonneg_left h2 h1p_pos.le
        have hr1 : p * (1 / 2 / p - 1) = 1 / 2 - p := by field_simp [hp_pos.ne']
        have hr2 : (1 - p) * (1 / 2 / (1 - p) - 1) = 1 / 2 - (1 - p) := by field_simp [h1p_pos.ne']
        linarith
  -- Bound the rest sum by `(1 - p) * log (2^g / (1 - p))` via `tag_concavity_log_sum_bound`
  have hrest_le : ∑ a ∈ S_rest, -((μ {a}).toReal * Real.log ((μ {a}).toReal)) ≤
      -(1 - p) * Real.log (1 - p) + (1 - p) * ((g : ℝ) * Real.log 2) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp_le1) with h1 | h1p_pos
    · have hall0 : ∀ a ∈ S_rest, (μ {a}).toReal = 0 := fun a ha =>
        le_antisymm (by
          have := Finset.single_le_sum (f := fun b => (μ {b}).toReal) (fun _ _ => ENNReal.toReal_nonneg) ha
          linarith) ENNReal.toReal_nonneg
      rw [Finset.sum_eq_zero (fun a ha => by rw [hall0 a ha]; simp), ← h1]; simp
    · have hcard : S_rest.card ≤ 2 ^ g := by
        calc S_rest.card ≤ (Finset.univ : Finset (Fin (2 ^ g))).card := Finset.card_le_card (Finset.erase_subset _ _)
          _ = 2 ^ g := Fintype.card_fin _
      have htc := tag_concavity_log_sum_bound S_rest hcard zero_lt_one (fun a => (μ {a}).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (by rw [hsum_rest]; exact h1p_pos)
      dsimp only at htc
      rw [hsum_rest, one_mul, Nat.cast_pow, Nat.cast_ofNat] at htc
      have hlhs : ∑ a ∈ S_rest, (μ {a}).toReal * Real.log (1 / (μ {a}).toReal) =
          ∑ a ∈ S_rest, -((μ {a}).toReal * Real.log ((μ {a}).toReal)) :=
        Finset.sum_congr rfl fun a _ => by rw [one_div, Real.log_inv]; ring
      rw [hlhs, Real.log_div (by positivity) h1p_pos.ne', Real.log_pow] at htc
      linarith
  linarith

/-- **Equal-or-adjacent cell probability bound (`R14` L120)**:
for two i.i.d. draws from `μ` on `Fin (2 ^ g)` (`g ≥ 1`),
`((μ.prod μ) { q | |(q.1.val : ℤ) - (q.2.val : ℤ)| ≤ 1 }).toReal ≤
  3 / g + 3 * (g * log 2 - finEnt μ) / (g * log 2)`. -/
lemma iid_adj_cell_prob_le_of_entDef {g : ℕ} (hg : 1 ≤ g)
    (μ : Measure (Fin (2 ^ g))) [IsProbabilityMeasure μ] :
    ((μ.prod μ) { q : Fin (2 ^ g) × Fin (2 ^ g) | |(q.1.val : ℤ) - (q.2.val : ℤ)| ≤ 1 }).toReal ≤
      3 / (g : ℝ) + 3 * ((g : ℝ) * Real.log 2 - finEnt μ) / ((g : ℝ) * Real.log 2) := by
  classical
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : (Finset.univ : Finset (Fin (2 ^ g))).Nonempty := Finset.univ_nonempty
  obtain ⟨a_star, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun a => (μ {a}).toReal) hne
  set p_max := (μ {a_star}).toReal
  have hp_le : p_max ≤ 1 / (g : ℝ) + ((g : ℝ) * Real.log 2 - finEnt μ) / ((g : ℝ) * Real.log 2) := by
    have hfe := finEnt_le_log_two_add_one_sub_max μ a_star
    dsimp only at hfe
    have hmul : p_max * ((g : ℝ) * Real.log 2) ≤ Real.log 2 + ((g : ℝ) * Real.log 2 - finEnt μ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hg_pos hlog2).le
    rw [mul_div_cancel_right₀ _ (mul_pos hg_pos hlog2).ne', add_div] at hdiv
    have hrew : Real.log 2 / ((g : ℝ) * Real.log 2) = 1 / (g : ℝ) := by field_simp [hg_pos.ne', hlog2.ne']
    rwa [hrew] at hdiv
  -- Show `(μ.prod μ) { |q.1 - q.2| ≤ 1 } ≤ 3 * p_max`
  let Adj : Set (Fin (2 ^ g) × Fin (2 ^ g)) := { q | |(q.1.val : ℤ) - (q.2.val : ℤ)| ≤ 1 }
  have hAdj_m : MeasurableSet Adj := MeasurableSet.of_discrete
  have hprod_le : ((μ.prod μ) Adj).toReal ≤ 3 * p_max := by
    rw [Measure.prod_apply hAdj_m]
    have hslice : ∀ a : Fin (2 ^ g), μ (Prod.mk a ⁻¹' Adj) ≤ ENNReal.ofReal (3 * p_max) := fun a => by
      let Nb : Finset (Fin (2 ^ g)) := Finset.univ.filter fun b => |(a.val : ℤ) - (b.val : ℤ)| ≤ 1
      have hNb_card : Nb.card ≤ 3 := by
        have hinj : ∀ b ∈ Nb, (b.val : ℤ) ∈ ({(a.val : ℤ) - 1, (a.val : ℤ), (a.val : ℤ) + 1} : Finset ℤ) := fun b hb => by
          have h := (Finset.mem_filter.mp hb).2
          rw [abs_le] at h
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hcard_im : (Nb.image fun b : Fin (2 ^ g) => (b.val : ℤ)).card = Nb.card :=
          Finset.card_image_of_injective _ fun b₁ b₂ h => Fin.ext (Int.ofNat.inj h)
        rw [← hcard_im]
        exact (Finset.card_le_card (Finset.image_subset_iff.mpr hinj)).trans
          (by calc ({(a.val : ℤ) - 1, (a.val : ℤ), (a.val : ℤ) + 1} : Finset ℤ).card
                ≤ ({(a.val : ℤ), (a.val : ℤ) + 1} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({(a.val : ℤ) + 1} : Finset ℤ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp)
      have hset_eq : Prod.mk a ⁻¹' Adj = ⋃ b ∈ Nb, ({b} : Set (Fin (2 ^ g))) := by
        ext b; simp [Adj, Nb]
      rw [hset_eq, measure_biUnion_finset (fun b₁ _ b₂ _ hne' => disjoint_singleton.mpr hne')
        (fun b _ => measurableSet_singleton b)]
      calc ∑ b ∈ Nb, μ {b}
          ≤ ∑ _b ∈ Nb, ENNReal.ofReal p_max := Finset.sum_le_sum fun b _ => by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ {b})]
            exact ENNReal.ofReal_le_ofReal (hmax b (Finset.mem_univ b))
        _ = (Nb.card : ℝ≥0∞) * ENNReal.ofReal p_max := by simp
        _ ≤ 3 * ENNReal.ofReal p_max := by gcongr; exact_mod_cast hNb_card
        _ = ENNReal.ofReal (3 * p_max) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hle_e : ∫⁻ a, μ (Prod.mk a ⁻¹' Adj) ∂μ ≤ ENNReal.ofReal (3 * p_max) :=
      (lintegral_mono hslice).trans (by rw [lintegral_const, measure_univ, mul_one])
    have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)] at htoR
  have hmul : 3 * p_max ≤ 3 / (g : ℝ) + 3 * ((g : ℝ) * Real.log 2 - finEnt μ) / ((g : ℝ) * Real.log 2) := by
    rw [show 3 / (g : ℝ) + 3 * ((g : ℝ) * Real.log 2 - finEnt μ) / ((g : ℝ) * Real.log 2) =
      3 * (1 / (g : ℝ) + ((g : ℝ) * Real.log 2 - finEnt μ) / ((g : ℝ) * Real.log 2)) by ring]
    linarith
  exact hprod_le.trans hmul

/-- **Non-adjacent `n₂`-subcells inside the same `n₁`-cell yield exact exponential probe scale
bounds (`R14` L121–125)**: combines `2^{-n₂} ≤ |y' - y| ≤ 2^{-n₁}` with
`SmallParameterStandardMap.TwoPeak.exponential_probe_separation_absorption`. -/
theorem tiny_probe_param_bounds_of_nonadj
    {α₁ p₁ p₂ α₂ δ D b b_hat B_J B_hat x d_J y y' : ℝ} {n₁ g : ℕ}
    (hα₁ : 1 < α₁) (hp₁ : α₁ < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < α₂) (hα₂ : α₂ < 2)
    (hδ : 0 < δ) (hD4 : 4 ≤ D)
    (hb_bin : |b - b_hat| ≤ 1 / D) (hB_bin : |B_J - B_hat| ≤ 1 / D)
    (hrem : δ * D ≤ b_hat - x)
    (hD_large : (2 + 4 * Real.log 2) / (δ * min (p₁ - α₁) (α₂ - p₂)) ≤ D)
    (hd_lo : 1 / Real.sqrt 2 ≤ d_J) (hd_hi : d_J ≤ 1)
    (hn₁ : n₁ = Nat.ceil ((B_hat + x + p₁ * (b_hat - x)) / Real.log 2))
    (hn₂ : n₁ + g = Nat.ceil ((B_hat + x + p₂ * (b_hat - x)) / Real.log 2))
    (harg1_nn : 0 ≤ B_hat + x + p₁ * (b_hat - x))
    (hsame : dyadicFloor n₁ y' = dyadicFloor n₁ y)
    (hnonadj : 2 ≤ |((dyadicFloorSub n₁ g y').val : ℤ) - ((dyadicFloorSub n₁ g y).val : ℤ)|) :
    Real.exp (-α₂ * (b - x)) ≤ |d_J * Real.exp (B_J + x) * (y' - y)| ∧
      |d_J * Real.exp (B_J + x) * (y' - y)| ≤ Real.exp (-α₁ * (b - x)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2n1 : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
  have h2n2 : (0 : ℝ) < (2 : ℝ) ^ (n₁ + g) := by positivity
  have hD_pos : 0 < D := by linarith
  -- Distance bounds `2^{-(n₁ + g)} ≤ |y' - y| ≤ 2^{-n₁}`
  have hdist_hi : |y' - y| ≤ ((2 : ℝ) ^ n₁)⁻¹ := by
    have h1 := Int.floor_le ((2 : ℝ) ^ n₁ * y)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ n₁ * y)
    have h3 := Int.floor_le ((2 : ℝ) ^ n₁ * y')
    have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ n₁ * y')
    change (dyadicFloor n₁ y : ℝ) ≤ (2 : ℝ) ^ n₁ * y at h1
    change (2 : ℝ) ^ n₁ * y < (dyadicFloor n₁ y : ℝ) + 1 at h2
    change (dyadicFloor n₁ y' : ℝ) ≤ (2 : ℝ) ^ n₁ * y' at h3
    change (2 : ℝ) ^ n₁ * y' < (dyadicFloor n₁ y' : ℝ) + 1 at h4
    rw [hsame] at h3 h4
    have habs : |(2 : ℝ) ^ n₁ * (y' - y)| ≤ 1 := by
      rw [mul_sub, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos h2n1] at habs
    have hdiv := div_le_div_of_nonneg_right habs h2n1.le
    rwa [one_div, mul_div_cancel_left₀ _ h2n1.ne'] at hdiv
  have hdist_lo : ((2 : ℝ) ^ (n₁ + g))⁻¹ ≤ |y' - y| := by
    have hadd1 := dyadicFloor_add_eq n₁ g y
    have hadd2 := dyadicFloor_add_eq n₁ g y'
    have hdiff_fl : 2 ≤ |dyadicFloor (n₁ + g) y' - dyadicFloor (n₁ + g) y| := by
      rw [hadd1, hadd2, hsame]
      have : (2 ^ g : ℤ) * dyadicFloor n₁ y + ((dyadicFloorSub n₁ g y').val : ℤ) -
          ((2 ^ g : ℤ) * dyadicFloor n₁ y + ((dyadicFloorSub n₁ g y).val : ℤ)) =
          ((dyadicFloorSub n₁ g y').val : ℤ) - ((dyadicFloorSub n₁ g y).val : ℤ) := by ring
      rwa [this]
    have h1 := Int.floor_le ((2 : ℝ) ^ (n₁ + g) * y)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ (n₁ + g) * y)
    have h3 := Int.floor_le ((2 : ℝ) ^ (n₁ + g) * y')
    have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ (n₁ + g) * y')
    change (dyadicFloor (n₁ + g) y : ℝ) ≤ (2 : ℝ) ^ (n₁ + g) * y at h1
    change (2 : ℝ) ^ (n₁ + g) * y < (dyadicFloor (n₁ + g) y : ℝ) + 1 at h2
    change (dyadicFloor (n₁ + g) y' : ℝ) ≤ (2 : ℝ) ^ (n₁ + g) * y' at h3
    change (2 : ℝ) ^ (n₁ + g) * y' < (dyadicFloor (n₁ + g) y' : ℝ) + 1 at h4
    have hdiffR : (2 : ℝ) ≤ |(dyadicFloor (n₁ + g) y' : ℝ) - (dyadicFloor (n₁ + g) y : ℝ)| := by
      exact_mod_cast hdiff_fl
    have habs : 1 ≤ |(2 : ℝ) ^ (n₁ + g) * (y' - y)| := by
      rw [mul_sub]
      rcases le_or_gt (dyadicFloor (n₁ + g) y : ℝ) (dyadicFloor (n₁ + g) y' : ℝ) with hle | hlt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiffR
        have : 1 ≤ (2 : ℝ) ^ (n₁ + g) * y' - (2 : ℝ) ^ (n₁ + g) * y := by linarith
        exact this.trans (le_abs_self _)
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hdiffR
        have : 1 ≤ (2 : ℝ) ^ (n₁ + g) * y - (2 : ℝ) ^ (n₁ + g) * y' := by linarith
        exact this.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
    rw [abs_mul, abs_of_pos h2n2] at habs
    have hdiv := div_le_div_of_nonneg_right habs h2n2.le
    rwa [one_div, mul_div_cancel_left₀ _ h2n2.ne'] at hdiv
  -- Convert `2^{-n₁}` and `2^{-(n₁ + g)}` to exponentials via `hn₁`, `hn₂`
  have hB_quarter : |B_J - B_hat| ≤ 1 / 4 :=
    hB_bin.trans ((div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 4)).mpr (by linarith))
  have hB_abs := abs_le.mp hB_quarter
  have hb_x_nn : 0 ≤ b_hat - x := by nlinarith
  have harg2_nn : 0 ≤ B_hat + x + p₂ * (b_hat - x) := by nlinarith
  have hn1_ge : (B_hat + x + p₁ * (b_hat - x)) / Real.log 2 ≤ (n₁ : ℝ) := by
    rw [hn₁]; exact Nat.le_ceil _
  have hn2_lt : ((n₁ + g : ℕ) : ℝ) < (B_hat + x + p₂ * (b_hat - x)) / Real.log 2 + 1 := by
    rw [hn₂]; exact Nat.ceil_lt_add_one (div_nonneg harg2_nn hlog2.le)
  have hpow_eq : ∀ m : ℕ, ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m : ℝ) * Real.log 2) := fun m => by
    rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos]
  have hd_pos : 0 < d_J := lt_of_lt_of_le (by positivity) hd_lo
  have hτ_abs : |d_J * Real.exp (B_J + x) * (y' - y)| = d_J * Real.exp (B_J + x) * |y' - y| := by
    rw [abs_mul, abs_of_pos (mul_pos hd_pos (Real.exp_pos _))]
  have hτ_hi : |d_J * Real.exp (B_J + x) * (y' - y)| ≤ 2 * Real.exp (-p₁ * (b_hat - x)) := by
    rw [hτ_abs]
    calc d_J * Real.exp (B_J + x) * |y' - y|
        ≤ 1 * Real.exp (B_J + x) * ((2 : ℝ) ^ n₁)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hd_hi (Real.exp_pos _).le) hdist_hi (abs_nonneg _)
            (mul_nonneg zero_le_one (Real.exp_pos _).le)
      _ = Real.exp (B_J + x - (n₁ : ℝ) * Real.log 2) := by
          rw [one_mul, hpow_eq, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.log 2 - p₁ * (b_hat - x)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : B_hat + x + p₁ * (b_hat - x) ≤ (n₁ : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hn1_ge
          have h2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
          linarith
      _ = 2 * Real.exp (-p₁ * (b_hat - x)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos]; congr 1; ring
  have hτ_lo : (1 / 4 : ℝ) * Real.exp (-p₂ * (b_hat - x)) ≤ |d_J * Real.exp (B_J + x) * (y' - y)| := by
    rw [hτ_abs]
    have hsqrt2_le : (Real.sqrt 2)⁻¹ = Real.exp (-(Real.log 2 / 2)) := by
      rw [Real.exp_neg]; congr 1
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]; congr 1; ring
    calc (1 / 4 : ℝ) * Real.exp (-p₂ * (b_hat - x))
        = Real.exp (-2 * Real.log 2 + -p₂ * (b_hat - x)) := by
          rw [Real.exp_add]; congr 1
          have : -2 * Real.log 2 = Real.log ((2 : ℝ) ^ (-2 : ℤ)) := by rw [Real.log_zpow]; ring
          rw [this, Real.exp_log (by norm_num)]; norm_num
      _ ≤ Real.exp (-(Real.log 2 / 2) + (B_J + x) - ((n₁ + g : ℕ) : ℝ) * Real.log 2) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : ((n₁ + g : ℕ) : ℝ) * Real.log 2 < B_hat + x + p₂ * (b_hat - x) + Real.log 2 := by
            have := (lt_div_iff₀ hlog2).mp (by linarith : ((n₁ + g : ℕ) : ℝ) - 1 < (B_hat + x + p₂ * (b_hat - x)) / Real.log 2)
            linarith
          have h2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
          linarith
      _ = (1 / Real.sqrt 2) * Real.exp (B_J + x) * ((2 : ℝ) ^ (n₁ + g))⁻¹ := by
          rw [one_div, hsqrt2_le, hpow_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ d_J * Real.exp (B_J + x) * |y' - y| :=
          mul_le_mul (mul_le_mul_of_nonneg_right hd_lo (Real.exp_pos _).le) hdist_lo
            (inv_nonneg.mpr h2n2.le) (mul_nonneg hd_pos.le (Real.exp_pos _).le)
  exact exponential_probe_separation_absorption hα₁ hp₁ hp₁₂ hp₂ hα₂ hδ (by linarith : 2 ≤ D) hb_bin hrem hD_large hτ_lo hτ_hi

/-- **Windowed 1D entropy-increment sum bound (`R14` L111–116)**:
for any non-decreasing sequence `E : ℕ → ℝ` (in particular `n ↦ axisEnt lam n g`) and any window
`[n₀, n₁]` with `n₀ + r ≤ n₁`,
`∑ m ∈ Finset.Icc n₀ (n₁ - r), (E (m + r) - E m) ≤ r * (E n₁ - E n₀)`. -/
lemma sum_axisEnt_window_diff_le (E : ℕ → ℝ) (hmono : ∀ m, E m ≤ E (m + 1))
    {n₀ n₁ r : ℕ} (hle : n₀ + r ≤ n₁) :
    ∑ m ∈ Finset.Icc n₀ (n₁ - r), (E (m + r) - E m) ≤ (r : ℝ) * (E n₁ - E n₀) := by
  have htel : ∀ (d m : ℕ), E (m + d) - E m = ∑ j ∈ Finset.range d, (E (m + j + 1) - E (m + j)) := fun d => by
    induction d with
    | zero => intro m; simp
    | succ d ih => intro m; rw [Finset.sum_range_succ, ← ih m]; ring
  simp_rw [htel r]
  rw [Finset.sum_comm]
  have heach : ∀ j ∈ Finset.range r,
      ∑ m ∈ Finset.Icc n₀ (n₁ - r), (E (m + j + 1) - E (m + j)) ≤ E n₁ - E n₀ := fun j hj => by
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hshift : ∑ m ∈ Finset.Icc n₀ (n₁ - r), (E (m + j + 1) - E (m + j)) =
        E (n₁ - r + 1 + j) - E (n₀ + j) := by
      have hrec : ∀ L : ℕ, ∑ m ∈ Finset.Icc n₀ (n₀ + L), (E (m + j + 1) - E (m + j)) =
          E (n₀ + L + 1 + j) - E (n₀ + j) := fun L => by
        induction L with
        | zero =>
          simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
          rw [show n₀ + j + 1 = n₀ + 1 + j by omega]
        | succ L' ihL =>
          have hsub : Finset.Icc n₀ (n₀ + (L' + 1)) = insert (n₀ + (L' + 1)) (Finset.Icc n₀ (n₀ + L')) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : n₀ + (L' + 1) ∉ Finset.Icc n₀ (n₀ + L') := by simp only [Finset.mem_Icc]; omega
          rw [hsub, Finset.sum_insert hnotmem, ihL,
            show n₀ + (L' + 1) + j + 1 = n₀ + (L' + 1) + 1 + j by omega,
            show n₀ + (L' + 1) + j = n₀ + L' + 1 + j by omega]
          ring
      have hEq : n₁ - r = n₀ + (n₁ - r - n₀) := by omega
      conv_lhs => rw [hEq]
      rw [hrec (n₁ - r - n₀), ← hEq]
    rw [hshift]
    have hmon_le : ∀ a b : ℕ, a ≤ b → E a ≤ E b := fun a b hab => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => simp
      | succ d' ihd => exact ihd.trans (hmono (a + d'))
    linarith [hmon_le (n₁ - r + 1 + j) n₁ (by omega), hmon_le n₀ (n₀ + j) (by omega)]
  calc ∑ j ∈ Finset.range r, ∑ m ∈ Finset.Icc n₀ (n₁ - r), (E (m + j + 1) - E (m + j))
      ≤ ∑ _j ∈ Finset.range r, (E n₁ - E n₀) := Finset.sum_le_sum heach
    _ = (r : ℝ) * (E n₁ - E n₀) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end

end SmallParameterStandardMap.TwoPeak.R18
