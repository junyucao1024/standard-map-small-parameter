module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3a_AsymptoticMainArrays
public import SmallParameterStandardMap.TwoPeak.R18.Step8c3b2_AuxSamples
public import SmallParameterStandardMap.TwoPeak.R17

@[expose] public section

/-!
# `R18` Step 9b3b1: Grid Conditional Copy Attachment & Slice-Mixture Probe Bounds

Reusable measure-theoretic engine for attaching `X`-probes and tiny `P`-probes across the entire
`(n + 2) × (n + 2)` main array and bounding their strip-collision and adjacent-cell probabilities:
1. `attachGridCopies` & `attachGridCopies_props`: attaches an `I`-indexed family of `k`-copy
   conditionally i.i.d. probes fixing `Φ i (X₀ i ω)` in a single `compProd`, preserving the ambient
   law `Λ` and giving every single `i : I` the exact `attachCopies` marginal law.
2. `dyadicFloor_eq_of_ge`: monotonicity of dyadic cell agreement (`n₀ ≤ n₁`).
3. `sliceMixture_condCopyList_lintegral`: exact slice-mixture disintegration of
   `(P_law.map Φ) ⊗ₘ condCopyListKernel P_law Φ (k + 1)` over a finite disjoint mixture
   `Z⁻¹ • (ν_ref.prod volume).restrict (⋃ a ∈ F, S a ×ˢ I a)` when the dyadic depth `n_of a t : ℕ`
   depends measurably on `(a, t)`.
4. `slice_strip_prob_le_of_condFinEnt`: averages `mean_cond_blTest_diff_le` + `probe_strip_prob_le_of_bl`
   into a direct strip-collision bound on a single `(μ, n)` slice.
5. `slice_adj_subcell_prob_le_of_condFinEnt`: averages `iid_adj_cell_prob_le_of_entDef` via
   `integral_finEnt_deficiency_compProd` into a direct adjacent-subcell bound on a single `(μ, n₁, g)` slice.
6. `tinyBandP1`, `tinyBandP2`, and `tinyBand_params_spec`: explicit inner exponents
   `p₁ l < p₂ l` strictly inside `(tinyBandLo l, tinyBandHi l)` with uniform gap `1 / 10800`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## 1. Finite-Index Grid Attachment via `kernelFinProd` -/

/-- Product Markov kernel indexed by an arbitrary finite type `I`, built from `kernelFinProd`. -/
def kernelFintypeProd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {I : Type*} [Fintype I] (κ : I → Kernel Ω β) : Kernel Ω (I → β) :=
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  (kernelFinProd (fun j : Fin (Fintype.card I) => κ (e.symm j))).map (fun f i => f (e i))

lemma measurable_precomp_equiv {I J β : Type*} [MeasurableSpace β] (e : I ≃ J) :
    Measurable fun f : J → β => fun i : I => f (e i) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)

instance isMarkovKernel_kernelFintypeProd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {I : Type*} [Fintype I] (κ : I → Kernel Ω β) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (kernelFintypeProd κ) := by
  unfold kernelFintypeProd
  have _ : ∀ j : Fin (Fintype.card I), IsMarkovKernel (κ ((Fintype.equivFin I).symm j)) :=
    fun j => inferInstance
  exact Kernel.IsMarkovKernel.map _ (measurable_precomp_equiv (Fintype.equivFin I))

lemma map_eval_kernelFintypeProd {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {I : Type*} [Fintype I] (κ : I → Kernel Ω β) [∀ i, IsMarkovKernel (κ i)]
    (i : I) (ω : Ω) :
    (kernelFintypeProd κ ω).map (fun f => f i) = κ i ω := by
  unfold kernelFintypeProd
  let e := Fintype.equivFin I
  have _ : ∀ j : Fin (Fintype.card I), IsMarkovKernel (κ (e.symm j)) := fun j => inferInstance
  rw [Kernel.map_apply _ (measurable_precomp_equiv e),
    Measure.map_map (measurable_pi_apply i) (measurable_precomp_equiv e)]
  change (kernelFinProd (fun j => κ (e.symm j)) ω).map (fun f => f (e i)) = κ i ω
  rw [map_eval_kernelFinProd (fun j => κ (e.symm j)) (e i) ω, e.symm_apply_apply]

/-- Attach an `I`-indexed grid of `k`-copy conditionally i.i.d. probes fixing `Φ i (X₀ i ω)`
to an ambient coupling `(Ω, Λ)` in a single `compProd`. -/
def attachGridCopies {Ω E Φ_sp I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace Φ_sp] [Fintype I]
    (Λ : Measure Ω) (P_law : Measure E) [IsProbabilityMeasure P_law]
    {X₀ : I → Ω → E} (hX₀ : ∀ i, Measurable (X₀ i))
    {Φ : I → E → Φ_sp} (hΦ : ∀ i, Measurable (Φ i)) (k : ℕ) :
    Measure (Ω × (I → Fin k → E)) :=
  Λ ⊗ₘ kernelFintypeProd (fun i : I =>
    (condCopyListKernel P_law (Φ i) k).comap (Φ i ∘ X₀ i) ((hΦ i).comp (hX₀ i)))

/-- **Exact properties of `attachGridCopies`**:
1. `IsProbabilityMeasure Λ_ext`.
2. `Λ_ext.fst = Λ` (ambient coupling untouched).
3. For every `i : I`, projecting `p ↦ (p.1, p.2 i)` yields `attachCopies Λ P_law (hX₀ i) (hΦ i) k`.
4. Consequently, every copy `p.2 i u` has exact marginal `P_law`, fixes `Φ i (p.2 i u) = Φ i (X₀ i p.1)`
   almost surely (when `Φ_sp` is Standard Borel), and `(Φ i (X₀ i p.1), Fin.cons (X₀ i p.1) (p.2 i))`
   has exact law `(P_law.map (Φ i)) ⊗ₘ condCopyListKernel P_law (Φ i) (k + 1)`. -/
theorem attachGridCopies_props {Ω E Φ_sp I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace Φ_sp] [Fintype I]
    (Λ : Measure Ω) [IsProbabilityMeasure Λ] (P_law : Measure E) [IsProbabilityMeasure P_law]
    {X₀ : I → Ω → E} (hX₀ : ∀ i, Measurable (X₀ i))
    {Φ : I → E → Φ_sp} (hΦ : ∀ i, Measurable (Φ i))
    (hmarg : ∀ i, Λ.map (X₀ i) = P_law) (k : ℕ) :
    let Λ_ext := attachGridCopies Λ P_law hX₀ hΦ k
    IsProbabilityMeasure Λ_ext ∧
    Λ_ext.fst = Λ ∧
    (∀ i : I, Λ_ext.map (fun p => (p.1, p.2 i)) = attachCopies Λ P_law (hX₀ i) (hΦ i) k) ∧
    (∀ i : I, ∀ u : Fin k, Λ_ext.map (fun p => p.2 i u) = P_law) ∧
    (StandardBorelSpace Φ_sp → ∀ i : I, ∀ u : Fin k,
      ∀ᵐ p ∂Λ_ext, Φ i (p.2 i u) = Φ i (X₀ i p.1)) ∧
    (∀ i : I, Λ_ext.map (fun p => (Φ i (X₀ i p.1), Fin.cons (X₀ i p.1) (p.2 i))) =
      (P_law.map (Φ i)) ⊗ₘ condCopyListKernel P_law (Φ i) (k + 1)) := by
  intro Λ_ext
  let κ_i : I → Kernel Ω (Fin k → E) := fun i =>
    (condCopyListKernel P_law (Φ i) k).comap (Φ i ∘ X₀ i) ((hΦ i).comp (hX₀ i))
  have _ : ∀ i, IsMarkovKernel (κ_i i) := fun i => inferInstance
  have _ : IsProbabilityMeasure Λ_ext := by dsimp only [Λ_ext, attachGridCopies]; infer_instance
  have hfst : Λ_ext.fst = Λ := Measure.fst_compProd Λ (kernelFintypeProd κ_i)
  have hproj : ∀ i : I, Λ_ext.map (fun p => (p.1, p.2 i)) = attachCopies Λ P_law (hX₀ i) (hΦ i) k := fun i => by
    have hm_proj : Measurable fun p : Ω × (I → Fin k → E) => (p.1, p.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    ext s hs
    rw [Measure.map_apply hm_proj hs]
    dsimp only [Λ_ext, attachGridCopies, attachCopies]
    rw [Measure.compProd_apply (hm_proj hs), Measure.compProd_apply hs]
    refine lintegral_congr fun ω => ?_
    have hpre : Prod.mk ω ⁻¹' ((fun p : Ω × (I → Fin k → E) => (p.1, p.2 i)) ⁻¹' s) =
        (fun f : I → Fin k → E => f i) ⁻¹' (Prod.mk ω ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (hs.preimage measurable_prodMk_left),
      map_eval_kernelFintypeProd κ_i i ω]
  refine ⟨inferInstance, hfst, hproj, ?_, ?_, ?_⟩
  · intro i u
    have hm1 : Measurable fun p : Ω × (I → Fin k → E) => (p.1, p.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hm2 : Measurable fun q : Ω × (Fin k → E) => q.2 u :=
      (measurable_pi_apply u).comp measurable_snd
    have hcomp : (fun p : Ω × (I → Fin k → E) => p.2 i u) = (fun q : Ω × (Fin k → E) => q.2 u) ∘
        (fun p => (p.1, p.2 i)) := rfl
    rw [hcomp, ← Measure.map_map hm2 hm1, hproj i]
    exact (attachCopies_props Λ P_law (hX₀ i) (hΦ i) (hmarg i) k).2.2.1 u
  · intro hSB i u
    have hm1 : Measurable fun p : Ω × (I → Fin k → E) => (p.1, p.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hae := (attachCopies_props Λ P_law (hX₀ i) (hΦ i) (hmarg i) k).2.2.2.1 hSB u
    have hdiag_m : MeasurableSet { q : Ω × (Fin k → E) | Φ i (q.2 u) = Φ i (X₀ i q.1) } := by
      have hmL : Measurable fun q : Ω × (Fin k → E) => Φ i (q.2 u) :=
        (hΦ i).comp ((measurable_pi_apply u).comp measurable_snd)
      have hmR : Measurable fun q : Ω × (Fin k → E) => Φ i (X₀ i q.1) :=
        ((hΦ i).comp (hX₀ i)).comp measurable_fst
      exact measurableSet_eq_fun hmL hmR
    rw [← hproj i] at hae
    exact (ae_map_iff hm1.aemeasurable hdiag_m).mp hae
  · intro i
    have hm1 : Measurable fun p : Ω × (I → Fin k → E) => (p.1, p.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hm2 : Measurable fun q : Ω × (Fin k → E) => (Φ i (X₀ i q.1), Fin.cons (α := fun _ => E) (X₀ i q.1) q.2) :=
      (((hΦ i).comp (hX₀ i)).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j => by
          refine Fin.cases ?_ ?_ j
          · simpa only [Fin.cons_zero, Function.comp_def] using (hX₀ i).comp measurable_fst
          · intro l; simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply l).comp measurable_snd)
    have hcomp : (fun p : Ω × (I → Fin k → E) => (Φ i (X₀ i p.1), Fin.cons (X₀ i p.1) (p.2 i))) =
        (fun q : Ω × (Fin k → E) => (Φ i (X₀ i q.1), Fin.cons (X₀ i q.1) q.2)) ∘
        (fun p => (p.1, p.2 i)) := rfl
    rw [hcomp, ← Measure.map_map hm2 hm1, hproj i]
    exact (attachCopies_props Λ P_law (hX₀ i) (hΦ i) (hmarg i) k).2.2.2.2

/-! ## 2. Dyadic Floor Monotonicity -/

/-- Agreement at a finer dyadic depth `n₁ ≥ n₀` implies agreement at the coarser depth `n₀`. -/
lemma dyadicFloor_eq_of_ge {n₀ n₁ : ℕ} (hle : n₀ ≤ n₁) {y y' : ℝ}
    (heq : dyadicFloor n₁ y' = dyadicFloor n₁ y) :
    dyadicFloor n₀ y' = dyadicFloor n₀ y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h1 := dyadicFloor_add_eq n₀ d y
  have h2 := dyadicFloor_add_eq n₀ d y'
  rw [heq] at h2
  have hlt1 : (dyadicFloorSub n₀ d y).val < 2 ^ d := (dyadicFloorSub n₀ d y).isLt
  have hlt2 : (dyadicFloorSub n₀ d y').val < 2 ^ d := (dyadicFloorSub n₀ d y').isLt
  have hlt1' : ((dyadicFloorSub n₀ d y).val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast hlt1
  have hlt2' : ((dyadicFloorSub n₀ d y').val : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast hlt2
  have hpow_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
  have hdiff : (2 ^ d : ℤ) * (dyadicFloor n₀ y' - dyadicFloor n₀ y) =
      ((dyadicFloorSub n₀ d y).val : ℤ) - ((dyadicFloorSub n₀ d y').val : ℤ) := by linarith
  have hbound : |(2 ^ d : ℤ) * (dyadicFloor n₀ y' - dyadicFloor n₀ y)| < (2 ^ d : ℤ) := by
    rw [hdiff, abs_lt]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (dyadicFloorSub n₀ d y).val,
      Nat.cast_nonneg (α := ℤ) (dyadicFloorSub n₀ d y').val]
  rw [abs_mul, abs_of_pos hpow_pos] at hbound
  have hz : |dyadicFloor n₀ y' - dyadicFloor n₀ y| = 0 := by nlinarith [abs_nonneg (dyadicFloor n₀ y' - dyadicFloor n₀ y)]
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

/-! ## 3. Exact Slice-Mixture Disintegration for `condCopyListKernel` -/

/-- Helper: for any Markov kernel `κ : Kernel α β` and measurable `A : Set (α × β)`,
the section measure `a ↦ κ a (Prod.mk a ⁻¹' A)` is measurable. -/
private lemma measurable_kernel_prod_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] {A : Set (α × β)} (hA : MeasurableSet A) :
    Measurable fun a : α => κ a (Prod.mk a ⁻¹' A) := by
  have h1 : Measurable fun a : α => ∫⁻ b, A.indicator (fun _ => (1 : ℝ≥0∞)) (a, b) ∂(κ a) :=
    (measurable_const.indicator hA).lintegral_kernel_prod_right'
  have heq : (fun a : α => ∫⁻ b, A.indicator (fun _ => (1 : ℝ≥0∞)) (a, b) ∂(κ a)) =
      fun a : α => κ a (Prod.mk a ⁻¹' A) := funext fun a => by
    rw [← lintegral_indicator_one (hA.preimage measurable_prodMk_left)]
    refine lintegral_congr fun b => ?_
    by_cases h : (a, b) ∈ A <;> simp [Set.indicator, h]
  rwa [heq] at h1

/-- Exact slice-mixture disintegration of `(P_law.map Φ) ⊗ₘ condCopyListKernel P_law Φ (k + 1)`
when `P_law = Z⁻¹ • (ν_ref.prod volume).restrict (⋃ a ∈ F, S a ×ˢ I a)` is a finite disjoint
product mixture and `Φ(x, t) = (idxOf x, t, w_of (idxOf x) x, dyadicFloor (n_of (idxOf x) t) (y_of (idxOf x) x))`. -/
theorem sliceMixture_condCopyList_lintegral {X α : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [DecidableEq α]
    (ν_ref : Measure X) [SFinite ν_ref] (F : Finset α)
    (S : α → Set X) (I : α → Set ℝ)
    (hS_m : ∀ a ∈ F, MeasurableSet (S a))
    (hI_m : ∀ a ∈ F, MeasurableSet (I a))
    (hS_disj : ∀ a₁ ∈ F, ∀ a₂ ∈ F, a₁ ≠ a₂ → Disjoint (S a₁) (S a₂))
    (hS_pos : ∀ a ∈ F, 0 < ν_ref (S a)) (hS_lt : ∀ a ∈ F, ν_ref (S a) < ⊤)
    (hI_lt : ∀ a ∈ F, volume (I a) < ⊤)
    (idxOf : X → α) (hidx_m : Measurable idxOf)
    (hidx_eq : ∀ a ∈ F, ∀ x ∈ S a, idxOf x = a)
    (w_of y_of : α → X → ℝ) (hw_m : ∀ a, Measurable (w_of a)) (hy_m : ∀ a, Measurable (y_of a))
    (n_of : α → ℝ → ℕ) (hn_m : ∀ a, Measurable (n_of a))
    (hZ_pos : 0 < ∑ a ∈ F, ν_ref (S a) * volume (I a))
    (k : ℕ)
    {f : (α × ℝ × ℝ × ℤ) × (Fin (k + 1) → X × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    let Z : ℝ≥0∞ := ∑ a ∈ F, ν_ref (S a) * volume (I a)
    let Dom : Set (X × ℝ) := ⋃ a ∈ F, S a ×ˢ I a
    let P_law : Measure (X × ℝ) := Z⁻¹ • (ν_ref.prod volume).restrict Dom
    let Φ : X × ℝ → α × ℝ × ℝ × ℤ := fun q =>
      (idxOf q.1, q.2, w_of (idxOf q.1) q.1, dyadicFloor (n_of (idxOf q.1) q.2) (y_of (idxOf q.1) q.1))
    let _ : IsProbabilityMeasure P_law := ⟨by
      dsimp only [P_law, Dom, Z]
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        measure_biUnion_finset (f := fun a => S a ×ˢ I a) (fun a₁ ha₁ a₂ ha₂ hne =>
          disjoint_left.mpr fun q h1 h2 => (hS_disj a₁ ha₁ a₂ ha₂ hne).le_bot ⟨h1.1, h2.1⟩)
          (fun a ha => (hS_m a ha).prod (hI_m a ha))]
      simp_rw [Measure.prod_prod]
      have hZ_lt : (∑ a ∈ F, ν_ref (S a) * volume (I a)) < ⊤ :=
        ENNReal.sum_lt_top.mpr fun a ha => ENNReal.mul_lt_top (hS_lt a ha) (hI_lt a ha)
      exact ENNReal.inv_mul_cancel hZ_pos.ne' hZ_lt.ne⟩
    ∫⁻ p, f p ∂((P_law.map Φ) ⊗ₘ condCopyListKernel P_law Φ (k + 1)) =
      Z⁻¹ * ∑ a ∈ F, if ha : a ∈ F then ν_ref (S a) *
        ∫⁻ t in I a,
          (let μ_a : Measure X := (ν_ref (S a))⁻¹ • ν_ref.restrict (S a)
           let _ : IsProbabilityMeasure μ_a := ⟨by
             dsimp only [μ_a]
             rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
             exact ENNReal.inv_mul_cancel (hS_pos a ha).ne' (hS_lt a ha).ne⟩
           let ψ : X → ℝ × ℤ := fun x => (w_of a x, dyadicFloor (n_of a t) (y_of a x))
           ∫⁻ φ, ∫⁻ v, f ((a, t, φ), fun i => (v i, t))
             ∂(condCopyListKernel μ_a ψ (k + 1) φ) ∂(μ_a.map ψ)) ∂volume else 0 := by
  classical
  intro Z Dom P_law Φ _hP_law
  have hZ_lt : Z < ⊤ := ENNReal.sum_lt_top.mpr fun a ha => ENNReal.mul_lt_top (hS_lt a ha) (hI_lt a ha)
  have hDom_m : MeasurableSet Dom :=
    Finset.measurableSet_biUnion F fun a ha => (hS_m a ha).prod (hI_m a ha)
  have hΦ_m : Measurable Φ := by
    have hm_w : Measurable fun q : X × ℝ => w_of (idxOf q.1) q.1 := by
      intro s hs
      have heq : (fun q : X × ℝ => w_of (idxOf q.1) q.1) ⁻¹' s =
          ⋃ a : α, (idxOf ∘ Prod.fst) ⁻¹' {a} ∩ (fun q : X × ℝ => w_of a q.1) ⁻¹' s := by
        ext q; simp
      rw [heq]; exact MeasurableSet.iUnion fun a =>
        ((hidx_m.comp measurable_fst) (measurableSet_singleton a)).inter
          (((hw_m a).comp measurable_fst) hs)
    have hm_c : Measurable fun q : X × ℝ => dyadicFloor (n_of (idxOf q.1) q.2) (y_of (idxOf q.1) q.1) := by
      intro s hs
      have heq : (fun q : X × ℝ => dyadicFloor (n_of (idxOf q.1) q.2) (y_of (idxOf q.1) q.1)) ⁻¹' s =
          ⋃ a : α, ⋃ m : ℕ, (idxOf ∘ Prod.fst) ⁻¹' {a} ∩
            ((fun q : X × ℝ => n_of a q.2) ⁻¹' {m}) ∩
            ((fun q : X × ℝ => dyadicFloor m (y_of a q.1)) ⁻¹' s) := by
        ext q; simp
      rw [heq]
      exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun m =>
        (((hidx_m.comp measurable_fst) (measurableSet_singleton a)).inter
          (((hn_m a).comp measurable_snd) (measurableSet_singleton m))).inter
          ((((measurable_dyadicFloor m).comp (hy_m a)).comp measurable_fst) hs)
    exact (hidx_m.comp measurable_fst).prodMk (measurable_snd.prodMk (hm_w.prodMk hm_c))
  -- Slice normalized laws `μ_a` (defined for all `a : α` using `if ha : a ∈ F` so `κ_am` is total)
  let x₀ : X := Classical.arbitrary X
  let μ_tot : α → Measure X := fun a =>
    if _ : a ∈ F then (ν_ref (S a))⁻¹ • ν_ref.restrict (S a) else Measure.dirac x₀
  have _hP_tot : ∀ a : α, IsProbabilityMeasure (μ_tot a) := fun a => by
    dsimp only [μ_tot]; split_ifs with ha
    · exact ⟨by
        rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
        exact ENNReal.inv_mul_cancel (hS_pos a ha).ne' (hS_lt a ha).ne⟩
    · infer_instance
  let ψ_am : α → ℕ → X → ℝ × ℤ := fun a m x => (w_of a x, dyadicFloor m (y_of a x))
  have hψ_m : ∀ a m, Measurable (ψ_am a m) := fun a m => (hw_m a).prodMk ((measurable_dyadicFloor m).comp (hy_m a))
  let κ_am : α → ℕ → Kernel (ℝ × ℤ) X := fun a m => condCopyKernel (μ_tot a) (ψ_am a m)
  have hm_pair_const : ∀ t : ℝ, Measurable fun x : X => (x, t) := fun _ => measurable_id.prodMk measurable_const
  have hm_Φpair : Measurable fun q : X × ℝ => (Φ q, q) := hΦ_m.prodMk measurable_id
  -- Explicit candidate conditional kernel `κ_exp : Kernel (α × ℝ × ℝ × ℤ) (X × ℝ)`
  let κ_exp : Kernel (α × ℝ × ℝ × ℤ) (X × ℝ) :=
    Kernel.mk (fun p => (κ_am p.1 (n_of p.1 p.2.1) p.2.2).map (fun x => (x, p.2.1))) (by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      have hA_eq : ∀ p : α × ℝ × ℝ × ℤ,
          ((κ_am p.1 (n_of p.1 p.2.1) p.2.2).map (fun x => (x, p.2.1))) A =
            κ_am p.1 (n_of p.1 p.2.1) p.2.2 ((fun x => (x, p.2.1)) ⁻¹' A) := fun p =>
        Measure.map_apply (hm_pair_const p.2.1) hA
      simp_rw [hA_eq]
      intro s hs
      have hpart : (fun p : α × ℝ × ℝ × ℤ => κ_am p.1 (n_of p.1 p.2.1) p.2.2 ((fun x => (x, p.2.1)) ⁻¹' A)) ⁻¹' s =
          ⋃ a : α, ⋃ m : ℕ, (Prod.fst ⁻¹' ({a} : Set α)) ∩
            ((fun p : α × ℝ × ℝ × ℤ => n_of a p.2.1) ⁻¹' ({m} : Set ℕ)) ∩
            ((fun p : α × ℝ × ℝ × ℤ => κ_am a m p.2.2 ((fun x => (x, p.2.1)) ⁻¹' A)) ⁻¹' s) := by
        ext p; simp
      rw [hpart]
      refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun m =>
        ((measurable_fst (measurableSet_singleton a)).inter
          (((hn_m a).comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton m))).inter ?_
      have hm_am : Measurable fun q : ℝ × (ℝ × ℤ) => κ_am a m q.2 ((fun x => (x, q.1)) ⁻¹' A) := by
        have hm_sec : Measurable fun q : ℝ × (ℝ × ℤ) =>
            ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) (x, q.1) ∂((κ_am a m).prodMkLeft ℝ q) :=
          (measurable_const.indicator
            ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)) hA)).lintegral_kernel_prod_right'
        have heq_sec : (fun q : ℝ × (ℝ × ℤ) =>
            ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) (x, q.1) ∂((κ_am a m).prodMkLeft ℝ q)) =
            fun q : ℝ × (ℝ × ℤ) => κ_am a m q.2 ((fun x => (x, q.1)) ⁻¹' A) := funext fun q => by
          rw [Kernel.prodMkLeft_apply, ← lintegral_indicator_one (hA.preimage (hm_pair_const q.1))]
          refine lintegral_congr fun x => ?_
          by_cases hx : (x, q.1) ∈ A <;> simp [Set.indicator, hx]
        rwa [heq_sec] at hm_sec
      exact (hm_am.comp measurable_snd) hs)
  have _hκ_exp : IsMarkovKernel κ_exp := ⟨fun p => ⟨by
    change ((κ_am p.1 (n_of p.1 p.2.1) p.2.2).map (fun x => (x, p.2.1))) univ = 1
    rw [Measure.map_apply (hm_pair_const p.2.1) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  -- Helper: exact `lintegral` decomposition of `P_law` over `a ∈ F` and `t ∈ I a`
  have hP_lint : ∀ {g : X × ℝ → ℝ≥0∞}, Measurable g →
      ∫⁻ q, g q ∂P_law =
        Z⁻¹ * ∑ a ∈ F, ν_ref (S a) * ∫⁻ t in I a, (∫⁻ x, g (x, t) ∂(μ_tot a)) ∂volume := fun {g} hg => by
    dsimp only [P_law, Dom]
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_biUnion_finset (t := fun a => S a ×ˢ I a) (fun a₁ ha₁ a₂ ha₂ hne =>
        disjoint_left.mpr fun q h1 h2 => (hS_disj a₁ ha₁ a₂ ha₂ hne).le_bot ⟨h1.1, h2.1⟩)
        (fun a ha => (hS_m a ha).prod (hI_m a ha))]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Measure.prod_restrict, lintegral_prod_symm _ hg.aemeasurable]
    have hμ_eq : ν_ref.restrict (S a) = ν_ref (S a) • μ_tot a := by
      simp only [μ_tot, ha, dite_true, smul_smul,
        ENNReal.mul_inv_cancel (hS_pos a ha).ne' (hS_lt a ha).ne, one_smul]
    simp_rw [hμ_eq, lintegral_smul_measure, smul_eq_mul, lintegral_const_mul _ (hg.lintegral_prod_left' (μ := μ_tot a))]
  -- Prove `(P_law.map Φ) ⊗ₘ κ_exp = P_law.map (fun q => (Φ q, q))`
  have hdis_exp : (P_law.map Φ) ⊗ₘ κ_exp = P_law.map (fun q => (Φ q, q)) := by
    ext A hA
    have hm_secA := measurable_kernel_prod_section κ_exp hA
    rw [Measure.compProd_apply hA, Measure.map_apply hm_Φpair hA,
      ← lintegral_indicator_one (hm_Φpair hA),
      lintegral_map hm_secA hΦ_m]
    rw [hP_lint (g := fun q => κ_exp (Φ q) (Prod.mk (Φ q) ⁻¹' A)) (hm_secA.comp hΦ_m),
      hP_lint (g := ((fun q => (Φ q, q)) ⁻¹' A).indicator 1) (measurable_const.indicator (hm_Φpair hA))]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    refine setLIntegral_congr_fun (hI_m a ha) fun t _ => ?_
    have hdis_at := condCopyKernel_disint (μ_tot a) (hψ_m a (n_of a t))
    have h1 : ∀ x ∈ S a, κ_exp (Φ (x, t)) (Prod.mk (Φ (x, t)) ⁻¹' A) =
        κ_am a (n_of a t) (ψ_am a (n_of a t) x)
          (Prod.mk (ψ_am a (n_of a t) x) ⁻¹' ((fun p : (ℝ × ℤ) × X => ((a, t, p.1), (p.2, t))) ⁻¹' A)) := fun x hx => by
      have hidx := hidx_eq a ha x hx
      change ((κ_am (idxOf x) (n_of (idxOf x) t) (w_of (idxOf x) x, dyadicFloor (n_of (idxOf x) t) (y_of (idxOf x) x))).map
        (fun x' => (x', t))) (Prod.mk (Φ (x, t)) ⁻¹' A) = _
      rw [hidx, Measure.map_apply (hm_pair_const t) (hA.preimage measurable_prodMk_left)]
      congr 1; ext x'; simp [Φ, ψ_am, hidx]
    have hae_S : ∀ᵐ x ∂(μ_tot a), x ∈ S a := by
      rw [ae_iff]
      change μ_tot a (S a)ᶜ = 0
      simp only [μ_tot, ha, dite_true, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hS_m a ha).compl, compl_inter_self, measure_empty, mul_zero]
    rw [lintegral_congr_ae (hae_S.mono fun x hx => h1 x hx)]
    let B : Set ((ℝ × ℤ) × X) := (fun p : (ℝ × ℤ) × X => ((a, t, p.1), (p.2, t))) ⁻¹' A
    have hm_emb : Measurable fun p : (ℝ × ℤ) × X => ((a, t, p.1), (p.2, t)) :=
      (measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
        (measurable_snd.prodMk measurable_const)
    have hB_m : MeasurableSet B := hm_emb hA
    have hmp_at : Measurable fun x : X => (ψ_am a (n_of a t) x, x) := (hψ_m a (n_of a t)).prodMk measurable_id
    calc ∫⁻ x, κ_am a (n_of a t) (ψ_am a (n_of a t) x) (Prod.mk (ψ_am a (n_of a t) x) ⁻¹' B) ∂(μ_tot a)
        = ∫⁻ φ, κ_am a (n_of a t) φ (Prod.mk φ ⁻¹' B) ∂((μ_tot a).map (ψ_am a (n_of a t))) :=
          (lintegral_map (measurable_kernel_prod_section (κ_am a (n_of a t)) hB_m) (hψ_m a (n_of a t))).symm
      _ = (((μ_tot a).map (ψ_am a (n_of a t))) ⊗ₘ κ_am a (n_of a t)) B := (Measure.compProd_apply hB_m).symm
      _ = ((μ_tot a).map (fun x => (ψ_am a (n_of a t) x, x))) B := by rw [hdis_at]
      _ = ∫⁻ x, B.indicator (fun _ => (1 : ℝ≥0∞)) (ψ_am a (n_of a t) x, x) ∂(μ_tot a) := by
          rw [Measure.map_apply hmp_at hB_m, ← lintegral_indicator_one (hmp_at hB_m)]
          refine lintegral_congr fun x => ?_
          by_cases hx : (ψ_am a (n_of a t) x, x) ∈ B <;> simp [Set.indicator, hx]
      _ = ∫⁻ x, ((fun q => (Φ q, q)) ⁻¹' A).indicator 1 (x, t) ∂(μ_tot a) := by
          refine lintegral_congr_ae (hae_S.mono fun x hx => ?_)
          have hidx := hidx_eq a ha x hx
          by_cases hmem : (Φ (x, t), (x, t)) ∈ A
          · have hmem' : (ψ_am a (n_of a t) x, x) ∈ B := by
              change ((a, t, ψ_am a (n_of a t) x), (x, t)) ∈ A
              simpa [Φ, ψ_am, hidx] using hmem
            simp [Set.indicator, hmem', hmem]
          · have hmem' : (ψ_am a (n_of a t) x, x) ∉ B := by
              intro h; apply hmem
              change ((a, t, ψ_am a (n_of a t) x), (x, t)) ∈ A at h
              simpa [Φ, ψ_am, hidx] using h
            simp [Set.indicator, hmem', hmem]
  -- Conclude `κ_exp =ᵐ[P_law.map Φ] condCopyKernel P_law Φ`
  have hfst_map : (P_law.map (fun q => (Φ q, q))).fst = P_law.map Φ := by
    rw [Measure.fst, Measure.map_map measurable_fst hm_Φpair]; rfl
  have _hP_pair : IsProbabilityMeasure (P_law.map (fun q => (Φ q, q))) :=
    ⟨by rw [Measure.map_apply hm_Φpair MeasurableSet.univ]; exact measure_univ⟩
  have hae_κ : κ_exp =ᵐ[P_law.map Φ] condCopyKernel P_law Φ := by
    have h1 := eq_condKernel_of_measure_eq_compProd (ρ := P_law.map (fun q => (Φ q, q))) κ_exp
      (by rw [hfst_map]; exact hdis_exp.symm)
    rwa [hfst_map] at h1
  -- Lift `κ_exp =ᵐ condCopyKernel` to `(k + 1)`-fold `kernelFinProd`
  have hfin_map : ∀ (p : α × ℝ × ℝ × ℤ),
      kernelFinProd (fun _ : Fin (k + 1) => κ_exp) p =
        (condCopyListKernel (μ_tot p.1) (ψ_am p.1 (n_of p.1 p.2.1)) (k + 1) p.2.2).map
          (fun v i => (v i, p.2.1)) := fun p => by
    have hm_lift : Measurable fun v : Fin (k + 1) → X => fun i : Fin (k + 1) => (v i, p.2.1) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i).prodMk measurable_const
    have _hP1 : IsProbabilityMeasure ((condCopyListKernel (μ_tot p.1) (ψ_am p.1 (n_of p.1 p.2.1)) (k + 1) p.2.2).map
        (fun v i => (v i, p.2.1))) :=
      ⟨by rw [Measure.map_apply hm_lift MeasurableSet.univ]; exact measure_univ⟩
    refine Measure.ext_of_generateFrom_of_iUnion
      (C := { s | ∃ T : Fin (k + 1) → Set (X × ℝ), (∀ i, MeasurableSet (T i)) ∧ s = Set.univ.pi T })
      (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
      (fun _ => ⟨fun _ => univ, fun _ => MeasurableSet.univ, by ext; simp⟩)
      (fun _ => measure_ne_top _ _) ?_
    · rw [← generateFrom_pi]; congr 1; ext s; simp [eq_comm]
    · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ _
      exact ⟨fun i => T₁ i ∩ T₂ i, fun i => (hT₁ i).inter (hT₂ i), by ext v; simp [forall_and]⟩
    · rintro _ ⟨T, hT, rfl⟩
      rw [kernelFinProd_univ_pi _ p T hT, Measure.map_apply hm_lift (MeasurableSet.univ_pi hT)]
      have hpre : (fun v : Fin (k + 1) → X => fun i => (v i, p.2.1)) ⁻¹' Set.univ.pi T =
          Set.univ.pi (fun i => (fun x : X => (x, p.2.1)) ⁻¹' T i) := by ext v; simp
      rw [hpre, condCopyListKernel, kernelFinProd_univ_pi _ p.2.2 _
        (fun i => (hT i).preimage (hm_pair_const p.2.1))]
      refine Finset.prod_congr rfl fun i _ => ?_
      change ((κ_am p.1 (n_of p.1 p.2.1) p.2.2).map (fun x => (x, p.2.1))) (T i) = _
      rw [Measure.map_apply (hm_pair_const p.2.1) (hT i)]
  have hae_list : kernelFinProd (fun _ : Fin (k + 1) => κ_exp) =ᵐ[P_law.map Φ]
      condCopyListKernel P_law Φ (k + 1) :=
    hae_κ.mono fun p hp => by
      refine Measure.ext_of_generateFrom_of_iUnion
        (C := { s | ∃ T : Fin (k + 1) → Set (X × ℝ), (∀ i, MeasurableSet (T i)) ∧ s = Set.univ.pi T })
        (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
        (fun _ => ⟨fun _ => univ, fun _ => MeasurableSet.univ, by ext; simp⟩)
        (fun _ => measure_ne_top _ _) ?_
      · rw [← generateFrom_pi]; congr 1; ext s; simp [eq_comm]
      · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ _
        exact ⟨fun i => T₁ i ∩ T₂ i, fun i => (hT₁ i).inter (hT₂ i), by ext v; simp [forall_and]⟩
      · rintro _ ⟨T, hT, rfl⟩
        rw [kernelFinProd_univ_pi _ p T hT, condCopyListKernel, kernelFinProd_univ_pi _ p T hT]
        exact Finset.prod_congr rfl fun i _ => by rw [hp]
  -- Evaluate the lintegral via `hae_list`, `hfin_map`, and `hP_lint`
  rw [Measure.lintegral_compProd hf]
  have hm_int : Measurable fun p : α × ℝ × ℝ × ℤ => ∫⁻ v, f (p, v) ∂(kernelFinProd (fun _ : Fin (k + 1) => κ_exp) p) :=
    hf.lintegral_kernel_prod_right'
  rw [lintegral_congr_ae (hae_list.mono fun p hp => by rw [← hp]),
    lintegral_map hm_int hΦ_m,
    hP_lint (g := fun q => ∫⁻ v, f (Φ q, v) ∂(kernelFinProd (fun _ : Fin (k + 1) => κ_exp) (Φ q))) (hm_int.comp hΦ_m)]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [ha, dite_true]
  congr 1
  refine setLIntegral_congr_fun (hI_m a ha) fun t _ => ?_
  have hae_S : ∀ᵐ x ∂(μ_tot a), x ∈ S a := by
    rw [ae_iff]
    change μ_tot a (S a)ᶜ = 0
    simp only [μ_tot, ha, dite_true, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (hS_m a ha).compl, compl_inter_self, measure_empty, mul_zero]
  have hm_lift_t : Measurable fun v : Fin (k + 1) → X => fun i : Fin (k + 1) => (v i, t) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).prodMk measurable_const
  have hcongr : ∀ᵐ x ∂(μ_tot a),
      (∫⁻ v, f (Φ (x, t), v) ∂(kernelFinProd (fun _ : Fin (k + 1) => κ_exp) (Φ (x, t)))) =
        ∫⁻ v, f ((a, t, ψ_am a (n_of a t) x), fun i => (v i, t))
          ∂(condCopyListKernel (μ_tot a) (ψ_am a (n_of a t)) (k + 1) (ψ_am a (n_of a t) x)) :=
    hae_S.mono fun x hx => by
      have hidx := hidx_eq a ha x hx
      have hΦ_eq : Φ (x, t) = (a, t, ψ_am a (n_of a t) x) := by simp [Φ, ψ_am, hidx]
      rw [hΦ_eq, hfin_map (a, t, ψ_am a (n_of a t) x)]
      exact lintegral_map (hf.comp (measurable_const.prodMk measurable_id)) hm_lift_t
  rw [lintegral_congr_ae hcongr]
  have hm_inner : Measurable fun φ : ℝ × ℤ =>
      ∫⁻ v, f ((a, t, φ), fun i => (v i, t))
        ∂(condCopyListKernel (μ_tot a) (ψ_am a (n_of a t)) (k + 1) φ) := by
    have hm_f2 : Measurable fun p : (ℝ × ℤ) × (Fin (k + 1) → X) => f ((a, t, p.1), fun i => (p.2 i, t)) :=
      hf.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
        (measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))
    exact hm_f2.lintegral_kernel_prod_right'
  rw [← lintegral_map hm_inner (hψ_m a (n_of a t))]
  have _hP_a : IsProbabilityMeasure ((ν_ref (S a))⁻¹ • ν_ref.restrict (S a)) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hS_pos a ha).ne' (hS_lt a ha).ne⟩
  have hμ_eq : μ_tot a = (ν_ref (S a))⁻¹ • ν_ref.restrict (S a) := by simp only [μ_tot, ha, dite_true]
  have hcond_eq : ∀ φ, condCopyListKernel (μ_tot a) (ψ_am a (n_of a t)) (k + 1) φ =
      condCopyListKernel ((ν_ref (S a))⁻¹ • ν_ref.restrict (S a)) (ψ_am a (n_of a t)) (k + 1) φ := fun φ => by
    simp only [condCopyListKernel, condCopyKernel, hμ_eq]
  simp_rw [hcond_eq, hμ_eq]; rfl

/-! ## 4. Single-Slice Strip Collision & Adjacent-Subcell Probability Bounds -/

/-- **Single-slice `X`-probe strip collision bound**: combines `mean_cond_blTest_diff_le` and
`probe_strip_prob_le_of_bl` directly on the averaged `(k + 1)`-copy law. -/
theorem slice_strip_prob_le_of_condFinEnt {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {w_coord y_coord : X → ℝ} (hw : Measurable w_coord) (hy : Measurable y_coord)
    (n r k : ℕ) {i j : Fin (k + 1)} (hij : i ≠ j)
    {η δ_s : ℝ} (hη : 0 < η) (hδ : 0 < δ_s) :
    let ψ_n : X → ℝ × ℤ := fun x => (w_coord x, dyadicFloor n (y_coord x))
    let ρ_nr : Measure ((ℝ × ℤ) × Fin (2 ^ r)) :=
      μ.map (fun x => (ψ_n x, dyadicFloorSub n r (y_coord x)))
    let Λ_k : Measure ((ℝ × ℤ) × (Fin (k + 1) → X)) :=
      (μ.map ψ_n) ⊗ₘ condCopyListKernel μ ψ_n (k + 1)
    (Λ_k { p | |dyadicFloorRescale n (y_coord (p.2 i)) - dyadicFloorRescale n (y_coord (p.2 j))| ≤ 4 * η }).toReal ≤
      8 * η + 2 * δ_s +
        (2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) +
          2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log 2 - condFinEnt ρ_nr) / 2)) / min 1 δ_s := by
  intro ψ_n ρ_nr Λ_k
  have hψ_m : Measurable ψ_n := hw.prodMk ((measurable_dyadicFloor n).comp hy)
  have _hPψ : IsProbabilityMeasure (μ.map ψ_n) :=
    ⟨by rw [Measure.map_apply hψ_m MeasurableSet.univ]; exact measure_univ⟩
  have _hPΛ : IsProbabilityMeasure Λ_k := by dsimp only [Λ_k]; infer_instance
  let resc : (ℝ × ℤ) × (Fin (k + 1) → X) → (Fin (k + 1) → ℝ) :=
    fun p l => dyadicFloorRescale n (y_coord (p.2 l))
  have hresc_m : Measurable resc :=
    measurable_pi_iff.mpr fun l => (measurable_dyadicFloorRescale n).comp (hy.comp ((measurable_pi_apply l).comp measurable_snd))
  let ν : Measure (Fin (k + 1) → ℝ) := Λ_k.map resc
  have _hPν : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hresc_m MeasurableSet.univ]; exact measure_univ⟩
  let ε_BL : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) +
    2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * ((r : ℝ) * Real.log 2 - condFinEnt ρ_nr) / 2)
  have hε_nn : 0 ≤ ε_BL := by positivity
  have hbl_ν : ∀ φ : (Fin (k + 1) → ℝ) → ℝ, IsBLTest φ →
      |∫ u, φ u ∂ν - ∫ u, φ u ∂(unifCube (k + 1))| ≤ ε_BL := fun φ hφ => by
    have h1 := mean_cond_blTest_diff_le μ hw hy n r k hφ
    have hcomp_int : ∫ u, φ u ∂ν =
        ∫ φ0, (∫ v, φ (fun l => dyadicFloorRescale n (y_coord (v l)))
          ∂(condCopyListKernel μ ψ_n (k + 1) φ0)) ∂(μ.map ψ_n) := by
      dsimp only [ν]
      rw [integral_map hresc_m.aemeasurable hφ.1.aestronglyMeasurable]
      have hint_f : Integrable (fun p : (ℝ × ℤ) × (Fin (k + 1) → X) => φ (resc p)) Λ_k :=
        Integrable.of_bound (hφ.1.comp hresc_m).aestronglyMeasurable 1
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hφ.2.1 _)
      exact Measure.integral_compProd hint_f
    rw [hcomp_int]
    have hconst : ∫ u, φ u ∂(unifCube (k + 1)) =
        ∫ _φ0, (∫ u, φ u ∂(unifCube (k + 1))) ∂(μ.map ψ_n) := by
      rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    have hm_fib : Measurable fun φ0 : ℝ × ℤ =>
        ∫ v, φ (fun l => dyadicFloorRescale n (y_coord (v l))) ∂(condCopyListKernel μ ψ_n (k + 1) φ0) :=
      ((hφ.1.comp (measurable_pi_iff.mpr fun l =>
        (measurable_dyadicFloorRescale n).comp (hy.comp (measurable_pi_apply l)))).stronglyMeasurable.integral_kernel).measurable
    have hint_fib : Integrable (fun φ0 =>
        ∫ v, φ (fun l => dyadicFloorRescale n (y_coord (v l))) ∂(condCopyListKernel μ ψ_n (k + 1) φ0)) (μ.map ψ_n) :=
      Integrable.of_bound hm_fib.aestronglyMeasurable 1 (ae_of_all _ fun φ0 => by
        rw [Real.norm_eq_abs]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ v, |φ (fun l => dyadicFloorRescale n (y_coord (v l)))| ∂(condCopyListKernel μ ψ_n (k + 1) φ0)
            ≤ ∫ _v, (1 : ℝ) ∂(condCopyListKernel μ ψ_n (k + 1) φ0) :=
              integral_mono (Integrable.of_bound (continuous_abs.measurable.comp (hφ.1.comp
                (measurable_pi_iff.mpr fun l => (measurable_dyadicFloorRescale n).comp
                  (hy.comp (measurable_pi_apply l))))).aestronglyMeasurable 1
                (ae_of_all _ fun _ => by rw [Real.norm_eq_abs, abs_abs]; exact hφ.2.1 _))
                (integrable_const 1) (fun _ => hφ.2.1 _)
          _ = 1 := by simp)
    rw [hconst, ← integral_sub hint_fib (integrable_const _)]
    exact abs_integral_le_integral_abs.trans h1
  have hS_m : MeasurableSet { u : Fin (k + 1) → ℝ | |u i - u j| ≤ 4 * η } :=
    measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))) measurable_const
  have hmeq : Λ_k { p | |dyadicFloorRescale n (y_coord (p.2 i)) - dyadicFloorRescale n (y_coord (p.2 j))| ≤ 4 * η } =
      ν { u | |u i - u j| ≤ 4 * η } := by
    dsimp only [ν]; rw [Measure.map_apply hresc_m hS_m]; rfl
  rw [hmeq]
  exact probe_strip_prob_le_of_bl ν hij hη hδ hε_nn hbl_ν

/-- **Single-slice tiny `P`-probe adjacent-subcell bound**: integrates `iid_adj_cell_prob_le_of_entDef`
against `μ.map ψ_{n₁}` using `integral_finEnt_deficiency_compProd`. -/
theorem slice_adj_subcell_prob_le_of_condFinEnt {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {w_coord y_coord : X → ℝ} (hw : Measurable w_coord) (hy : Measurable y_coord)
    (n₁ : ℕ) {g : ℕ} (hg : 1 ≤ g) :
    let ψ_n : X → ℝ × ℤ := fun x => (w_coord x, dyadicFloor n₁ (y_coord x))
    let ρ_g : Measure ((ℝ × ℤ) × Fin (2 ^ g)) :=
      μ.map (fun x => (ψ_n x, dyadicFloorSub n₁ g (y_coord x)))
    let Λ_2 : Measure ((ℝ × ℤ) × (Fin 2 → X)) :=
      (μ.map ψ_n) ⊗ₘ condCopyListKernel μ ψ_n 2
    (Λ_2 { p | |((dyadicFloorSub n₁ g (y_coord (p.2 0))).val : ℤ) -
        ((dyadicFloorSub n₁ g (y_coord (p.2 1))).val : ℤ)| ≤ 1 }).toReal ≤
      3 / (g : ℝ) + 3 * ((g : ℝ) * Real.log 2 - condFinEnt ρ_g) / ((g : ℝ) * Real.log 2) := by
  intro ψ_n ρ_g Λ_2
  have hψ_m : Measurable ψ_n := hw.prodMk ((measurable_dyadicFloor n₁).comp hy)
  have _hPψ : IsProbabilityMeasure (μ.map ψ_n) :=
    ⟨by rw [Measure.map_apply hψ_m MeasurableSet.univ]; exact measure_univ⟩
  let κ := condCopyKernel μ ψ_n
  let sub : X → Fin (2 ^ g) := fun x => dyadicFloorSub n₁ g (y_coord x)
  have hsub_m : Measurable sub := (measurable_dyadicFloorSub n₁ g).comp hy
  let κ_g : Kernel (ℝ × ℤ) (Fin (2 ^ g)) := κ.map sub
  have _hκg : IsMarkovKernel κ_g := Kernel.IsMarkovKernel.map κ hsub_m
  let Adj : Set (Fin (2 ^ g) × Fin (2 ^ g)) := { q | |(q.1.val : ℤ) - (q.2.val : ℤ)| ≤ 1 }
  have hAdj_m : MeasurableSet Adj := MeasurableSet.of_discrete
  let E : Set ((ℝ × ℤ) × (Fin 2 → X)) := { p | (sub (p.2 0), sub (p.2 1)) ∈ Adj }
  have hE_m : MeasurableSet E :=
    ((hsub_m.comp ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      (hsub_m.comp ((measurable_pi_apply 1).comp measurable_snd))) hAdj_m
  -- Identify each fiber's `2`-copy subcell marginal with `(κ_g φ).prod (κ_g φ)`
  have hfib_eq : ∀ φ : ℝ × ℤ,
      condCopyListKernel μ ψ_n 2 φ (Prod.mk φ ⁻¹' E) = ((κ_g φ).prod (κ_g φ)) Adj := fun φ => by
    have hm_pair : Measurable fun v : Fin 2 → X => (sub (v 0), sub (v 1)) :=
      (hsub_m.comp (measurable_pi_apply 0)).prodMk (hsub_m.comp (measurable_pi_apply 1))
    have hmap_eq : (condCopyListKernel μ ψ_n 2 φ).map (fun v => (sub (v 0), sub (v 1))) =
        (κ_g φ).prod (κ_g φ) := by
      have _hP1 : IsProbabilityMeasure ((condCopyListKernel μ ψ_n 2 φ).map (fun v => (sub (v 0), sub (v 1)))) :=
        ⟨by rw [Measure.map_apply hm_pair MeasurableSet.univ]; exact measure_univ⟩
      refine Measure.ext_of_generateFrom_of_iUnion
        (C := { s | ∃ A B : Set (Fin (2 ^ g)), MeasurableSet A ∧ MeasurableSet B ∧ s = A ×ˢ B })
        (B := fun _ : ℕ => univ) ?_ ?_ (Set.iUnion_const univ)
        (fun _ => ⟨univ, univ, MeasurableSet.univ, MeasurableSet.univ, by simp⟩)
        (fun _ => measure_ne_top _ _) ?_
      · rw [← generateFrom_prod]; congr 1; ext s; simp [Set.mem_image2, eq_comm]
      · rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
        exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext p; simp; tauto⟩
      · rintro _ ⟨A, B, hA, hB, rfl⟩
        rw [Measure.map_apply hm_pair (hA.prod hB), Measure.prod_prod]
        let T : Fin 2 → Set X := fun i => if i = 0 then sub ⁻¹' A else sub ⁻¹' B
        have hT_m : ∀ i, MeasurableSet (T i) := fun i => by fin_cases i; exact hsub_m hA; exact hsub_m hB
        have hpre : (fun v : Fin 2 → X => (sub (v 0), sub (v 1))) ⁻¹' (A ×ˢ B) = Set.univ.pi T := by
          ext v; simp only [T, mem_preimage, mem_prod, mem_univ_pi]
          exact ⟨fun ⟨h0, h1⟩ i => by fin_cases i; exact h0; exact h1,
            fun h => ⟨by simpa using h 0, by simpa using h 1⟩⟩
        rw [hpre, condCopyListKernel, kernelFinProd_univ_pi _ φ T hT_m, Fin.prod_univ_two]
        dsimp only [T, κ_g, κ]
        rw [Kernel.map_apply' _ hsub_m φ hA, Kernel.map_apply' _ hsub_m φ hB]; rfl
    rw [← hmap_eq, Measure.map_apply hm_pair hAdj_m]; rfl
  -- Integrate `iid_adj_cell_prob_le_of_entDef` over `φ`
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_a : Measurable fun φ : ℝ × ℤ => (((κ_g φ).prod (κ_g φ)) Adj).toReal := by
    have hm_e : Measurable fun φ : ℝ × ℤ => condCopyListKernel μ ψ_n 2 φ (Prod.mk φ ⁻¹' E) :=
      measurable_kernel_prod_section (condCopyListKernel μ ψ_n 2) hE_m
    have heq_f : (fun φ : ℝ × ℤ => condCopyListKernel μ ψ_n 2 φ (Prod.mk φ ⁻¹' E)) =
        fun φ : ℝ × ℤ => ((κ_g φ).prod (κ_g φ)) Adj := funext hfib_eq
    rw [heq_f] at hm_e
    exact ENNReal.measurable_toReal.comp hm_e
  have hL_eq : (Λ_2 E).toReal = ∫ φ, (((κ_g φ).prod (κ_g φ)) Adj).toReal ∂(μ.map ψ_n) := by
    dsimp only [Λ_2]
    rw [Measure.compProd_apply hE_m]
    simp_rw [hfib_eq]
    have hint_a : Integrable (fun φ => (((κ_g φ).prod (κ_g φ)) Adj).toReal) (μ.map ψ_n) :=
      Integrable.of_bound hm_a.aestronglyMeasurable 1 (ae_of_all _ fun φ => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (κ_g φ).prod (κ_g φ)) (s := Adj))
        rwa [ENNReal.toReal_one] at this)
    have hof := ofReal_integral_eq_lintegral_ofReal hint_a (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    have hlint_eq : ∫⁻ φ, ((κ_g φ).prod (κ_g φ)) Adj ∂(μ.map ψ_n) =
        ∫⁻ φ, ENNReal.ofReal (((κ_g φ).prod (κ_g φ)) Adj).toReal ∂(μ.map ψ_n) :=
      lintegral_congr fun φ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hlint_eq, ← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  have hm_ent : Measurable fun φ => finEnt (κ_g φ) := by
    unfold finEnt
    refine Finset.measurable_sum Finset.univ fun a _ => ?_
    have hm_aa : Measurable fun φ => (κ_g φ {a}).toReal :=
      ENNReal.measurable_toReal.comp (Kernel.measurable_coe κ_g (measurableSet_singleton a))
    exact hm_aa.neg.mul (Real.measurable_log.comp hm_aa)
  have hint_rhs : Integrable (fun φ => 3 / (g : ℝ) +
      3 * ((g : ℝ) * Real.log 2 - finEnt (κ_g φ)) / ((g : ℝ) * Real.log 2)) (μ.map ψ_n) := by
    refine (integrable_const _).add (Integrable.div_const (Integrable.const_mul ?_ 3) _)
    refine (integrable_const _).sub (Integrable.of_bound hm_ent.aestronglyMeasurable ((g : ℝ) * Real.log 2)
      (ae_of_all _ fun φ => ?_))
    have hnn : 0 ≤ finEnt (κ_g φ) := by
      unfold finEnt; refine Finset.sum_nonneg fun a _ => ?_
      rw [neg_mul, neg_nonneg]; refine mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_
      exact Real.log_nonpos ENNReal.toReal_nonneg (by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κ_g φ) (s := {a}))
        rwa [ENNReal.toReal_one] at this)
    have hle := finEnt_le_log_card (κ_g φ)
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle
  have hint_lhs : Integrable (fun φ => (((κ_g φ).prod (κ_g φ)) Adj).toReal) (μ.map ψ_n) :=
    Integrable.of_bound hm_a.aestronglyMeasurable 1 (ae_of_all _ fun φ => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (κ_g φ).prod (κ_g φ)) (s := Adj))
        rwa [ENNReal.toReal_one] at this)
  have hρ_comp : ρ_g = (μ.map ψ_n) ⊗ₘ κ_g := by
    have hm_pm : Measurable (Prod.map (id : ℝ × ℤ → ℝ × ℤ) sub) := measurable_id.prodMap hsub_m
    have hmp : Measurable fun x : X => (ψ_n x, x) := hψ_m.prodMk measurable_id
    have hcomp : (fun x : X => (ψ_n x, sub x)) = Prod.map id sub ∘ (fun x => (ψ_n x, x)) := rfl
    rw [show ρ_g = μ.map (fun x => (ψ_n x, sub x)) from rfl, hcomp,
      ← Measure.map_map hm_pm hmp, ← condCopyKernel_disint μ hψ_m]
    ext s hs
    rw [Measure.map_apply hm_pm hs, Measure.compProd_apply (hm_pm hs), Measure.compProd_apply hs]
    exact lintegral_congr fun φ => (Kernel.map_apply' κ hsub_m φ (hs.preimage measurable_prodMk_left)).symm
  have hdis_ent := integral_finEnt_deficiency_compProd (μ.map ψ_n) κ_g
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← hρ_comp] at hdis_ent
  change (Λ_2 E).toReal ≤ _
  rw [hL_eq]
  calc ∫ φ, (((κ_g φ).prod (κ_g φ)) Adj).toReal ∂(μ.map ψ_n)
      ≤ ∫ φ, (3 / (g : ℝ) + 3 * ((g : ℝ) * Real.log 2 - finEnt (κ_g φ)) / ((g : ℝ) * Real.log 2)) ∂(μ.map ψ_n) :=
        integral_mono hint_lhs hint_rhs fun φ => iid_adj_cell_prob_le_of_entDef hg (κ_g φ)
    _ = 3 / (g : ℝ) + 3 * ((g : ℝ) * Real.log 2 - condFinEnt ρ_g) / ((g : ℝ) * Real.log 2) := by
        rw [integral_add (integrable_const _) (Integrable.div_const (Integrable.const_mul (by
            refine (integrable_const _).sub (Integrable.of_bound hm_ent.aestronglyMeasurable ((g : ℝ) * Real.log 2)
              (ae_of_all _ fun φ => ?_))
            have hnn : 0 ≤ finEnt (κ_g φ) := by
              unfold finEnt; refine Finset.sum_nonneg fun a _ => ?_
              rw [neg_mul, neg_nonneg]; refine mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_
              exact Real.log_nonpos ENNReal.toReal_nonneg (by
                have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κ_g φ) (s := {a}))
                rwa [ENNReal.toReal_one] at this)
            have hle := finEnt_le_log_card (κ_g φ)
            rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle) 3) _),
          integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
          integral_div, integral_const_mul, hdis_ent]

/-! ## 5. Inner Exponents `(p₁ l, p₂ l)` Inside the `216` Tiny-Probe Bands -/

/-- Lower inner exponent `p₁ l` strictly inside `(tinyBandLo l, tinyBandHi l)`. -/
def tinyBandP1 (l : Fin 216) : ℝ := (2 * tinyBandLo l + tinyBandHi l) / 3

/-- Upper inner exponent `p₂ l` strictly inside `(tinyBandLo l, tinyBandHi l)`. -/
def tinyBandP2 (l : Fin 216) : ℝ := (tinyBandLo l + 2 * tinyBandHi l) / 3

lemma tinyBand_params_spec (l : Fin 216) :
    (1 : ℝ) < tinyBandLo l ∧
    tinyBandLo l < tinyBandP1 l ∧
    tinyBandP1 l < tinyBandP2 l ∧
    tinyBandP2 l < tinyBandHi l ∧
    tinyBandHi l < 2 ∧
    tinyBandP1 l - tinyBandLo l = 1 / 10800 ∧
    tinyBandP2 l - tinyBandP1 l = 1 / 10800 ∧
    tinyBandHi l - tinyBandP2 l = 1 / 10800 := by
  have hb := tiny_probe_bands_and_ratio_divergence.2.1 l
  have hlen : tinyBandHi l - tinyBandLo l = 1 / 3600 := by
    unfold tinyBandLo tinyBandHi; push_cast; ring
  unfold tinyBandP1 tinyBandP2
  refine ⟨by linarith [hb.1], by linarith, by linarith, by linarith, by linarith [hb.2.2],
    by linarith, by linarith, by linarith⟩

end

end SmallParameterStandardMap.TwoPeak.R18
