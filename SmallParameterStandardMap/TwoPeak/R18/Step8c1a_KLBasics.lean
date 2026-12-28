module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

@[expose] public section

/-!
# `R18` Step 8c1a: KL Chain-Rule, Discrete Conditioning & `m`-Fold Kernel Powers

Core Standard-Borel KL identities backing `R13` (`e15894a278915635`) Part 1:
1. `measSwap`, `mutInfo`, `klDiv_map_measurableEquiv`, `klDiv_compProd_sum_dirac`,
   `klDiv_finMixture_le`.
2. `finEnt`, `condAtom`, `klDiv_condAtom_sum`, `mutInfo_le_finEnt`.
3. `kernelPow`, `measPow`, `finConsEquiv`, `map_eval_compProd_kernelPow`, and
   `klDiv_compProd_kernelPow`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### 1. Core KL algebraic helpers, finite mixtures, and finite conditioning -/

/-- Swap coordinates of a product measure: `μ.map Prod.swap`. -/
def measSwap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) : Measure (β × α) :=
  μ.map Prod.swap

instance isProbabilityMeasure_measSwap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (measSwap μ) :=
  ⟨by rw [measSwap, Measure.map_apply measurable_swap MeasurableSet.univ]; exact measure_univ⟩

lemma fst_measSwap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) : (measSwap μ).fst = μ.snd := by
  rw [Measure.fst, measSwap, Measure.map_map measurable_fst measurable_swap]; rfl

lemma snd_measSwap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) : (measSwap μ).snd = μ.fst := by
  rw [Measure.snd, measSwap, Measure.map_map measurable_snd measurable_swap]; rfl

lemma measSwap_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] :
    measSwap (μ.prod ν) = ν.prod μ := Measure.prod_swap

/-- Mutual information `I(X; Y) = D(μ ‖ μ.fst × μ.snd)` in `ℝ≥0∞`. -/
def mutInfo {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) : ℝ≥0∞ :=
  klDiv μ (μ.fst.prod μ.snd)

/-- `klDiv` is invariant under measurable equivalences. -/
lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
    Measure.map_id, Measure.map_id] at h

/-- `mutInfo` is symmetric under `measSwap`. -/
lemma mutInfo_measSwap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsProbabilityMeasure μ] :
    mutInfo (measSwap μ) = mutInfo μ := by
  unfold mutInfo
  rw [fst_measSwap, snd_measSwap, ← measSwap_prod]
  exact klDiv_map_measurableEquiv μ (μ.fst.prod μ.snd) MeasurableEquiv.prodComm

/-- Exact KL divergence of a discrete composition-product against the same finite discrete base. -/
lemma klDiv_compProd_sum_dirac {ι α : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace α]
    (w : ι → ℝ≥0) (κ η : Kernel ι α) [IsMarkovKernel κ] [IsMarkovKernel η] :
    let ν : Measure ι := ∑ i : ι, (w i : ℝ≥0∞) • Measure.dirac i
    klDiv (ν ⊗ₘ κ) (ν ⊗ₘ η) = ∑ i : ι, (w i : ℝ≥0∞) * klDiv (κ i) (η i) := by
  classical
  intro ν
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.coe_lt_top
  have hν_app : ∀ i : ι, ν {i} = (w i : ℝ≥0∞) := fun i => by
    simp only [ν, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton i), indicator_singleton]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlint : ∀ f : ι → ℝ≥0∞, ∫⁻ i, f i ∂ν = ∑ i : ι, (w i : ℝ≥0∞) * f i := fun f => by
    simp only [ν, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hset_sing : ∀ (i : ι) (f : ι → ℝ≥0∞), ∫⁻ j in ({i} : Set ι), f j ∂ν = (w i : ℝ≥0∞) * f i := fun i f => by
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hν_app]
  have hac_iff : (ν ⊗ₘ κ) ≪ (ν ⊗ₘ η) ↔ ∀ i : ι, w i ≠ 0 → κ i ≪ η i := by
    constructor
    · intro hac i hwi s hs0
      obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs0
      have h2 : (ν ⊗ₘ κ) ({i} ×ˢ t) = 0 := hac (by
        rw [Measure.compProd_apply_prod (measurableSet_singleton i) htm, hset_sing, ht0, mul_zero])
      rw [Measure.compProd_apply_prod (measurableSet_singleton i) htm, hset_sing] at h2
      have hkt0 : κ i t = 0 := (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hwi)
      exact measure_mono_null hst hkt0
    · intro hall s hs0
      obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs0
      refine measure_mono_null hst ?_
      rw [Measure.compProd_apply htm, hlint] at ht0 ⊢
      rw [Finset.sum_eq_zero_iff] at ht0 ⊢
      intro i hi
      by_cases hwi : w i = 0
      · simp [hwi]
      · have hη0 : η i (Prod.mk i ⁻¹' t) = 0 :=
          (mul_eq_zero.mp (ht0 i hi)).resolve_left (by exact_mod_cast hwi)
        rw [hall i hwi hη0, mul_zero]
  by_cases hac : (ν ⊗ₘ κ) ≪ (ν ⊗ₘ η)
  · have hall := hac_iff.mp hac
    have hrn : (ν ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) =ᵐ[ν ⊗ₘ η] fun p => (κ p.1).rnDeriv (η p.1) p.2 := by
      have hm_rhs : Measurable fun p : ι × α => (κ p.1).rnDeriv (η p.1) p.2 :=
        measurable_from_prod_countable_right fun i => Measure.measurable_rnDeriv (κ i) (η i)
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (Measure.measurable_rnDeriv _ _) hm_rhs fun s hs _ => ?_
      rw [Measure.setLIntegral_rnDeriv hac _, Measure.compProd_apply hs]
      have hset : ∫⁻ p in s, (κ p.1).rnDeriv (η p.1) p.2 ∂(ν ⊗ₘ η) =
          ∫⁻ i, ∫⁻ x in Prod.mk i ⁻¹' s, (κ i).rnDeriv (η i) x ∂(η i) ∂ν := by
        rw [← lintegral_indicator hs, Measure.lintegral_compProd (hm_rhs.indicator hs)]
        refine lintegral_congr fun i => ?_
        rw [← lintegral_indicator (measurable_prodMk_left hs)]
        refine lintegral_congr fun x => ?_
        by_cases hx : (i, x) ∈ s <;> simp [Set.indicator, hx]
      rw [hset, hlint, hlint]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hwi : w i = 0
      · simp [hwi]
      · rw [Measure.setLIntegral_rnDeriv (hall i hwi) _]
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have hcongr : ∫⁻ p, ENNReal.ofReal (klFun ((ν ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p).toReal) ∂(ν ⊗ₘ η) =
        ∫⁻ p, ENNReal.ofReal (klFun ((κ p.1).rnDeriv (η p.1) p.2).toReal) ∂(ν ⊗ₘ η) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn] with p hp using by rw [hp]
    rw [hcongr]
    have hm_kl : Measurable fun p : ι × α =>
        ENNReal.ofReal (klFun ((κ p.1).rnDeriv (η p.1) p.2).toReal) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_klFun.measurable.comp ENNReal.measurable_toReal).comp
          (measurable_from_prod_countable_right fun i => Measure.measurable_rnDeriv (κ i) (η i)))
    rw [Measure.lintegral_compProd hm_kl, hlint]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · rw [← klDiv_eq_lintegral_klFun_of_ac (hall i hwi)]
  · rw [klDiv_of_not_ac hac]
    have hnot : ¬ ∀ i : ι, w i ≠ 0 → κ i ≪ η i := fun h => hac (hac_iff.mpr h)
    push Not at hnot
    obtain ⟨i₀, hwi₀, hnot_ac⟩ := hnot
    have htop : (w i₀ : ℝ≥0∞) * klDiv (κ i₀) (η i₀) = ⊤ := by
      rw [klDiv_of_not_ac hnot_ac, ENNReal.mul_top (by exact_mod_cast hwi₀)]
    exact (top_le_iff.mp (htop ▸ Finset.single_le_sum
      (f := fun i => (w i : ℝ≥0∞) * klDiv (κ i) (η i)) (fun _ _ => zero_le) (Finset.mem_univ i₀))).symm

/-- **Convexity of `klDiv` on finite mixtures**:
`klDiv (∑ i, w i • μ i) π ≤ ∑ i, w i * klDiv (μ i) π`. -/
lemma klDiv_finMixture_le {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (w : ι → ℝ≥0) (hw : ∑ i : ι, (w i : ℝ≥0∞) = 1)
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (π : Measure α) [IsProbabilityMeasure π] :
    klDiv (∑ i : ι, (w i : ℝ≥0∞) • μ i) π ≤ ∑ i : ι, (w i : ℝ≥0∞) * klDiv (μ i) π := by
  classical
  let _mι : MeasurableSpace ι := ⊤
  have _msι : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let ν : Measure ι := ∑ i : ι, (w i : ℝ≥0∞) • Measure.dirac i
  have _hνP : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one, hw]⟩
  let κ : Kernel ι α := { toFun := μ, measurable' := measurable_of_countable _ }
  have _hκM : IsMarkovKernel κ := ⟨fun i => by change IsProbabilityMeasure (μ i); infer_instance⟩
  have hmap1 : (ν ⊗ₘ κ).map Prod.snd = ∑ i : ι, (w i : ℝ≥0∞) • μ i := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs)]
    simp only [ν, κ, Kernel.coe_mk, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply]
    rfl
  have hmap2 : (ν ⊗ₘ Kernel.const ι π).map Prod.snd = π := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs)]
    have hpre : ∀ a : ι, (Prod.mk a ⁻¹' (Prod.snd ⁻¹' s) : Set α) = s := fun _ => rfl
    simp_rw [Kernel.const_apply, hpre]
    rw [lintegral_const, measure_univ, mul_one]
  calc klDiv (∑ i : ι, (w i : ℝ≥0∞) • μ i) π
      = klDiv ((ν ⊗ₘ κ).map Prod.snd) ((ν ⊗ₘ Kernel.const ι π).map Prod.snd) := by rw [hmap1, hmap2]
    _ ≤ klDiv (ν ⊗ₘ κ) (ν ⊗ₘ Kernel.const ι π) := klDiv_map_le _ _ measurable_snd
    _ = ∑ i : ι, (w i : ℝ≥0∞) * klDiv (μ i) π := klDiv_compProd_sum_dirac w κ (Kernel.const ι π)

/-- Finite-alphabet Shannon entropy `H(ν) = ∑_a -ν({a}) log ν({a})` (natural log). -/
def finEnt {γ : Type*} [Fintype γ] [MeasurableSpace γ] (ν : Measure γ) : ℝ :=
  ∑ a : γ, -(ν {a}).toReal * Real.log (ν {a}).toReal

lemma finEnt_nonneg {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    (ν : Measure γ) [IsProbabilityMeasure ν] : 0 ≤ finEnt ν := by
  refine Finset.sum_nonneg fun a _ => ?_
  have hle1 : (ν {a}).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := {a}))
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ν {a})) with h0 | hpos
  · simp [← h0]
  · nlinarith [Real.log_nonpos hpos.le hle1]

/-- Conditional probability measure `L(X | A = a)` at a finite atom `a : γ`, falling back to
`ρ.fst` on zero-mass atoms so it is always a probability measure. -/
def condAtom {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (ρ : Measure (α × γ)) (a : γ) : Measure α :=
  if ρ.snd {a} = 0 then ρ.fst else (ρ.snd {a})⁻¹ • (ρ.restrict (univ ×ˢ {a})).fst

lemma isProbabilityMeasure_condAtom {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ] (a : γ) :
    IsProbabilityMeasure (condAtom ρ a) := by
  unfold condAtom
  split_ifs with h0
  · infer_instance
  · refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.fst_apply MeasurableSet.univ,
      Measure.restrict_apply (measurable_fst MeasurableSet.univ)]
    have heq : (Prod.fst ⁻¹' univ ∩ (univ ×ˢ {a}) : Set (α × γ)) = Prod.snd ⁻¹' {a} := by
      ext ⟨x, y⟩; simp
    rw [heq, ← Measure.snd_apply (measurableSet_singleton a)]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)

/-- Radon-Nikodym derivative of a finite sum of finite measures. -/
private lemma rnDeriv_finset_sum_ae {α γ : Type*} [MeasurableSpace α]
    (S : Finset γ) (μ : γ → Measure α) (ν : Measure α)
    [∀ a, IsFiniteMeasure (μ a)] [IsFiniteMeasure ν] :
    (∑ a ∈ S, μ a).rnDeriv ν =ᵐ[ν] fun x => ∑ a ∈ S, (μ a).rnDeriv ν x := by
  classical
  induction S using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact Measure.rnDeriv_zero ν
  | @insert a T ha ih =>
      rw [Finset.sum_insert ha]
      have hfinT : IsFiniteMeasure (∑ b ∈ T, μ b) := ⟨by
        rw [FunLike.coe_sum, Finset.sum_apply]
        exact ENNReal.sum_lt_top.mpr fun b _ => measure_lt_top _ _⟩
      filter_upwards [Measure.rnDeriv_add' (μ a) (∑ b ∈ T, μ b) ν, ih] with x h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- Explicit discrete conditional Markov kernel `α → Measure γ` for a finite alphabet `γ`,
disintegrating `ρ = ρ.fst ⊗ₘ κ` without requiring `StandardBorelSpace γ`. -/
private lemma exists_discreteCondKernel {α γ : Type*} [Fintype γ] [MeasurableSpace α]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ] :
    ∃ κ : Kernel α γ, IsMarkovKernel κ ∧ ρ.fst ⊗ₘ κ = ρ := by
  classical
  let μa : γ → Measure α := fun a => (ρ.restrict (univ ×ˢ {a})).fst
  have _hμa_fin : ∀ a : γ, IsFiniteMeasure (μa a) := fun a => by dsimp [μa]; infer_instance
  have hsum_μa : ∑ a : γ, μa a = ρ.fst := by
    ext s hs
    simp only [FunLike.coe_sum, Finset.sum_apply, μa, Measure.fst_apply hs,
      Measure.restrict_apply (measurable_fst hs)]
    rw [← measure_biUnion_finset (f := fun a : γ => (Prod.fst ⁻¹' s : Set (α × γ)) ∩ (univ ×ˢ ({a} : Set γ)))
      (fun a _ b _ hab => by
        apply Set.disjoint_left.mpr
        intro p hp1 hp2
        exact hab ((show p.2 = a from hp1.2.2).symm.trans hp2.2.2))
      (fun a _ => (measurable_fst hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a)))]
    congr 1; ext ⟨x, y⟩; simp
  have hac_a : ∀ a : γ, μa a ≪ ρ.fst := fun a =>
    Measure.absolutelyContinuous_of_le (Measure.le_iff.mpr fun s _ => by
      rw [← hsum_μa, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun b => μa b s) (fun _ _ => zero_le) (Finset.mem_univ a))
  have hsum_rn : (fun x => ∑ a : γ, (μa a).rnDeriv ρ.fst x) =ᵐ[ρ.fst] fun _ => 1 := by
    have h1 := rnDeriv_finset_sum_ae Finset.univ μa ρ.fst
    rw [hsum_μa] at h1
    filter_upwards [h1, ρ.fst.rnDeriv_self] with x hx1 hx2
    exact hx1.symm.trans hx2
  let p : γ → α → ℝ≥0∞ := fun a x =>
    if (∑ b : γ, (μa b).rnDeriv ρ.fst x) = 1 then (μa a).rnDeriv ρ.fst x else ρ.snd {a}
  have hp_meas : ∀ a : γ, Measurable (p a) := fun a =>
    Measurable.ite
      ((measurableSet_singleton 1).preimage (Finset.measurable_sum _ fun b _ => Measure.measurable_rnDeriv _ _))
      (Measure.measurable_rnDeriv _ _) measurable_const
  have hp_sum : ∀ x : α, ∑ a : γ, p a x = 1 := fun x => by
    dsimp only [p]
    split_ifs with h1
    · exact h1
    · rw [← measure_biUnion_finset (f := fun a : γ => ({a} : Set γ)) (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun a _ => measurableSet_singleton a)]
      have hu : (⋃ a ∈ (Finset.univ : Finset γ), ({a} : Set γ)) = univ := by ext y; simp
      rw [hu, measure_univ]
  have hp_ae : ∀ a : γ, p a =ᵐ[ρ.fst] (μa a).rnDeriv ρ.fst := fun a => by
    filter_upwards [hsum_rn] with x hx; dsimp only [p]; exact ite_eq_left hx
  let κ : Kernel α γ :=
    { toFun := fun x => ∑ a : γ, p a x • Measure.dirac a
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
        simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hs]
        exact Finset.measurable_sum _ fun a _ => (hp_meas a).mul measurable_const }
  have hM : IsMarkovKernel κ := ⟨fun x => ⟨by
    simp only [κ, Kernel.coe_mk, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
      hp_sum x]⟩⟩
  refine ⟨κ, hM, ?_⟩
  ext s hs
  rw [Measure.compProd_apply hs]
  have hmeas_sec : ∀ a : γ, MeasurableSet { x : α | (x, a) ∈ s } := fun a =>
    (measurable_id.prodMk measurable_const) hs
  have hrhs : ρ s = ∑ a : γ, μa a { x : α | (x, a) ∈ s } := by
    have hdisj_s : s = ⋃ a : γ, (s ∩ (univ ×ˢ {a})) := by ext ⟨x, y⟩; simp
    conv_lhs => rw [hdisj_s]
    rw [measure_iUnion (f := fun a : γ => s ∩ (univ ×ˢ ({a} : Set γ)))
      (fun a b hab => by
        apply Set.disjoint_left.mpr
        intro q h1 h2
        exact hab ((show q.2 = a from h1.2.2).symm.trans h2.2.2))
      (fun a => hs.inter (MeasurableSet.univ.prod (measurableSet_singleton a))), tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Measure.fst_apply (hmeas_sec a), Measure.restrict_apply (measurable_fst (hmeas_sec a))]
    congr 1; ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_univ, mem_singleton_iff, true_and,
      mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨hx, hy⟩ => ⟨hy ▸ hx, hy⟩, fun ⟨hx, hy⟩ => ⟨hy ▸ hx, hy⟩⟩
  rw [hrhs]
  have hκ_app : ∀ x : α, κ x (Prod.mk x ⁻¹' s) = ∑ a : γ, ({ x : α | (x, a) ∈ s }.indicator (p a) x) := fun x => by
    simp only [κ, Kernel.coe_mk, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hxa : (x, a) ∈ s <;> simp [Set.indicator, hxa]
  simp_rw [hκ_app]
  rw [lintegral_finsetSum _ fun a _ => (hp_meas a).indicator (hmeas_sec a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_indicator (hmeas_sec a)]
  calc ∫⁻ x in { x | (x, a) ∈ s }, p a x ∂ρ.fst
      = ∫⁻ x in { x | (x, a) ∈ s }, (μa a).rnDeriv ρ.fst x ∂ρ.fst :=
        setLIntegral_congr_fun_ae (hmeas_sec a) (by filter_upwards [hp_ae a] with x hx _; exact hx)
    _ = μa a { x | (x, a) ∈ s } := Measure.setLIntegral_rnDeriv (hac_a a) _

/-- **Exact finite-conditioning KL identity**:
`∑_a P(A = a) D(L(X | A = a) ‖ π) = D(L(X) ‖ π) + I(X; A)`. -/
lemma klDiv_condAtom_sum {α γ : Type*} [Fintype γ] [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ]
    (π : Measure α) [IsProbabilityMeasure π] :
    ∑ a : γ, ρ.snd {a} * klDiv (condAtom ρ a) π = klDiv ρ.fst π + mutInfo ρ := by
  classical
  have _hCA : ∀ a : γ, IsProbabilityMeasure (condAtom ρ a) := isProbabilityMeasure_condAtom ρ
  let w : γ → ℝ≥0 := fun a => (ρ.snd {a}).toNNReal
  have hw_coe : ∀ a : γ, (w a : ℝ≥0∞) = ρ.snd {a} := fun a =>
    ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hν_eq : ρ.snd = ∑ a : γ, (w a : ℝ≥0∞) • Measure.dirac a := by
    ext s hs
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, hw_coe]
    have hsum : ρ.snd s = ∑ a ∈ Finset.univ.filter (· ∈ s), ρ.snd {a} := by
      rw [← measure_biUnion_finset (f := fun a : γ => ({a} : Set γ)) (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun a _ => measurableSet_singleton a)]
      congr 1; ext x; simp
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ s <;> simp [Set.indicator, ha]
  let κ : Kernel γ α := { toFun := condAtom ρ, measurable' := measurable_of_countable _ }
  have _hκM : IsMarkovKernel κ := ⟨fun a => by change IsProbabilityMeasure (condAtom ρ a); infer_instance⟩
  have hdisint : measSwap ρ = ρ.snd ⊗ₘ κ := by
    ext s hs
    rw [measSwap, Measure.map_apply measurable_swap hs, Measure.compProd_apply hs, hν_eq]
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hw_coe]
    have hpart : (Prod.swap ⁻¹' s : Set (α × γ)) =
        ⋃ a : γ, (Prod.swap ⁻¹' s ∩ (univ ×ˢ {a})) := by
      ext ⟨x, y⟩; simp
    rw [hpart, measure_iUnion (f := fun a : γ => (Prod.swap ⁻¹' s : Set (α × γ)) ∩ (univ ×ˢ ({a} : Set γ)))
      (fun a b hab => by
        apply Set.disjoint_left.mpr
        intro p hp1 hp2
        exact hab ((show p.2 = a from hp1.2.2).symm.trans hp2.2.2))
      (fun a => (measurable_swap hs).inter (MeasurableSet.univ.prod (measurableSet_singleton a))),
      tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ρ (Prod.swap ⁻¹' s ∩ univ ×ˢ {a}) = ρ.snd {a} * condAtom ρ a (Prod.mk a ⁻¹' s)
    unfold condAtom
    split_ifs with h0
    · rw [h0, zero_mul]
      exact measure_mono_null (t := Prod.snd ⁻¹' {a}) (fun p hp => hp.2.2)
        (by rwa [← Measure.snd_apply (measurableSet_singleton a)])
    · rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
        Measure.fst_apply (measurable_prodMk_left hs),
        Measure.restrict_apply (measurable_fst (measurable_prodMk_left hs))]
      congr 1; ext ⟨x, y⟩; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ,
        mem_singleton_iff, true_and]
      exact ⟨fun ⟨hx, hy⟩ => ⟨hy ▸ hx, hy⟩, fun ⟨hx, hy⟩ => ⟨hy ▸ hx, hy⟩⟩
  have hprod : ρ.snd ⊗ₘ Kernel.const γ π = ρ.snd.prod π := Measure.compProd_const
  have hlhs : ∑ a : γ, ρ.snd {a} * klDiv (condAtom ρ a) π = klDiv (measSwap ρ) (ρ.snd.prod π) := by
    rw [hdisint, ← hprod]
    have h1 := klDiv_compProd_sum_dirac w κ (Kernel.const γ π)
    rw [← hν_eq] at h1
    simpa only [hw_coe, κ, Kernel.coe_mk, Kernel.const_apply] using h1.symm
  have hrhs1 : klDiv (measSwap ρ) (ρ.snd.prod π) = klDiv ρ (π.prod ρ.snd) := by
    rw [← measSwap_prod]
    exact klDiv_map_measurableEquiv ρ (π.prod ρ.snd) MeasurableEquiv.prodComm
  obtain ⟨η, _hηM, hη_eq⟩ := exists_discreteCondKernel ρ
  have hrhs2 : klDiv ρ (π.prod ρ.snd) = klDiv ρ.fst π + mutInfo ρ := by
    conv_lhs => rw [← hη_eq, ← Measure.compProd_const]
    rw [klDiv_compProd_eq_add, hη_eq, Measure.compProd_const, mutInfo]
  rw [hlhs, hrhs1, hrhs2]

/-- Mutual information with a finite alphabet `γ` is at most its Shannon entropy `H(A)`. -/
lemma mutInfo_le_finEnt {α γ : Type*} [Fintype γ] [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ] :
    mutInfo ρ ≤ ENNReal.ofReal (finEnt ρ.snd) := by
  have _hCA : ∀ a : γ, IsProbabilityMeasure (condAtom ρ a) := isProbabilityMeasure_condAtom ρ
  have h1 := klDiv_condAtom_sum ρ ρ.fst
  rw [klDiv_self, zero_add] at h1
  rw [← h1]
  unfold finEnt
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => by
    have hle1 : (ρ.snd {a}).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ρ.snd) (s := {a}))
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ρ.snd {a})) with h0 | hpos
    · simp [← h0]
    · nlinarith [Real.log_nonpos hpos.le hle1])]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h0 : ρ.snd {a} = 0
  · simp [h0]
  · have hlt : ρ.snd {a} < ⊤ := measure_lt_top _ _
    have hp_pos : 0 < (ρ.snd {a}).toReal := ENNReal.toReal_pos h0 hlt.ne
    have hle_meas : condAtom ρ a ≤ (ρ.snd {a})⁻¹ • ρ.fst := Measure.le_iff.mpr fun s hs => by
      simp only [condAtom, h0, ↓reduceIte, Measure.smul_apply, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [Measure.fst_apply hs, Measure.fst_apply hs]
      exact Measure.restrict_le_self _
    have hac : condAtom ρ a ≪ ρ.fst :=
      (Measure.absolutelyContinuous_of_le hle_meas).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
    have hrn_le : (condAtom ρ a).rnDeriv ρ.fst ≤ᵐ[ρ.fst] fun _ => (ρ.snd {a})⁻¹ := by
      have hm_rn := Measure.measurable_rnDeriv (condAtom ρ a) ρ.fst
      rw [Filter.EventuallyLE, ae_iff]
      have hsub : { x | ¬ (condAtom ρ a).rnDeriv ρ.fst x ≤ (ρ.snd {a})⁻¹ } ⊆
          ⋃ n : ℕ, { x | (ρ.snd {a})⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (condAtom ρ a).rnDeriv ρ.fst x } := by
        intro x hx
        simp only [mem_ofPred_eq, not_le] at hx
        by_cases htop : (condAtom ρ a).rnDeriv ρ.fst x = ⊤
        · exact mem_iUnion.mpr ⟨0, by simp [htop]⟩
        · have hdiff : 0 < ((condAtom ρ a).rnDeriv ρ.fst x).toReal - ((ρ.snd {a})⁻¹).toReal :=
            sub_pos.mpr (ENNReal.toReal_strict_mono htop hx)
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiff
          refine mem_iUnion.mpr ⟨n, ?_⟩
          have h1 : (ρ.snd {a})⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ =
              ENNReal.ofReal (((ρ.snd {a})⁻¹).toReal + 1 / ((n : ℝ) + 1)) := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
              ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h0), one_div,
              ENNReal.ofReal_inv_of_pos (by positivity)]
            congr 1; simp [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]
          simp only [mem_ofPred_eq]
          rw [h1, ← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      exact measure_mono_null hsub (measure_iUnion_null fun n => by
        let En := { x | (ρ.snd {a})⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (condAtom ρ a).rnDeriv ρ.fst x }
        have hEnm : MeasurableSet En := measurableSet_le measurable_const hm_rn
        have hge : ((ρ.snd {a})⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ρ.fst En ≤ (ρ.snd {a})⁻¹ * ρ.fst En :=
          calc ((ρ.snd {a})⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ρ.fst En
              = ∫⁻ _ in En, ((ρ.snd {a})⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂ρ.fst := (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ x in En, (condAtom ρ a).rnDeriv ρ.fst x ∂ρ.fst :=
                setLIntegral_mono' hEnm fun x hx => hx
            _ = condAtom ρ a En := Measure.setLIntegral_rnDeriv hac En
            _ ≤ (ρ.snd {a})⁻¹ * ρ.fst En := hle_meas En
        rw [add_mul] at hge
        have hfin : (ρ.snd {a})⁻¹ * ρ.fst En ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h0) (measure_ne_top _ _)
        have h0' : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ρ.fst En = 0 := by
          have := ENNReal.add_le_add_iff_left hfin |>.mp (hge.trans (by rw [add_zero]))
          exact le_antisymm this zero_le
        exact (mul_eq_zero.mp h0').resolve_left (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
    have hint_klFun : Integrable (fun x => klFun ((condAtom ρ a).rnDeriv ρ.fst x).toReal) ρ.fst := by
      refine Integrable.mono' (g := fun _ => max 1 (((ρ.snd {a})⁻¹).toReal * |Real.log ((ρ.snd {a})⁻¹).toReal| + 1))
        (integrable_const _)
        (((continuous_klFun.measurable.comp ENNReal.measurable_toReal).comp (Measure.measurable_rnDeriv _ _)).aestronglyMeasurable) ?_
      filter_upwards [hrn_le] with x hx
      rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
      have htr : ((condAtom ρ a).rnDeriv ρ.fst x).toReal ≤ ((ρ.snd {a})⁻¹).toReal :=
        ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr h0) hx
      have hnn : 0 ≤ ((condAtom ρ a).rnDeriv ρ.fst x).toReal := ENNReal.toReal_nonneg
      unfold klFun
      rcases eq_or_lt_of_le hnn with h0' | hp'
      · rw [← h0']; simp
      · have hlog_le : Real.log ((condAtom ρ a).rnDeriv ρ.fst x).toReal ≤ Real.log ((ρ.snd {a})⁻¹).toReal :=
          Real.log_le_log hp' htr
        have h1 : ((condAtom ρ a).rnDeriv ρ.fst x).toReal * Real.log ((condAtom ρ a).rnDeriv ρ.fst x).toReal ≤
            ((ρ.snd {a})⁻¹).toReal * |Real.log ((ρ.snd {a})⁻¹).toReal| :=
          (mul_le_mul_of_nonneg_left (hlog_le.trans (le_abs_self _)) hnn).trans
            (mul_le_mul_of_nonneg_right htr (abs_nonneg _))
        exact (by linarith : _ ≤ ((ρ.snd {a})⁻¹).toReal * |Real.log ((ρ.snd {a})⁻¹).toReal| + 1).trans (le_max_right _ _)
    have hint : Integrable (llr (condAtom ρ a) ρ.fst) (condAtom ρ a) :=
      (integrable_klFun_rnDeriv_iff hac).mp hint_klFun
    have hkl_le : klDiv (condAtom ρ a) ρ.fst ≤ ENNReal.ofReal (-Real.log (ρ.snd {a}).toReal) := by
      rw [klDiv_of_ac_of_integrable hac hint]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
      refine ENNReal.ofReal_le_ofReal ?_
      have hae : ∀ᵐ x ∂(condAtom ρ a), llr (condAtom ρ a) ρ.fst x ≤ -Real.log (ρ.snd {a}).toReal := by
        filter_upwards [hac.ae_le hrn_le, Measure.rnDeriv_pos hac] with x hx hpos
        rw [llr, ← Real.log_inv, ← ENNReal.toReal_inv]
        exact Real.log_le_log (ENNReal.toReal_pos hpos.ne' (lt_of_le_of_lt hx (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h0))).ne)
          (ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr h0) hx)
      calc ∫ x, llr (condAtom ρ a) ρ.fst x ∂(condAtom ρ a)
          ≤ ∫ _, -Real.log (ρ.snd {a}).toReal ∂(condAtom ρ a) :=
            integral_mono_ae hint (integrable_const _) hae
        _ = -Real.log (ρ.snd {a}).toReal := by simp
    calc ρ.snd {a} * klDiv (condAtom ρ a) ρ.fst
        ≤ ρ.snd {a} * ENNReal.ofReal (-Real.log (ρ.snd {a}).toReal) :=
          mul_le_mul_of_nonneg_left hkl_le zero_le
      _ = ENNReal.ofReal (-(ρ.snd {a}).toReal * Real.log (ρ.snd {a}).toReal) := by
          have hr : ρ.snd {a} = ENNReal.ofReal (ρ.snd {a}).toReal := (ENNReal.ofReal_toReal hlt.ne).symm
          conv_lhs => rw [hr]
          rw [← ENNReal.ofReal_mul hp_pos.le, ENNReal.toReal_ofReal hp_pos.le]; congr 1; ring

/-! ### 2. `kernelPow`, `measPow`, and exact `m`-fold replication KL identity -/

/-- Measurable equivalence `β × (Fin m → β) ≃ᵐ (Fin (m + 1) → β)` via `Fin.cons`. -/
def finConsEquiv (β : Type*) [MeasurableSpace β] (m : ℕ) :
    (β × (Fin m → β)) ≃ᵐ (Fin (m + 1) → β) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := Prod.ext (by simp) (funext fun i => by simp)
  right_inv f := by ext i; refine Fin.cases rfl (fun _ => rfl) i
  measurable_toFun := measurable_pi_iff.mpr fun i =>
    Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i
  measurable_invFun := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr fun j => measurable_pi_apply j.succ)

/-- `m`-fold conditionally independent product kernel `α → (Fin m → β)`. -/
def kernelPow {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : (m : ℕ) → Kernel α (Fin m → β)
  | 0 => Kernel.const α (Measure.dirac Fin.elim0)
  | m + 1 => (κ ×ₖ kernelPow κ m).map (finConsEquiv β m)

instance isMarkovKernel_kernelPow {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] : ∀ m : ℕ, IsMarkovKernel (kernelPow κ m)
  | 0 => by dsimp [kernelPow]; infer_instance
  | m + 1 => by
      have _ih : IsMarkovKernel (kernelPow κ m) := isMarkovKernel_kernelPow κ m
      refine ⟨fun a => ?_⟩
      dsimp [kernelPow]
      rw [Kernel.map_apply _ (finConsEquiv β m).measurable]
      exact ⟨by rw [Measure.map_apply (finConsEquiv β m).measurable MeasurableSet.univ]; exact measure_univ⟩

/-- `m`-fold i.i.d. product measure on `Fin m → β`. -/
def measPow {β : Type*} [MeasurableSpace β] (q : Measure β) (m : ℕ) : Measure (Fin m → β) :=
  kernelPow (Kernel.const Unit q) m ()

instance isProbabilityMeasure_measPow {β : Type*} [MeasurableSpace β]
    (q : Measure β) [IsProbabilityMeasure q] (m : ℕ) :
    IsProbabilityMeasure (measPow q m) := by
  unfold measPow; infer_instance

lemma kernelPow_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (q : Measure β) [IsProbabilityMeasure q] :
    ∀ m : ℕ, kernelPow (Kernel.const α q) m = Kernel.const α (measPow q m)
  | 0 => rfl
  | m + 1 => by
      have ih := kernelPow_const (α := α) q m
      ext a s hs
      simp only [kernelPow, measPow, ih, Kernel.map_apply' _ (finConsEquiv β m).measurable _ hs,
        Kernel.prod_apply, Kernel.const_apply]

lemma measPow_succ {β : Type*} [MeasurableSpace β] (q : Measure β) [IsProbabilityMeasure q] (m : ℕ) :
    measPow q (m + 1) = (q.prod (measPow q m)).map (finConsEquiv β m) := by
  ext s hs
  simp only [measPow, kernelPow, Kernel.map_apply' _ (finConsEquiv β m).measurable _ hs,
    Kernel.prod_apply, Kernel.const_apply, Measure.map_apply (finConsEquiv β m).measurable hs]

/-- Every coordinate marginal of `kernelPow κ m a` equals `κ a`. -/
lemma map_eval_kernelPow {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    ∀ (m : ℕ) (i : Fin m) (a : α), (kernelPow κ m a).map (fun f => f i) = κ a
  | 0, i, _ => Fin.elim0 i
  | m + 1, i, a => by
      ext t ht
      rw [Measure.map_apply (measurable_pi_apply i) ht]
      simp only [kernelPow, Kernel.map_apply _ (finConsEquiv β m).measurable,
        Measure.map_apply (finConsEquiv β m).measurable ((measurable_pi_apply i) ht), Kernel.prod_apply]
      refine Fin.cases ?_ (fun j => ?_) i
      · have hpre : (finConsEquiv β m ⁻¹' ((fun f => f 0) ⁻¹' t)) = t ×ˢ univ := by
          ext ⟨b, f⟩; simp [finConsEquiv]
        rw [hpre, Measure.prod_prod, measure_univ, mul_one]
      · have hpre : (finConsEquiv β m ⁻¹' ((fun f => f j.succ) ⁻¹' t)) =
            univ ×ˢ ((fun f : Fin m → β => f j) ⁻¹' t) := by
          ext ⟨b, f⟩; simp [finConsEquiv]
        rw [hpre, Measure.prod_prod, measure_univ, one_mul,
          ← Measure.map_apply (measurable_pi_apply j) ht, map_eval_kernelPow κ m j a]

/-- Every coordinate marginal `(a, y_i)` of `μ ⊗ₘ kernelPow κ m` equals `μ ⊗ₘ κ`. -/
lemma map_eval_compProd_kernelPow {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (m : ℕ) (i : Fin m) : (μ ⊗ₘ kernelPow κ m).map (fun p => (p.1, p.2 i)) = μ ⊗ₘ κ := by
  have hm_eval : Measurable fun p : α × (Fin m → β) => (p.1, p.2 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm_eval hs, Measure.compProd_apply (hm_eval hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  have h1 := congrArg (fun M : Measure β => M (Prod.mk a ⁻¹' s)) (map_eval_kernelPow κ m i a)
  rwa [Measure.map_apply (measurable_pi_apply i) (measurable_prodMk_left hs)] at h1

/-- **Exact `m`-fold conditionally independent replication KL identity**:
`D(μ ⊗ₘ κ^⊗m ‖ μ ⊗ₘ q^⊗m) = m · D(μ ⊗ₘ κ ‖ μ ⊗ₘ q)`. -/
lemma klDiv_compProd_kernelPow {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (q : Measure β) [IsProbabilityMeasure q] :
    ∀ m : ℕ, klDiv (μ ⊗ₘ kernelPow κ m) (μ ⊗ₘ Kernel.const α (measPow q m)) =
      (m : ℝ≥0∞) * klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const α q)
  | 0 => by
      simp only [Nat.cast_zero, zero_mul]
      have heq : kernelPow κ 0 = Kernel.const α (measPow q 0) := rfl
      rw [heq, klDiv_self]
  | m + 1 => by
      let e1 : (α × (β × (Fin m → β))) ≃ᵐ (α × (Fin (m + 1) → β)) :=
        (MeasurableEquiv.refl α).prodCongr (finConsEquiv β m)
      let e2 : (α × (β × (Fin m → β))) ≃ᵐ ((α × β) × (Fin m → β)) :=
        (MeasurableEquiv.prodAssoc).symm
      let e12 : ((α × β) × (Fin m → β)) ≃ᵐ (α × (Fin (m + 1) → β)) := e2.symm.trans e1
      have hmap_gen : ∀ (κ₁ : Kernel α β) (η : Kernel α (Fin m → β)) [IsMarkovKernel κ₁] [IsMarkovKernel η],
          ((μ ⊗ₘ κ₁) ⊗ₘ (η.comap Prod.fst measurable_fst)).map e12 =
            μ ⊗ₘ ((κ₁ ×ₖ η).map (finConsEquiv β m)) := by
        intro κ₁ η _ _
        ext s hs
        rw [Measure.map_apply e12.measurable hs,
          Measure.compProd_apply (e12.measurable hs),
          Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (e12.measurable hs)),
          Measure.compProd_apply hs]
        refine lintegral_congr fun a => ?_
        simp only [Kernel.map_apply _ (finConsEquiv β m).measurable,
          Measure.map_apply (finConsEquiv β m).measurable (measurable_prodMk_left hs),
          Kernel.prod_apply, Measure.prod_apply ((finConsEquiv β m).measurable (measurable_prodMk_left hs))]
        refine lintegral_congr fun b => ?_
        simp only [Kernel.comap_apply]; rfl
      have hmap_lhs : ((μ ⊗ₘ κ) ⊗ₘ ((kernelPow κ m).comap Prod.fst measurable_fst)).map e12 =
          μ ⊗ₘ kernelPow κ (m + 1) := hmap_gen κ (kernelPow κ m)
      have hmap_rhs : ((μ ⊗ₘ Kernel.const α q) ⊗ₘ ((Kernel.const α (measPow q m)).comap Prod.fst measurable_fst)).map e12 =
          μ ⊗ₘ Kernel.const α (measPow q (m + 1)) := by
        have h1 := hmap_gen (Kernel.const α q) (Kernel.const α (measPow q m))
        have hconst_r : (Kernel.const α q ×ₖ Kernel.const α (measPow q m)).map (finConsEquiv β m) =
            Kernel.const α (measPow q (m + 1)) := by
          rw [← kernelPow_const q m, ← kernelPow_const q (m + 1)]; rfl
        rwa [hconst_r] at h1
      rw [← hmap_lhs, ← hmap_rhs, klDiv_map_measurableEquiv _ _ e12, klDiv_compProd_eq_add]
      let e3 : ((α × β) × (Fin m → β)) ≃ᵐ ((α × (Fin m → β)) × β) :=
        { toFun := fun p => ((p.1.1, p.2), p.1.2)
          invFun := fun p => ((p.1.1, p.2), p.1.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
            (measurable_snd.comp measurable_fst)
          measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
            (measurable_snd.comp measurable_fst) }
      let κb : Kernel (α × (Fin m → β)) β := κ.comap Prod.fst measurable_fst
      have _hκbM : IsMarkovKernel κb := by dsimp [κb]; infer_instance
      have hswap_gen : ∀ (η : Kernel α (Fin m → β)) [IsMarkovKernel η],
          ((μ ⊗ₘ κ) ⊗ₘ (η.comap Prod.fst measurable_fst)).map e3 = (μ ⊗ₘ η) ⊗ₘ κb := by
        intro η _
        ext s hs
        rw [Measure.map_apply e3.measurable hs, Measure.compProd_apply (e3.measurable hs),
          Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (e3.measurable hs)),
          Measure.compProd_apply hs, Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hs)]
        refine lintegral_congr fun a => ?_
        simp only [Kernel.comap_apply, κb]
        have hs' : MeasurableSet { p : β × (Fin m → β) | ((a, p.2), p.1) ∈ s } :=
          ((measurable_const.prodMk measurable_snd).prodMk measurable_fst) hs
        have hs'' : MeasurableSet { p : (Fin m → β) × β | ((a, p.1), p.2) ∈ s } :=
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hs
        have h1 : ∫⁻ b, η a (Prod.mk (a, b) ⁻¹' (e3 ⁻¹' s)) ∂κ a =
            ((κ a).prod (η a)) { p : β × (Fin m → β) | ((a, p.2), p.1) ∈ s } := by
          rw [Measure.prod_apply hs']; rfl
        have h2 : ∫⁻ y, κ a (Prod.mk (a, y) ⁻¹' s) ∂η a =
            ((η a).prod (κ a)) { p : (Fin m → β) × β | ((a, p.1), p.2) ∈ s } := by
          rw [Measure.prod_apply hs'']; rfl
        rw [h1, h2, ← measSwap_prod, measSwap, Measure.map_apply measurable_swap hs']
        rfl
      have hterm2 : klDiv ((μ ⊗ₘ κ) ⊗ₘ (kernelPow κ m).comap Prod.fst measurable_fst)
            ((μ ⊗ₘ κ) ⊗ₘ (Kernel.const α (measPow q m)).comap Prod.fst measurable_fst) =
          klDiv (μ ⊗ₘ kernelPow κ m) (μ ⊗ₘ Kernel.const α (measPow q m)) := by
        rw [← klDiv_map_measurableEquiv _ _ e3, hswap_gen (kernelPow κ m),
          hswap_gen (Kernel.const α (measPow q m)), klDiv_compProd_left]
      rw [hterm2, klDiv_compProd_kernelPow μ κ q m, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end

end SmallParameterStandardMap.TwoPeak.R18
